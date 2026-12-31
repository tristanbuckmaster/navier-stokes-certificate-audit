import Audit.adjoint.AdjointCellWholeParts

/-!
# `adjoint/adjoint_defect.py`: `cell_bounds` (lines 338-550), the ten columns of one adjoint on one cell

`cell_bounds.contract`: for one adjoint and one cell, every column of `S` that the parts of the program give is `>= 0`
or `+inf`, and there are numbers `E_col >= 0` with `E_col^(1/2) <= ((1+10^-9) S_col)^(1/2) + loss_col` for each finite
column (`cell_bounds.BoundedWith`, `cell_bounds.loss`: `10^-38` for VALUE and GRADIENT, `10^-100` for the SHARP pair,
`2 10^-110` for ROUNDING, `10^-110` for the others). All losses are at most `10^-38`, so `cell_bounds.Bounded`, the
hypothesis of `dual_norm_bounds.Contract` on the arrays of the cells, holds too. `E` is the exact quantity of the page
for THETA, PHI, FLUX, GROWTH, VALUE, GRADIENT; for the two pairs REMAINDER, ROUNDING and SHARP, SHARP_ROUNDING it
bounds the exact quantity by `I^(1/2) <= E^(1/2) + E'^(1/2)`. The second vector of each pair is also bounded with the
larger weights `1/(o^2+1/4)`.

The columns: 0 THETA, 1 PHI, 2 FLUX, 3 REMAINDER, 4 ROUNDING, 5 GROWTH, 6 VALUE, 7 GRADIENT, 8 SHARP,
9 SHARP_ROUNDING. GROWTH, REMAINDER, ROUNDING, VALUE and GRADIENT are summed over the pieces of nodes (`chunks`);
piece `c` has the nodes `finSigmaFinEquiv ⟨c, m⟩`. SHARP and SHARP_ROUNDING are summed over blocks (tangent, piece).

Each column has its own inputs here, also where the program uses one array for several columns (the amplitudes and
samples): the statement holds for any inputs that satisfy the hypotheses, so also when they are the same. Shared are
the nodes, the coordinates, the weights of the modes and the node weights of the "remainder" rule.

Not here: the case of a missing integrand (the column stays 0; that the exact quantity is 0 is `plan_cell`); the loop
over the groups of adjoints; the sum over the cells (`evaluate`, in `dual_norm_bounds.contract`); and what the parts
name under "NOT proved" (the exact samples and modes, the integrals as weighted sums, the held `g_A + 40 u`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

open cell_bounds in
/-- **`cell_bounds`: the ten columns of one adjoint on one cell.** -/
theorem cell_bounds.contract
    -- the arithmetic, the launches, the pieces of the nodes and the sizes (`defect/ranges.py`, `plan_cell`)
    (M : ArithModel) (lastError : List Bool → Prog ℤ) {C : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (N1 N2 J1 J2 K m : ℕ) (hnn : (∑ c, n c) ≤ 10 ^ 4) (hK : K ≤ 80401) (N11 : 1 ≤ N1) (N21 : 1 ≤ N2)
    (N14 : N1 ≤ 403) (N24 : N2 ≤ 403) (hJ1 : 2 * J1 + 1 ≤ N1) (hJ2 : 2 * J2 + 1 ≤ N2) (hm : 3 ≤ m)
    -- the node coordinates
    (x q r : Fin (∑ c, n c) → Float64Val) (xe qe Re : Fin (∑ c, n c) → ℝ)
    (hx : ∀ nd, (x nd).IsFin ∧ 0 ≤ xe nd ∧ xe nd ≤ 1 ∧ |(x nd).val - xe nd| ≤ 2 * u * xe nd)
    (hq : ∀ nd, (q nd).IsFin ∧ 1 / 10 ^ 8 ≤ qe nd ∧ qe nd = 1 - xe nd ^ 2 ∧ (q nd).val ≤ 1 ∧
      |(q nd).val - qe nd| ≤ 2 * u * qe nd)
    (hr : ∀ nd, (r nd).IsFin ∧ 1 / 10 ^ 4 ≤ Re nd ∧ Re nd ≤ 10 ^ 14 ∧ |(r nd).val - Re nd| ≤ 2 * u * Re nd)
    -- THETA, PHI, FLUX: the potentials and pressures
    (Kp : ℕ) (mid : Fin (∑ c, n c) → Fin 21 → Fin Kp → ComplexF)
    (rad : Fin (∑ c, n c) → Fin 21 → Fin Kp → Float64Val) (zp : Fin (∑ c, n c) → Fin 21 → Fin Kp → ℂ)
    (pair : Fin Kp → Float64Val) (mult : Fin Kp → ℝ) (wθ wφ wf : Fin (∑ c, n c) → Float64Val)
    (Wθ Wφ Wf : Fin (∑ c, n c) → ℝ) (hKp : Kp ≤ 2000)
    (hballp : ∀ nd s k, NonNegOrInf (rad nd s k) ∧
      ((mid nd s k).IsFin → (rad nd s k).IsFin → ‖zp nd s k - (mid nd s k).val‖ ≤ (rad nd s k).val))
    (hmult : ∀ k, (mult k = 1 ∨ mult k = 2) ∧ (pair k).IsFin ∧ (pair k).val = mult k)
    (hWp : ∀ (W : Fin (∑ c, n c) → ℝ) (w : Fin (∑ c, n c) → Float64Val),
      (W, w) = (Wθ, wθ) ∨ (W, w) = (Wφ, wφ) ∨ (W, w) = (Wf, wf) →
      ∀ nd, 0 ≤ W nd ∧ W nd ≤ 101 / 100 * 10 ^ 60 ∧ NonNegOrInf (w nd) ∧ ((w nd).IsFin → W nd ≤ (w nd).val))
    -- the keys of the half torus, the weights of the modes and of the rule "remainder"
    (keys : Fin K → ℤ × ℤ) (hinj : Function.Injective keys)
    (half : ∀ k, 0 < (keys k).1 + (keys k).2 ∨ ((keys k).1 + (keys k).2 = 0 ∧ 0 ≤ (keys k).1))
    (hw : Fin 3 → Fin K → Float64Val) (weight wt : Fin (∑ c, n c) → Float64Val) (W : Fin (∑ c, n c) → ℝ)
    (hhw : ∀ c k, NonNegOrInf (hw c k) ∧ ((hw c k).IsFin → (1 - u) * cell_bounds.hExact m (keys k) c ≤ (hw c k).val))
    (hW : ∀ nd, 0 ≤ W nd ∧ W nd ≤ 10 ^ 88 ∧ W nd * Re nd ^ 2 ≤ 102 / 100 * 10 ^ 88 ∧ NonNegOrInf (weight nd) ∧
      ((weight nd).IsFin → (1 - u) ^ 5 * (W nd * Re nd ^ 2) ≤ (weight nd).val) ∧ NonNegOrInf (wt nd) ∧
      ((wt nd).IsFin → W nd ≤ (wt nd).val))
    -- GROWTH
    (Ka : ℕ) (col : Fin Ka → Fin K) (wk : Fin Ka → ℤ) (zm : Fin 3 → Fin (∑ c, n c) → Fin Ka → ComplexF)
    (zr : Fin 3 → Fin (∑ c, n c) → Fin Ka → Float64Val) (zg : Fin 3 → Fin (∑ c, n c) → Fin Ka → ℂ)
    (hcol : Function.Injective col) (hwk : ∀ k, |wk k| ≤ 400)
    (hballg : ∀ i nd k, NonNegOrInf (zr i nd k) ∧
      ((zm i nd k).IsFin → (zr i nd k).IsFin → ‖zg i nd k - (zm i nd k).val‖ ≤ (zr i nd k).val))
    -- REMAINDER, ROUNDING
    (fw smp : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val)
    (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF)
    (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1)) (neg : Fin K → Bool)
    (a1 a2 a3 : Fin 3 → Fin (∑ c, n c) → Fin K → Option (ComplexF × Float64Val))
    (e1 e2 e3 : Fin 3 → Fin (∑ c, n c) → Fin K → ℂ) (pot : Fin K → Bool)
    (P : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF) (Pr : Fin 3 → Fin (∑ c, n c) → Fin K → Float64Val)
    (p : Fin 3 → Fin (∑ c, n c) → Fin K → ℂ) (w z : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → ℝ)
    (A eA : Fin 12 → Fin (∑ c, n c) → Float64Val) (Aw ew : Fin 15 → Fin (∑ c, n c) → Float64Val) (g : Float64Val)
    (hneg : ∀ k, neg k = decide ((keys k).2 < 0))
    (hsrc : ∀ k, (((src k).1 : ℕ) : ℤ) - (J1 : ℤ) = (if (keys k).2 < 0 then -(keys k).1 else (keys k).1) ∧
      (((src k).2 : ℕ) : ℤ) = |(keys k).2|)
    (hb2 : ∀ a k, (back2 a k 0).IsFin ∧ (back2 a k 1).IsFin ∧
      ‖(⟨(back2 a k 0).val, (back2 a k 1).val⟩ : ℂ) -
          TwoStep.rt N2 (-(((k : ℕ) : ℤ) * ((a : ℕ) : ℤ))) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2)
    (hb1 : ∀ i a, (back1 i a).IsFin ∧
      ‖(back1 i a).val - TwoStep.rt N1 (-((((i : ℕ) : ℤ) - (J1 : ℤ)) * ((a : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤
        40001 / 10000 * u / N1)
    (rep : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (pad15 : ∀ s : Fin 16, 15 ≤ s.val → ∀ n1 nd n2, fw s n1 nd n2 = float64Zero ∧ w s n1 nd n2 = 0)
    (pad12 : ∀ s : Fin 16, 12 ≤ s.val → ∀ n1 nd n2, smp s n1 nd n2 = float64Zero ∧ z s n1 nd n2 = 0)
    (sW : cell_bounds.Sampled (fun s : Fin 15 => fw (Fin.castLE (by norm_num) s))
      (fun s : Fin 15 => w (Fin.castLE (by norm_num) s)) Aw ew)
    (sZ : cell_bounds.Sampled (fun s : Fin 12 => smp (Fin.castLE (by norm_num) s))
      (fun s : Fin 12 => z (Fin.castLE (by norm_num) s)) A eA)
    (ids : ∀ n1 nd n2, w 12 n1 nd n2 = 2 * xe nd * w 6 n1 nd n2 - qe nd * w 8 n1 nd n2 - w 10 n1 nd n2 ∧
      w 13 n1 nd n2 = w 9 n1 nd n2 / qe nd - w 6 n1 nd n2 - w 7 n1 nd n2 ∧
      w 14 n1 nd n2 = w 4 n1 nd n2 + w 2 n1 nd n2 + w 3 n1 nd n2)
    (hadd : ∀ c nd k, cell_bounds.Encl (e1 c nd k) (a1 c nd k) ∧ cell_bounds.Encl (e2 c nd k) (a2 c nd k) ∧
      cell_bounds.Encl (e3 c nd k) (a3 c nd k))
    (hP : ∀ c a k, pot k = true → NonNegOrInf (Pr c a k) ∧ ((P c a k).IsFin → (Pr c a k).IsFin →
      ‖p c a k - (P c a k).val‖ ≤ (Pr c a k).val))
    (gn : NonNegOrInf g) (hg : g.IsFin → cell_bounds.gA N1 N2 ≤ g.val ∧ g.val ≤ 1)
    -- VALUE, GRADIENT: `T` tangents, their samples; the samples of the adjoint; the weights of the two rules
    (T : ℕ) (hT : T ≤ 1000) (smpT : Fin T → Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val)
    (eT AT : Fin T → Fin 16 → Fin (∑ c, n c) → Float64Val) (rhoT : Fin T → Float64Val)
    (zs : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val) (ez Az : Fin 16 → Fin (∑ c, n c) → Float64Val)
    (wT : Fin T → Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → ℝ)
    (zv : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → ℝ) (rhoe : Fin T → ℝ) (Y : ℝ)
    (wtv : Fin 2 → Fin (∑ c, n c) → Float64Val) (Wv : Fin 2 → Fin (∑ c, n c) → ℝ)
    (hrho : ∀ i, 0 ≤ rhoe i ∧ rhoe i ≤ 1 ∧ NonNegOrInf (rhoT i) ∧ ((rhoT i).IsFin → rhoe i ≤ (rhoT i).val))
    (sT : ∀ i, cell_bounds.Sampled (smpT i) (wT i) (AT i) (eT i)) (sV : cell_bounds.Sampled zs zv Az ez)
    (Y0 : 0 ≤ Y) (Y1 : Y ≤ 10 ^ 80)
    (YW : ∀ col i n1 a n2, cell_bounds.exactOf col (fun k => wT i k n1 a n2) (xe a) (qe a) ≤ Y ^ 2)
    (YZ : ∀ n1 a n2, square_norm_exact (fun k => zv k n1 a n2) (qe a) ≤ Y ^ 2)
    (hWv : ∀ col a, 0 ≤ Wv col a ∧ Wv col a ≤ 101 / 100 * 10 ^ 60 ∧ NonNegOrInf (wtv col a) ∧
      ((wtv col a).IsFin → Wv col a ≤ (wtv col a).val))
    -- SHARP, SHARP_ROUNDING: blocks (tangent, piece)
    (J Ts : ℕ) {ns : Fin Ts → ℕ}
    (smpS : (t : Fin Ts) → Fin 16 → Fin N1 → Fin (ns t) → Fin N2 → Float64Val)
    (fz : (t : Fin Ts) → Fin 3 → Fin N1 → Fin (ns t) → Fin N2 → Float64Val)
    (xS qS : (t : Fin Ts) → Fin (ns t) → Float64Val) (AS eS : (t : Fin Ts) → Fin 16 → Fin (ns t) → Float64Val)
    (AzS ezS : (t : Fin Ts) → Fin 3 → Fin (ns t) → Float64Val) (rhoS : Fin Ts → Float64Val)
    (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val) (diag1 : Fin N1 → Fin (J + 1) → ComplexF)
    (h0 : Fin 3 → Fin (J + 1) → Float64Val) (gS : Float64Val) (wtS : (t : Fin Ts) → Fin (ns t) → Float64Val)
    (wS : (t : Fin Ts) → Fin 16 → Fin N1 → Fin (ns t) → Fin N2 → ℝ)
    (zS : (t : Fin Ts) → Fin 3 → Fin N1 → Fin (ns t) → Fin N2 → ℝ) (xeS qeS WS : (t : Fin Ts) → Fin (ns t) → ℝ)
    (ρe : Fin Ts → ℝ)
    (hJS1 : 2 * J + 1 ≤ N1) (hJS2 : 2 * J + 1 ≤ N2) (hTs : Ts ≤ 10 ^ 6) (hns : ∀ t, ns t ≤ 10 ^ 4)
    (hd2 : ∀ a d, (diag2 a d 0).IsFin ∧ (diag2 a d 1).IsFin ∧
      ‖(⟨(diag2 a d 0).val, (diag2 a d 1).val⟩ : ℂ) -
          TwoStep.rt N2 (((d : ℕ) : ℤ) * ((a : ℕ) : ℤ)) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2)
    (hd1 : ∀ a d, (diag1 a d).IsFin ∧
      ‖(diag1 a d).val - TwoStep.rt N1 (-(((d : ℕ) : ℤ) * ((a : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤ 40001 / 10000 * u / N1)
    (hxS : ∀ t a, (xS t a).IsFin ∧ 0 ≤ xeS t a ∧ xeS t a ≤ 1 ∧ |(xS t a).val - xeS t a| ≤ 2 * u * xeS t a)
    (hqS : ∀ t a, (qS t a).IsFin ∧ 0 ≤ qeS t a ∧ qeS t a = 1 - xeS t a ^ 2 ∧
      |(qS t a).val - qeS t a| ≤ 2 * u * qeS t a)
    (sWS : ∀ t, cell_bounds.Sampled (smpS t) (wS t) (AS t) (eS t))
    (sZS : ∀ t, cell_bounds.Sampled (fz t) (zS t) (AzS t) (ezS t))
    (A80 : ∀ t s a, (AS t s a).IsFin → (AS t s a).val ≤ 10 ^ 80)
    (Az80 : ∀ t j a, (AzS t j a).IsFin → (AzS t j a).val ≤ 10 ^ 80)
    (hρ : ∀ t, 0 ≤ ρe t ∧ NonNegOrInf (rhoS t) ∧ ((rhoS t).IsFin → ρe t ≤ (rhoS t).val ∧ (rhoS t).val ≤ 2))
    (hh0 : ∀ c d, NonNegOrInf (h0 c d) ∧ ((h0 c d).IsFin →
      (1 - u) * cell_bounds.hExact m (cell_bounds.diagKey d) c ≤ (h0 c d).val))
    (hWS : ∀ t a, 0 ≤ WS t a ∧ WS t a ≤ 10 ^ 88 ∧ NonNegOrInf (wtS t a) ∧
      ((wtS t a).IsFin → (1 + 5 / 10 ^ 10) * WS t a ≤ (wtS t a).val))
    (gSn : NonNegOrInf gS) (hgS : gS.IsFin → cell_bounds.gA N1 N2 ≤ gS.val ∧ gS.val ≤ 1) :
    -- the runs of the parts of the program
    ∀ th ∈ cell_bounds.theta_phi_flux M mid rad pair q r wθ wφ wf,
    ∀ gr : Fin C → Float64Val, (∀ c, gr c ∈ cell_bounds.growth M col wk (fun a => x (finSigmaFinEquiv ⟨c, a⟩))
      (fun a => q (finSigmaFinEquiv ⟨c, a⟩)) (fun i a k => zm i (finSigmaFinEquiv ⟨c, a⟩) k)
      (fun i a k => zr i (finSigmaFinEquiv ⟨c, a⟩) k) hw (fun a => weight (finSigmaFinEquiv ⟨c, a⟩))) →
    ∀ rem : Fin C → Float64Val, (∀ c, rem c ∈ cell_bounds.remainder M lastError
      (fun s n1 a n2 => fw s n1 (finSigmaFinEquiv ⟨c, a⟩) n2)
      (fun s n1 a n2 => smp s n1 (finSigmaFinEquiv ⟨c, a⟩) n2) (fun a => x (finSigmaFinEquiv ⟨c, a⟩))
      (fun a => q (finSigmaFinEquiv ⟨c, a⟩)) (fun a => r (finSigmaFinEquiv ⟨c, a⟩)) back2 back1 src neg
      (fun i a k => a1 i (finSigmaFinEquiv ⟨c, a⟩) k) (fun i a k => a2 i (finSigmaFinEquiv ⟨c, a⟩) k)
      (fun i a k => a3 i (finSigmaFinEquiv ⟨c, a⟩) k) pot (fun i a k => P i (finSigmaFinEquiv ⟨c, a⟩) k)
      (fun i a k => Pr i (finSigmaFinEquiv ⟨c, a⟩) k) hw (fun a => weight (finSigmaFinEquiv ⟨c, a⟩))) →
    ∀ rnd : Fin C → Float64Val, (∀ c, rnd c ∈ cell_bounds.rounding M
      (fun s a => A s (finSigmaFinEquiv ⟨c, a⟩)) (fun s a => eA s (finSigmaFinEquiv ⟨c, a⟩))
      (fun s a => Aw s (finSigmaFinEquiv ⟨c, a⟩)) (fun s a => ew s (finSigmaFinEquiv ⟨c, a⟩)) g
      (fun a => wt (finSigmaFinEquiv ⟨c, a⟩))) →
    ∀ val : Fin 2 → Fin C → Float64Val, (∀ j c, val j c ∈ cell_bounds.pairColumn M j
      (fun i k n1 a n2 => smpT i k n1 (finSigmaFinEquiv ⟨c, a⟩) n2)
      (fun i k a => eT i k (finSigmaFinEquiv ⟨c, a⟩)) (fun i k a => AT i k (finSigmaFinEquiv ⟨c, a⟩)) rhoT
      (fun k n1 a n2 => zs k n1 (finSigmaFinEquiv ⟨c, a⟩) n2) (fun k a => ez k (finSigmaFinEquiv ⟨c, a⟩))
      (fun k a => Az k (finSigmaFinEquiv ⟨c, a⟩)) (fun a => x (finSigmaFinEquiv ⟨c, a⟩))
      (fun a => q (finSigmaFinEquiv ⟨c, a⟩)) (fun a => wtv j (finSigmaFinEquiv ⟨c, a⟩))) →
    ∀ sh ∈ cell_bounds.sharp M lastError smpS fz xS qS AS eS AzS ezS rhoS diag2 diag1 h0 gS wtS,
      let B := fun a s => cell_bounds.exactSq mult (zp a s)
      ∃ E : Fin 10 → ℝ,
        cell_bounds.BoundedWith cell_bounds.loss E ![th.1, th.2.1, th.2.2, cell_bounds.overPieces M rem,
          cell_bounds.overPieces M rnd, cell_bounds.overPieces M gr, cell_bounds.overPieces M (val 0),
          cell_bounds.overPieces M (val 1), sh.1, sh.2] ∧
        cell_bounds.Bounded E ![th.1, th.2.1, th.2.2, cell_bounds.overPieces M rem, cell_bounds.overPieces M rnd,
          cell_bounds.overPieces M gr, cell_bounds.overPieces M (val 0), cell_bounds.overPieces M (val 1),
          sh.1, sh.2] ∧
        E 0 = (∑ a, Wθ a * (qe a * (B a 3 + B a 4) / 2 + B a 5)) ∧
        E 1 = (∑ a, Wφ a * (((qe a * (B a 6 + B a 7) + B a 9 + B a 10 + B a 12 + B a 13) / 2 + B a 8 +
          qe a * (B a 11 + B a 14)) / Re a ^ 2)) ∧
        E 2 = (∑ a, Wf a * ((qe a * (B a 15 + B a 16) + qe a * qe a * (B a 18 + B a 19)) / 2 + B a 17 +
          qe a * B a 20)) ∧
        E 5 = (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (fun c => cell_bounds.hExact m (keys (col k)) c)
          (cell_bounds.Cart (xe a) (qe a) (fun i => (wk k : ℂ) * zg i a k) 0)) ∧
        (∀ j : Fin 2, E (![6, 7] j) = ∑ a, Wv j a * ((∑ n1, ∑ n2,
          (∑ i, rhoe i * cell_bounds.exactOf j (fun k => wT i k n1 a n2) (xe a) (qe a)) *
            square_norm_exact (fun k => zv k n1 a n2) (qe a)) / ((N1 * N2 : ℕ) : ℝ))) ∧
        Real.sqrt (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe a) (qe a) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c a k)
              (fun c => if pot k then p c a k else 0))) ≤ Real.sqrt (E 3) + Real.sqrt (E 4) ∧
        Real.sqrt (cell_bounds.sharpExact (J := J) m ρe wS zS xeS qeS WS) ≤ Real.sqrt (E 8) + Real.sqrt (E 9) ∧
        -- the second vectors of the two pairs are bounded also with the larger weights
        ((cell_bounds.overPieces M rem).IsFin → (cell_bounds.overPieces M rnd).IsFin →
          ∃ ε : Fin 3 → Fin (∑ c, n c) → Fin K → ℂ,
            Real.sqrt (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (cell_bounds.hExact m (keys k))
                (cell_bounds.Cart (xe a) (qe a) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c a k)
                  (fun c => if pot k then p c a k else 0))) ≤
              Real.sqrt (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (cell_bounds.hExact m (keys k))
                (cell_bounds.Cart (xe a) (qe a)
                  (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c a k - ε c a k)
                  (fun c => if pot k then p c a k else 0))) +
              Real.sqrt (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (cell_bounds.hExact m (keys k))
                (cell_bounds.Cart (xe a) (qe a) (fun c => ε c a k) 0)) ∧
            Real.sqrt (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (cell_bounds.hExact m (keys k))
                (cell_bounds.Cart (xe a) (qe a)
                  (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c a k - ε c a k)
                  (fun c => if pot k then p c a k else 0))) ≤
              Real.sqrt ((1 + 1 / 10 ^ 9) * (cell_bounds.overPieces M rem).val) + 1 / 10 ^ 110 ∧
            Real.sqrt (∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (cell_bounds.hLarge m (keys k))
                (cell_bounds.Cart (xe a) (qe a) (fun c => ε c a k) 0)) ≤
              Real.sqrt ((1 + 1 / 10 ^ 9) * (cell_bounds.overPieces M rnd).val) + 2 / 10 ^ 110) ∧
        (sh.1.IsFin → sh.2.IsFin → ∃ v : (t : Fin Ts) → Fin 3 → Fin (ns t) → Fin (J + 1) → ℂ,
          let err := fun t c n d => cell_bounds.gdiag (wS t) (zS t) (xeS t) (qeS t) c n d - v t c n d
          let hsmall := fun d : Fin (J + 1) => cell_bounds.hExact m (cell_bounds.diagKey d)
          let hlarge := fun d : Fin (J + 1) => cell_bounds.hLarge m (cell_bounds.diagKey d)
          Real.sqrt (cell_bounds.sharpExact (J := J) m ρe wS zS xeS qeS WS) ≤
            Real.sqrt (cell_bounds.sharpForm ρe xeS qeS WS hsmall v) +
              Real.sqrt (cell_bounds.sharpForm ρe xeS qeS WS hsmall err) ∧
          Real.sqrt (cell_bounds.sharpForm ρe xeS qeS WS hsmall v) ≤
            Real.sqrt ((1 + 1 / 10 ^ 9) * sh.1.val) + 1 / 10 ^ 100 ∧
          Real.sqrt (cell_bounds.sharpForm ρe xeS qeS WS hlarge err) ≤
            Real.sqrt ((1 + 1 / 10 ^ 9) * sh.2.val) + 1 / 10 ^ 100) := by
  intro th hth gr hgr rem hrem rnd hrnd val hval sh hsh B
  have un := u_nonneg
  have qe0 : ∀ a, 0 < qe a := fun a => lt_of_lt_of_le (by norm_num) (hq a).2.1
  have qe1 : ∀ a, qe a ≤ 1 := fun a => by rw [(hq a).2.2.1]; linarith [sq_nonneg (xe a)]
  have xe1 : ∀ a, |xe a| ≤ 1 := fun a => by rw [abs_of_nonneg (hx a).2.1]; exact (hx a).2.2.1
  have hx' : ∀ a, (x a).IsFin ∧ |xe a| ≤ 1 ∧ |(x a).val - xe a| ≤ 2 * u * |xe a| := fun a =>
    ⟨(hx a).1, xe1 a, by rw [abs_of_nonneg (hx a).2.1]; exact (hx a).2.2.2⟩
  have hq' : ∀ a, (q a).IsFin ∧ 0 < qe a ∧ qe a = 1 - xe a ^ 2 ∧ |(q a).val - qe a| ≤ 2 * u * qe a := fun a =>
    ⟨(hq a).1, qe0 a, (hq a).2.2.1, (hq a).2.2.2.2⟩
  -- THETA, PHI, FLUX
  have t := cell_bounds.theta_phi_flux.contract M (∑ c, n c) Kp mid rad zp pair mult q r wθ wφ wf qe Re Wθ Wφ Wf
    hnn hKp hballp hmult (fun a => ⟨(hq a).1, (hq a).2.1, qe1 a, (hq a).2.2.2.1, (hq a).2.2.2.2⟩) hr hWp th hth
  obtain ⟨t1, t2, t3⟩ := t
  -- GROWTH
  have hh := fun k => cell_bounds.hExact_le hm (half k)
  have gr_mem := cell_bounds.growth_pieces M hn col wk x q zm zr hw weight gr hgr
  have G := cell_bounds.growth.contract M (∑ c, n c) Ka K col wk x q zm zr hw weight xe qe (fun a => W a * Re a ^ 2)
    zg (fun c k => cell_bounds.hExact m (keys k) c) hnn hK hcol hwk hx'
    (fun a => ⟨(hq a).1, (qe0 a).le, qe1 a, (hq a).2.2.2.2⟩) hballg
    (fun c k => ⟨(hhw c k).1, ((hh k).1 c).1, ((hh k).1 c).2, (hhw c k).2⟩)
    (fun a => ⟨mul_nonneg (hW a).1 (sq_nonneg _), (hW a).2.2.1, (hW a).2.2.2.1, (hW a).2.2.2.2.1⟩) _ gr_mem
  -- REMAINDER, ROUNDING
  have R := cell_bounds.remainder_rounding_pieces M lastError hn N1 N2 J1 J2 K m fw smp x q r back2 back1 src neg keys
    a1 a2 a3 e1 e2 e3 pot P Pr p hw weight wt w z A eA Aw ew g xe qe Re W hnn hK N14 N24 hJ1 hJ2 hm hinj half hneg hsrc
    hb2 hb1 rep kept hx' hq' hr pad15 pad12 sW sZ ids hadd hP hhw hW gn hg rem hrem rnd hrnd
  -- VALUE, GRADIENT
  have V := fun j : Fin 2 => cell_bounds.value_gradient.contract M j T N1 (∑ c, n c) N2 smpT eT AT rhoT zs ez Az x q
    (wtv j) wT zv rhoe xe qe (Wv j) Y hnn hT N11 N14 N21 N24 (fun a => hx a) hq' hrho sT sV Y0 Y1
    (fun i n1 a n2 => YW j i n1 a n2) YZ (hWv j) _
    (cell_bounds.pairColumn_pieces M j hn smpT eT AT rhoT zs ez Az x q (wtv j) (val j) (hval j))
  -- SHARP, SHARP_ROUNDING
  have S := cell_bounds.sharp.contract M lastError N1 N2 J Ts m ns smpS fz xS qS AS eS AzS ezS rhoS diag2 diag1 h0 gS
    wtS wS zS xeS qeS WS ρe N14 N24 hJS1 hJS2 hm hTs hns hd2 hd1 rep kept hxS hqS sWS sZS A80 Az80 hρ hh0 hWS gSn hgS
    sh hsh
  -- the two pairs
  have Irem0 := cell_bounds.sum_form_nonneg (W := fun a => W a * Re a ^ 2) (qe := qe)
    (fun a => mul_nonneg (hW a).1 (sq_nonneg _)) (fun a => (qe0 a).le)
    (h := fun k c => cell_bounds.hExact m (keys k) c) (fun k c => ((hh k).1 c).1)
    (fun a k => cell_bounds.Cart (xe a) (qe a) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c a k)
      (fun c => if pot k then p c a k else 0))
  have pos : ∀ s : Float64Val, ∀ δ : ℝ, 0 ≤ δ → 0 ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * s.val) + δ := fun s δ d =>
    add_nonneg (Real.sqrt_nonneg _) d
  obtain ⟨E3, E4, E30, E40, E34, b3, b4⟩ := cell_bounds.pair_split Irem0 (cell_bounds.overPieces M rem)
    (cell_bounds.overPieces M rnd) (pos _ (1 / 10 ^ 110) (by positivity)) (pos _ (2 / 10 ^ 110) (by positivity))
    (fun f3 f4 => by
      obtain ⟨E', E'', h1, h2, h3, h4, h5, -⟩ := R.2.2 f3 f4
      exact ⟨E', E'', h1, h2, h3, h4, h5⟩)
  have Xsh0 : 0 ≤ cell_bounds.sharpExact (J := J) m ρe wS zS xeS qeS WS := by
    refine Finset.sum_nonneg fun t _ => mul_nonneg (hρ t).1 (cell_bounds.sum_form_nonneg
      (fun a => (hWS t a).1) (fun a => (hqS t a).2.1) (fun d c => ?_) _)
    have half' : 0 < (cell_bounds.diagKey d).1 + (cell_bounds.diagKey d).2 ∨
        ((cell_bounds.diagKey d).1 + (cell_bounds.diagKey d).2 = 0 ∧ 0 ≤ (cell_bounds.diagKey d).1) :=
      Or.inr ⟨by simp [cell_bounds.diagKey], by simp [cell_bounds.diagKey]⟩
    exact ((cell_bounds.hExact_le hm half').1 c).1
  obtain ⟨E8, E9, E80, E90, E89, b8, b9⟩ := cell_bounds.pair_split Xsh0 sh.1 sh.2
    (pos _ (1 / 10 ^ 100) (by positivity)) (pos _ (1 / 10 ^ 100) (by positivity))
    (fun f1 f2 => by
      obtain ⟨-, v, h⟩ := S.2.2 f1 f2
      dsimp only at h
      obtain ⟨p1, p2, h3, h4, h5, -⟩ := h
      exact ⟨_, _, p1, p2, h3, h4, h5⟩)
  have B0 : ∀ a s, 0 ≤ B a s := fun a s => Finset.sum_nonneg fun k _ => by
    refine mul_nonneg ?_ (sq_nonneg _)
    rcases (hmult k).1 with h | h <;> rw [h] <;> norm_num
  have q0 : ∀ a, 0 ≤ qe a := fun a => (qe0 a).le
  let E0 := ∑ a, Wθ a * (qe a * (B a 3 + B a 4) / 2 + B a 5)
  let E1 := ∑ a, Wφ a * (((qe a * (B a 6 + B a 7) + B a 9 + B a 10 + B a 12 + B a 13) / 2 + B a 8 +
    qe a * (B a 11 + B a 14)) / Re a ^ 2)
  let E2 := ∑ a, Wf a * ((qe a * (B a 15 + B a 16) + qe a * qe a * (B a 18 + B a 19)) / 2 + B a 17 +
    qe a * B a 20)
  let E5 := ∑ a, W a * Re a ^ 2 * ∑ k, cell_bounds.form (qe a) (fun c => cell_bounds.hExact m (keys (col k)) c)
    (cell_bounds.Cart (xe a) (qe a) (fun i => (wk k : ℂ) * zg i a k) 0)
  let Ev := fun j : Fin 2 => ∑ a, Wv j a * ((∑ n1, ∑ n2,
    (∑ i, rhoe i * cell_bounds.exactOf j (fun k => wT i k n1 a n2) (xe a) (qe a)) *
      square_norm_exact (fun k => zv k n1 a n2) (qe a)) / ((N1 * N2 : ℕ) : ℝ))
  have E00 : 0 ≤ E0 := cell_bounds.theta_nonneg (fun a => (hWp Wθ wθ (Or.inl rfl) a).1) q0 B0
  have E10 : 0 ≤ E1 := cell_bounds.phi_nonneg (R := Re) (fun a => (hWp Wφ wφ (Or.inr (Or.inl rfl)) a).1) q0 B0
  have E20 : 0 ≤ E2 := cell_bounds.flux_nonneg (fun a => (hWp Wf wf (Or.inr (Or.inr rfl)) a).1) q0 B0
  have E50 : 0 ≤ E5 := cell_bounds.sum_form_nonneg (W := fun a => W a * Re a ^ 2) (qe := qe)
    (fun a => mul_nonneg (hW a).1 (sq_nonneg _)) q0 (h := fun k c => cell_bounds.hExact m (keys (col k)) c)
    (fun k c => ((hh (col k)).1 c).1)
    (fun a k => cell_bounds.Cart (xe a) (qe a) (fun i => (wk k : ℂ) * zg i a k) 0)
  have Ev0 : ∀ j, 0 ≤ Ev j := fun j : Fin 2 => cell_bounds.value_nonneg (x := xe) (fun a => (hWv j a).1) q0
    (fun i => (hrho i).1) j wT zv
  have bounded : cell_bounds.BoundedWith cell_bounds.loss
      ![E0, E1, E2, E3, E4, E5, Ev 0, Ev 1, E8, E9] ![th.1, th.2.1, th.2.2, cell_bounds.overPieces M rem,
        cell_bounds.overPieces M rnd, cell_bounds.overPieces M gr, cell_bounds.overPieces M (val 0),
        cell_bounds.overPieces M (val 1), sh.1, sh.2] := by
    intro col'
    fin_cases col'
    · exact ⟨E00, t1.1, t1.2⟩
    · exact ⟨E10, t2.1, t2.2⟩
    · exact ⟨E20, t3.1, t3.2⟩
    · exact ⟨E30, R.1, b3⟩
    · exact ⟨E40, R.2.1, b4⟩
    · exact ⟨E50, G.1, G.2⟩
    · exact ⟨Ev0 0, (V 0).1, (V 0).2⟩
    · exact ⟨Ev0 1, (V 1).1, (V 1).2⟩
    · exact ⟨E80, S.1, b8⟩
    · exact ⟨E90, S.2.1, b9⟩
  refine ⟨![E0, E1, E2, E3, E4, E5, Ev 0, Ev 1, E8, E9], bounded, cell_bounds.bounded_of bounded, rfl, rfl, rfl, rfl,
    fun j => ?_, E34, E89, ?_, ?_⟩
  · fin_cases j <;> rfl
  · intro f3 f4
    obtain ⟨E', E'', -, -, h3, h4, -, ε, e', e'', hl⟩ := R.2.2 f3 f4
    rw [e', e''] at h3
    rw [e'] at h4
    exact ⟨ε, h3, h4, hl⟩
  · intro f1 f2
    obtain ⟨-, v, h⟩ := S.2.2 f1 f2
    dsimp only at h
    obtain ⟨-, -, h3, h4, -, h6⟩ := h
    exact ⟨v, h3, h4, h6⟩

/-- A column that stays 0 because its integrand is missing: it is bounded with `E = 0`. -/
lemma cell_bounds.missing_column : NonNegOrInf float64Zero ∧
    (float64Zero.IsFin → Real.sqrt 0 ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * float64Zero.val) + 1 / 10 ^ 38) :=
  ⟨nonNegOrInf_zero, fun _ => by rw [Real.sqrt_zero]; positivity⟩

#print axioms adjoint.adjoint_defect.cell_bounds.contract

end adjoint.adjoint_defect
