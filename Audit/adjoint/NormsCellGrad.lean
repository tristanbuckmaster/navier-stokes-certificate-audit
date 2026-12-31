import Audit.adjoint.NormsCellHelp

/-!
# `cell_norms`, tangents and centre (lines 237-255): the contracts

Page `norms.md`, `cell_norms`, lines 4 to 7 of the table. The definitions are `cell_tangents` and `cell_centre` in
`NormsCellNorms.lean`. `v_c` is `v_exact` of `l3_bound` for the nine exact sums `fx` of `gradient_frame`, the factors
`c9 = (1, q, q, q, q, 1, 1, 1, 1) / R^2` and any exact weights in the balls. The integral of the centre line is taken as
the sum over the nodes (`CellGrid.weights`; not here).

**Hypotheses and who supplies them.** At most `10^4` nodes and 2000 keys, `|k_i| ≤ 100`, `10^-8 ≤ q`, `10^-4 ≤ R ≤ 10^14`,
the balls of the weights: data check `defect/ranges.py:230-244`. Keys distinct, never `k` and `-k`: `data/read.md`,
`_half_families`. `0 ≤ x ≤ 1`, `q = 1 - x^2`, `x̂`, `q̂`, `R̂` within `1.01 u`: `node_symbols`, `node_ball`, L4. `tw`:
`orbit/torus.py:28-35`. `rad ≥ 0` and the enclosure with loss `2^-1072`: `amplitudes.contract`, `centre_amplitudes`.
`FrameContract`: `gradient_frame.contract`. `r_i = 0` or `r_i ≥ 10^-250`, sum at most 1000, at most `10^4` directions:
data check `defect/ranges.py:250-263` (`r_i` in `[10^-12, 1]`, at most 1000 directions) and `r = 0` for the field `W^s`
(`adjoint/norms_stage.py:57`); the page says only `r_i ≥ 0`. `last_reported`, `kept'`: `product`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-- The loop of lines 247 and 249: a rounded sum from 0 of numbers `≥ 0`. -/
lemma foldl_low (M : ArithModel) {α : Type} (x : α → Float64Val) (hx : ∀ a, (x a).IsFin → 0 ≤ (x a).val) (l : List α)
    (s : Float64Val) (hs : s.IsFin → 0 ≤ s.val) (f : (l.foldl (fun t a => M.add_rn t (x a)) s).IsFin) :
    s.IsFin ∧ (∀ a ∈ l, (x a).IsFin) ∧ 0 ≤ (l.foldl (fun t a => M.add_rn t (x a)) s).val ∧
      (1 - u) ^ l.length * (s.val + (l.map fun a => (x a).val).sum) ≤
        (l.foldl (fun t a => M.add_rn t (x a)) s).val := by
  have u1 := one_sub_u_nonneg
  have u2 := one_sub_u_le_one
  induction l generalizing s with
  | nil => exact ⟨f, by simp, hs f, by simp⟩
  | cons a l ih =>
    have hn : (M.add_rn s (x a)).IsFin → 0 ≤ (M.add_rn s (x a)).val := by
      intro h
      obtain ⟨fs, fa⟩ := add_rn_isFin_args M h
      exact (fin_add_low M h (hs fs) (hx a fa)).2
    obtain ⟨f1, f2, t0, low⟩ := ih (M.add_rn s (x a)) hn f
    obtain ⟨fs, fa⟩ := add_rn_isFin_args M f1
    have al := (fin_add_low M f1 (hs fs) (hx a fa)).1
    refine ⟨fs, List.forall_mem_cons.2 ⟨fa, f2⟩, t0, ?_⟩
    have rest : 0 ≤ (l.map fun a => (x a).val).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact hx b (f2 b hb)
    rw [List.length_cons, List.map_cons, List.sum_cons, pow_succ]
    refine le_trans ?_ low
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg u1 _)
    have b : (1 - u) * (l.map fun a => (x a).val).sum ≤ (l.map fun a => (x a).val).sum :=
      mul_le_of_le_one_left rest u2
    have c : (1 - u) * (s.val + ((x a).val + (l.map fun a => (x a).val).sum)) =
        (1 - u) * (s.val + (x a).val) + (1 - u) * (l.map fun a => (x a).val).sum := by ring
    linarith

end NC

/-- **`cell_norms`, the tangents.** -/
theorem cell_tangents.contract (M : ArithModel) {lastError : List Bool → Prog ℤ} {tw : ℤ → ℤ → ComplexF} {gf : Frame}
    {fx : (Fin 16 → ℂ) → ℝ → ℝ → Fin 9 → ℂ} {ent : Fin 9 → List (Fin 16)} (frame_ok : FrameContract M gf fx ent)
    {n I K : ℕ} {keys : Fin K → ℤ × ℤ} {xh qh Rh : Fin n → Float64Val} {w_sq w_fourth : Ball n} {r : Fin I → ℚ}
    {mid : Fin I → Fin 16 → Fin n → Fin K → ComplexF} {rad : Fin I → Fin 16 → Fin n → Fin K → Float64Val}
    {x q R : Fin n → ℝ} (nodes : n ≤ 10000) (dirs : I ≤ 10000) (K0 : 0 < K) (K2000 : K ≤ 2000)
    (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (inj : Function.Injective keys) (noneg : ∀ i j, keys i = -keys j → keys i = 0)
    (roots : ∀ s j : ℤ, (tw s j).IsFin ∧ ‖(tw s j).val - root (2 * gwidth keys - 1) (s * j)‖ ≤ 2 * u)
    (x0 : ∀ nd, 0 ≤ x nd ∧ x nd ≤ 1) (q_def : ∀ nd, q nd = 1 - x nd ^ 2) (q8 : ∀ nd, 1 / 10 ^ 8 ≤ q nd)
    (R1 : ∀ nd, 1 / 10 ^ 4 ≤ R nd ∧ R nd ≤ 10 ^ 14)
    (hx : ∀ nd, |(xh nd).val - x nd| ≤ 101 / 100 * u * x nd)
    (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (hR : ∀ nd, |(Rh nd).val - R nd| ≤ 101 / 100 * u * R nd)
    (data_sq : w_sq.Data M) (data_fourth : w_fourth.Data M) (rad_nn : ∀ i s nd k, NonNegOrInf (rad i s nd k))
    (r0 : ∀ i, r i = 0 ∨ 1 / 10 ^ 250 ≤ (r i : ℝ)) (rsum : ∑ i, (r i : ℝ) ≤ 1000)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept' : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {out : TangentsOut I} (run : out ∈ cell_tangents M lastError tw gf keys xh qh Rh w_sq w_fourth r mid rad)
    {W W4 : Fin n → ℝ} (enc : w_sq.Encl W) (enc4 : w_fourth.Encl W4)
    {z : Fin I → Fin 16 → Fin n → Fin K → ℂ}
    (encl : ∀ i s nd k, (mid i s nd k).IsFin → (rad i s nd k).IsFin →
      ‖z i s nd k - (mid i s nd k).val‖ ≤ (rad i s nd k).val + 2 ^ (-1072 : ℤ))
    {v : Fin I → ℝ}
    (v_def : ∀ i, v i = v_exact keys (fun c nd k => fx (fun s => z i s nd k) (x nd) (q nd) c) (c9 q R) W W4) :
    (∀ i, (out.row i).IsFin → 0 ≤ (out.row i).val ∧ v i ≤ (out.row i).val + 45 / 10 ^ 31 ∧
      ∀ c s, s ∈ ent c → ∀ nd k, (mid i s nd k).IsFin ∧ (rad i s nd k).IsFin) ∧
    (∀ i, (out.grad_cube i).IsFin → 0 ≤ (out.grad_cube i).val ∧
      v i ≤ (out.grad_cube i).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 5 / 10 ^ 30) ∧
    (out.box_cube.IsFin → 0 ≤ out.box_cube.val ∧
      ∑ i, (r i : ℝ) * v i ≤ out.box_cube.val ^ (1 / 3 : ℝ) + 5 / 10 ^ 27) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  unfold cell_tangents at run
  obtain ⟨V, hV, run⟩ := Prog.mem_bind.1 run
  replace run := Prog.mem_pure.1 run
  subst run
  dsimp only
  have q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1 := fun nd =>
    ⟨q8 nd, by rw [q_def]; have := sq_nonneg (x nd); linarith⟩
  have F := fun c nd => cw9_ok M q1 hq R1 hR c nd
  have Fnn : ∀ c nd, NonNegOrInf (cw9 M qh Rh c nd) := fun c nd =>
    nonNegOrInf_of_fin (F c nd).1 (le_trans (mul_nonneg (by norm_num) (F c nd).2.1) (F c nd).2.2.1)
  have WO := fun nd => weight_ok M data_sq nd
  have WO4 := fun nd => weight_ok M data_fourth nd
  have wnn : ∀ nd, NonNegOrInf (weight M w_sq nd) := fun nd =>
    nonNegOrInf_of_fin (WO nd).1 (le_trans (by norm_num) (WO nd).2.1)
  have w4nn : ∀ nd, NonNegOrInf (weight M w_fourth nd) := fun nd =>
    nonNegOrInf_of_fin (WO4 nd).1 (le_trans (by norm_num) (WO4 nd).2.1)
  have W30 := fun nd => (WO nd).2.2.2 W enc
  have W430 := fun nd => (WO4 nd).2.2.2 W4 enc4
  -- one direction
  have DIR : ∀ i, (V i).IsFin → 0 ≤ (V i).val ∧ v i ≤ (V i).val + 45 / 10 ^ 31 ∧
      ∀ c s, s ∈ ent c → ∀ nd k, (mid i s nd k).IsFin ∧ (rad i s nd k).IsFin := by
    intro i f
    have h := hV i
    obtain ⟨fr, hfr, h⟩ := Prog.mem_bind.1 h
    have G : ∀ nd k (z16 : Fin 16 → ℂ), (∀ s, (mid i s nd k).IsFin → (rad i s nd k).IsFin →
          ‖z16 s - (mid i s nd k).val‖ ≤ (rad i s nd k).val + 2 ^ (-1072 : ℤ)) →
        (∀ c, NonNegOrInf ((fr (nd, k)).2 c)) ∧
        (∀ c, ((fr (nd, k)).1 c).IsFin → ((fr (nd, k)).2 c).IsFin →
          (∀ s ∈ ent c, (mid i s nd k).IsFin ∧ (rad i s nd k).IsFin) ∧
          ‖fx z16 (x nd) (q nd) c - ((fr (nd, k)).1 c).val‖ ≤ ((fr (nd, k)).2 c).val + 2 ^ (-1070 : ℤ)) := by
      intro nd k z16 hz
      exact frame_ok (x0 nd).1 (x0 nd).2 (q_def nd) (hx nd) (hq nd) (fun s => rad_nn i s nd k) hz (hfr (nd, k))
    have self : ∀ nd k s, (mid i s nd k).IsFin → (rad i s nd k).IsFin →
        ‖(mid i s nd k).val - (mid i s nd k).val‖ ≤ (rad i s nd k).val + 2 ^ (-1072 : ℤ) := by
      intro nd k s _ fr'
      rw [sub_self, norm_zero]
      exact add_nonneg ((rad_nn i s nd k).2 fr') (zpow_nonneg zero_le_two _)
    have rnn : ∀ c nd k, NonNegOrInf ((fr (nd, k)).2 c) := fun c nd k => (G nd k _ (self nd k)).1 c
    have L := l3_bound.contract M (C := 9) (keys := keys) (mid := fun c nd k => (fr (nd, k)).1 c)
      (rad := fun c nd k => (fr (nd, k)).2 c) (cw := cw9 M qh Rh) (w2 := weight M w_sq) (w4 := weight M w_fourth)
      le_rfl nodes K0 K2000 near inj noneg roots rnn Fnn wnn w4nn
      (fun c nd _ => (F c nd).2.2.2.trans (by norm_num))
      (fun nd _ => ⟨(WO nd).2.1, (WO nd).2.2.1⟩) (fun nd _ => ⟨(WO4 nd).2.1, (WO4 nd).2.2.1⟩)
      last_reported kept' h f
    obtain ⟨fins, -, -, v0, bound⟩ := L
    refine ⟨v0, ?_, fun c s hs nd k => ((G nd k _ (self nd k)).2 c (fins c nd k).1 (fins c nd k).2).1 s hs⟩
    rw [v_def]
    exact bound _ (c9 q R) W W4
      (fun c nd k mf rf => ((G nd k (fun s => z i s nd k) (fun s => encl i s nd k)).2 c mf rf).2)
      (fun c nd => ⟨(F c nd).2.1, le_trans (le_mul_of_one_le_left (F c nd).2.1 (by norm_num)) (F c nd).2.2.1⟩)
      (fun nd => by
        have a0 : 0 ≤ W nd := le_trans (by norm_num) (W30 nd).1
        exact ⟨a0, le_trans (le_mul_of_one_le_left a0 (by norm_num)) (W30 nd).2.1⟩)
      (fun nd => by
        have a0 : 0 ≤ W4 nd := le_trans (by norm_num) (W430 nd).1
        exact ⟨a0, le_trans (le_mul_of_one_le_left a0 (by norm_num)) (W430 nd).2.1⟩)
  refine ⟨fun i f => DIR i f, fun i f => ?_, fun f => ?_⟩
  · -- `grad_cube`
    have fv : (V i).IsFin := (mul_rn_isFin_args M f).2
    obtain ⟨v0, bound, -⟩ := DIR i fv
    obtain ⟨-, -, q0, low⟩ := cube_low M (nonNegOrInf_of_fin fv v0) f
    refine ⟨q0, ?_⟩
    have l : (45 / 10 ^ 31 : ℝ) + 1 / 10 ^ 100 ≤ 5 / 10 ^ 30 := by norm_num
    change _ ≤ (cube M (V i)).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 5 / 10 ^ 30
    linarith
  · -- `box_cube`
    have rlit : ∀ i, (lit M (r i : ℝ)).IsFin ∧ (lit M (r i : ℝ)).val = M.rn (r i : ℝ) ∧ 0 ≤ (r i : ℝ) ∧
        (1 - u) * (r i : ℝ) ≤ M.rn (r i : ℝ) := by
      intro i
      have c0 : 0 ≤ (r i : ℝ) := by
        rcases r0 i with h | h
        · rw [h]; simp
        · exact le_trans (by positivity) h
      have c1 : (r i : ℝ) ≤ 1000 :=
        (Finset.single_le_sum (f := fun i => (r i : ℝ)) (fun j _ => by
          rcases r0 j with h | h
          · rw [h]; simp
          · exact le_trans (by positivity) h) (Finset.mem_univ i)).trans rsum
      obtain ⟨a, b⟩ := lit_small M c0 (small400 (c1.trans (by norm_num)))
      refine ⟨a, b, c0, ?_⟩
      rcases r0 i with h | h
      · rw [h]; simp [rn_zero]
      · refine rn_ge_of_normal M (le_trans ?_ h)
        have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by
          rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]
        rw [e]
        refine one_div_le_one_div_of_le (by positivity) ?_
        calc (10 : ℝ) ^ 250 = (10 ^ 59) ^ 4 * 10 ^ 14 := by rw [← pow_mul, ← pow_add]
          _ ≤ (2 ^ 196) ^ 4 * 2 ^ 47 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _)
              (by norm_num) (by positivity) (by positivity)
          _ = 2 ^ 831 := by rw [← pow_mul, ← pow_add]
          _ ≤ 2 ^ 1022 := pow_le_pow_right₀ one_le_two (by norm_num)
    obtain ⟨fu, ulow, uup⟩ := UP_fin M
    have U0 : 0 ≤ (UP M).val := le_trans (by norm_num) ulow
    set T : Fin I → Float64Val := fun i => M.mul_rn (M.mul_rn (lit M (r i : ℝ)) (UP M)) (V i) with hT
    have pnn : ∀ i, (M.mul_rn (lit M (r i : ℝ)) (UP M)).IsFin → 0 ≤ (M.mul_rn (lit M (r i : ℝ)) (UP M)).val := by
      intro i h
      obtain ⟨a, b, c0, -⟩ := rlit i
      rw [mul_rn_val M h]
      exact rn_nonneg M (mul_nonneg (by rw [b]; exact rn_nonneg M c0) U0)
    have Tnn : ∀ i, (T i).IsFin → 0 ≤ (T i).val := fun i h => by
      obtain ⟨fp, fv⟩ := mul_rn_isFin_args M h
      have e : (T i).val = M.rn ((M.mul_rn (lit M (r i : ℝ)) (UP M)).val * (V i).val) := mul_rn_val M h
      rw [e]
      exact rn_nonneg M (mul_nonneg (pnn i fp) (DIR i fv).1)
    set tot := box_total M r V with htot
    have te : tot = (List.finRange I).foldl (fun t i => M.add_rn t (T i)) float64Zero := rfl
    have zz : (float64Zero : Float64Val).val = 0 := val_float64Zero
    have ft : tot.IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M f).1).1
    obtain ⟨-, fT, t0, sl⟩ := foldl_low M T Tnn (List.finRange I) float64Zero (fun _ => zz.ge) (te ▸ ft)
    rw [← te] at t0 sl
    obtain ⟨-, -, q0, low⟩ := cube_low M (nonNegOrInf_of_fin ft t0) f
    change 0 ≤ (cube M tot).val ∧ _ ≤ (cube M tot).val ^ (1 / 3 : ℝ) + _
    refine ⟨q0, ?_⟩
    have fT' : ∀ i, (T i).IsFin := fun i => fT i (List.mem_finRange i)
    have fV : ∀ i, (V i).IsFin := fun i => (mul_rn_isFin_args M (fT' i)).2
    rw [zz, zero_add, List.length_finRange, ← List.ofFn_eq_map, List.sum_ofFn] at sl
    -- one direction of the box
    have one : ∀ i, (1 + 7 / 10 ^ 10) * ((r i : ℝ) * (V i).val) - etaMin ≤ (T i).val := by
      intro i
      obtain ⟨a, b, c0, d⟩ := rlit i
      have V0 : 0 ≤ (V i).val := (DIR i (fV i)).1
      have fp : (M.mul_rn (lit M (r i : ℝ)) (UP M)).IsFin := (mul_rn_isFin_args M (fT' i)).1
      have p : (1 + 8 / 10 ^ 10) * (r i : ℝ) - etaMin / 2 ≤ (M.mul_rn (lit M (r i : ℝ)) (UP M)).val := by
        have h := mul_low M fp (x := (1 - u) * (r i : ℝ)) (y := 1 + 9 / 10 ^ 10)
          (mul_nonneg one_sub_u_nonneg c0) (by norm_num) (b ▸ d) ulow
        have k : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + 9 / 10 ^ 10)) := by rw [hu]; norm_num
        have m := mul_le_mul_of_nonneg_right k c0
        linarith
      rcases r0 i with h | h
      · have z0 : (r i : ℝ) = 0 := by rw [h]; simp
        rw [z0, zero_mul, mul_zero, zero_sub]
        have := Tnn i (fT' i)
        linarith
      · -- the radius is large against the smallest number
        have big : etaMin ≤ 1 / 10 ^ 20 * (r i : ℝ) := by
          have m := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
          refine es.trans (le_trans ?_ m)
          norm_num
        have p2 : (1 + 75 / 10 ^ 11) * (r i : ℝ) ≤ (M.mul_rn (lit M (r i : ℝ)) (UP M)).val := by
          have k : (1 / 10 ^ 20 : ℝ) * (r i : ℝ) ≤ 5 / 10 ^ 11 * (r i : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) c0
          linarith
        have h2 := mul_low M (fT' i) (x := (1 + 75 / 10 ^ 11) * (r i : ℝ)) (y := (V i).val)
          (mul_nonneg (by norm_num) c0) V0 p2 le_rfl
        have k : (1 + 7 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 + 75 / 10 ^ 11) := by rw [hu]; norm_num
        have m := mul_le_mul_of_nonneg_right k (mul_nonneg c0 V0)
        have e : (1 - u) * ((1 + 75 / 10 ^ 11) * (r i : ℝ) * (V i).val) =
            (1 - u) * (1 + 75 / 10 ^ 11) * ((r i : ℝ) * (V i).val) := by ring
        have h3 : (1 - u) * ((1 + 75 / 10 ^ 11) * (r i : ℝ) * (V i).val) - etaMin / 2 ≤ (T i).val := h2
        linarith
    have sumT : (1 + 7 / 10 ^ 10) * (∑ i, (r i : ℝ) * (V i).val) - 10000 * etaMin ≤ ∑ i, (T i).val := by
      have a := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at a
      have b : (I : ℝ) * etaMin ≤ 10000 * etaMin := mul_le_mul_of_nonneg_right (by exact_mod_cast dirs) e0
      linarith
    set SV := ∑ i, (r i : ℝ) * (V i).val with hSV
    have r00 : ∀ i, 0 ≤ (r i : ℝ) := fun i => (rlit i).2.2.1
    have SV0 : 0 ≤ SV := Finset.sum_nonneg fun i _ => mul_nonneg (r00 i) (DIR i (fV i)).1
    have T0 : 0 ≤ ∑ i, (T i).val := Finset.sum_nonneg fun i _ => Tnn i (fT' i)
    have totlow : (1 + 6 / 10 ^ 10) * SV - 10000 * etaMin ≤ tot.val := by
      have k : (1 : ℝ) - 2 / 10 ^ 12 ≤ (1 - u) ^ I := by
        refine le_trans ?_ (bernoulli_one_sub_u _)
        have : (I : ℝ) ≤ 10000 := by exact_mod_cast dirs
        have := mul_le_mul_of_nonneg_right this u0
        have e : (10000 : ℝ) * u ≤ 2 / 10 ^ 12 := by rw [hu]; norm_num
        linarith
      have a := (mul_le_mul_of_nonneg_right k T0).trans sl
      have b := mul_le_mul_of_nonneg_left sumT (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 12 by norm_num)
      have c : (1 + 6 / 10 ^ 10) * SV ≤ (1 - 2 / 10 ^ 12) * ((1 + 7 / 10 ^ 10) * SV) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) SV0
      have d : (1 - 2 / 10 ^ 12) * (10000 * etaMin) ≤ 10000 * etaMin :=
        mul_le_of_le_one_left (by linarith) (by norm_num)
      linarith
    set C := (cube M tot).val ^ (1 / 3 : ℝ) with hC
    have C0 : 0 ≤ C := Real.rpow_nonneg q0 _
    have SVC : SV ≤ C + 2 / 10 ^ 100 := by
      have a : 10000 * etaMin ≤ 1 / 10 ^ 100 := by
        have := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 10000 by norm_num)
        refine this.trans ?_
        norm_num
      have b : (1 + 2 * u) * C ≤ (1 + 6 / 10 ^ 10) * C := mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) C0
      have c : (1 + 6 / 10 ^ 10) * SV ≤ (1 + 6 / 10 ^ 10) * (C + 2 / 10 ^ 100) := by
        have d : (2 : ℝ) / 10 ^ 100 ≤ (1 + 6 / 10 ^ 10) * (2 / 10 ^ 100) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        have e : (2 : ℝ) / 10 ^ 100 = 1 / 10 ^ 100 + 1 / 10 ^ 100 := by ring
        rw [mul_add]
        linarith
      exact le_of_mul_le_mul_left c (by norm_num)
    have vr : ∑ i, (r i : ℝ) * v i ≤ SV + 45 / 10 ^ 31 * 1000 := by
      have a : ∀ i, (r i : ℝ) * v i ≤ (r i : ℝ) * (V i).val + 45 / 10 ^ 31 * (r i : ℝ) := by
        intro i
        have b := mul_le_mul_of_nonneg_left (DIR i (fV i)).2.1 (r00 i)
        have c : (r i : ℝ) * ((V i).val + 45 / 10 ^ 31) = (r i : ℝ) * (V i).val + 45 / 10 ^ 31 * (r i : ℝ) := by ring
        linarith
      refine (Finset.sum_le_sum fun i _ => a i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left rsum (by positivity))
    have l : (45 / 10 ^ 31 : ℝ) * 1000 + 2 / 10 ^ 100 ≤ 5 / 10 ^ 27 := by norm_num
    linarith

/-- **`cell_norms`, the centre.** -/
theorem cell_centre.contract (M : ArithModel) {gf : Frame} {fx : (Fin 16 → ℂ) → ℝ → ℝ → Fin 9 → ℂ}
    {ent : Fin 9 → List (Fin 16)} (frame_ok : FrameContract M gf fx ent)
    {n K : ℕ} {xh qh Rh : Fin n → Float64Val} {w : Ball n}
    {mid : Fin 16 → Fin n → Fin K → ComplexF} {rad : Fin 16 → Fin n → Fin K → Float64Val}
    {x q R : Fin n → ℝ} (nodes : n ≤ 10000)
    (x0 : ∀ nd, 0 ≤ x nd ∧ x nd ≤ 1) (q_def : ∀ nd, q nd = 1 - x nd ^ 2) (q8 : ∀ nd, 1 / 10 ^ 8 ≤ q nd)
    (R1 : ∀ nd, 1 / 10 ^ 4 ≤ R nd ∧ R nd ≤ 10 ^ 14)
    (hx : ∀ nd, |(xh nd).val - x nd| ≤ 101 / 100 * u * x nd)
    (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (hR : ∀ nd, |(Rh nd).val - R nd| ≤ 101 / 100 * u * R nd)
    (data : w.Data M) (rad_nn : ∀ s nd k, NonNegOrInf (rad s nd k))
    {out : Fin K → Float64Val} (run : out ∈ cell_centre M gf xh qh Rh w mid rad)
    {W : Fin n → ℝ} (enc : w.Encl W) {z : Fin 16 → Fin n → Fin K → ℂ}
    (encl : ∀ s nd k, (mid s nd k).IsFin → (rad s nd k).IsFin →
      ‖z s nd k - (mid s nd k).val‖ ≤ (rad s nd k).val + 2 ^ (-1072 : ℤ)) :
    ∀ k, (out k).IsFin → (∀ c s, s ∈ ent c → ∀ nd, (mid s nd k).IsFin ∧ (rad s nd k).IsFin) ∧
      ∑ nd, W nd * R nd ^ 2 *
        (∑ c, c9 q R c nd * ‖fx (fun s => z s nd k) (x nd) (q nd) c‖ ^ 2) ^ 2 ≤ (out k).val + 1 / 10 ^ 230 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  unfold cell_centre at run
  obtain ⟨fr, hfr, run⟩ := Prog.mem_bind.1 run
  obtain ⟨μ, hμ, run⟩ := Prog.mem_bind.1 run
  obtain ⟨f, hf, run⟩ := Prog.mem_bind.1 run
  have q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1 := fun nd =>
    ⟨q8 nd, by rw [q_def]; have := sq_nonneg (x nd); linarith⟩
  have F := fun c nd => cw9_ok M q1 hq R1 hR c nd
  have Fnn : ∀ c nd, NonNegOrInf (cw9 M qh Rh c nd) := fun c nd =>
    nonNegOrInf_of_fin (F c nd).1 (le_trans (mul_nonneg (by norm_num) (F c nd).2.1) (F c nd).2.2.1)
  have WO := fun nd => weight_ok M data nd
  have W30 := fun nd => (WO nd).2.2.2 W enc
  intro k fo
  have G : ∀ nd (z16 : Fin 16 → ℂ), (∀ s, (mid s nd k).IsFin → (rad s nd k).IsFin →
        ‖z16 s - (mid s nd k).val‖ ≤ (rad s nd k).val + 2 ^ (-1072 : ℤ)) →
      (∀ c, NonNegOrInf ((fr (nd, k)).2 c)) ∧
      (∀ c, ((fr (nd, k)).1 c).IsFin → ((fr (nd, k)).2 c).IsFin →
        (∀ s ∈ ent c, (mid s nd k).IsFin ∧ (rad s nd k).IsFin) ∧
        ‖fx z16 (x nd) (q nd) c - ((fr (nd, k)).1 c).val‖ ≤ ((fr (nd, k)).2 c).val + 2 ^ (-1070 : ℤ)) := by
    intro nd z16 hz
    exact frame_ok (x0 nd).1 (x0 nd).2 (q_def nd) (hx nd) (hq nd) (fun s => rad_nn s nd k) hz (hfr (nd, k))
  have self : ∀ nd s, (mid s nd k).IsFin → (rad s nd k).IsFin →
      ‖(mid s nd k).val - (mid s nd k).val‖ ≤ (rad s nd k).val + 2 ^ (-1072 : ℤ) := by
    intro nd s _ fr'
    rw [sub_self, norm_zero]
    exact add_nonneg ((rad_nn s nd k).2 fr') (zpow_nonneg zero_le_two _)
  have rnn : ∀ c nd, NonNegOrInf ((fr (nd, k)).2 c) := fun c nd => (G nd _ (self nd)).1 c
  have AL := fun c nd => amp_low M (hμ (c, nd, k)) (rnn c nd)
  set A : Fin 9 → Fin n → Float64Val := fun c nd => amp M (μ (c, nd, k)) ((fr (nd, k)).2 c) with hA
  have Tnn : ∀ nd c, NonNegOrInf (sqterm M (A c nd) (cw9 M qh Rh c nd)) := fun nd c =>
    nonNegOrInf_mul_rn M (sq_nni M _) (Fnn c nd)
  have fnn : ∀ nd, NonNegOrInf (f (nd, k)) := fun nd =>
    (Assume.torch.sum_lower M (hf (nd, k)) (Tnn nd)).1
  set rr : Fin n → Float64Val := fun nd => M.mul_rn (Rh nd) (Rh nd) with hrr
  have mnn : ∀ nd, NonNegOrInf (M.mul_rn (rr nd) (weight M w nd)) := fun nd =>
    nonNegOrInf_mul_rn M (sq_nni M _)
      (nonNegOrInf_of_fin (WO nd).1 (le_trans (by norm_num) (WO nd).2.1))
  have pnn : ∀ nd, NonNegOrInf (M.mul_rn (M.mul_rn (f (nd, k)) (f (nd, k))) (M.mul_rn (rr nd) (weight M w nd))) :=
    fun nd => nonNegOrInf_mul_rn M (sq_nni M _) (mnn nd)
  obtain ⟨fp, o0, up⟩ := sum_up M nodes (run k) pnn fo
  set R2 : Fin n → ℝ := fun nd => R nd ^ 2 with hR2
  have node : ∀ nd, (∀ c, ((fr (nd, k)).1 c).IsFin ∧ ((fr (nd, k)).2 c).IsFin) ∧
      W nd * R nd ^ 2 * (∑ c, c9 q R c nd * ‖fx (fun s => z s nd k) (x nd) (q nd) c‖ ^ 2) ^ 2 ≤
        (1 - 1 / 10 ^ 9) * (M.mul_rn (M.mul_rn (f (nd, k)) (f (nd, k))) (M.mul_rn (rr nd) (weight M w nd))).val +
          (10 ^ 88 + 1) * etaMin := by
    intro nd
    obtain ⟨fF, fm⟩ := mul_rn_isFin_args M (fp nd)
    have ff : (f (nd, k)).IsFin := (mul_rn_isFin_args M fF).1
    have frr : (rr nd).IsFin := (mul_rn_isFin_args M fm).1
    have term : ∀ c, (sqterm M (A c nd) (cw9 M qh Rh c nd)).IsFin →
        (((fr (nd, k)).1 c).IsFin ∧ ((fr (nd, k)).2 c).IsFin) ∧
        c9 q R c nd * ‖fx (fun s => z s nd k) (x nd) (q nd) c‖ ^ 2 ≤
          (1 - 6 / 10 ^ 10) * (sqterm M (A c nd) (cw9 M qh Rh c nd)).val + (10 ^ 9 + 2) * etaMin := by
      intro c fT
      have al := AL c nd
      have fA : (A c nd).IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M fT).1).1
      obtain ⟨fr2, fr1, hz⟩ := al.2 fA
      have enc16 := ((G nd (fun s => z s nd k) (fun s => encl s nd k)).2 c fr1 fr2).2
      exact ⟨⟨fr1, fr2⟩,
        (term_low M al.1 (F c nd) (by norm_num) (norm_nonneg _) (fun _ => hz _ enc16) fT).2⟩
    obtain ⟨fT, -⟩ := (Assume.torch.sum_lower M (hf (nd, k)) (Tnn nd)).2 ff
    refine ⟨fun c => (term c (fT c)).1, ?_⟩
    have cl := comp_low M le_rfl
      (X := fun c => c9 q R c nd * ‖fx (fun s => z s nd k) (x nd) (q nd) c‖ ^ 2)
      (τ := (10 ^ 9 + 2) * etaMin) (mul_nonneg (by norm_num) e0) (Tnn nd) (fun c h => (term c h).2) (hf (nd, k)) ff
    obtain ⟨-, Gf⟩ := cl
    set Gx := ∑ c, c9 q R c nd * ‖fx (fun s => z s nd k) (x nd) (q nd) c‖ ^ 2 with hGx
    have Gx0 : 0 ≤ Gx := Finset.sum_nonneg fun c _ => mul_nonneg (F c nd).2.1 (sq_nonneg _)
    have f0 : 0 ≤ (f (nd, k)).val := (fnn nd).2 ff
    set y := (f (nd, k)).val with hy
    set τ := 9 * ((10 ^ 9 + 2) * etaMin) with hτ
    have τ0 : 0 ≤ τ := by rw [hτ]; positivity
    have τs : τ ≤ 1 / 10 ^ 250 / 10 ^ 62 := by
      have a := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 9 * (10 ^ 9 + 2) by positivity)
      refine le_trans (le_of_eq (by rw [hτ]; ring)) (a.trans ?_)
      norm_num
    have G2 : Gx ^ 2 ≤ (1 - 7 / 10 ^ 10) * y ^ 2 + 1 / 10 ^ 250 / 10 ^ 150 := by
      have a : Gx ^ 2 ≤ ((1 - 4 / 10 ^ 10) * y + τ) ^ 2 := pow_le_pow_left₀ Gx0 Gf 2
      have b : ((1 - 4 / 10 ^ 10) * y + τ) ^ 2 =
          (1 - 4 / 10 ^ 10) ^ 2 * y ^ 2 + 2 * (1 - 4 / 10 ^ 10) * (y * τ) + τ * τ := by ring
      have c : 2 * (1 - 4 / 10 ^ 10) * (y * τ) ≤ 2 * (y * τ) := by
        have d : (2 : ℝ) * (1 - 4 / 10 ^ 10) ≤ 2 := by norm_num
        exact mul_le_mul_of_nonneg_right d (mul_nonneg f0 τ0)
      have d : τ * τ ≤ (1 / 10 ^ 250 / 10 ^ 62) * (1 / 10 ^ 250 / 10 ^ 62) := mul_le_mul τs τs τ0 (by positivity)
      have e : (1 - 4 / 10 ^ 10) ^ 2 * y ^ 2 ≤ (1 - 79 / 10 ^ 11) * y ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      have g : 2 * (y * τ) ≤ 1 / 10 ^ 100 * y ^ 2 + 1 / 10 ^ 250 / 10 ^ 160 := by
        rcases le_total (1 / 10 ^ 100 : ℝ) y with big | small
        · have τy : 2 * τ ≤ 1 / 10 ^ 100 * y := by
            have h := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 1 / 10 ^ 100 by positivity)
            refine le_trans (mul_le_mul_of_nonneg_left τs zero_le_two) (le_trans ?_ h)
            norm_num
          have h := mul_le_mul_of_nonneg_left τy f0
          have i : (0 : ℝ) ≤ 1 / 10 ^ 250 / 10 ^ 160 := by positivity
          have j : y * (1 / 10 ^ 100 * y) = 1 / 10 ^ 100 * y ^ 2 := by ring
          linarith
        · have h := mul_le_mul small τs τ0 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 100)
          have i : 2 * (1 / 10 ^ 100 * (1 / 10 ^ 250 / 10 ^ 62)) ≤ (1 / 10 ^ 250 / 10 ^ 160 : ℝ) := by norm_num
          have j : (0 : ℝ) ≤ 1 / 10 ^ 100 * y ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
          linarith
      have h : (1 - 79 / 10 ^ 11) * y ^ 2 + 1 / 10 ^ 100 * y ^ 2 ≤ (1 - 7 / 10 ^ 10) * y ^ 2 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      have i : (1 / 10 ^ 250 / 10 ^ 160 : ℝ) + (1 / 10 ^ 250 / 10 ^ 62) * (1 / 10 ^ 250 / 10 ^ 62) ≤
          1 / 10 ^ 250 / 10 ^ 150 := by norm_num
      linarith
    have Flow : (1 - u) * (y * y) - etaMin / 2 ≤ (M.mul_rn (f (nd, k)) (f (nd, k))).val :=
      mul_low M fF f0 f0 le_rfl le_rfl
    have F0 : 0 ≤ (M.mul_rn (f (nd, k)) (f (nd, k))).val := (sq_nni M _).2 fF
    set Fv := (M.mul_rn (f (nd, k)) (f (nd, k))).val with hFv
    have inv : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
    have GF : Gx ^ 2 ≤ (1 - 6 / 10 ^ 10) * Fv + etaMin := by
      have a : y ^ 2 ≤ (1 + 2 * u) * (Fv + etaMin / 2) := by
        have g := mul_le_mul_of_nonneg_right inv (mul_nonneg f0 f0)
        have i := mul_le_mul_of_nonneg_left (show (1 - u) * (y * y) ≤ Fv + etaMin / 2 by linarith)
          (show 0 ≤ 1 + 2 * u by linarith)
        rw [sq]; linarith
      have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 - 7 / 10 ^ 10 by norm_num)
      have c : (1 - 7 / 10 ^ 10) * (1 + 2 * u) ≤ (1 - 6 / 10 ^ 10 : ℝ) := by rw [hu]; norm_num
      have d := mul_le_mul_of_nonneg_right c (show 0 ≤ Fv + etaMin / 2 by linarith)
      have g : (1 - 6 / 10 ^ 10) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by linarith) (by norm_num)
      have h : (1 / 10 ^ 250 / 10 ^ 150 : ℝ) ≤ etaMin / 2 := by
        have i : (1 / 10 ^ 250 / 10 ^ 150 : ℝ) ≤ 1 / 10 ^ 250 / 10 ^ 74 / 2 := by norm_num
        have j := eta_big
        linarith
      linarith
    -- the weight of the node
    have r4 := (R1 nd).1
    have r14 := (R1 nd).2
    have R0 : 0 < R nd := lt_of_lt_of_le (by norm_num) r4
    have r2 : 1 / 10 ^ 8 ≤ R nd ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) r4 2
      refine le_trans (le_of_eq ?_) this
      norm_num
    have r28 : R nd ^ 2 ≤ 10 ^ 28 := by
      have := pow_le_pow_left₀ R0.le r14 2
      refine this.trans (le_of_eq ?_)
      norm_num
    have rhl : (1 - 2 * u) * R nd ≤ (Rh nd).val := by
      have a := (abs_le.1 (hR nd)).1
      have : 0 ≤ u * R nd := mul_nonneg u0 R0.le
      linarith
    have rh0 : 0 ≤ (Rh nd).val := le_trans (mul_nonneg (by rw [hu]; norm_num) R0.le) rhl
    have rrl : (1 - 6 * u) * R nd ^ 2 ≤ (rr nd).val := by
      have a := mul_le_mul rhl rhl (mul_nonneg (by rw [hu]; norm_num) R0.le) rh0
      have k1 : 1 - 4 * u ≤ (1 - 2 * u) * (1 - 2 * u) := by
        have : 0 ≤ u * u := mul_nonneg u0 u0
        linarith
      have b := mul_le_mul_of_nonneg_right k1 (sq_nonneg (R nd))
      have e : (1 - 2 * u) * R nd * ((1 - 2 * u) * R nd) = (1 - 2 * u) * (1 - 2 * u) * R nd ^ 2 := by ring
      have c := rn_low M (mul_nonneg (show 0 ≤ 1 - 4 * u by rw [hu]; norm_num) (sq_nonneg (R nd)))
        (show (1 - 4 * u) * R nd ^ 2 ≤ (Rh nd).val * (Rh nd).val by linarith)
      have v : (rr nd).val = M.rn ((Rh nd).val * (Rh nd).val) := mul_rn_val M frr
      rw [← v] at c
      have k2 : (1 - 6 * u) + u ≤ (1 - u) * (1 - 4 * u) := by
        have : 0 ≤ u * u := mul_nonneg u0 u0
        linarith
      have d := mul_le_mul_of_nonneg_right k2 (sq_nonneg (R nd))
      have t : etaMin ≤ u * (1 / 10 ^ 8) := es.trans (by rw [hu]; norm_num)
      have w' : u * (1 / 10 ^ 8) ≤ u * R nd ^ 2 := mul_le_mul_of_nonneg_left r2 u0
      linarith
    have Wp : 0 ≤ W nd := le_trans (by norm_num) (W30 nd).1
    set P := R nd ^ 2 * W nd with hP
    have P38 : 1 / 10 ^ 40 ≤ P := by
      have a := mul_le_mul r2 (W30 nd).1 (by positivity) (sq_nonneg (R nd))
      refine le_trans (le_of_eq ?_) a
      norm_num
    have P0 : 0 ≤ P := le_trans (by positivity) P38
    have P88 : P ≤ 10 ^ 88 := by
      have a := mul_le_mul r28 (W30 nd).2.2 Wp (by positivity : (0 : ℝ) ≤ 10 ^ 28)
      refine a.trans (le_of_eq ?_)
      rw [← pow_add]
    have rr0 : 0 ≤ (rr nd).val := (sq_nni M _).2 frr
    have w0 : 0 ≤ (weight M w nd).val := le_trans (by norm_num) (WO nd).2.1
    have mlow : (1 + 7 / 10 ^ 10) * P ≤ (M.mul_rn (rr nd) (weight M w nd)).val := by
      have a := mul_low M fm (x := (1 - 6 * u) * R nd ^ 2) (y := (1 + 8 / 10 ^ 10) * W nd)
        (mul_nonneg (by rw [hu]; norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) Wp) rrl (W30 nd).2.1
      have k1 : (1 + 75 / 10 ^ 11 : ℝ) ≤ (1 - u) * ((1 - 6 * u) * (1 + 8 / 10 ^ 10)) := by rw [hu]; norm_num
      have b := mul_le_mul_of_nonneg_right k1 P0
      have e : (1 - u) * ((1 - 6 * u) * R nd ^ 2 * ((1 + 8 / 10 ^ 10) * W nd)) =
          (1 - u) * ((1 - 6 * u) * (1 + 8 / 10 ^ 10)) * P := by rw [hP]; ring
      have c : etaMin ≤ (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 40) := es.trans (by norm_num)
      have d : (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 40) ≤ 5 / 10 ^ 11 * P := mul_le_mul_of_nonneg_left P38 (by norm_num)
      linarith
    set mv := (M.mul_rn (rr nd) (weight M w nd)).val with hmv
    have m0 : 0 ≤ mv := le_trans (mul_nonneg (by norm_num) P0) mlow
    have plow : (1 - u) * (Fv * mv) - etaMin / 2 ≤
        (M.mul_rn (M.mul_rn (f (nd, k)) (f (nd, k))) (M.mul_rn (rr nd) (weight M w nd))).val :=
      mul_low M (fp nd) F0 m0 le_rfl le_rfl
    have p0 := (pnn nd).2 (fp nd)
    set pv := (M.mul_rn (M.mul_rn (f (nd, k)) (f (nd, k))) (M.mul_rn (rr nd) (weight M w nd))).val with hpv
    have Pm : P ≤ (1 - 6 / 10 ^ 10) * mv := by
      have k1 : (1 : ℝ) ≤ (1 - 6 / 10 ^ 10) * (1 + 7 / 10 ^ 10) := by norm_num
      have a := mul_le_mul_of_nonneg_right k1 P0
      have b := mul_le_mul_of_nonneg_left mlow (show (0 : ℝ) ≤ 1 - 6 / 10 ^ 10 by norm_num)
      linarith
    have a := mul_le_mul_of_nonneg_left GF P0
    have b : P * ((1 - 6 / 10 ^ 10) * Fv) ≤ (1 - 1 / 10 ^ 9) * pv + etaMin := by
      have c := mul_le_mul_of_nonneg_right Pm (show 0 ≤ (1 - 6 / 10 ^ 10) * Fv from mul_nonneg (by norm_num) F0)
      have d : Fv * mv ≤ (1 + 2 * u) * (pv + etaMin / 2) := by
        have g := mul_le_mul_of_nonneg_right inv (mul_nonneg F0 m0)
        have i := mul_le_mul_of_nonneg_left (show (1 - u) * (Fv * mv) ≤ pv + etaMin / 2 by linarith)
          (show 0 ≤ 1 + 2 * u by linarith)
        linarith
      have e : (1 - 6 / 10 ^ 10) * mv * ((1 - 6 / 10 ^ 10) * Fv) =
          (1 - 6 / 10 ^ 10) * (1 - 6 / 10 ^ 10) * (Fv * mv) := by ring
      have g := mul_le_mul_of_nonneg_left d
        (show (0 : ℝ) ≤ (1 - 6 / 10 ^ 10) * (1 - 6 / 10 ^ 10) by norm_num)
      have k1 : (1 - 6 / 10 ^ 10) * (1 - 6 / 10 ^ 10) * (1 + 2 * u) ≤ (1 - 1 / 10 ^ 9 : ℝ) := by
        rw [hu]; norm_num
      have i := mul_le_mul_of_nonneg_right k1 (show 0 ≤ pv + etaMin / 2 by linarith)
      have l : (1 - 1 / 10 ^ 9) * (etaMin / 2) ≤ etaMin := by
        have := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) (show (1 - 1 / 10 ^ 9 : ℝ) ≤ 1 by norm_num)
        linarith
      linarith
    have c := mul_le_mul_of_nonneg_right P88 e0
    have d : P * ((1 - 6 / 10 ^ 10) * Fv + etaMin) = P * ((1 - 6 / 10 ^ 10) * Fv) + P * etaMin := by ring
    have e : W nd * R nd ^ 2 = P := by rw [hP]; ring
    have g : (10 ^ 88 + 1) * etaMin = 10 ^ 88 * etaMin + etaMin := by ring
    rw [e]
    linarith
  refine ⟨fun c s hs nd => ((G nd _ (self nd)).2 c ((node nd).1 c).1 ((node nd).1 c).2).1 s hs, ?_⟩
  refine (Finset.sum_le_sum fun nd _ => (node nd).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have a := mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 9 by norm_num)
  have b : (1 - 1 / 10 ^ 9) * ((1 + 2 / 10 ^ 12) * (out k).val) ≤ (out k).val := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left o0 (by norm_num)
  have c : (n : ℝ) * ((10 ^ 88 + 1) * etaMin) ≤ 1 / 10 ^ 230 := by
    have d : (n : ℝ) * ((10 ^ 88 + 1) * etaMin) ≤ 10000 * ((10 ^ 88 + 1) * etaMin) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nodes) (mul_nonneg (by positivity) e0)
    have g := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 10000 * (10 ^ 88 + 1) by positivity)
    refine d.trans (le_trans (le_of_eq (by ring)) (g.trans ?_))
    norm_num
  linarith

end adjoint.norms
