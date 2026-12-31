import NSOrbit.Proofs.Rnd110V2Main
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd101Main NSOrbit.Rnd102Main

namespace NSOrbit

open private errorBound_spec rnd110_mink_w complex_dot_cs le_padded128 rnd110_res_ok emitResidues_spec
  rnd110_N_le_pow rnd110_bound_ok from NSOrbit.Proofs.Rnd110V2Main

def CrtFree (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) : Prop :=
  ∀ (S : ℕ → Float64Val) (Sz : ℕ → ℤ) (N : ℤ) (bound c1 c2 : Float64Val) (sg : ℝ) (g s t : ℤ),
    |N| ≤ (2 : ℤ) ^ P.bits →
    (∀ l < P.nDigits, (S l).IsFin ∧ (S l).val = (Sz l : ℝ) ∧ 0 ≤ Sz l ∧
      Sz l ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) →
    (∑ l ∈ Finset.range P.nDigits, Sz l * (2 : ℤ) ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)] →
    bound.IsFin → bound.val ≤ (2 : ℝ) ^ P.bits * (1 + (2 : ℝ) ^ (-40 : ℤ)) →
    (sg = 1 ∨ sg = -1) → (-21 : ℤ) ≤ g → g ≤ 19 →
    (-480 : ℤ) ≤ s → s ≤ 480 → (-480 : ℤ) ≤ t → t ≤ 480 →
    let out := crtFinish M Lb P S bound (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))) (pow2i (-t)) c1 c2
    ¬ out.fail → out.outHi.IsFin →
    let Z : ℝ := sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(s + t))
    out.outLo.IsFin ∧
    |out.outHi.val + out.outLo.val - (Z + c1.val + c2.val)| ≤
      (6 / 5 : ℝ) * u ^ 2 * |out.outHi.val| +
        (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z| + |c1.val| + |c2.val|)

private lemma two_parts (e0 e1 h0 h1 z0 z1 d0 d1 a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (he0 : |e0| ≤ a * |h0| + b * (k * |z0| + d0))
    (he1 : |e1| ≤ a * |h1| + b * (k * |z1| + d1)) :
    ‖(⟨e0, e1⟩ : ℂ)‖ ≤ a * ‖(⟨h0, h1⟩ : ℂ)‖ + b * (k * ‖(⟨z0, z1⟩ : ℂ)‖ + (d0 + d1)) := by
  have hn : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := fun x y => by
    rw [← Real.sqrt_sq (norm_nonneg (⟨x, y⟩ : ℂ)), Complex.sq_norm, Complex.normSq_apply]
    congr 1; ring
  have habs : ∀ x y : ℝ, ‖(⟨|x|, |y|⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ := fun x y => by
    rw [hn, hn, sq_abs, sq_abs]
  have mono : ‖(⟨e0, e1⟩ : ℂ)‖ ≤
      ‖(⟨a * |h0| + b * (k * |z0| + d0), a * |h1| + b * (k * |z1| + d1)⟩ : ℂ)‖ := by
    rw [hn, hn]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he0 2
    · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he1 2
  have split : (⟨a * |h0| + b * (k * |z0| + d0), a * |h1| + b * (k * |z1| + d1)⟩ : ℂ) =
      (a : ℂ) * ⟨|h0|, |h1|⟩ + ((b * k : ℝ) : ℂ) * ⟨|z0|, |z1|⟩ + (b : ℂ) * ⟨d0, d1⟩ := by
    apply Complex.ext <;> simp <;> ring
  have hd : ‖(⟨d0, d1⟩ : ℂ)‖ ≤ d0 + d1 := by
    rw [hn, Real.sqrt_le_left (add_nonneg hd0 hd1)]
    nlinarith [mul_nonneg hd0 hd1]
  have nr : ∀ (c : ℝ), 0 ≤ c → ∀ w : ℂ, ‖(c : ℂ) * w‖ = c * ‖w‖ := fun c hc w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  refine mono.trans ?_
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [nr a ha, nr (b * k) (mul_nonneg hb hk), nr b hb, habs, habs]
  have := mul_le_mul_of_nonneg_left hd hb
  linear_combination this

private lemma assemble (o0 o1 hi0 hi1 c0 c1 Z0 Z1 x y d al ab ba na nb R : ℝ) {S St : ℂ}
    (e0 : |o0 - (c0 + Z0)| ≤ (6 / 5 : ℝ) * u ^ 2 * |hi0| +
      (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + (x + y)))
    (e1 : |o1 - (c1 + Z1)| ≤ (6 / 5 : ℝ) * u ^ 2 * |hi1| +
      (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z1| + d))
    (hZ : (al : ℂ) * St = ⟨Z0, Z1⟩) (hZn : ‖(⟨Z0, Z1⟩ : ℂ)‖ ≤ |al| * (na * nb))
    (herr : ‖S - St‖ ≤ ab + ba) (hEB : |al| * (ab + (2 : ℝ) ^ (-145 : ℤ) * na * nb + ba) ≤ R)
    (hxy : 0 ≤ x + y) (hd : 0 ≤ d) :
    ‖(⟨o0, o1⟩ : ℂ) - ((⟨c0, c1⟩ : ℂ) + (al : ℂ) * S)‖ ≤
      R + (2 : ℝ) ^ (-105 : ℤ) * ‖(⟨hi0, hi1⟩ : ℂ)‖ + (2 : ℝ) ^ (-149 : ℤ) * (x + y + d) := by
  have he := two_parts (o0 - (c0 + Z0)) (o1 - (c1 + Z1)) hi0 hi1 Z0 Z1 (x + y) d ((6 / 5 : ℝ) * u ^ 2)
    ((2 : ℝ) ^ (-151 : ℤ)) (201 / 100) (by positivity) (by positivity) (by norm_num) hxy hd e0 e1
  have hsub_eq : (⟨o0, o1⟩ : ℂ) - ((⟨c0, c1⟩ : ℂ) + (al : ℂ) * S) =
      (⟨o0 - (c0 + Z0), o1 - (c1 + Z1)⟩ : ℂ) - (al : ℂ) * (S - St) := by
    rw [mul_sub, hZ]
    apply Complex.ext <;> simp <;> ring
  rw [hsub_eq]
  have tri := norm_sub_le (⟨o0 - (c0 + Z0), o1 - (c1 + Z1)⟩ : ℂ) ((al : ℂ) * (S - St))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at tri
  have de := mul_le_mul_of_nonneg_left herr (abs_nonneg al)
  have hconst_u : (6 / 5 : ℝ) * u ^ 2 ≤ (2 : ℝ) ^ (-105 : ℤ) := by unfold u; norm_num
  have hconst_c : (2 : ℝ) ^ (-151 : ℤ) ≤ (2 : ℝ) ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hconst_z : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) ≤ (2 : ℝ) ^ (-145 : ℤ) := by
    calc (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ)
        ≤ (2 : ℝ) ^ (-151 : ℤ) * (2 : ℝ) ^ (6 : ℤ) :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (-145 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have t1 := mul_le_mul_of_nonneg_right hconst_u (norm_nonneg (⟨hi0, hi1⟩ : ℂ))
  have t2 := mul_le_mul_of_nonneg_right hconst_c (add_nonneg hxy hd)
  have t3 : (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖) ≤
      |al| * ((2 : ℝ) ^ (-145 : ℤ) * na * nb) := by
    have nn : (0 : ℝ) ≤ |al| * (na * nb) := le_trans (norm_nonneg _) hZn
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hZn (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right hconst_z nn).trans (le_of_eq (by ring))
  linear_combination tri + he + de + t1 + t2 + t3 + hEB

theorem rnd_110_free (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan)
    (Ra Rb : Row) (ba bb : ℕ) (ga gb : Option ℤ) (conjB cx : Bool)
    (alpha : Float64Val) (sg : ℝ) (g : ℤ) (C : PairEntry)
    (hOF : OutsideFactsV5 M Lb) (hTests : P.Tests) (hKinds : P.KindsOK) (hPcx : P.cplx = cx)
    (hRacx : Ra.cx = cx) (hRbcx : Rb.cx = cx) (hinner : Ra.inner = Rb.inner)
    (hsignA : Ra.innerSign = 1) (hsignB : Rb.innerSign = -1) (hExpEq : Rb.innerExp = Ra.innerExp)
    (hNRa : ToIntegersNoReport M Lb Ra ba ga) (hNRb : ToIntegersNoReport M Lb Rb bb gb)
    (hsg : sg = 1 ∨ sg = -1) (hg1 : (-21 : ℤ) ≤ g) (hg2 : g ≤ 19) (halpha : alpha = f64 (sg * (2 : ℝ) ^ g))
    (hCrt : CrtFree M Lb P) :
    let A := toIntegers M Lb Ra ba ga false false
    let B := toIntegers M Lb Rb bb gb false conjB
    let xa := A.residues P
    let xb := B.residues P
    ProductRequire P A B alpha →
    let Na := Rnd2aA.intEntry cx A.n
    let Nb := Rnd2aA.intEntryConj cx conjB B.n
    (∀ c, c < nParts cx →
      let out := productOfIntegers M Lb P A B xa xb alpha C c
      out.outHi.IsFin ∧ ¬ out.fail) →
    let (row1, col1, row2, col2) := errorBound M A B alpha
    let out0 := productOfIntegers M Lb P A B xa xb alpha C 0
    let out1 := productOfIntegers M Lb P A B xa xb alpha C 1
    let outC : ℂ :=
      if cx then ⟨out0.outHi.val + out0.outLo.val, out1.outHi.val + out1.outLo.val⟩
      else ((out0.outHi.val + out0.outLo.val : ℝ) : ℂ)
    let outHiC : ℂ :=
      if cx then ⟨out0.outHi.val, out1.outHi.val⟩ else (out0.outHi.val : ℂ)
    let cVal : ℂ :=
      if cx then ⟨(C 0).1.val + (C 0).2.val, (C 1).1.val + (C 1).2.val⟩
      else (((C 0).1.val + (C 0).2.val : ℝ) : ℂ)
    let exactSum : ℂ :=
      ∑ k ∈ Finset.range Ra.inner,
        Rnd2aA.exactEntry Ra false k * Rnd2aA.exactEntry Rb conjB k
    out0.outHi.IsFin ∧ out0.outLo.IsFin ∧
      (cx = true → out1.outHi.IsFin ∧ out1.outLo.IsFin) ∧
      ‖outC - (cVal + (alpha.val : ℂ) * exactSum)‖ ≤
        row1.val * col1.val + row2.val * col2.val + (2 : ℝ) ^ (-105 : ℤ) * ‖outHiC‖ +
          (2 : ℝ) ^ (-149 : ℤ) * (|(C 0).1.val| + |(C 0).2.val| +
            if cx then |(C 1).1.val| + |(C 1).2.val| else 0) ∧
      |alpha.val| * ((2 : ℝ) ^ (-145 : ℤ) * A.norm.val * B.norm.val) ≤
        row1.val * col1.val + row2.val * col2.val := by
  intro A B xa xb hReq Na Nb hParts

  have hsA : Ra.innerSign = 1 ∨ Ra.innerSign = -1 := Or.inl hsignA
  have hsB : Rb.innerSign = 1 ∨ Rb.innerSign = -1 := Or.inr hsignB
  have h101A := rnd_101 M Lb Ra hOF hsA (fun p hp k hk => by
    have h := hNRa.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNRa.2.2.2.1
  have h101B := rnd_101 M Lb Rb hOF hsB (fun p hp k hk => by
    have h := hNRb.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNRb.2.2.2.1
  have h102A := rnd_102 M Lb Ra ba ga false false hOF hsA hNRa
  have h102B := rnd_102 M Lb Rb bb gb false conjB hOF hsB hNRb
  have hK_eq : padded128 A.inner = padded128 B.inner := hReq.2.1
  have hba_bb : ba + bb ≤ P.bits := hReq.1
  have hPbits_lo : 48 ≤ P.bits := by have := hNRa.1; have := hNRb.1; omega
  have hPbits_hi : P.bits ≤ 375 := by
    have hprod_le : P.product ≤ 256 ^ P.nMod := by
      unfold ModuliPlan.product ModuliPlan.nMod
      have hlist : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1 ≤ 256) → (L.map Prod.fst).prod ≤ 256 ^ L.length := by
        intro L hL; induction L with
        | nil => simp
        | cons x rs ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
          calc x.1 * (rs.map Prod.fst).prod ≤ 256 * 256 ^ rs.length :=
                Nat.mul_le_mul (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))
            _ = 256 ^ rs.length * 256 := by ring
      exact hlist P.moduli hTests.2.1
    have hpow_le : 2 ^ (P.bits + 9) ≤ 2 ^ 384 := by
      calc 2 ^ (P.bits + 9) ≤ P.product := Nat.le_trans (Nat.le_add_right _ _) hTests.2.2.2.1
        _ ≤ 256 ^ P.nMod := hprod_le
        _ ≤ 256 ^ 48 := Nat.pow_le_pow_right (by norm_num) hTests.2.2.1
        _ = 2 ^ 384 := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
    omega

  have hEB := errorBound_spec M Lb Ra Rb ba bb ga gb conjB alpha sg g
    hOF hsA hsB hNRa hNRb hsg hg1 hg2 halpha

  let K := Ra.inner
  let w (k : ℕ) : ℝ := (2 : ℝ) ^ (Ra.shift (k * nParts cx))
  have hw_pos : ∀ k, 0 < w k := fun k => zpow_pos (by norm_num) _
  have hshift_eq_A : ∀ k, Ra.shift (k * nParts cx) = Ra.shift (k * nParts cx + (nParts cx - 1)) := by
    intro k
    unfold Row.shift
    rw [hRacx]
    cases Ra.innerExp with
    | none => rfl
    | some p =>
      cases cx
      · simp [nParts]
      · simp only [nParts, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl,
          show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
  have hshift_neg_B : ∀ k, Rb.shift (k * nParts cx) = -Ra.shift (k * nParts cx) := by
    intro k
    unfold Row.shift
    rw [hRacx, hRbcx, hExpEq, hsignA, hsignB]
    cases Ra.innerExp <;> simp
  have hshift_eq_B : ∀ k, Rb.shift (k * nParts cx) = Rb.shift (k * nParts cx + (nParts cx - 1)) := by
    intro k
    unfold Row.shift
    rw [hRbcx]
    cases Rb.innerExp with
    | none => rfl
    | some p =>
      cases cx
      · simp [nParts]
      · simp only [nParts, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl,
          show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
  let aE (k : ℕ) : ℂ := Rnd2aA.exactEntry Ra false k
  let bE (k : ℕ) : ℂ := Rnd2aA.exactEntry Rb conjB k
  let atE (k : ℕ) : ℂ :=
    ((2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) : ℝ) •
      (⟨((Na k).1 : ℝ), ((Na k).2 : ℝ)⟩ : ℂ)
  let btE (k : ℕ) : ℂ :=
    ((2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) : ℝ) •
      (⟨((Nb k).1 : ℝ), ((Nb k).2 : ℝ)⟩ : ℂ)

  have haE_sq : ∑ k ∈ Finset.range K, ‖aE k‖ ^ 2 * w k ^ 2 ≤ A.norm.val ^ 2 := by
    have h1 := h101A.2.2.2
    have hstep : ∀ k < K, ‖aE k‖ ^ 2 * w k ^ 2 ≤
        ∑ c ∈ Finset.range (nParts cx),
          (|(Ra.hi (k * nParts cx + c)).val| +
            (match Ra.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
          (4 : ℝ) ^ (Ra.shift (k * nParts cx + c)) := by
      intro k _
      have hw2 : ∀ c < nParts cx, w k ^ 2 = (4 : ℝ) ^ (Ra.shift (k * nParts cx + c)) := by
        intro c hc
        have hsh : Ra.shift (k * nParts cx + c) = Ra.shift (k * nParts cx) := by
          unfold Row.shift; rw [hRacx]
          cases Ra.innerExp with
          | none => rfl
          | some p =>
            cases cx
            · simp [nParts] at hc; subst hc; simp [nParts]
            · simp only [nParts, ↓reduceIte] at hc ⊢
              rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                simp only [add_zero, show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
        rw [hsh]; dsimp only [w]
        rw [← zpow_natCast, ← zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        congr 1; ring
      have hterm_le : ∀ a, (Ra.exact a) ^ 2 ≤
          (|(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 := by
        intro a; unfold Row.exact
        have htri : |(Ra.hi a).val + (match Ra.lo with | none => (0 : ℝ) | some l => (l a).val)| ≤
            |(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
          cases Ra.lo with
          | none => simp
          | some l => exact abs_add_le _ _
        calc ((Ra.hi a).val + (match Ra.lo with | none => (0 : ℝ) | some l => (l a).val)) ^ 2
            = |(Ra.hi a).val + (match Ra.lo with | none => (0 : ℝ) | some l => (l a).val)| ^ 2 := (sq_abs _).symm
          _ ≤ (|(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 2
      cases hcx : cx
      · simp only [aE, Rnd2aA.exactEntry, hRacx, hcx, Bool.false_eq_true, ↓reduceIte,
          nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hwk := hw2 0 (by simp [nParts, hcx])
        simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one, add_zero] at hwk
        rw [hwk]
        exact mul_le_mul_of_nonneg_right (hterm_le k) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
      · simp only [aE, Rnd2aA.exactEntry, hRacx, hcx, Bool.false_eq_true, ↓reduceIte, nParts, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
        have hnorm : ‖(⟨Ra.exact (2 * k), Ra.exact (2 * k + 1)⟩ : ℂ)‖ ^ 2 =
            Ra.exact (2 * k) ^ 2 + Ra.exact (2 * k + 1) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hw0 := hw2 0 (by simp [nParts, hcx])
        have hw1 := hw2 1 (by simp [nParts, hcx])
        simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at hw0 hw1 ⊢
        rw [hnorm, add_mul]
        exact add_le_add
          (by rw [hw0]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
          (by rw [hw1]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k + 1)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
    calc ∑ k ∈ Finset.range K, ‖aE k‖ ^ 2 * w k ^ 2
        ≤ ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
            (|(Ra.hi (k * nParts cx + c)).val| +
              (match Ra.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
            (4 : ℝ) ^ (Ra.shift (k * nParts cx + c)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = ∑ a ∈ Finset.range Ra.nVals,
            (|(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
            (4 : ℝ) ^ (Ra.shift a) := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨k, c⟩ hp
            simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
            unfold Row.nVals; rw [hRacx]; nlinarith
          · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
            simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
            cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
          · intro a ha
            simp only [Finset.mem_range] at ha
            unfold Row.nVals at ha; rw [hRacx] at ha
            refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
            simp only [Finset.mem_product, Finset.mem_range]
            cases cx <;> simp [nParts] at ha ⊢ <;> omega
      _ ≤ A.norm.val ^ 2 := h1
  have hbE_sq : ∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2 ≤ B.norm.val ^ 2 := by
    have h1 := h101B.2.2.2
    have hstep : ∀ k < K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2 ≤
        ∑ c ∈ Finset.range (nParts cx),
          (|(Rb.hi (k * nParts cx + c)).val| +
            (match Rb.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
          (4 : ℝ) ^ (Rb.shift (k * nParts cx + c)) := by
      intro k _
      have hw2 : ∀ c < nParts cx, (w k)⁻¹ ^ 2 = (4 : ℝ) ^ (Rb.shift (k * nParts cx + c)) := by
        intro c hc
        have hsh : Rb.shift (k * nParts cx + c) = Rb.shift (k * nParts cx) := by
          unfold Row.shift; rw [hRbcx]
          cases Rb.innerExp with
          | none => rfl
          | some p =>
            cases cx
            · simp [nParts] at hc; subst hc; simp [nParts]
            · simp only [nParts, ↓reduceIte] at hc ⊢
              rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                simp only [add_zero, show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
        rw [hsh, hshift_neg_B]; dsimp only [w]
        rw [← zpow_neg, ← zpow_natCast, ← zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        congr 1; ring
      have hterm_le : ∀ a, (Rb.exact a) ^ 2 ≤
          (|(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 := by
        intro a; unfold Row.exact
        have htri : |(Rb.hi a).val + (match Rb.lo with | none => (0 : ℝ) | some l => (l a).val)| ≤
            |(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
          cases Rb.lo with
          | none => simp
          | some l => exact abs_add_le _ _
        calc ((Rb.hi a).val + (match Rb.lo with | none => (0 : ℝ) | some l => (l a).val)) ^ 2
            = |(Rb.hi a).val + (match Rb.lo with | none => (0 : ℝ) | some l => (l a).val)| ^ 2 := (sq_abs _).symm
          _ ≤ (|(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 2
      cases hcx : cx
      · simp only [bE, Rnd2aA.exactEntry, hRbcx, hcx, Bool.false_eq_true, ↓reduceIte,
          nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hwk := hw2 0 (by simp [nParts, hcx])
        simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one, add_zero] at hwk
        rw [hwk]
        exact mul_le_mul_of_nonneg_right (hterm_le k) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
      · simp only [bE, Rnd2aA.exactEntry, hRbcx, hcx, ↓reduceIte, nParts, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
        have hnorm : ‖(⟨Rb.exact (2 * k), if conjB then -Rb.exact (2 * k + 1) else Rb.exact (2 * k + 1)⟩ : ℂ)‖ ^ 2 =
            Rb.exact (2 * k) ^ 2 + Rb.exact (2 * k + 1) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; cases conjB <;> simp <;> ring
        have hw0 := hw2 0 (by simp [nParts, hcx])
        have hw1 := hw2 1 (by simp [nParts, hcx])
        simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at hw0 hw1 ⊢
        rw [hnorm, add_mul]
        exact add_le_add
          (by rw [hw0]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
          (by rw [hw1]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k + 1)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
    calc ∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2
        ≤ ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
            (|(Rb.hi (k * nParts cx + c)).val| +
              (match Rb.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
            (4 : ℝ) ^ (Rb.shift (k * nParts cx + c)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = ∑ a ∈ Finset.range Rb.nVals,
            (|(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
            (4 : ℝ) ^ (Rb.shift a) := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨k, c⟩ hp
            simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
            unfold Row.nVals; rw [hRbcx, ← hinner]; nlinarith
          · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
            simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
            cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
          · intro a ha
            simp only [Finset.mem_range] at ha
            unfold Row.nVals at ha; rw [hRbcx, ← hinner] at ha
            refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
            simp only [Finset.mem_product, Finset.mem_range]
            cases cx <;> simp [nParts] at ha ⊢ <;> omega
      _ ≤ B.norm.val ^ 2 := h1

  have hresA_sq : ∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2 ≤ A.rest.val ^ 2 := by
    have hrho_le := h102A.2.2.2.2.2.2.2.1
    have hres_le := h102A.2.2.2.2.2.2.2.2.1
    have hsum_eq : ∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2 =
        (2 : ℝ) ^ (-2 * A.rowExp) *
          ∑ a ∈ Finset.range Ra.nVals, (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k < K, ‖aE k - atE k‖ ^ 2 * w k ^ 2 =
          ∑ c ∈ Finset.range (nParts cx),
            (2 : ℝ) ^ (-2 * A.rowExp) *
              (Ra.exact (k * nParts cx + c) * (2 : ℝ) ^ (Ra.ex A.rowExp (k * nParts cx + c)) -
                (A.n (k * nParts cx + c) : ℝ)) ^ 2 := by
        intro k _
        have hcomp : ∀ a, a / nParts cx = k →
            (Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) ^ 2 * w k ^ 2 =
            (2 : ℝ) ^ (-2 * A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
          intro a ha
          have hsh : Ra.shift a = Ra.shift (k * nParts cx) := by
            unfold Row.shift; rw [hRacx]
            cases Ra.innerExp with
            | none => rfl
            | some p =>
              have hdiv : k * nParts cx / nParts cx = k := Nat.mul_div_cancel k (by cases cx <;> decide)
              simp [ha, hdiv]
          have heq : (Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) * w k =
              (2 : ℝ) ^ (-A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) := by
            dsimp only [w, Row.ex]; rw [hsh]
            have h1 : (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (2 : ℝ) ^ (Ra.shift (k * nParts cx)) =
                (2 : ℝ) ^ (-A.rowExp) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            have h2 : (2 : ℝ) ^ (-A.rowExp) * (2 : ℝ) ^ (A.rowExp + Ra.shift (k * nParts cx)) =
                (2 : ℝ) ^ (Ra.shift (k * nParts cx)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            calc (Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) *
                    (2 : ℝ) ^ (Ra.shift (k * nParts cx))
                = Ra.exact a * (2 : ℝ) ^ (Ra.shift (k * nParts cx)) -
                  (2 : ℝ) ^ (-A.rowExp) * (A.n a : ℝ) := by rw [← h1]; ring
              _ = (2 : ℝ) ^ (-A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (A.rowExp + Ra.shift (k * nParts cx)) - (A.n a : ℝ)) := by
                  rw [← h2]; ring
          calc _ = ((Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) * w k) ^ 2 := by ring
            _ = ((2 : ℝ) ^ (-A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ))) ^ 2 := by rw [heq]
            _ = (2 : ℝ) ^ (-2 * A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
                rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; ring
        cases hcx : cx
        · simp only [aE, atE, Na, Rnd2aA.exactEntry, Rnd2aA.intEntry, hRacx, hcx, Bool.false_eq_true,
            ↓reduceIte, nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero,
            Complex.real_smul, Int.cast_zero]
          have hsub : (Ra.exact k : ℂ) - ((2 : ℝ) ^ (-(A.rowExp + Ra.shift k)) : ℝ) * (⟨(A.n k : ℝ), 0⟩ : ℂ) =
              ((Ra.exact k - (2 : ℝ) ^ (-(A.rowExp + Ra.shift k)) * (A.n k : ℝ) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h := hcomp k (by simp [nParts, hcx])
          simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one] at h
          exact h
        · simp only [aE, atE, Na, Rnd2aA.exactEntry, Rnd2aA.intEntry, hRacx, hcx, Bool.false_eq_true, ↓reduceIte,
            nParts, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hnorm : ‖(⟨Ra.exact (2 * k), Ra.exact (2 * k + 1)⟩ : ℂ) -
              ((2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * 2))) : ℝ) • (⟨(A.n (2 * k) : ℝ), (A.n (2 * k + 1) : ℝ)⟩ : ℂ)‖ ^ 2 =
              (Ra.exact (2 * k) - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * 2))) * (A.n (2 * k) : ℝ)) ^ 2 +
              (Ra.exact (2 * k + 1) - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * 2))) * (A.n (2 * k + 1) : ℝ)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
            ring
          have h0 := hcomp (2 * k) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          have h1 := hcomp (2 * k + 1) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at h0 h1 hnorm ⊢
          rw [hnorm, add_mul, h0, h1]
      calc ∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2
          = ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
              (2 : ℝ) ^ (-2 * A.rowExp) *
                (Ra.exact (k * nParts cx + c) * (2 : ℝ) ^ (Ra.ex A.rowExp (k * nParts cx + c)) -
                  (A.n (k * nParts cx + c) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
        _ = ∑ a ∈ Finset.range Ra.nVals,
              (2 : ℝ) ^ (-2 * A.rowExp) *
                (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨k, c⟩ hp
              simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
              unfold Row.nVals; rw [hRacx]; nlinarith
            · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
              simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
              cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
            · intro a ha
              simp only [Finset.mem_range] at ha
              unfold Row.nVals at ha; rw [hRacx] at ha
              refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
              simp only [Finset.mem_product, Finset.mem_range]
              cases cx <;> simp [nParts] at ha ⊢ <;> omega
    rw [hsum_eq]
    calc (2 : ℝ) ^ (-2 * A.rowExp) *
            ∑ a ∈ Finset.range Ra.nVals, (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2
        ≤ (2 : ℝ) ^ (-2 * A.rowExp) * (rowRho M Lb Ra A.rowExp (rowNorm M Lb Ra)).val ^ 2 :=
          mul_le_mul_of_nonneg_left hrho_le (by positivity)
      _ = ((rowRho M Lb Ra A.rowExp (rowNorm M Lb Ra)).val * (2 : ℝ) ^ (-A.rowExp)) ^ 2 := by
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-A.rowExp)), ← zpow_mul]
          rw [show (-A.rowExp) * (2 : ℕ) = -2 * A.rowExp by push_cast; ring]; ring
      _ ≤ A.rest.val ^ 2 := pow_le_pow_left₀ (mul_nonneg h102A.2.1 (by positivity))
          (by simpa [A, toIntegers] using hres_le) 2
  have hresB_sq : ∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2 ≤ B.rest.val ^ 2 := by
    have hrho_le := h102B.2.2.2.2.2.2.2.1
    have hres_le := h102B.2.2.2.2.2.2.2.2.1
    have hsum_eq : ∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2 =
        (2 : ℝ) ^ (-2 * B.rowExp) *
          ∑ a ∈ Finset.range Rb.nVals, (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k < K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2 =
          ∑ c ∈ Finset.range (nParts cx),
            (2 : ℝ) ^ (-2 * B.rowExp) *
              (Rb.exact (k * nParts cx + c) * (2 : ℝ) ^ (Rb.ex B.rowExp (k * nParts cx + c)) -
                (B.n (k * nParts cx + c) : ℝ)) ^ 2 := by
        intro k _
        have hcomp : ∀ a, a / nParts cx = k →
            (Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) ^ 2 * (w k)⁻¹ ^ 2 =
            (2 : ℝ) ^ (-2 * B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
          intro a ha
          have hsh : Rb.shift a = Rb.shift (k * nParts cx) := by
            unfold Row.shift; rw [hRbcx]
            cases Rb.innerExp with
            | none => rfl
            | some p =>
              have hdiv : k * nParts cx / nParts cx = k := Nat.mul_div_cancel k (by cases cx <;> decide)
              simp [ha, hdiv]
          have hwinv : (w k)⁻¹ = (2 : ℝ) ^ (Rb.shift (k * nParts cx)) := by
            rw [hshift_neg_B]; dsimp only [w]; rw [← zpow_neg]
          have heq : (Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) * (w k)⁻¹ =
              (2 : ℝ) ^ (-B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) := by
            rw [hwinv]; dsimp only [Row.ex]; rw [hsh]
            have h1 : (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (2 : ℝ) ^ (Rb.shift (k * nParts cx)) =
                (2 : ℝ) ^ (-B.rowExp) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            have h2 : (2 : ℝ) ^ (-B.rowExp) * (2 : ℝ) ^ (B.rowExp + Rb.shift (k * nParts cx)) =
                (2 : ℝ) ^ (Rb.shift (k * nParts cx)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            calc (Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) *
                    (2 : ℝ) ^ (Rb.shift (k * nParts cx))
                = Rb.exact a * (2 : ℝ) ^ (Rb.shift (k * nParts cx)) -
                  (2 : ℝ) ^ (-B.rowExp) * (B.n a : ℝ) := by rw [← h1]; ring
              _ = (2 : ℝ) ^ (-B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (B.rowExp + Rb.shift (k * nParts cx)) - (B.n a : ℝ)) := by
                  rw [← h2]; ring
          calc _ = ((Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) * (w k)⁻¹) ^ 2 := by ring
            _ = ((2 : ℝ) ^ (-B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ))) ^ 2 := by rw [heq]
            _ = (2 : ℝ) ^ (-2 * B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
                rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; ring
        cases hcx : cx
        · simp only [bE, btE, Nb, Rnd2aA.exactEntry, Rnd2aA.intEntryConj, hRbcx, hcx, Bool.false_eq_true,
            ↓reduceIte, nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero,
            Complex.real_smul, Int.cast_zero]
          have hsub : (Rb.exact k : ℂ) - ((2 : ℝ) ^ (-(B.rowExp + Rb.shift k)) : ℝ) * (⟨(B.n k : ℝ), 0⟩ : ℂ) =
              ((Rb.exact k - (2 : ℝ) ^ (-(B.rowExp + Rb.shift k)) * (B.n k : ℝ) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h := hcomp k (by simp [nParts, hcx])
          simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one] at h
          exact h
        · simp only [bE, btE, Nb, Rnd2aA.exactEntry, Rnd2aA.intEntryConj, hRbcx, hcx, ↓reduceIte,
            nParts, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hnorm : ‖(⟨Rb.exact (2 * k), if conjB then -Rb.exact (2 * k + 1) else Rb.exact (2 * k + 1)⟩ : ℂ) -
              ((2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * 2))) : ℝ) •
                (⟨(B.n (2 * k) : ℝ), ((if conjB then -B.n (2 * k + 1) else B.n (2 * k + 1) : ℤ) : ℝ)⟩ : ℂ)‖ ^ 2 =
              (Rb.exact (2 * k) - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * 2))) * (B.n (2 * k) : ℝ)) ^ 2 +
              (Rb.exact (2 * k + 1) - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * 2))) * (B.n (2 * k + 1) : ℝ)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            cases conjB <;> simp only [↓reduceIte, Bool.false_eq_true, Int.cast_neg, Complex.sub_re,
              Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
          have h0 := hcomp (2 * k) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          have h1 := hcomp (2 * k + 1) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at h0 h1 hnorm ⊢
          rw [hnorm, add_mul, h0, h1]
      calc ∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2
          = ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
              (2 : ℝ) ^ (-2 * B.rowExp) *
                (Rb.exact (k * nParts cx + c) * (2 : ℝ) ^ (Rb.ex B.rowExp (k * nParts cx + c)) -
                  (B.n (k * nParts cx + c) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
        _ = ∑ a ∈ Finset.range Rb.nVals,
              (2 : ℝ) ^ (-2 * B.rowExp) *
                (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨k, c⟩ hp
              simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
              unfold Row.nVals; rw [hRbcx, ← hinner]; nlinarith
            · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
              simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
              cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
            · intro a ha
              simp only [Finset.mem_range] at ha
              unfold Row.nVals at ha; rw [hRbcx, ← hinner] at ha
              refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
              simp only [Finset.mem_product, Finset.mem_range]
              cases cx <;> simp [nParts] at ha ⊢ <;> omega
    rw [hsum_eq]
    calc (2 : ℝ) ^ (-2 * B.rowExp) *
            ∑ a ∈ Finset.range Rb.nVals, (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2
        ≤ (2 : ℝ) ^ (-2 * B.rowExp) * (rowRho M Lb Rb B.rowExp (rowNorm M Lb Rb)).val ^ 2 :=
          mul_le_mul_of_nonneg_left hrho_le (by positivity)
      _ = ((rowRho M Lb Rb B.rowExp (rowNorm M Lb Rb)).val * (2 : ℝ) ^ (-B.rowExp)) ^ 2 := by
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-B.rowExp)), ← zpow_mul]
          rw [show (-B.rowExp) * (2 : ℕ) = -2 * B.rowExp by push_cast; ring]; ring
      _ ≤ B.rest.val ^ 2 := pow_le_pow_left₀ (mul_nonneg h102B.2.1 (by positivity))
          (by simpa [B, toIntegers] using hres_le) 2

  have hnorm_a_le : Real.sqrt (∑ k ∈ Finset.range K, ‖aE k‖ ^ 2 * w k ^ 2) ≤ A.norm.val := by
    calc _ ≤ Real.sqrt (A.norm.val ^ 2) := Real.sqrt_le_sqrt haE_sq
      _ = A.norm.val := Real.sqrt_sq h101A.2.1
  have hnorm_b_le : Real.sqrt (∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2) ≤ B.norm.val := by
    calc _ ≤ Real.sqrt (B.norm.val ^ 2) := Real.sqrt_le_sqrt hbE_sq
      _ = B.norm.val := Real.sqrt_sq h101B.2.1
  have hnorm_da_le : Real.sqrt (∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2) ≤ A.rest.val := by
    calc _ ≤ Real.sqrt (A.rest.val ^ 2) := Real.sqrt_le_sqrt hresA_sq
      _ = A.rest.val := Real.sqrt_sq h102A.2.2.2.1
  have hnorm_db_le : Real.sqrt (∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2) ≤ B.rest.val := by
    calc _ ≤ Real.sqrt (B.rest.val ^ 2) := Real.sqrt_le_sqrt hresB_sq
      _ = B.rest.val := Real.sqrt_sq h102B.2.2.2.1

  have hmink_w : ∀ (u v : ℕ → ℂ) (wt : ℕ → ℝ), (∀ k, 0 ≤ wt k) →
      Real.sqrt (∑ k ∈ Finset.range K, ‖u k - v k‖ ^ 2 * wt k ^ 2) ≤
      Real.sqrt (∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2) +
      Real.sqrt (∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2) :=
    rnd110_mink_w K
  have hnorm_at_le : Real.sqrt (∑ k ∈ Finset.range K, ‖atE k‖ ^ 2 * w k ^ 2) ≤ A.norm.val + A.rest.val := by
    have hrew : ∑ k ∈ Finset.range K, ‖atE k‖ ^ 2 * w k ^ 2 =
        ∑ k ∈ Finset.range K, ‖aE k - (aE k - atE k)‖ ^ 2 * w k ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [sub_sub_cancel]
    rw [hrew]
    exact (hmink_w aE (fun k => aE k - atE k) w (fun k => (hw_pos k).le)).trans (add_le_add hnorm_a_le hnorm_da_le)
  have hnorm_bt_le : Real.sqrt (∑ k ∈ Finset.range K, ‖btE k‖ ^ 2 * (w k)⁻¹ ^ 2) ≤ B.norm.val + B.rest.val := by
    have hrew : ∑ k ∈ Finset.range K, ‖btE k‖ ^ 2 * (w k)⁻¹ ^ 2 =
        ∑ k ∈ Finset.range K, ‖bE k - (bE k - btE k)‖ ^ 2 * (w k)⁻¹ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [sub_sub_cancel]
    rw [hrew]
    exact (hmink_w bE (fun k => bE k - btE k) (fun k => (w k)⁻¹) (fun k => inv_nonneg.mpr (hw_pos k).le)).trans
      (add_le_add hnorm_b_le hnorm_db_le)

  set N0 := Rnd2aA.dotIntPart K Na Nb false
  set N1 := Rnd2aA.dotIntPart K Na Nb true
  have hdot_eq : ∑ k ∈ Finset.range K, atE k * btE k =
      ((2 : ℝ) ^ (-(A.rowExp + B.rowExp)) : ℝ) • (⟨(N0 : ℝ), (N1 : ℝ)⟩ : ℂ) := by
    have hterm : ∀ k, atE k * btE k =
        ((2 : ℝ) ^ (-(A.rowExp + B.rowExp)) : ℝ) •
          (⟨(((Na k).1 * (Nb k).1 - (Na k).2 * (Nb k).2 : ℤ) : ℝ),
            (((Na k).1 * (Nb k).2 + (Na k).2 * (Nb k).1 : ℤ) : ℝ)⟩ : ℂ) := by
      intro k
      dsimp only [atE, btE]
      rw [hshift_neg_B]
      have hpow : (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) *
          (2 : ℝ) ^ (-(B.rowExp + -Ra.shift (k * nParts cx))) =
          (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      rw [smul_mul_smul_comm, hpow]
      congr 1
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul]
    simp_rw [hterm, ← Finset.smul_sum]
    congr 1
    apply Complex.ext <;> simp [N0, N1, Rnd2aA.dotIntPart, Complex.re_sum, Complex.im_sum]

  have hdot_err : ‖(∑ k ∈ Finset.range K, aE k * bE k) - (∑ k ∈ Finset.range K, atE k * btE k)‖ ≤
      A.rest.val * B.norm.val + (A.norm.val + A.rest.val) * B.rest.val := by
    have hsplit : (∑ k ∈ Finset.range K, aE k * bE k) - (∑ k ∈ Finset.range K, atE k * btE k) =
        (∑ k ∈ Finset.range K, (aE k - atE k) * bE k) + (∑ k ∈ Finset.range K, atE k * (bE k - btE k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    calc ‖(∑ k ∈ Finset.range K, (aE k - atE k) * bE k) + (∑ k ∈ Finset.range K, atE k * (bE k - btE k))‖
        ≤ ‖∑ k ∈ Finset.range K, (aE k - atE k) * bE k‖ + ‖∑ k ∈ Finset.range K, atE k * (bE k - btE k)‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt (∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range K, ‖atE k‖ ^ 2 * w k ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2) :=
          add_le_add (complex_dot_cs _ _ _ w (fun k _ => hw_pos k))
            (complex_dot_cs _ _ _ w (fun k _ => hw_pos k))
      _ ≤ A.rest.val * B.norm.val + (A.norm.val + A.rest.val) * B.rest.val :=
          add_le_add (mul_le_mul hnorm_da_le hnorm_b_le (Real.sqrt_nonneg _) h102A.2.2.2.1)
            (mul_le_mul hnorm_at_le hnorm_db_le (Real.sqrt_nonneg _) (add_nonneg h101A.2.1 h102A.2.2.2.1))

  have hdot_norm : ‖∑ k ∈ Finset.range K, atE k * btE k‖ ≤
      (A.norm.val + A.rest.val) * (B.norm.val + B.rest.val) :=
    (complex_dot_cs (Finset.range K) atE btE w (fun k _ => hw_pos k)).trans
      (mul_le_mul hnorm_at_le hnorm_bt_le (Real.sqrt_nonneg _) (add_nonneg h101A.2.1 h102A.2.2.2.1))

  have hres_ok : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let res := modularTile P (padded128 A.inner) xa xb
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ N0 [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ N0 + j * N1 [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ N0 - j * N1 [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).1 * (Nb k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).2 * (Nb k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡ (∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2)) [ZMOD (p : ℤ)] := by
    intro m hm

    have hslotA : ∀ k < padded128 A.inner,
        let n1 := if k < K then (Na k).1 else 0
        let n2 := if k < K then (Na k).2 else 0
        (∀ r ∈ xa m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, xa m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, xa m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, xa m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k _
      have hWA := h102A.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hWle := h102A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hwd := h102A.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hW_eq : nWords A.bits = nWords ba := rfl
      have hW1 : 0 < nWords ba := by
        unfold nWords
        by_cases hba : 62 < ba
        · rw [if_pos hba]; unfold ceilDiv; omega
        · rw [if_neg hba]; norm_num
      have hbd_re := hwd (k * nParts A.cx) 0 hW1
      have hbd_im := hwd (k * nParts A.cx + 1) 0 hW1
      have hz_re : (if k * nParts A.cx < Ra.nVals then (if Ra.cx ∧ k * nParts A.cx % 2 = 1 ∧ false then -A.n (k * nParts A.cx) else A.n (k * nParts A.cx)) else 0) =
          (if k < K then (Na k).1 else 0) := by
        cases hcx : cx
        · simp [A, toIntegers, hRacx, hcx, nParts, Row.nVals, Na, Rnd2aA.intEntry, K]
        · simp [A, toIntegers, hRacx, hcx, nParts, Row.nVals, Na, Rnd2aA.intEntry, K, mul_comm 2 k]
      have hz_im : P.cplx = true →
          (if k * nParts A.cx + 1 < Ra.nVals then (if Ra.cx ∧ (k * nParts A.cx + 1) % 2 = 1 ∧ false then -A.n (k * nParts A.cx + 1) else A.n (k * nParts A.cx + 1)) else 0) =
          (if k < K then (Na k).2 else 0) := by
        intro hpc
        have hcx : cx = true := hPcx.symm.trans hpc
        have : k * 2 + 1 < K * 2 ↔ k < K := by omega
        simp [A, toIntegers, hRacx, hcx, nParts, Row.nVals, Na, Rnd2aA.intEntry, K, mul_comm 2 k, this]
      have hNre : |if k < K then (Na k).1 else 0| < (2 : ℤ) ^ (32 * nWords A.bits - 1) := by
        rw [← hz_re]
        have hp2w : (2 : ℤ) ^ (32 * nWords ba) = 2 * (2 : ℤ) ^ (32 * nWords ba - 1) := by
          conv_lhs => rw [show 32 * nWords ba = (32 * nWords ba - 1) + 1 by omega, pow_succ]
          ring
        rw [hW_eq]
        exact abs_lt.mpr ⟨by linarith [hbd_re.1], by linarith [hbd_re.2.1, hp2w]⟩
      have hNim : P.cplx = true → |if k < K then (Na k).2 else 0| < (2 : ℤ) ^ (32 * nWords A.bits - 1) := by
        intro hpc; rw [← hz_im hpc]
        have hp2w : (2 : ℤ) ^ (32 * nWords ba) = 2 * (2 : ℤ) ^ (32 * nWords ba - 1) := by
          conv_lhs => rw [show 32 * nWords ba = (32 * nWords ba - 1) + 1 by omega, pow_succ]
          ring
        rw [hW_eq]
        exact abs_lt.mpr ⟨by linarith [hbd_im.1], by linarith [hbd_im.2.1, hp2w]⟩
      refine emitResidues_spec P (nWords A.bits) m _ _ _ _ hKinds hTests.2.1 hm hW1 hWle hNre hNim ?_ ?_
      · intro t ht; rw [← hz_re]; exact (hwd (k * nParts A.cx) t ht).2.2
      · intro hpc t ht; rw [← hz_im hpc]; exact (hwd (k * nParts A.cx + 1) t ht).2.2
    have hslotB : ∀ k < padded128 A.inner,
        let n1 := if k < K then (Nb k).1 else 0
        let n2 := if k < K then (Nb k).2 else 0
        (∀ r ∈ xb m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, xb m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, xb m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, xb m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k _
      have hWB := h102B.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hWle := h102B.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hwd := h102B.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hW1 : 0 < nWords bb := by
        unfold nWords
        by_cases hbb : 62 < bb
        · rw [if_pos hbb]; unfold ceilDiv; omega
        · rw [if_neg hbb]; norm_num
      have hbd_re := hwd (k * nParts B.cx) 0 hW1
      have hbd_im := hwd (k * nParts B.cx + 1) 0 hW1
      have hz_re : (if k * nParts B.cx < Rb.nVals then (if Rb.cx ∧ k * nParts B.cx % 2 = 1 ∧ conjB then -B.n (k * nParts B.cx) else B.n (k * nParts B.cx)) else 0) =
          (if k < K then (Nb k).1 else 0) := by
        cases hcx : cx
        · simp [B, toIntegers, hRbcx, hcx, nParts, Row.nVals, Nb, Rnd2aA.intEntryConj, K, hinner]
        · simp [B, toIntegers, hRbcx, hcx, nParts, Row.nVals, Nb, Rnd2aA.intEntryConj, K, hinner, mul_comm 2 k]
      have hz_im : P.cplx = true →
          (if k * nParts B.cx + 1 < Rb.nVals then (if Rb.cx ∧ (k * nParts B.cx + 1) % 2 = 1 ∧ conjB then -B.n (k * nParts B.cx + 1) else B.n (k * nParts B.cx + 1)) else 0) =
          (if k < K then (Nb k).2 else 0) := by
        intro hpc
        have hcx : cx = true := hPcx.symm.trans hpc
        have hodd : (k * 2 + 1) % 2 = 1 := by omega
        have hlt : k * 2 + 1 < Rb.inner * 2 ↔ k < Rb.inner := by omega
        cases conjB <;> simp [B, toIntegers, hRbcx, hcx, nParts, Row.nVals, Nb, Rnd2aA.intEntryConj, K, hinner, mul_comm 2 k, hodd, hlt]
      have hNre : |if k < K then (Nb k).1 else 0| < (2 : ℤ) ^ (32 * nWords B.bits - 1) := by
        rw [← hz_re]
        have hp2w : (2 : ℤ) ^ (32 * nWords bb) = 2 * (2 : ℤ) ^ (32 * nWords bb - 1) := by
          conv_lhs => rw [show 32 * nWords bb = (32 * nWords bb - 1) + 1 by omega, pow_succ]
          ring
        rw [show nWords B.bits = nWords bb from rfl]
        exact abs_lt.mpr ⟨by linarith [hbd_re.1], by linarith [hbd_re.2.1, hp2w]⟩
      have hNim : P.cplx = true → |if k < K then (Nb k).2 else 0| < (2 : ℤ) ^ (32 * nWords B.bits - 1) := by
        intro hpc; rw [← hz_im hpc]
        have hp2w : (2 : ℤ) ^ (32 * nWords bb) = 2 * (2 : ℤ) ^ (32 * nWords bb - 1) := by
          conv_lhs => rw [show 32 * nWords bb = (32 * nWords bb - 1) + 1 by omega, pow_succ]
          ring
        rw [show nWords B.bits = nWords bb from rfl]
        exact abs_lt.mpr ⟨by linarith [hbd_im.1], by linarith [hbd_im.2.1, hp2w]⟩
      refine emitResidues_spec P (nWords B.bits) m _ _ _ _ hKinds hTests.2.1 hm hW1 hWle hNre hNim ?_ ?_
      · intro t ht; rw [← hz_re]; exact (hwd (k * nParts B.cx) t ht).2.2
      · intro hpc t ht; rw [← hz_im hpc]; exact (hwd (k * nParts B.cx + 1) t ht).2.2
    exact rnd110_res_ok P K (padded128 A.inner) (le_padded128 Ra.inner) xa xb Na Nb cx
      hTests.2.1 hKinds hPcx
      (fun hcxF k => by simp [Na, Nb, Rnd2aA.intEntry, Rnd2aA.intEntryConj, hcxF])
      m hm hslotA hslotB

  have hN_le_pow : |N0| ≤ (2 : ℤ) ^ P.bits ∧ (cx = true → |N1| ≤ (2 : ℤ) ^ P.bits) := by
    have hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤ A.intNorm.val ^ 2 := by
      have hsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) =
          ∑ a ∈ Finset.range Ra.nVals, ((A.n a : ℝ)) ^ 2 := by
        cases hcx : cx
        · simp [Na, Rnd2aA.intEntry, Row.nVals, hRacx, hcx, nParts, K]
        · have : Ra.nVals = K * 2 := by unfold Row.nVals; rw [hRacx, hcx]; rfl
          rw [this]
          have hpair : ∀ k, ((A.n (2 * k) : ℝ)) ^ 2 + ((A.n (2 * k + 1) : ℝ)) ^ 2 =
              ((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2 := fun k => by simp [Na, Rnd2aA.intEntry, hcx]
          suffices ∀ m : ℕ, ∑ k ∈ Finset.range m, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) =
              ∑ a ∈ Finset.range (m * 2), ((A.n a : ℝ)) ^ 2 from this K
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, show (k + 1) * 2 = k * 2 + 2 by ring,
                Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hpair k,
                show k * 2 = 2 * k by ring]
            ring
      rw [hsq]; exact h102A.2.2.2.2.2.2.2.2.2.1
    have hBsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) ≤ B.intNorm.val ^ 2 := by
      have hsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) =
          ∑ a ∈ Finset.range Rb.nVals, ((B.n a : ℝ)) ^ 2 := by
        cases hcx : cx
        · simp [Nb, Rnd2aA.intEntryConj, Row.nVals, hRbcx, hcx, nParts, K, hinner]
        · have : Rb.nVals = K * 2 := by unfold Row.nVals; rw [hRbcx, hcx, ← hinner]; rfl
          rw [this]
          have hpair : ∀ k, ((B.n (2 * k) : ℝ)) ^ 2 + ((B.n (2 * k + 1) : ℝ)) ^ 2 =
              ((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2 := fun k => by
            cases conjB <;> simp [Nb, Rnd2aA.intEntryConj, hcx]
          suffices ∀ m : ℕ, ∑ k ∈ Finset.range m, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) =
              ∑ a ∈ Finset.range (m * 2), ((B.n a : ℝ)) ^ 2 from this K
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, show (k + 1) * 2 = k * 2 + 2 by ring,
                Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hpair k,
                show k * 2 = 2 * k by ring]
            ring
      rw [hsq]; exact h102B.2.2.2.2.2.2.2.2.2.1
    have h := rnd110_N_le_pow K ba bb P.bits hba_bb Na Nb A.intNorm.val B.intNorm.val
      h102A.2.2.2.2.2.1 h102B.2.2.2.2.2.1 h102A.2.2.2.2.2.2.1 h102B.2.2.2.2.2.2.1 hAsq hBsq
    exact ⟨h.1, fun _ => h.2⟩

  have hbound_ok :
      let bnd := M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ)))
      bnd.IsFin ∧ bnd.val ≤ (2 : ℝ) ^ P.bits * (1 + (2 : ℝ) ^ (-40 : ℤ)) :=
    rnd110_bound_ok M A.intNorm B.intNorm ba bb P.bits hba_bb hPbits_lo hPbits_hi
      h102A.2.2.2.2.1 h102B.2.2.2.2.1 h102A.2.2.2.2.2.1 h102B.2.2.2.2.2.1
      h102A.2.2.2.2.2.2.1 h102B.2.2.2.2.2.2.1

  have h107 := rnd_107 M P (padded128 A.inner)
    (fun k => if k < K then Na k else (0, 0))
    (fun k => if k < K then Nb k else (0, 0))
    (modularTile P (padded128 A.inner) xa xb)
    hTests hKinds
    (fun hcxF k hk => by
      have hcx_f : cx = false := by rw [← hPcx, hcxF]
      split_ifs <;> simp [Na, Nb, Rnd2aA.intEntry, Rnd2aA.intEntryConj, hcx_f])
    (fun m hm => by
      have h := hres_ok m hm
      have hK_le_pad : K ≤ padded128 A.inner := le_padded128 Ra.inner
      have hpad_eq : ∀ (f : ℕ → ℤ), (∀ k, K ≤ k → f k = 0) →
          ∑ k ∈ Finset.range (padded128 A.inner), f k = ∑ k ∈ Finset.range K, f k := by
        intro f hf
        exact (Finset.sum_subset (Finset.range_mono hK_le_pad) fun k _ hnk =>
          hf k (not_lt.mp (by simpa [Finset.mem_range] using hnk))).symm
      have hdot_eq0 : Rnd2aA.dotIntPart (padded128 A.inner)
          (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) false = N0 := by
        simp only [Rnd2aA.dotIntPart, Bool.false_eq_true, ↓reduceIte, N0]
        rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      have hdot_eq1 : Rnd2aA.dotIntPart (padded128 A.inner)
          (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) true = N1 := by
        simp only [Rnd2aA.dotIntPart, ↓reduceIte, N1]
        rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      dsimp only at h ⊢
      split_ifs at h ⊢
      · rw [hdot_eq0]; exact h
      · rw [hdot_eq0, hdot_eq1]; exact h
      · have hs0 : (∑ k ∈ Finset.range (padded128 A.inner),
            (if k < K then Na k else (0, 0)).1 * (if k < K then Nb k else (0, 0)).1) =
            ∑ k ∈ Finset.range K, (Na k).1 * (Nb k).1 := by
          rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        have hs1 : (∑ k ∈ Finset.range (padded128 A.inner),
            (if k < K then Na k else (0, 0)).2 * (if k < K then Nb k else (0, 0)).2) =
            ∑ k ∈ Finset.range K, (Na k).2 * (Nb k).2 := by
          rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        have hs2 : (∑ k ∈ Finset.range (padded128 A.inner),
            ((if k < K then Na k else (0, 0)).1 + (if k < K then Na k else (0, 0)).2) *
            ((if k < K then Nb k else (0, 0)).1 + (if k < K then Nb k else (0, 0)).2)) =
            ∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2) := by
          rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        rw [hs0, hs1, hs2]; exact h)

  set S := accumulateDigits M P (modularTile P (padded128 A.inner) xa xb)
  have hdot_pad0 : Rnd2aA.dotIntPart (padded128 A.inner)
      (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) false = N0 := by
    have hK_le_pad : K ≤ padded128 A.inner := le_padded128 Ra.inner
    simp only [Rnd2aA.dotIntPart, Bool.false_eq_true, ↓reduceIte, N0]
    rw [← Finset.sum_subset (Finset.range_mono hK_le_pad) fun k _ hnk => by
      simp only [Finset.mem_range] at hnk; simp [hnk]]
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  have hdot_pad1 : Rnd2aA.dotIntPart (padded128 A.inner)
      (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) true = N1 := by
    have hK_le_pad : K ≤ padded128 A.inner := le_padded128 Ra.inner
    simp only [Rnd2aA.dotIntPart, ↓reduceIte, N1]
    rw [← Finset.sum_subset (Finset.range_mono hK_le_pad) fun k _ hnk => by
      simp only [Finset.mem_range] at hnk; simp [hnk]]
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  set Z0 : ℝ := sg * (2 : ℝ) ^ g * (N0 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) with hZ0def
  set Z1 : ℝ := sg * (2 : ℝ) ^ g * (N1 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) with hZ1def
  have halpha_val : alpha.val = sg * (2 : ℝ) ^ g := by
    have hsg_fin : IsFloat64 (sg * (2 : ℝ) ^ g) := by
      have h2g := RoundingBallsAux.isFloat64_zpow g (by omega) (by omega)
      rcases hsg with rfl | rfl
      · simpa using h2g
      · refine ⟨?_, by simpa using h2g.2⟩
        obtain ⟨m, e, hm, he, heq⟩ := h2g.1
        exact ⟨-m, e, by simpa using hm, he, by push_cast; rw [neg_mul, heq]; ring⟩
    rw [halpha, f64, dif_pos hsg_fin]; rfl
  obtain ⟨hr1F, hc1F, hr2F, hc2F, hr1_nn, hc1_nn, hr2_nn, hc2_nn, hEB_le⟩ := hEB
  set out0 := productOfIntegers M Lb P A B xa xb alpha C 0 with hout0
  set out1 := productOfIntegers M Lb P A B xa xb alpha C 1 with hout1

  have part : ∀ (im : Bool) (N : ℤ) (c : ℕ), c < nParts cx → decide (c = 1) = im →
      |N| ≤ (2 : ℤ) ^ P.bits →
      (∀ l < P.nDigits, (S im l).IsFin ∧ (S im l).val = (⌊(S im l).val⌋ : ℝ) ∧ 0 ≤ ⌊(S im l).val⌋ ∧
        ⌊(S im l).val⌋ ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) →
      (∑ l ∈ Finset.range P.nDigits, ⌊(S im l).val⌋ * (2 : ℤ) ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)] →
      let out := productOfIntegers M Lb P A B xa xb alpha C c
      out.outHi.IsFin ∧ out.outLo.IsFin ∧
      |out.outHi.val + out.outLo.val -
          ((C c).1.val + (C c).2.val + sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)))| ≤
        (6 / 5 : ℝ) * u ^ 2 * |out.outHi.val| + (2 : ℝ) ^ (-151 : ℤ) *
          ((201 / 100 : ℝ) * |sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp))| +
            (|(C c).1.val| + |(C c).2.val|)) := by
    intro im N c hc him hN hdig hcong out
    have eq : out = crtFinish M Lb P (S im)
        (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
        (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-A.rowExp))) (pow2i (-B.rowExp)) (C c).1 (C c).2 := by
      simp [out, productOfIntegers, S, halpha, him]
    have hp := hParts c hc
    have hfin : out.outHi.IsFin := hp.1
    have hnf : ¬ out.fail := hp.2
    have h := hCrt (S im) (fun l => ⌊(S im l).val⌋) N
      (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
      (C c).1 (C c).2 sg g A.rowExp B.rowExp hN hdig hcong hbound_ok.1 hbound_ok.2 hsg hg1 hg2
      hNRa.2.2.2.2.2.1 hNRa.2.2.2.2.1 hNRb.2.2.2.2.2.1 hNRb.2.2.2.2.1 (eq ▸ hnf) (eq ▸ hfin)
    rw [← eq] at h
    refine ⟨hfin, h.1, ?_⟩
    have e1 : sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) + (C c).1.val + (C c).2.val =
        (C c).1.val + (C c).2.val + sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) := by ring
    rw [← e1, ← add_assoc ((201 / 100 : ℝ) * _)]
    exact h.2
  have h0 := part false N0 0 (by cases cx <;> simp [nParts]) (by simp) hN_le_pow.1 h107.1.1
    (by rw [← hdot_pad0]; exact h107.1.2)
  have h1 : cx = true → out1.outHi.IsFin ∧ out1.outLo.IsFin ∧
      |out1.outHi.val + out1.outLo.val - ((C 1).1.val + (C 1).2.val + Z1)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |out1.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z1| + (|(C 1).1.val| + |(C 1).2.val|)) := by
    intro hcxT
    have h107_1 := h107.2 (by rw [hPcx, hcxT])
    exact part true N1 1 (by simp [nParts, hcxT]) (by simp) (hN_le_pow.2 hcxT) h107_1.1
      (by rw [← hdot_pad1]; exact h107_1.2)
  refine ⟨h0.1, h0.2.1, fun h => ⟨(h1 h).1, (h1 h).2.1⟩, ?_, ?_⟩
  swap
  · suffices key : (2 : ℝ) ^ (-145 : ℤ) * A.norm.val * B.norm.val ≤ A.rest.val * B.norm.val +
        (2 : ℝ) ^ (-145 : ℤ) * (A.norm.val + A.rest.val) * (B.norm.val + B.rest.val) +
        (A.norm.val + A.rest.val) * B.rest.val from
      (mul_le_mul_of_nonneg_left key (abs_nonneg _)).trans hEB_le
    have nA : 0 ≤ A.norm.val := h101A.2.1
    have nB : 0 ≤ B.norm.val := h101B.2.1
    have rA : 0 ≤ A.rest.val := h102A.2.2.2.1
    have rB : 0 ≤ B.rest.val := h102B.2.2.2.1
    have m1 : A.norm.val * B.norm.val ≤ (A.norm.val + A.rest.val) * (B.norm.val + B.rest.val) :=
      mul_le_mul (le_add_of_nonneg_right rA) (le_add_of_nonneg_right rB) nB (add_nonneg nA rA)
    have m2 := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (-145 : ℤ) by positivity)
    have m3 := mul_nonneg rA nB
    have m4 := mul_nonneg (add_nonneg nA rA) rB
    have e1 : (2 : ℝ) ^ (-145 : ℤ) * A.norm.val * B.norm.val =
        (2 : ℝ) ^ (-145 : ℤ) * (A.norm.val * B.norm.val) := by ring
    have e2 : (2 : ℝ) ^ (-145 : ℤ) * (A.norm.val + A.rest.val) * (B.norm.val + B.rest.val) =
        (2 : ℝ) ^ (-145 : ℤ) * ((A.norm.val + A.rest.val) * (B.norm.val + B.rest.val)) := by ring
    linarith only [m2, m3, m4, e1, e2]
  have hZ_eq : (alpha.val : ℂ) * ∑ k ∈ Finset.range K, atE k * btE k = (⟨Z0, Z1⟩ : ℂ) := by
    rw [hdot_eq, halpha_val]
    apply Complex.ext <;> simp only [Z0, Z1, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
  have hZ_norm : ‖(⟨Z0, Z1⟩ : ℂ)‖ ≤ |alpha.val| * ((A.norm.val + A.rest.val) * (B.norm.val + B.rest.val)) := by
    rw [← hZ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hdot_norm (abs_nonneg _)

  set o1 : ℝ := if cx then out1.outHi.val + out1.outLo.val else 0 with ho1
  set k1 : ℝ := if cx then out1.outHi.val else 0 with hk1
  set c1 : ℝ := if cx then (C 1).1.val + (C 1).2.val else 0 with hc1
  set d1 : ℝ := if cx then |(C 1).1.val| + |(C 1).2.val| else 0 with hd1
  have hd1nn : 0 ≤ d1 := by rw [hd1]; split <;> positivity
  have e1b : |o1 - (c1 + Z1)| ≤ (6 / 5 : ℝ) * u ^ 2 * |k1| +
      (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z1| + d1) := by
    rcases Bool.eq_false_or_eq_true cx with hcx | hcx
    · have := (h1 hcx).2.2
      simp only [ho1, hk1, hc1, hd1, hcx, if_true]
      exact this
    · have hN1_0 : N1 = 0 := by
        simp [N1, Rnd2aA.dotIntPart, Nb, Na, Rnd2aA.intEntry, Rnd2aA.intEntryConj, hcx]
      have hZ1_0 : Z1 = 0 := by simp [Z1, hN1_0]
      simp [ho1, hk1, hc1, hd1, hcx, hZ1_0]
  have eo : (if cx then (⟨out0.outHi.val + out0.outLo.val, out1.outHi.val + out1.outLo.val⟩ : ℂ)
      else ((out0.outHi.val + out0.outLo.val : ℝ) : ℂ)) = ⟨out0.outHi.val + out0.outLo.val, o1⟩ := by
    rcases Bool.eq_false_or_eq_true cx with hcx | hcx
    · simp only [ho1, hcx, if_true]
    · simp only [ho1, hcx, Bool.false_eq_true, if_false]; rfl
  have ek : (if cx then (⟨out0.outHi.val, out1.outHi.val⟩ : ℂ) else (out0.outHi.val : ℂ)) =
      ⟨out0.outHi.val, k1⟩ := by
    rcases Bool.eq_false_or_eq_true cx with hcx | hcx
    · simp only [hk1, hcx, if_true]
    · simp only [hk1, hcx, Bool.false_eq_true, if_false]; rfl
  have ec : (if cx then (⟨(C 0).1.val + (C 0).2.val, (C 1).1.val + (C 1).2.val⟩ : ℂ)
      else (((C 0).1.val + (C 0).2.val : ℝ) : ℂ)) = ⟨(C 0).1.val + (C 0).2.val, c1⟩ := by
    rcases Bool.eq_false_or_eq_true cx with hcx | hcx
    · simp only [hc1, hcx, if_true]
    · simp only [hc1, hcx, Bool.false_eq_true, if_false]; rfl
  change ‖(if cx then (⟨out0.outHi.val + out0.outLo.val, out1.outHi.val + out1.outLo.val⟩ : ℂ)
      else ((out0.outHi.val + out0.outLo.val : ℝ) : ℂ)) -
      ((if cx then (⟨(C 0).1.val + (C 0).2.val, (C 1).1.val + (C 1).2.val⟩ : ℂ)
          else (((C 0).1.val + (C 0).2.val : ℝ) : ℂ)) +
        (alpha.val : ℂ) * ∑ k ∈ Finset.range K, aE k * bE k)‖ ≤
    (errorBound M A B alpha).1.val * (errorBound M A B alpha).2.1.val +
      (errorBound M A B alpha).2.2.1.val * (errorBound M A B alpha).2.2.2.val +
      (2 : ℝ) ^ (-105 : ℤ) * ‖(if cx then (⟨out0.outHi.val, out1.outHi.val⟩ : ℂ) else (out0.outHi.val : ℂ))‖ +
      (2 : ℝ) ^ (-149 : ℤ) * (|(C 0).1.val| + |(C 0).2.val| + d1)
  rw [eo, ek, ec]
  have he := two_parts (out0.outHi.val + out0.outLo.val - ((C 0).1.val + (C 0).2.val + Z0)) (o1 - (c1 + Z1))
    out0.outHi.val k1 Z0 Z1 (|(C 0).1.val| + |(C 0).2.val|) d1 ((6 / 5 : ℝ) * u ^ 2) ((2 : ℝ) ^ (-151 : ℤ))
    (201 / 100) (by positivity) (by positivity) (by norm_num) (by positivity) hd1nn h0.2.2 e1b
  exact assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0.2.2 e1b hZ_eq hZ_norm hdot_err hEB_le
    (by positivity) hd1nn

end NSOrbit
