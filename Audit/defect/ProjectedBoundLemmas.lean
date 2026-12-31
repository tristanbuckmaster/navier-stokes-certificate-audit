import Audit.defect.ProjectedBoundProg
import Audit.defect.ProjectedBoundCx

/-!
# `projected_bound`: lemmas for the contract

The data of one pair (page, step (d)), the weights (line 874), the long sum (line 876), `size >= 1/1000`,
`jacobi` and the last line.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

lemma jacobiM_given (M : ArithModel) {q : ℕ} (q10 : q ≤ 10) : JacobiGiven (jacobiM M q) := by
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have off : ∀ k : ℕ, k + 1 ≤ 11 → (jacobiOff M (k + 1)).IsFin ∧
      |(jacobiOff M (k + 1)).val - ((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1)|
        ≤ 3 * u * (((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1)) := by
    intro k hk
    have h := jacobiOff_close M (k := k + 1) (by omega) hk
    simpa only [Nat.cast_add, Nat.cast_one] using h
  unfold jacobiM
  by_cases h1 : (j : ℕ) = i + 1
  · rw [if_pos h1]
    obtain ⟨f, e⟩ := off i (by omega)
    exact ⟨f, fun _ => e, fun h => absurd h (by omega), fun h => absurd h1 h⟩
  · rw [if_neg h1]
    by_cases h2 : (i : ℕ) = j + 1
    · rw [if_pos h2]
      obtain ⟨f, e⟩ := off j (by omega)
      exact ⟨f, fun h => absurd h h1, fun _ => e, fun _ h => absurd h2 h⟩
    · rw [if_neg h2]
      exact ⟨isFin_float64Zero, fun h => absurd h h1, fun h => absurd h h2, fun _ _ => val_float64Zero⟩

/-- `size` is not small: the first row of `L` has `l Gamma l^T` near 1 and `||Gamma|| <= 180000`. -/
lemma size_low {n : ℕ} (i0 : Fin n) (L : Fin n → Fin n → ℝ) {r0 r1 σ δ : ℝ} (r00 : 0 ≤ r0) (h : r0 ≤ r1)
    (top : r1 ≤ 60000) (σ0 : 0 ≤ σ) (spec : ∀ y : Fin n → ℝ, ∑ i, (∑ j, L i j * y j) ^ 2 ≤ σ ^ 2 * ∑ j, y j ^ 2)
    (δ0 : 0 ≤ δ) (δ1 : δ < 1 / 10 ^ 6)
    (dfc : ∑ a, ∑ b, defectEntry L (gammaExact r0 r1 n) a b ^ 2 ≤ δ ^ 2) : 1 / 1000 ≤ σ := by
  have one : defectEntry L (gammaExact r0 r1 n) i0 i0 ^ 2 ≤ δ ^ 2 :=
    le_trans (le_trans (Finset.single_le_sum (f := fun b => defectEntry L (gammaExact r0 r1 n) i0 b ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i0))
      (Finset.single_le_sum (f := fun a => ∑ b, defectEntry L (gammaExact r0 r1 n) a b ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i0))) dfc
  have a1 := (abs_le.1 (abs_le_of_sq_le_sq one δ0)).2
  unfold defectEntry at a1
  rw [if_pos rfl] at a1
  set x : Fin n → ℝ := fun a => L i0 a with hx
  have row : ∑ a, x a ^ 2 ≤ σ ^ 2 := row_sq_le L spec i0
  have G0 : ∀ a b : Fin n, 0 ≤ gammaExact r0 r1 n a b := fun a b => by
    rw [gammaExact_eq]; exact (Gn_bound r00 h top a b).1
  have Gsym : ∀ a b : Fin n, gammaExact r0 r1 n a b = gammaExact r0 r1 n b a := by
    intro a b
    rw [gammaExact_eq, gammaExact_eq]
    unfold Gn
    by_cases e : (a : ℕ) = b
    · rw [e]
    · have e' : ¬ (b : ℕ) = a := fun h => e h.symm
      rw [if_neg e, if_neg e']
      split_ifs <;> first | rfl | omega
  have rows : ∀ a : Fin n, ∑ b, gammaExact r0 r1 n a b ≤ 180000 := by
    intro a
    have each : ∀ b : Fin n, gammaExact r0 r1 n a b ≤
        (if (b : ℕ) = a then 60000 else 0) + (if (b : ℕ) = a + 1 then 60000 else 0)
          + (if (a : ℕ) = b + 1 then 60000 else 0) := by
      intro b
      rw [gammaExact_eq]
      have g := (Gn_bound r00 h top a b).2
      by_cases c1 : (b : ℕ) = a
      · rw [if_pos c1, if_neg (by omega), if_neg (by omega)]; linarith only [g]
      by_cases c2 : (b : ℕ) = a + 1
      · rw [if_neg c1, if_pos c2, if_neg (by omega)]; linarith only [g]
      by_cases c3 : (a : ℕ) = b + 1
      · rw [if_neg c1, if_neg c2, if_pos c3]; linarith only [g]
      have z : Gn r0 r1 a b = 0 := by
        unfold Gn
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [z, if_neg c1, if_neg c2, if_neg c3]; norm_num
    have atmost : ∀ (P : Fin n → Prop) [DecidablePred P], (∀ b c, P b → P c → b = c) →
        ∑ b, (if P b then (60000 : ℝ) else 0) ≤ 60000 := by
      intro P _ uni
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have c : (Finset.univ.filter P).card ≤ 1 := Finset.card_le_one.2 fun b hb c hc =>
        uni b c (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hc).2
      have c' : ((Finset.univ.filter P).card : ℝ) ≤ 1 := by exact_mod_cast c
      exact (mul_le_mul_of_nonneg_right c' (by norm_num)).trans_eq (one_mul _)
    refine (Finset.sum_le_sum fun b _ => each b).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 := atmost (fun b => (b : ℕ) = a) (fun b c hb hc => Fin.ext (by omega))
    have s2 := atmost (fun b => (b : ℕ) = a + 1) (fun b c hb hc => Fin.ext (by omega))
    have s3 := atmost (fun b => (a : ℕ) = b + 1) (fun b c hb hc => Fin.ext (by omega))
    linarith only [s1, s2, s3]
  have quad : ∑ a, ∑ b, L i0 a * gammaExact r0 r1 n a b * L i0 b ≤ 180000 * ∑ a, x a ^ 2 := by
    have each : ∀ a b : Fin n, x a * gammaExact r0 r1 n a b * x b
        ≤ x a ^ 2 * gammaExact r0 r1 n a b / 2 + x b ^ 2 * gammaExact r0 r1 n a b / 2 := by
      intro a b
      have := mul_nonneg (G0 a b) (sq_nonneg (x a - x b))
      have e : gammaExact r0 r1 n a b * (x a - x b) ^ 2 = x a ^ 2 * gammaExact r0 r1 n a b
          + x b ^ 2 * gammaExact r0 r1 n a b - 2 * (x a * gammaExact r0 r1 n a b * x b) := by ring
      linarith only [this, e]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => each a b).trans ?_
    have half : ∑ a, ∑ b, x a ^ 2 * gammaExact r0 r1 n a b / 2 ≤ 90000 * ∑ a, x a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (rows a) (sq_nonneg (x a))
      linarith only [this]
    have swap : ∑ a, ∑ b, x b ^ 2 * gammaExact r0 r1 n a b / 2
        = ∑ a, ∑ b, x a ^ 2 * gammaExact r0 r1 n a b / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [Gsym]
    simp only [Finset.sum_add_distrib]
    rw [swap]
    linarith only [half]
  by_contra c
  have c' : σ < 1 / 1000 := lt_of_not_ge c
  have s2 : σ ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ σ0 c'.le 2
  have q : ∑ a, ∑ b, L i0 a * gammaExact r0 r1 n a b * L i0 b ≤ 180000 * (1 / 1000) ^ 2 :=
    quad.trans (mul_le_mul_of_nonneg_left (row.trans s2) (by norm_num))
  have n1 : (180000 : ℝ) * (1 / 1000) ^ 2 + 1 / 10 ^ 6 < 1 := by norm_num
  linarith only [a1, q, n1, δ1]

/-- The square root of a sum of two squares, with two losses. -/
lemma hyp_loss {A C x y e f : ℝ} (A0 : 0 ≤ A) (C0 : 0 ≤ C) (e0 : 0 ≤ e) (f0 : 0 ≤ f) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hA : A ≤ x + e) (hC : C ≤ y + f) : Real.sqrt (A ^ 2 + C ^ 2) ≤ Real.sqrt (x ^ 2 + y ^ 2) + e + f := by
  set R := Real.sqrt (x ^ 2 + y ^ 2) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have R2 : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have xR : x ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have yR : y ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have a := pow_le_pow_left₀ A0 hA 2
  have c := pow_le_pow_left₀ C0 hC 2
  have p := mul_le_mul_of_nonneg_right xR e0
  have r := mul_le_mul_of_nonneg_right yR f0
  have ef := mul_nonneg e0 f0
  have e1 : (R + e + f) ^ 2 = R ^ 2 + 2 * (R * e) + 2 * (R * f) + e ^ 2 + f ^ 2 + 2 * (e * f) := by ring
  have e2 : (x + e) ^ 2 = x ^ 2 + 2 * (x * e) + e ^ 2 := by ring
  have e3 : (y + f) ^ 2 = y ^ 2 + 2 * (y * f) + f ^ 2 := by ring
  linarith only [a, c, p, r, ef, e1, e2, e3, R2]

/-- The data of one pair: `m` and `em` of the merge against the exact moments (page, step (d)). -/
lemma pair_data (M : ArithModel) {q : ℕ} {B : Type} (p : Parts q B) (μbar : Fin 8 → B → Ent q → ℂ) (b : B)
    (moments : ∀ k e, (p.em k b).IsFin → 0 ≤ (p.em k b).val ∧ CFin (p.m k b e) ∧
      ‖μbar k b e - cv (p.m k b e)‖ + 1 / 10 ^ 13 * ‖cv (p.m k b e)‖
        ≤ (1 - 1 / 10 ^ 10) * (p.em k b).val + 1 / 10 ^ 198)
    (mab : Ent q → Float64Val) (mx : Float64Val)
    (hmab : ∀ e, (mab e).IsFin → CFin (mhat M p b e) ∧ 0 ≤ (mab e).val ∧
      |(mab e).val - ‖cv (mhat M p b e)‖| ≤ 10 * u * ‖cv (mhat M p b e)‖ + 1 / (10 ^ 150) ^ 2)
    (hmx : mx.IsFin → 0 ≤ mx.val ∧ ∀ e, (mab e).IsFin ∧ (mab e).val ≤ mx.val)
    (ef : (emFull M p b mx).IsFin) :
    0 ≤ (emFull M p b mx).val ∧ (∃ mm, 0 ≤ mm ∧ (∀ s : Al q, CFin (mhat M p b (emb q s))) ∧
      (∀ s : Al q, ‖cv (mhat M p b (emb q s))‖ ≤ mm) ∧
      ∀ s : Al q, ‖(∑ k, μbar k b (emb q s)) - cv (mhat M p b (emb q s))‖ + 9 / 10 ^ 13 * mm
        ≤ (1 + 10 * u) * (emFull M p b mx).val + 1 / 10 ^ 190) ∧
      ((emFull M p b mx).val = 0 → ∀ s : Al q, ‖∑ k, μbar k b (emb q s)‖ ≤ 1 / 10 ^ 180) := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have ef' : (emFull M p b mx).IsFin := ef
  unfold emFull at ef'
  have args := add_rn_isFin_args M ef'
  have pargs := mul_rn_isFin_args M args.2
  obtain ⟨emk, Elow, E0⟩ := seqsum_low M (fun k => p.em k b) args.1 (fun k hk =>
    (moments k (emb q ⟨1, (⟨0, Nat.succ_pos q⟩, ⟨0, Nat.succ_pos q⟩)⟩) hk).1)
  obtain ⟨mx0, mxle⟩ := hmx pargs.2
  have om : |(1 : ℝ) / 10 ^ 12| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
  obtain ⟨-, lv⟩ := lit_val M om
  have ll : (1 - u) * (1 / 10 ^ 12) ≤ (lit M (1 / 10 ^ 12)).val := by
    rw [lv]
    refine rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) ?_)
    norm_num
  have l0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := by rw [lv]; exact rn_nonneg M (by positivity)
  obtain ⟨Pl, P0⟩ := mul_low M args.2 l0 mx0
  obtain ⟨el, e00⟩ := add_low M ef' E0 P0
  set E := (seqsum M (List.ofFn fun k => p.em k b)).val with hE
  set Pm := (M.mul_rn (lit M (1 / 10 ^ 12)) mx).val with hPm
  have eeq : (emFull M p b mx).val = (M.add_rn (seqsum M (List.ofFn fun k => p.em k b))
      (M.mul_rn (lit M (1 / 10 ^ 12)) mx)).val := rfl
  rw [← eeq] at el e00
  set S := ∑ k, (p.em k b).val with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (emk k).2
  refine ⟨e00, ?_, ?_⟩
  swap
  · intro z s
    have El : E ≤ 0 := by
      have h1 : (1 - u) * (E + Pm) ≤ 0 := z ▸ el
      have h2 : (1 - u) * E ≤ 0 :=
        le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right P0) (by linarith only [us])) h1
      exact nonpos_of_mul_nonpos_right h2 (by linarith only [us])
    have S00 : S ≤ 0 := by
      have h1 : (1 - 10 * u) * S ≤ 0 := Elow.trans El
      exact nonpos_of_mul_nonpos_right h1 (by linarith only [us])
    have each : ∀ k, ‖μbar k b (emb q s)‖ ≤ 1 / 10 ^ 184 := by
      intro k
      have pz : (p.em k b).val = 0 := le_antisymm (le_trans
        (Finset.single_le_sum (f := fun k => (p.em k b).val) (fun k _ => (emk k).2) (Finset.mem_univ k)) S00)
        (emk k).2
      have m := (moments k (emb q s) (emk k).1).2.2
      rw [pz, mul_zero, zero_add] at m
      have n1 : ‖cv (p.m k b (emb q s))‖ ≤ 1 / 10 ^ 185 := by
        have t : (1 : ℝ) / 10 ^ 198 = 1 / 10 ^ 13 * (1 / 10 ^ 185) := by norm_num
        have h : 1 / 10 ^ 13 * ‖cv (p.m k b (emb q s))‖ ≤ 1 / 10 ^ 13 * (1 / 10 ^ 185) :=
          t ▸ (le_add_of_nonneg_left (norm_nonneg _)).trans m
        exact le_of_mul_le_mul_left h (by positivity)
      have n2' : ‖μbar k b (emb q s) - cv (p.m k b (emb q s))‖ ≤ 1 / 10 ^ 198 :=
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (norm_nonneg _))).trans m
      have t := norm_sub_norm_le (μbar k b (emb q s)) (cv (p.m k b (emb q s)))
      have tt : (1 : ℝ) / 10 ^ 185 + 1 / 10 ^ 198 ≤ 1 / 10 ^ 184 := by norm_num
      linarith only [t, n1, n2', tt]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => each k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  -- the moments of the sum
  set mm := (mx.val + 1 / (10 ^ 150) ^ 2) / (1 - 10 * u) with hmm
  have d0 : (0 : ℝ) < 1 - 10 * u := by linarith only [us]
  have mm0 : 0 ≤ mm := div_nonneg (add_nonneg mx0 (by positivity)) d0.le
  have absm : ∀ e, CFin (mhat M p b e) ∧ ‖cv (mhat M p b e)‖ ≤ mm := by
    intro e
    obtain ⟨af, ale⟩ := mxle e
    obtain ⟨cf, -, err⟩ := hmab e af
    refine ⟨cf, ?_⟩
    rw [hmm, le_div_iff₀ d0]
    have h := (abs_le.1 err).1
    have e1 : ‖cv (mhat M p b e)‖ * (1 - 10 * u)
        = ‖cv (mhat M p b e)‖ - 10 * u * ‖cv (mhat M p b e)‖ := by ring
    linarith only [h, ale, e1]
  refine ⟨mm, mm0, fun s => (absm _).1, fun s => (absm _).2, fun s => ?_⟩
  set e := emb q s with he
  have mf := (absm e).1
  obtain ⟨rek, reE⟩ := seqsum_close M (fun k => (p.m k b e).1) mf.1
  obtain ⟨imk, imE⟩ := seqsum_close M (fun k => (p.m k b e).2) mf.2
  set N := ∑ k, ‖cv (p.m k b e)‖ with hN
  have N0 : 0 ≤ N := Finset.sum_nonneg fun k _ => norm_nonneg _
  have close : ‖(∑ k, cv (p.m k b e)) - cv (mhat M p b e)‖ ≤ 20 * u * N := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : |((∑ k, cv (p.m k b e)) - cv (mhat M p b e)).re| ≤ 10 * u * N := by
      rw [Complex.sub_re, Complex.re_sum, abs_sub_comm]
      refine reE.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by linarith only [u0]))
      exact Complex.abs_re_le_norm (cv (p.m k b e))
    have him : |((∑ k, cv (p.m k b e)) - cv (mhat M p b e)).im| ≤ 10 * u * N := by
      rw [Complex.sub_im, Complex.im_sum, abs_sub_comm]
      refine imE.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by linarith only [u0]))
      exact Complex.abs_im_le_norm (cv (p.m k b e))
    linarith only [hre, him]
  have parts : ‖(∑ k, μbar k b e) - ∑ k, cv (p.m k b e)‖ + 1 / 10 ^ 13 * N
      ≤ (1 - 1 / 10 ^ 10) * S + 8 * (1 / 10 ^ 198) := by
    have h1 : ‖(∑ k, μbar k b e) - ∑ k, cv (p.m k b e)‖ ≤ ∑ k, ‖μbar k b e - cv (p.m k b e)‖ := by
      rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun k _ => (moments k e (emk k).1).2.2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hN, ← hS,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have c8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [c8] at h2
    linarith only [h1, h2]
  have mmle : 9 / 10 ^ 13 * mm ≤ Pm + 1 / (10 ^ 145) ^ 2 := by
    have h1 : (1 - 2 * u) * (1 / 10 ^ 12) * mx.val - 1 / (10 ^ 150) ^ 2 ≤ Pm := by
      refine le_trans (sub_le_sub_right ?_ _) Pl
      have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ll mx0)
        (show (0 : ℝ) ≤ 1 - u by linarith only [us])
      refine le_trans ?_ c
      have z : 0 ≤ u * u * ((1 / 10 ^ 12) * mx.val) :=
        mul_nonneg (mul_nonneg u0 u0) (mul_nonneg (by positivity) mx0)
      have e1 : (1 - u) * ((1 - u) * (1 / 10 ^ 12) * mx.val)
          = (1 - 2 * u) * (1 / 10 ^ 12) * mx.val + u * u * ((1 / 10 ^ 12) * mx.val) := by ring
      linarith only [z, e1]
    have k : 9 / 10 ^ 13 / (1 - 10 * u) ≤ (1 - 2 * u) * (1 / 10 ^ 12) := by
      rw [div_le_iff₀ d0, u_eq]; norm_num
    have k2 : 9 / 10 ^ 13 / (1 - 10 * u) * (1 / (10 ^ 150) ^ 2) ≤ 1 / (10 ^ 150) ^ 2 := by
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one d0, u_eq]; norm_num
    have e1 : 9 / 10 ^ 13 * mm = 9 / 10 ^ 13 / (1 - 10 * u) * mx.val
        + 9 / 10 ^ 13 / (1 - 10 * u) * (1 / (10 ^ 150) ^ 2) := by rw [hmm]; ring
    have m := mul_le_mul_of_nonneg_right k mx0
    have tt : (1 : ℝ) / (10 ^ 150) ^ 2 + 1 / (10 ^ 150) ^ 2 ≤ 1 / (10 ^ 145) ^ 2 := by norm_num
    linarith only [h1, k2, e1, m, tt]
  have SE : (1 - 1 / 10 ^ 10) * S ≤ E := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ S0) Elow
    rw [u_eq]; norm_num
  have EP : E + Pm ≤ (1 + 2 * u) * (emFull M p b mx).val := by
    have k : 1 ≤ (1 + 2 * u) * (1 - u) := by
      have e1 : (1 + 2 * u) * (1 - u) = 1 + u * (1 - 2 * u) := by ring
      rw [e1]
      exact le_add_of_nonneg_right (mul_nonneg u0 (by linarith only [us]))
    have a := mul_le_mul_of_nonneg_right k (add_nonneg E0 P0)
    have d := mul_le_mul_of_nonneg_left el (show (0 : ℝ) ≤ 1 + 2 * u by linarith only [u0])
    rw [one_mul, mul_assoc] at a
    exact a.trans d
  have t := norm_sub_le_norm_sub_add_norm_sub (∑ k, μbar k b e) (∑ k, cv (p.m k b e)) (cv (mhat M p b e))
  have NN : 20 * u * N ≤ 1 / 10 ^ 13 * N := mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) N0
  have last : (1 + 2 * u) * (emFull M p b mx).val ≤ (1 + 10 * u) * (emFull M p b mx).val :=
    mul_le_mul_of_nonneg_right (by linarith only [u0]) e00
  have tt : (8 : ℝ) * (1 / 10 ^ 198) + 1 / (10 ^ 145) ^ 2 ≤ 1 / 10 ^ 190 := by norm_num
  change ‖(∑ k, μbar k b e) - cv (mhat M p b e)‖ + 9 / 10 ^ 13 * mm ≤ _
  linarith only [t, close, parts, mmle, SE, EP, NN, last, tt]

/-- One weight of line 874. -/
lemma weight_low (M : ArithModel) {ι Λ B : Type} (c : Cells ι Λ B)
    (b : B) (labels : c.mult b = 1 ∨ c.mult b = 2)
    (cellf : (c.f (c.cell b)).IsFin ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ (c.f (c.cell b)).val ∧ (c.f (c.cell b)).val ≤ 1)
    (table : 0 ≤ (c.T (c.lab b)).val)
    (tauNormal : (c.T (c.lab b)).val * (c.f (c.cell b)).val = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (c.T (c.lab b)).val * (c.f (c.cell b)).val)
    (wf : (weightB M c b).IsFin) :
    0 ≤ (weightB M c b).val ∧ (c.act b → (1 - u) ^ 4 * (1 + 2 ^ (-22 : ℤ)) * cbv c b ≤ (weightB M c b).val) := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have f0 : 0 < (c.f (c.cell b)).val := lt_of_lt_of_le (zpow_pos two_pos _) cellf.2.1
  have mult1 : (1 : ℝ) ≤ (c.mult b : ℝ) ∧ (c.mult b : ℝ) ≤ 2 := by
    rcases labels with h | h <;> rw [h] <;> norm_num
  unfold weightB at wf ⊢
  have a3 := mul_rn_isFin_args M wf
  have a2 := mul_rn_isFin_args M a3.1
  have a1 := mul_rn_isFin_args M a2.1
  obtain ⟨cf, fl, fh⟩ := cellf
  obtain ⟨-, wk⟩ := (defect.projected_stage._cells.contract M cf f0).2
  obtain ⟨wkf, wkl⟩ := wk fl fh
  set w := defect.projected_stage._cells M (c.f (c.cell b)) with hw
  set T := (c.T (c.lab b)).val with hT
  set f := (c.f (c.cell b)).val with hf
  have T0 : 0 ≤ T := table
  have wfge : f ≤ w.val := by
    refine le_trans ?_ wkl
    have k : (1 : ℝ) ≤ (1 - u) * (1 + 2 ^ (-22 : ℤ)) := by rw [u_eq]; norm_num
    exact le_mul_of_one_le_left f0.le k
  have w0 : 0 ≤ w.val := le_trans f0.le wfge
  have nl := Rel.natLit M (n := c.mult b) (le_trans (show c.mult b ≤ 2 by
    rcases labels with h | h <;> omega) (by norm_num))
  set m := (c.mult b : ℝ) with hm
  have m1 := mult1
  have indv : (open Classical in if c.act b then float64One else float64Zero).val = ind c b := by
    unfold ind
    split_ifs
    · exact val_float64One
    · exact val_float64Zero
  have indf : (open Classical in if c.act b then float64One else float64Zero).IsFin := by
    split_ifs
    · exact isFin_float64One
    · exact isFin_float64Zero
  have v1 := mul_rn_val M a2.1
  have p10 : 0 ≤ (M.mul_rn (c.T (c.lab b)) w).val := by rw [v1]; exact rn_nonneg M (mul_nonneg T0 w0)
  have v2 := mul_rn_val M a3.1
  have p20 : 0 ≤ (M.mul_rn (M.mul_rn (c.T (c.lab b)) w) (lit M m)).val := by
    rw [v2, nl.2]; exact rn_nonneg M (mul_nonneg p10 (le_trans zero_le_one m1.1))
  have v3 := mul_rn_val M wf
  refine ⟨?_, ?_⟩
  · rw [v3, indv]
    exact rn_nonneg M (mul_nonneg p20 (ind_range c b).1)
  intro act
  have i1 : ind c b = 1 := by unfold ind; rw [if_pos act]
  have goal : (1 - u) ^ 4 * (1 + 2 ^ (-22 : ℤ)) * cbv c b = (1 - u) ^ 4 * (1 + 2 ^ (-22 : ℤ)) * (T * f * m) := by
    simp only [cbv, ← hT, ← hf, ← hm, i1, mul_one]
  rw [goal]
  have u1 : (0 : ℝ) ≤ 1 - u := by linarith only [us]
  rcases tauNormal with t | t
  · rw [t, zero_mul, mul_zero, v3, indv]
    exact rn_nonneg M (mul_nonneg p20 (ind_range c b).1)
  have rep : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := ⟨1, -1022, by norm_num, by norm_num, by norm_num⟩
  have x1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ T * w.val := t.trans (mul_le_mul_of_nonneg_left wfge T0)
  have r1 : (1 - u) * (T * w.val) ≤ (M.mul_rn (c.T (c.lab b)) w).val := by
    rw [v1]; exact rn_ge_of_normal M x1
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn (c.T (c.lab b)) w).val := by
    rw [v1]; exact le_rn_of_le M rep x1
  set w1 := (M.mul_rn (c.T (c.lab b)) w).val with hw1
  have x2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ w1 * m := n1.trans (le_mul_of_one_le_right p10 m1.1)
  have r2 : (1 - u) * (w1 * m) ≤ (M.mul_rn (M.mul_rn (c.T (c.lab b)) w) (lit M m)).val := by
    rw [v2, nl.2]; exact rn_ge_of_normal M x2
  have n2' : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn (M.mul_rn (c.T (c.lab b)) w) (lit M m)).val := by
    rw [v2, nl.2]; exact le_rn_of_le M rep x2
  set w2 := (M.mul_rn (M.mul_rn (c.T (c.lab b)) w) (lit M m)).val with hw2
  have r3 : (1 - u) * w2 ≤ M.rn w2 := rn_ge_of_normal M n2'
  rw [v3, indv, i1, mul_one]
  refine le_trans ?_ r3
  have s1 : (1 - u) * (T * ((1 - u) * (1 + 2 ^ (-22 : ℤ)) * f)) ≤ w1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wkl T0) u1) r1
  have s2 : (1 - u) * ((1 - u) * (T * ((1 - u) * (1 + 2 ^ (-22 : ℤ)) * f)) * m) ≤ w2 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 (le_trans zero_le_one m1.1)) u1) r2
  have s3 := mul_le_mul_of_nonneg_left s2 u1
  refine le_trans (le_of_eq ?_) s3
  ring

/-- The long sum of line 876 (page, step (g)). -/
lemma long_sum (M : ArithModel) {B : Type} [Fintype B] (card : Fintype.card B + 600 ≤ 2 ^ 31)
    (kept weight : B → Float64Val) (cb : B → ℝ) (cb0 : ∀ b, 0 ≤ cb b) (kept0 : ∀ b, 0 ≤ (kept b).val)
    (weight0 : ∀ b, 0 ≤ (weight b).val)
    (wlow : ∀ b, cb b = 0 ∨ (1 - u) ^ 4 * (1 + 2 ^ (-22 : ℤ)) * cb b ≤ (weight b).val) {tot : Float64Val}
    (htot : IsSumTreeResult M (fun i => M.mul_rn (kept ((Fintype.equivFin B).symm i))
      (weight ((Fintype.equivFin B).symm i))) tot) (totf : tot.IsFin) :
    0 ≤ tot.val ∧ (∑ b, cb b * (kept b).val) - 1 / (10 ^ 145) ^ 2 ≤ tot.val := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  set nB := Fintype.card B with hnB
  have prodf := fun i => tree_fin M htot totf i
  set x : Fin nB → Float64Val := fun i =>
    M.mul_rn (kept ((Fintype.equivFin B).symm i)) (weight ((Fintype.equivFin B).symm i)) with hx
  have each : ∀ b, (1 - u) ^ 5 * (1 + 2 ^ (-22 : ℤ)) * (cb b * (kept b).val) - 1 / (10 ^ 150) ^ 2
      ≤ (M.mul_rn (kept b) (weight b)).val ∧ 0 ≤ (M.mul_rn (kept b) (weight b)).val := by
    intro b
    have pf : (M.mul_rn (kept b) (weight b)).IsFin := by
      have h := prodf (Fintype.equivFin B b)
      simpa only [Equiv.symm_apply_apply] using h
    obtain ⟨l, n0⟩ := mul_low M pf (kept0 b) (weight0 b)
    refine ⟨le_trans (sub_le_sub_right ?_ _) l, n0⟩
    have u1 : (0 : ℝ) ≤ 1 - u := by linarith only [us]
    rcases wlow b with z | w
    · rw [z, zero_mul, mul_zero]
      exact mul_nonneg u1 (mul_nonneg (kept0 b) (weight0 b))
    · have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (kept0 b)) u1
      refine le_trans (le_of_eq ?_) m
      ring
  have pos : ∀ i, NonNegOrInf (x i) := fun i =>
    nonNegOrInf_of_fin (prodf i) (each _).2
  have sq := (sum_lower M htot pos).2 totf
  have sl := sq.2
  have tot0 : 0 ≤ tot.val := by
    refine le_trans (mul_nonneg (pow_nonneg (by linarith only [us]) _) (Finset.sum_nonneg fun i _ => ?_)) sq.2
    exact (each _).2
  refine ⟨tot0, ?_⟩
  have reindex : ∑ i, (x i).val = ∑ b, (M.mul_rn (kept b) (weight b)).val :=
    Equiv.sum_comp (Fintype.equivFin B).symm (fun b => (M.mul_rn (kept b) (weight b)).val)
  rw [reindex, ← hnB] at sl
  set smk := ∑ b, cb b * (kept b).val with hsm
  have smn : 0 ≤ smk := Finset.sum_nonneg fun b _ => mul_nonneg (cb0 b) (kept0 b)
  have S1 : (1 - u) ^ 5 * (1 + 2 ^ (-22 : ℤ)) * smk - (nB : ℝ) * (1 / (10 ^ 150) ^ 2)
      ≤ ∑ b, (M.mul_rn (kept b) (weight b)).val := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => (each b).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsm, Finset.sum_const, Finset.card_univ, ← hnB,
      nsmul_eq_mul] at h
    exact h
  have u1 : (0 : ℝ) ≤ 1 - u := by linarith only [us]
  have m := mul_le_mul_of_nonneg_left S1 (pow_nonneg u1 (nB - 1))
  have long : (1 : ℝ) ≤ (1 - u) ^ (nB - 1) * ((1 - u) ^ 5 * (1 + 2 ^ (-22 : ℤ))) := by
    rw [← mul_assoc, ← pow_add]
    have nN : nB - 1 + 5 ≤ 2 ^ 31 - 596 := by
      have : nB + 600 ≤ 2 ^ 31 := card
      omega
    have p1 : (1 - u) ^ (2 ^ 31 - 596) ≤ (1 - u) ^ (nB - 1 + 5) :=
      pow_le_pow_of_le_one u1 (by linarith only [u0]) nN
    have bern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith only [us]) (2 ^ 31 - 596)
    rw [← sub_eq_add_neg] at bern
    have k : (1 : ℝ) ≤ (1 + ((2 ^ 31 - 596 : ℕ) : ℝ) * -u) * (1 + 2 ^ (-22 : ℤ)) := by
      have e : ((2 ^ 31 - 596 : ℕ) : ℝ) = 2 ^ 31 - 596 := by
        rw [Nat.cast_sub (by norm_num)]; norm_num
      rw [e, u_eq]; norm_num
    exact k.trans (mul_le_mul_of_nonneg_right (bern.trans p1) (by positivity))
  have a := mul_le_mul_of_nonneg_right long smn
  have t : (1 - u) ^ (nB - 1) * ((nB : ℝ) * (1 / (10 ^ 150) ^ 2)) ≤ 1 / (10 ^ 145) ^ 2 := by
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ u1 (by linarith only [u0]))).trans ?_
    have : (nB : ℝ) ≤ 2 ^ 31 := by
      have : nB + 600 ≤ 2 ^ 31 := card
      exact_mod_cast le_trans (Nat.le_add_right _ _) this
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    norm_num
  have e : (1 - u) ^ (nB - 1) * ((1 - u) ^ 5 * (1 + 2 ^ (-22 : ℤ)) * smk - (nB : ℝ) * (1 / (10 ^ 150) ^ 2))
      = (1 - u) ^ (nB - 1) * ((1 - u) ^ 5 * (1 + 2 ^ (-22 : ℤ))) * smk
        - (1 - u) ^ (nB - 1) * ((nB : ℝ) * (1 / (10 ^ 150) ^ 2)) := by ring
  rw [e] at m
  have h2 := sub_le_iff_le_add.1 (m.trans sl)
  rw [one_mul] at a
  exact sub_le_iff_le_add.2 ((a.trans h2).trans (add_le_add le_rfl t))

/-- Line 879: `hypot` and `UP`. -/
lemma end_bound (M : ArithModel) {pm oth h : Float64Val} (hh : h ∈ libHypot pm oth)
    (fin : (M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 9)))).IsFin) (pm0 : 0 ≤ pm.val) (oth0 : 0 ≤ oth.val)
    {A C e1 e2 : ℝ} (A0 : 0 ≤ A) (C0 : 0 ≤ C) (e10 : 0 ≤ e1) (e20 : 0 ≤ e2)
    (hA : (1 - 3 * u) * (A - e1) ≤ pm.val) (hC : (1 - 3 * u) * (C - e2) ≤ oth.val) :
    Real.sqrt (A ^ 2 + C ^ 2) ≤ (M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 9)))).val + e1 + e2
      + 4 / (10 ^ 150) ^ 2 := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  set up := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hup
  obtain ⟨upf, uplo, uphi⟩ := up_facts M
  rw [← hup] at upf uplo uphi
  have Xargs := mul_rn_isFin_args M fin
  obtain ⟨-, h0, herr⟩ := hh Xargs.1
  set R := Real.sqrt (pm.val ^ 2 + oth.val ^ 2) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have Xlow : (1 + 8 / 10 ^ 10) * R - 3 / (10 ^ 150) ^ 2 ≤ (M.mul_rn h up).val := by
    have a := (mul_low M fin h0 (le_trans (by positivity) uplo)).1
    have hl : (1 - 4 * u) * R - 1 / (10 ^ 150) ^ 2 ≤ h.val := by
      have b := (abs_le.1 herr).1
      have e : (1 - 4 * u) * R = R - 4 * u * R := by ring
      linarith only [b, e]
    have m := mul_le_mul_of_nonneg_right hl (show 0 ≤ up.val from le_trans (by positivity) uplo)
    have m2 := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 1 - u by linarith only [us])
    have k : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 - 4 * u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
    have k2 : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 - 4 * u) * up.val :=
      k.trans (mul_le_mul_of_nonneg_left uplo (mul_nonneg (by linarith only [us]) (by linarith only [us])))
    have m3 := mul_le_mul_of_nonneg_right k2 R0
    have t : (1 - u) * (up.val * (1 / (10 ^ 150) ^ 2)) ≤ 2 * (1 / (10 ^ 150) ^ 2) := by
      refine (mul_le_of_le_one_left (mul_nonneg (le_trans (by positivity) uplo) (by positivity))
        (by linarith only [u0])).trans ?_
      exact mul_le_mul_of_nonneg_right uphi (by positivity)
    have e : (1 - u) * (((1 - 4 * u) * R - 1 / (10 ^ 150) ^ 2) * up.val)
        = (1 - u) * (1 - 4 * u) * up.val * R - (1 - u) * (up.val * (1 / (10 ^ 150) ^ 2)) := by ring
    linarith only [a, m2, m3, t, e]
  have d0 : (0 : ℝ) < 1 - 3 * u := by linarith only [us]
  set x := pm.val / (1 - 3 * u) with hx
  set y := oth.val / (1 - 3 * u) with hy
  have x0 : 0 ≤ x := div_nonneg pm0 d0.le
  have y0 : 0 ≤ y := div_nonneg oth0 d0.le
  have Ax : A ≤ x + e1 := by
    have : A - e1 ≤ x := by rw [hx, le_div_iff₀ d0, mul_comm]; exact hA
    linarith only [this]
  have Cy : C ≤ y + e2 := by
    have : C - e2 ≤ y := by rw [hy, le_div_iff₀ d0, mul_comm]; exact hC
    linarith only [this]
  have t := hyp_loss A0 C0 e10 e20 x0 y0 Ax Cy
  have e : Real.sqrt (x ^ 2 + y ^ 2) = R / (1 - 3 * u) := by
    rw [hx, hy, div_pow, div_pow, ← add_div, Real.sqrt_div (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sqrt_sq d0.le]
  rw [e] at t
  have RX : R / (1 - 3 * u) ≤ (M.mul_rn h up).val + 4 / (10 ^ 150) ^ 2 := by
    rw [div_le_iff₀ d0]
    have k : (1 : ℝ) ≤ (1 + 8 / 10 ^ 10) * (1 - 3 * u) := by rw [u_eq]; norm_num
    have m := mul_le_mul_of_nonneg_right k R0
    have m2 := mul_le_mul_of_nonneg_right Xlow d0.le
    have m3 : (3 : ℝ) / (10 ^ 150) ^ 2 * (1 - 3 * u) ≤ 3 / (10 ^ 150) ^ 2 :=
      mul_le_of_le_one_right (by positivity) (by linarith only [u0])
    have m4 : (3 : ℝ) / (10 ^ 150) ^ 2 ≤ 4 / (10 ^ 150) ^ 2 * (1 - 3 * u) := by rw [u_eq]; norm_num
    have e1' : ((1 + 8 / 10 ^ 10) * R - 3 / (10 ^ 150) ^ 2) * (1 - 3 * u)
        = (1 + 8 / 10 ^ 10) * (1 - 3 * u) * R - 3 / (10 ^ 150) ^ 2 * (1 - 3 * u) := by ring
    have e2' : ((M.mul_rn h up).val + 4 / (10 ^ 150) ^ 2) * (1 - 3 * u)
        = (M.mul_rn h up).val * (1 - 3 * u) + 4 / (10 ^ 150) ^ 2 * (1 - 3 * u) := by ring
    linarith only [m, m2, m3, m4, e1', e2']
  linarith only [t, RX]

end defect.projected.Bound
