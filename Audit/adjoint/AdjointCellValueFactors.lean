import Audit.adjoint.AdjointCellValueBase

/-!
The two factors of VALUE and GRADIENT at one sample against the exact ones, with the losses of `LostProducts`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra orbit.box

namespace cell_bounds

/-- **One sample of the two factors.** From the held numbers of one tangent sum and one adjoint sample to the lower
bounds of the two factors with the losses of `LostProducts`. -/
lemma factor_adjoint (M : ArithModel) {zs : Fin 16 → Float64Val} {qh : Float64Val} {z ez Az : Fin 16 → ℝ} {qe : ℝ}
    {e A : Fin 16 → Float64Val} {aerr : Float64Val} (q0 : 0 < qe) (q1 : qe ≤ 1) (qn : NonNegOrInf qh)
    (hq : |qh.val - qe| ≤ 2 * u * qe)
    (en : ∀ k, NonNegOrInf (e k)) (An : ∀ k, NonNegOrInf (A k))
    (we : (∀ v : Fin 3, (e (vals (by norm_num) v)).IsFin ∧ (A (vals (by norm_num) v)).IsFin) →
      ∀ k, (zs k).IsFin → |(zs k).val - z k| ≤
        if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|)
    (ha : aerr ∈ adjointError M e A)
    (f : (M.add_rn (M.mul_rn (square_norm M zs qh) (oneMore M)) aerr).IsFin) :
    0 ≤ (M.add_rn (M.mul_rn (square_norm M zs qh) (oneMore M)) aerr).val ∧
      square_norm_exact z qe - LostProducts.y0 ≤
        (M.add_rn (M.mul_rn (square_norm M zs qh) (oneMore M)) aerr).val := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  unfold adjointError at ha
  obtain ⟨s, hs, ha⟩ := Prog.mem_bind.1 ha
  have ea := Prog.mem_pure.1 ha
  have er := errors_low M (by norm_num : (3 : ℕ) ≤ 16) (κ := 10) (by norm_num) (by norm_num)
    (fun v => en (vals (by norm_num) v)) (fun v => An (vals (by norm_num) v)) hs
  obtain ⟨-, two_v, two_n⟩ := lit_nat M (m := 2) (by norm_num)
  obtain ⟨-, big_v, big_n⟩ := lit_nat M (m := 1100000) (by norm_num)
  norm_num only [Nat.cast_ofNat] at two_v two_n big_v big_n
  set ff := M.mul_rn (M.mul_rn (lit M 2) s) (M.mul_rn (lit M 2) s) with hff
  have ffn : NonNegOrInf ff := sq_nn M _
  have an : NonNegOrInf aerr := by rw [ea]; exact nonNegOrInf_mul_rn M big_n ffn
  have hn : NonNegOrInf (square_norm M zs qh) := square_norm_nn M zs qn
  obtain ⟨hfin, afin, h0, a0, L0, low⟩ := pair_side M hn an f
  rw [ea] at afin a0
  obtain ⟨-, ffin, -, ff0, -, alow⟩ := mul_low M big_n ffn afin
  rw [← ea] at a0 alow
  rw [big_v] at alow
  have two : (lit M 2).IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M ffin).1).1
  have sfin : s.IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M ffin).1).2
  obtain ⟨eAf, slow⟩ := er.2 sfin
  set X := ∑ v : Fin 3, ((e (vals (by norm_num) v)).val + 10 * u * (A (vals (by norm_num) v)).val) with hX
  have each0 : ∀ v : Fin 3, 0 ≤ (e (vals (by norm_num) v)).val ∧ 0 ≤ 10 * u * (A (vals (by norm_num) v)).val :=
    fun v => ⟨(en _).2 (eAf v).1, mul_nonneg (by positivity) ((An _).2 (eAf v).2)⟩
  have X0 : 0 ≤ X := Finset.sum_nonneg fun v _ => add_nonneg (each0 v).1 (each0 v).2
  have sq := square_low M (κ := 2) (t := X) er.1 two two_v (by norm_num) (by norm_num) X0 (fun _ => slow) ffin
  rw [← hff] at sq
  have zf := square_norm.contract M (wh := zs) (qh := qh) (w := z)
    (eW := fun k => if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|)
    q0.le q1 hq (we eAf) hfin
  obtain ⟨-, -, root⟩ := zf
  have d : three (fun k => if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|) ≤ X := by
    have v0 : (vals (by norm_num : 7 ≤ 16) 0) = (0 : Fin 16) := rfl
    have v1 : (vals (by norm_num : 7 ≤ 16) 1) = (3 : Fin 16) := rfl
    have v2 : (vals (by norm_num : 7 ≤ 16) 2) = (6 : Fin 16) := rfl
    have e3 : three (fun k => if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|) =
        (e 0).val + (e 3).val + (e 6).val := by
      unfold three
      beta_reduce
      rw [if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl)), if_pos (Or.inr (Or.inr rfl))]
    have h := Finset.sum_le_sum (s := Finset.univ) fun v (_ : v ∈ Finset.univ) =>
      le_add_of_nonneg_right (a := (e (vals (by norm_num) v)).val) (each0 v).2
    rw [Fin.sum_univ_three, v0, v1, v2] at h
    rw [e3, hX]
    exact h
  have d0 : 0 ≤ three (fun k => if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|) := by
    have aux : ∀ k : Fin 16, 0 ≤ (if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|) := by
      intro k
      split_ifs with h
      · have : ∃ v : Fin 3, vals (by norm_num : 7 ≤ 16) v = k := by
          rcases h with h | h | h
          · exact ⟨0, by rw [h]; rfl⟩
          · exact ⟨1, by rw [h]; rfl⟩
          · exact ⟨2, by rw [h]; rfl⟩
        obtain ⟨v, hv⟩ := this
        rw [← hv]
        exact (each0 v).1
      · exact abs_nonneg _
    exact add_nonneg (add_nonneg (aux 0) (aux 3)) (aux 6)
  have Z0 : 0 ≤ square_norm_exact z qe := by
    unfold square_norm_exact
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg q0.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
  set l : ℝ := (2 : ℝ) ^ (-536 : ℤ) with hl
  have l0 : 0 ≤ l := by positivity
  have l2 : l ^ 2 = 4 * etaMin := by
    have h : l ^ 2 = (2 : ℝ) ^ (-1072 : ℤ) := by rw [hl, ← zpow_natCast, ← zpow_mul]; norm_num
    have h' : (4 : ℝ) * etaMin = (2 : ℝ) ^ (-1072 : ℤ) := by
      unfold etaMin
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      norm_num
    rw [h, h']
  have y := CellMath.weighted_young (Finset.univ : Finset (Fin 1)) (fun _ => 1)
    (fun _ => Real.sqrt (square_norm_exact z qe)) (fun _ => (square_norm M zs qh).val)
    (fun _ => three (fun k => if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|))
    (4 * u) l 2 (fun _ _ => zero_le_one) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => h0) (fun _ _ => d0)
    (by positivity) (le_trans (mul_le_mul_of_nonneg_left uu (by norm_num)) (by norm_num)) l0 le_rfl
    (fun _ _ => root)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Real.sq_sqrt Z0] at y
  refine ⟨L0, ?_⟩
  set h := (square_norm M zs qh).val with hh
  set D := three (fun k => if k = 0 ∨ k = 3 ∨ k = 6 then (e k).val else |(zs k).val - z k|) with hD
  have D2 : (2 * D) ^ 2 ≤ (2 * X) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two d0) (mul_le_mul_of_nonneg_left d zero_le_two) 2
  have D2' := mul_le_mul_of_nonneg_left D2 (show (0 : ℝ) ≤ 1100000 * (1 - 1 / 10 ^ 9) by norm_num)
  -- the held adjoint error
  set Q := (2 * X) ^ 2 with hQ
  have Q0 : 0 ≤ Q := sq_nonneg _
  have aval : 1100000 * (1 - 3 / 10 ^ 10) * Q - 1200000 * etaMin ≤ aerr.val := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq (show (0 : ℝ) ≤ 1100000 by norm_num))
      one_sub_u_nonneg
    have k1 : (1 - 3 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 - 2 / 10 ^ 10) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 10 by norm_num)
      exact le_trans (by norm_num) this
    have k2 := mul_le_mul_of_nonneg_right k1 (show 0 ≤ 1100000 * Q by positivity)
    have k3 : (1 - u) * (1100000 * etaMin) ≤ 1100000 * etaMin :=
      mul_le_of_le_one_left (mul_nonneg (by norm_num) etaMin_nonneg) one_sub_u_le_one
    have q : (1 - u) * (1100000 * ((1 - 2 / 10 ^ 10) * Q - etaMin)) =
        (1 - u) * (1 - 2 / 10 ^ 10) * (1100000 * Q) - (1 - u) * (1100000 * etaMin) := by ring
    linarith
  have c1 : (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * h ≤ (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * h) := by
    have k : (1 - 1 / 10 ^ 9 : ℝ) ≤ 1 - 6 * u := by
      have : (6 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 9 := by norm_num
      linarith
    have := mul_le_mul_of_nonneg_right k (show 0 ≤ (1 + 1 / 10 ^ 6) * h by positivity)
    linarith
  have c2 : 1100000 * (1 - 1 / 10 ^ 9) * Q ≤ (1 - 6 * u) * (1100000 * (1 - 3 / 10 ^ 10) * Q) := by
    have k : (1 - 1 / 10 ^ 9 : ℝ) ≤ (1 - 6 * u) * (1 - 3 / 10 ^ 10) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 6 * (1 / 10 ^ 15) ≤ 1 - 6 * u by linarith)
        (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 10 by norm_num)
      exact le_trans (by norm_num) this
    have := mul_le_mul_of_nonneg_right k (show 0 ≤ 1100000 * Q by positivity)
    linarith
  have c3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((1 + 1 / 10 ^ 6) * h)) aval)
    (show (0 : ℝ) ≤ 1 - 6 * u by linarith)
  have c4 : (1 - 6 * u) * (1200000 * etaMin) ≤ 1200000 * etaMin :=
    mul_le_of_le_one_left (mul_nonneg (by norm_num) etaMin_nonneg) (by linarith)
  have q : (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * h + (1100000 * (1 - 3 / 10 ^ 10) * Q - 1200000 * etaMin)) =
      (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * h) + (1 - 6 * u) * (1100000 * (1 - 3 / 10 ^ 10) * Q) -
        (1 - 6 * u) * (1200000 * etaMin) := by ring
  unfold LostProducts.y0
  rw [l2] at y
  linarith

/-- The same for the sum over the tangents. `v i` is the held sample norm of tangent `i`, `X i` the sum of its errors
with the added bounds. -/
lemma factor_tangents (M : ArithModel) {T : ℕ} (hT : T ≤ 1000) (v rho terr : Fin T → Float64Val)
    (rhoe E D X : Fin T → ℝ) (k δ l : ℝ)
    (rn0 : ∀ i, 0 ≤ rhoe i ∧ rhoe i ≤ 1 ∧ NonNegOrInf (rho i) ∧ ((rho i).IsFin → rhoe i ≤ (rho i).val))
    (vn : ∀ i, NonNegOrInf (v i)) (tn : ∀ i, NonNegOrInf (terr i)) (E0 : ∀ i, 0 ≤ E i)
    (terr_low : ∀ i, (terr i).IsFin → 0 ≤ X i ∧ (rho i).IsFin ∧ 16 * (1 - 3 / 10 ^ 10) * X i ^ 2 * rhoe i -
      2 * etaMin ≤ (terr i).val)
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 10 ^ 12) (l0 : 0 ≤ l) (l1 : l ^ 2 ≤ 16 * etaMin) (k2 : 2 ≤ k)
    (root : ∀ i, (terr i).IsFin → (v i).IsFin →
      0 ≤ D i ∧ k * D i ≤ 4 * X i ∧ Real.sqrt (E i) ≤ Real.sqrt (v i).val * (1 + δ) + D i + l)
    (f : (M.add_rn (M.mul_rn (overTangents M fun i => M.mul_rn (v i) (rho i)) (oneMore M))
      (M.mul_rn (lit M 1100000) (overTangents M terr))).IsFin) :
    0 ≤ (M.add_rn (M.mul_rn (overTangents M fun i => M.mul_rn (v i) (rho i)) (oneMore M))
        (M.mul_rn (lit M 1100000) (overTangents M terr))).val ∧
      (∑ i, rhoe i * E i) - LostProducts.p0 ≤
        (M.add_rn (M.mul_rn (overTangents M fun i => M.mul_rn (v i) (rho i)) (oneMore M))
          (M.mul_rn (lit M 1100000) (overTangents M terr))).val := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  obtain ⟨-, big_v, big_n⟩ := lit_nat M (m := 1100000) (by norm_num)
  norm_num only [Nat.cast_ofNat] at big_v big_n
  have pn : ∀ i, NonNegOrInf (M.mul_rn (v i) (rho i)) := fun i => nonNegOrInf_mul_rn M (vn i) (rn0 i).2.2.1
  have Vn := overTangents_near M hT _ pn
  have En := overTangents_near M hT _ tn
  obtain ⟨Vf, Ef, V0, E'0, L0, low⟩ := pair_side M Vn.1 (nonNegOrInf_mul_rn M big_n En.1) f
  set eV := overTangents M fun i => M.mul_rn (v i) (rho i) with heV
  set eE := overTangents M terr with heE
  refine ⟨L0, ?_⟩
  obtain ⟨pf, Vlow⟩ := Vn.2 Vf
  obtain ⟨-, eEf, -, eE0, -, Elow⟩ := mul_low M big_n En.1 Ef
  rw [big_v] at Elow
  obtain ⟨tf, Elow'⟩ := En.2 eEf
  have vf : ∀ i, (v i).IsFin := fun i => (mul_rn_isFin_args M (pf i)).1
  have rf : ∀ i, (rho i).IsFin := fun i => (mul_rn_isFin_args M (pf i)).2
  have v0 : ∀ i, 0 ≤ (v i).val := fun i => (vn i).2 (vf i)
  set P := ∑ i, rhoe i * (v i).val with hP
  set Q := ∑ i, rhoe i * X i ^ 2 with hQ
  set R := ∑ i, rhoe i with hR
  have P0 : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (rn0 i).1 (v0 i)
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (rn0 i).1 (sq_nonneg _)
  have R0 : 0 ≤ R := Finset.sum_nonneg fun i _ => (rn0 i).1
  have T' : (T : ℝ) ≤ 1000 := by exact_mod_cast hT
  have R1 : R ≤ 1000 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => (rn0 i).2.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h.trans T'
  have Teta : (T : ℝ) * etaMin ≤ 1000 * etaMin := mul_le_mul_of_nonneg_right T' eta
  -- `eV`
  have Vsum : (1 - u) * P - 500 * etaMin ≤ ∑ i, (M.mul_rn (v i) (rho i)).val := by
    have h : ∀ i, (1 - u) * (rhoe i * (v i).val) - etaMin / 2 ≤ (M.mul_rn (v i) (rho i)).val := by
      intro i
      obtain ⟨-, -, -, -, -, l⟩ := mul_low M (vn i) (rn0 i).2.2.1 (pf i)
      have a := mul_le_mul_of_nonneg_left ((rn0 i).2.2.2 (rf i)) (v0 i)
      have b := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
      rw [mul_comm (rhoe i)]
      linarith
    have s := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => h i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at s
    linarith
  -- `eE`
  have Tsum : 16 * (1 - 3 / 10 ^ 10) * Q - 2000 * etaMin ≤ ∑ i, (terr i).val := by
    have s := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => (terr_low i (tf i)).2.2
    have e : ∑ i, (16 * (1 - 3 / 10 ^ 10) * X i ^ 2 * rhoe i - 2 * etaMin) =
        16 * (1 - 3 / 10 ^ 10) * Q - (T : ℝ) * (2 * etaMin) := by
      rw [Finset.sum_sub_distrib, hQ, Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at s
    linarith
  have y := CellMath.weighted_young (Finset.univ : Finset (Fin T)) rhoe (fun i => Real.sqrt (E i))
    (fun i => (v i).val) D δ l k (fun i _ => (rn0 i).1) (fun i _ => Real.sqrt_nonneg _) (fun i _ => v0 i)
    (fun i _ => (root i (tf i) (vf i)).1) δ0 δ1 l0 k2 (fun i _ => (root i (tf i) (vf i)).2.2)
  have lhs : ∑ i, rhoe i * Real.sqrt (E i) ^ 2 = ∑ i, rhoe i * E i :=
    Finset.sum_congr rfl fun i _ => by rw [Real.sq_sqrt (E0 i)]
  have kD : ∑ i, rhoe i * (k * D i) ^ 2 ≤ 16 * Q := by
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := (root i (tf i) (vf i))
    have b := pow_le_pow_left₀ (mul_nonneg (le_trans zero_le_two k2) a.1) a.2.1 2
    have c := mul_le_mul_of_nonneg_left b (rn0 i).1
    have d : rhoe i * (4 * X i) ^ 2 = 16 * (rhoe i * X i ^ 2) := by ring
    linarith
  rw [lhs, ← hP, ← hR] at y
  have kD' := mul_le_mul_of_nonneg_left kD (show (0 : ℝ) ≤ 1100000 * (1 - 1 / 10 ^ 9) by norm_num)
  have lR : 2100000 * l ^ 2 * R ≤ 33600000000 * etaMin := by
    have a := mul_le_mul (mul_le_mul_of_nonneg_left l1 (show (0 : ℝ) ≤ 2100000 by norm_num)) R1 R0
      (by positivity)
    linarith
  -- the held numbers
  have eEl : 16 * (1 - 4 / 10 ^ 10) * Q - 2001 * etaMin ≤ eE.val := by
    have a := mul_le_mul_of_nonneg_left Tsum (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
    have b : (1 - 4 / 10 ^ 10 : ℝ) ≤ (1 - 3 / 10 ^ 11) * (1 - 3 / 10 ^ 10) := by norm_num
    have c := mul_le_mul_of_nonneg_right b (show 0 ≤ 16 * Q by positivity)
    have d : (1 - 3 / 10 ^ 11) * (2000 * etaMin) ≤ 2000 * etaMin :=
      mul_le_of_le_one_left (by positivity) (by norm_num)
    have q : (1 - 3 / 10 ^ 11) * (16 * (1 - 3 / 10 ^ 10) * Q - 2000 * etaMin) =
        (1 - 3 / 10 ^ 11) * (1 - 3 / 10 ^ 10) * (16 * Q) - (1 - 3 / 10 ^ 11) * (2000 * etaMin) := by ring
    linarith
  have El : 1100000 * (16 * (1 - 5 / 10 ^ 10) * Q) - 2300000000 * etaMin ≤
      (M.mul_rn (lit M 1100000) eE).val := by
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eEl (show (0 : ℝ) ≤ 1100000 by norm_num))
      one_sub_u_nonneg
    have b : (1 - 5 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 - 4 / 10 ^ 10) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 - 4 / 10 ^ 10 by norm_num)
      exact le_trans (by norm_num) this
    have c := mul_le_mul_of_nonneg_right b (show 0 ≤ 1100000 * (16 * Q) by positivity)
    have d : (1 - u) * (1100000 * (2001 * etaMin)) ≤ 1100000 * (2001 * etaMin) :=
      mul_le_of_le_one_left (by positivity) one_sub_u_le_one
    have q : (1 - u) * (1100000 * (16 * (1 - 4 / 10 ^ 10) * Q - 2001 * etaMin)) =
        (1 - u) * (1 - 4 / 10 ^ 10) * (1100000 * (16 * Q)) - (1 - u) * (1100000 * (2001 * etaMin)) := by ring
    linarith
  have Vl : (1 - 4 / 10 ^ 11) * P - 500 * etaMin ≤ eV.val := by
    have a := mul_le_mul_of_nonneg_left Vsum (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
    have b : (1 - 4 / 10 ^ 11 : ℝ) ≤ (1 - 3 / 10 ^ 11) * (1 - u) := by
      have := mul_le_mul_of_nonneg_left (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
      exact le_trans (by norm_num) this
    have c := mul_le_mul_of_nonneg_right b P0
    have d : (1 - 3 / 10 ^ 11) * (500 * etaMin) ≤ 500 * etaMin :=
      mul_le_of_le_one_left (by positivity) (by norm_num)
    have q : (1 - 3 / 10 ^ 11) * ((1 - u) * P - 500 * etaMin) =
        (1 - 3 / 10 ^ 11) * (1 - u) * P - (1 - 3 / 10 ^ 11) * (500 * etaMin) := by ring
    linarith
  have c1 : (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * P ≤
      (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * ((1 - 4 / 10 ^ 11) * P)) := by
    have k0 : (1 - 1 / 10 ^ 9 : ℝ) ≤ (1 - 6 * u) * (1 - 4 / 10 ^ 11) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 6 * (1 / 10 ^ 15) ≤ 1 - 6 * u by linarith)
        (show (0 : ℝ) ≤ 1 - 4 / 10 ^ 11 by norm_num)
      exact le_trans (by norm_num) this
    have := mul_le_mul_of_nonneg_right k0 (show 0 ≤ (1 + 1 / 10 ^ 6) * P by positivity)
    linarith
  have c2 : 1100000 * (1 - 1 / 10 ^ 9) * (16 * Q) ≤
      (1 - 6 * u) * (1100000 * (16 * (1 - 5 / 10 ^ 10) * Q)) := by
    have k0 : (1 - 1 / 10 ^ 9 : ℝ) ≤ (1 - 6 * u) * (1 - 5 / 10 ^ 10) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 6 * (1 / 10 ^ 15) ≤ 1 - 6 * u by linarith)
        (show (0 : ℝ) ≤ 1 - 5 / 10 ^ 10 by norm_num)
      exact le_trans (by norm_num) this
    have := mul_le_mul_of_nonneg_right k0 (show 0 ≤ 1100000 * (16 * Q) by positivity)
    linarith
  have c3 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left Vl (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 6 by norm_num)) El)
    (show (0 : ℝ) ≤ 1 - 6 * u by linarith)
  have c4 : (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * (500 * etaMin) + 2300000000 * etaMin) ≤ 2400000000 * etaMin := by
    have a : (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * (500 * etaMin) + 2300000000 * etaMin) ≤
        (1 + 1 / 10 ^ 6) * (500 * etaMin) + 2300000000 * etaMin :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have q : (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * ((1 - 4 / 10 ^ 11) * P - 500 * etaMin) +
      (1100000 * (16 * (1 - 5 / 10 ^ 10) * Q) - 2300000000 * etaMin)) =
      (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * ((1 - 4 / 10 ^ 11) * P)) +
      (1 - 6 * u) * (1100000 * (16 * (1 - 5 / 10 ^ 10) * Q)) -
      (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * (500 * etaMin) + 2300000000 * etaMin) := by ring
  unfold LostProducts.p0
  linarith

/-- The entry of `terr`: `(4 s)^2 rho` with `s` the sum of the errors with the added bounds. -/
lemma tangentError_low (M : ArithModel) {e A : Fin 16 → Float64Val} {rho terr : Float64Val} {rhoe : ℝ}
    (en : ∀ k, NonNegOrInf (e k)) (An : ∀ k, NonNegOrInf (A k)) (r0 : 0 ≤ rhoe) (r1 : rhoe ≤ 1)
    (rn0 : NonNegOrInf rho) (rl : rho.IsFin → rhoe ≤ rho.val) (h : terr ∈ tangentError M e A rho) :
    NonNegOrInf terr ∧ (terr.IsFin → rho.IsFin ∧ (∀ k, (e k).IsFin ∧ (A k).IsFin) ∧
      16 * (1 - 3 / 10 ^ 10) * (∑ k, ((e k).val + 30 * u * (A k).val)) ^ 2 * rhoe - 2 * etaMin ≤ terr.val) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  unfold tangentError at h
  obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 h
  have et := Prog.mem_pure.1 h
  have er := errors_low M (le_refl 16) (κ := 30) (by norm_num) le_rfl en An hs
  obtain ⟨-, four_v, four_n⟩ := lit_nat M (m := 4) (by norm_num)
  norm_num only [Nat.cast_ofNat] at four_v four_n
  set ff := M.mul_rn (M.mul_rn (lit M 4) s) (M.mul_rn (lit M 4) s) with hff
  have ffn : NonNegOrInf ff := sq_nn M _
  have tn : NonNegOrInf terr := by rw [et]; exact nonNegOrInf_mul_rn M ffn rn0
  refine ⟨tn, fun f => ?_⟩
  rw [et] at f
  obtain ⟨ffin, rf, ff0, rho0, -, low⟩ := mul_low M ffn rn0 f
  rw [← et] at low
  have four : (lit M 4).IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M ffin).1).1
  have sfin : s.IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M ffin).1).2
  obtain ⟨eAf, slow⟩ := er.2 sfin
  refine ⟨rf, eAf, ?_⟩
  set X := ∑ k, ((e k).val + 30 * u * (A k).val) with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun k _ =>
    add_nonneg ((en k).2 (eAf k).1) (mul_nonneg (by positivity) ((An k).2 (eAf k).2))
  have sq := square_low M (κ := 4) (t := X) er.1 four four_v (by norm_num) le_rfl X0 (fun _ => slow) ffin
  rw [← hff] at sq
  have a := mul_le_mul sq (rl rf) r0 ff0
  have q : ((1 - 2 / 10 ^ 10) * (4 * X) ^ 2 - etaMin) * rhoe =
      (1 - 2 / 10 ^ 10) * (16 * X ^ 2 * rhoe) - etaMin * rhoe := by ring
  have b : etaMin * rhoe ≤ etaMin := mul_le_of_le_one_right eta r1
  have c := mul_le_mul_of_nonneg_left (show (1 - 2 / 10 ^ 10) * (16 * X ^ 2 * rhoe) - etaMin ≤ ff.val * rho.val by
    linarith) one_sub_u_nonneg
  have d : (1 - 3 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 - 2 / 10 ^ 10) := by
    have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
      (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 10 by norm_num)
    exact le_trans (by norm_num) this
  have e' := mul_le_mul_of_nonneg_right d (show 0 ≤ 16 * X ^ 2 * rhoe by positivity)
  have g : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left eta one_sub_u_le_one
  have q2 : (1 - u) * ((1 - 2 / 10 ^ 10) * (16 * X ^ 2 * rhoe) - etaMin) =
      (1 - u) * (1 - 2 / 10 ^ 10) * (16 * X ^ 2 * rhoe) - (1 - u) * etaMin := by ring
  have q3 : 16 * (1 - 3 / 10 ^ 10) * X ^ 2 * rhoe = (1 - 3 / 10 ^ 10) * (16 * X ^ 2 * rhoe) := by ring
  linarith

/-- The exact values are not below 0. -/
lemma exactOf_nonneg (c : Fin 2) (w : Fin 16 → ℝ) (x : ℝ) {q : ℝ} (q0 : 0 ≤ q) : 0 ≤ exactOf c w x q := by
  unfold exactOf
  fin_cases c
  · change 0 ≤ square_norm_exact w q
    unfold square_norm_exact
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg q0 (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
  · change 0 ≤ gradient_square_exact w x q
    unfold gradient_square_exact
    positivity

end cell_bounds

end adjoint.adjoint_defect
