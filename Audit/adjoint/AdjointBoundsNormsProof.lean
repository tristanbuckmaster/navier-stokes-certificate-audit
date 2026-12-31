import Audit.adjoint.AdjointBoundsNormsParts

/-!
# `adjoint/adjoint_defect.py`: `dual_norm_bounds`, the theorem

Page: `adjoint_defect.md`, section `dual_norm_bounds`, conclusions 1 and 2.
The statement is `dual_norm_bounds.Contract` in `AdjointBoundsNorms.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect.dnb

open adjoint.adjoint_defect
open scoped Classical

attribute [local irreducible] pw bg

/-! ### The sums over parts and cells -/

/-- The sums of `evaluate` over the cells and then over the 16 parts (line 669). -/
lemma parts_total (M : ArithModel) {k : ℕ} (n : Fin 16 → ℕ)
    {S1 : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → Float64Val}
    (nn : ∀ p c j col, NonNegOrInf (S1 p c j col))
    (cells : ∑ p, n p ≤ 10 ^ 5) (j : Fin k) (col : Fin 10) :
    NonNegOrInf (dual_norm_bounds.total M (partSums M n S1) j col) ∧
    ((dual_norm_bounds.total M (partSums M n S1) j col).IsFin → (∀ p c, (S1 p c j col).IsFin) ∧
      pw 100016 * ∑ p, ∑ c, (S1 p c j col).val ≤ (dual_norm_bounds.total M (partSums M n S1) j col).val) := by
  have c0 := one_sub_u_nonneg
  set P : Fin 16 → Float64Val :=
    fun p => evaluate M (List.ofFn fun c => fun x : Fin k × Fin 10 => S1 p c x.1 x.2) (j, col) with hP
  have pf : ∀ p, NonNegOrInf (P p) ∧ ((P p).IsFin → (∀ c, (S1 p c j col).IsFin) ∧
      (1 - u) ^ n p * ∑ c, (S1 p c j col).val ≤ (P p).val) := by
    intro p
    have h := evaluate.contract M (Fin k × Fin 10) (List.ofFn fun c => fun x : Fin k × Fin 10 => S1 p c x.1 x.2)
      (fun s hs i => by
        obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hs
        exact nn p c i.1 i.2) (j, col)
    refine ⟨h.1, fun f => ?_⟩
    obtain ⟨a, b⟩ := h.2 f
    refine ⟨fun c => a _ (List.mem_ofFn.2 ⟨c, rfl⟩), ?_⟩
    rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at b
    exact b
  have tot : dual_norm_bounds.total M (partSums M n S1) j col =
      (List.ofFn P).foldl (fun t s => M.add_rn t s) float64Zero := by
    unfold dual_norm_bounds.total partSums
    rw [List.ofFn_eq_map, List.ofFn_eq_map (f := P), List.foldl_map, List.foldl_map] <;> rfl
  have tf := sum_facts M (List.ofFn P) (fun s => s) fun s hs => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hs; exact (pf p).1
  rw [← tot] at tf
  refine ⟨tf.1, fun sfin => ?_⟩
  obtain ⟨parts, sumlow⟩ := tf.2 sfin
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at sumlow
  have Pfin : ∀ p, (P p).IsFin := fun p => parts _ (List.mem_ofFn.2 ⟨p, rfl⟩)
  refine ⟨fun p c => ((pf p).2 (Pfin p)).1 c, ?_⟩
  have S10 : ∀ p c, 0 ≤ (S1 p c j col).val := fun p c => val_nonneg (nn p c j col)
  have np : ∀ p, n p ≤ 10 ^ 5 := fun p =>
    (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans cells
  have h1 : ∀ p, pw 100000 * ∑ c, (S1 p c j col).val ≤ (P p).val := fun p =>
    le_trans (mul_le_mul_of_nonneg_right (pw_le_pow ((np p).trans (by norm_num)))
      (Finset.sum_nonneg fun c _ => S10 p c)) ((pf p).2 (Pfin p)).2
  have h2 : pw 100000 * ∑ p, ∑ c, (S1 p c j col).val ≤ ∑ p, (P p).val := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ => h1 p
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg c0 16)
  have e : pw 100016 = (1 - u) ^ 16 * pw 100000 := by rw [← pw_eq 16, ← pw_add]
  rw [e, mul_assoc]
  exact h3.trans sumlow

/-- Minkowski over the cells: from "E ≲ S" in each cell to the sum over at most `10^5` cells. -/
lemma minkowski {I : Type} [Fintype I] (E S : I → ℝ) (S0 : ∀ i, 0 ≤ S i) (E0 : ∀ i, 0 ≤ E i)
    (h : ∀ i, Real.sqrt (E i) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S i) + 1 / 10 ^ 38)
    (card : (Fintype.card I : ℝ) ≤ 10 ^ 5) :
    Real.sqrt (4 * Real.pi * ∑ i, E i) ≤
      Real.sqrt (4 * Real.pi * (1 + 1 / 10 ^ 9) * ∑ i, S i) + 11211 / 10 * (1 / 10 ^ 38) := by
  set lam : ℝ := 1 / 10 ^ 38 with hlam
  set a : ℝ := 1 + 1 / 10 ^ 9 with ha
  have a0 : 0 ≤ a := by rw [ha]; norm_num
  have l0 : 0 ≤ lam := by rw [hlam]; norm_num
  have T0 : 0 ≤ ∑ i, S i := Finset.sum_nonneg fun i _ => S0 i
  set x : I → ℝ := fun i => Real.sqrt (a * S i) with hx
  have one : ∀ i : I, E i ≤ x i ^ 2 + 2 * lam * x i + lam ^ 2 := by
    intro i
    have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
    rw [Real.sq_sqrt (E0 i)] at h'
    exact h'.trans_eq (by simp only [hx]; ring)
  have sq : ∑ i, x i ^ 2 = a * ∑ i, S i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg a0 (S0 i))
  have cs : ∑ i, x i ≤ Real.sqrt (Fintype.card I) * Real.sqrt (a * ∑ i, S i) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    rw [sq, Finset.card_univ] at h
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le h
  have total : ∑ i, E i ≤ (Real.sqrt (a * ∑ i, S i) + Real.sqrt (Fintype.card I) * lam) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => one i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sq, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left cs (mul_nonneg zero_le_two l0)
    have e1 := Real.sq_sqrt (mul_nonneg a0 T0)
    have e2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    have e : (Real.sqrt (a * ∑ i, S i) + Real.sqrt (Fintype.card I) * lam) ^ 2 =
        Real.sqrt (a * ∑ i, S i) ^ 2 +
          2 * lam * (Real.sqrt (Fintype.card I) * Real.sqrt (a * ∑ i, S i)) +
          Real.sqrt (Fintype.card I) ^ 2 * lam ^ 2 := by ring
    rw [e, e1, e2]
    linarith only [h1]
  have pi0 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have h1 : Real.sqrt (4 * Real.pi * ∑ i, E i) ≤
      Real.sqrt (4 * Real.pi) * (Real.sqrt (a * ∑ i, S i) + Real.sqrt (Fintype.card I) * lam) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left total pi0)).trans_eq ?_
    rw [Real.sqrt_mul pi0, Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) l0))]
  have h2 : Real.sqrt (4 * Real.pi) * Real.sqrt (a * ∑ i, S i) = Real.sqrt (4 * Real.pi * a * ∑ i, S i) := by
    rw [← Real.sqrt_mul pi0, ← mul_assoc]
  have h3 : Real.sqrt (4 * Real.pi) * Real.sqrt (Fintype.card I) ≤ 11211 / 10 := by
    rw [← Real.sqrt_mul pi0, Real.sqrt_le_left (by norm_num)]
    have p := Real.pi_lt_d4
    have h := mul_le_mul (mul_le_mul_of_nonneg_left p.le (show (0 : ℝ) ≤ 4 by norm_num)) card
      (Nat.cast_nonneg _) (by norm_num)
    exact h.trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 l0
  have e : Real.sqrt (4 * Real.pi) * (Real.sqrt (a * ∑ i, S i) + Real.sqrt (Fintype.card I) * lam) =
      Real.sqrt (4 * Real.pi) * Real.sqrt (a * ∑ i, S i) +
        Real.sqrt (4 * Real.pi) * Real.sqrt (Fintype.card I) * lam := by ring
  exact h1.trans (e.le.trans (add_le_add h2.le h4))

/-- One norm `N`: between 0 and `2^512`, and large enough (conclusion 1). -/
lemma norm_sum (M : ArithModel) {k : ℕ} (n : Fin 16 → ℕ)
    {S1 : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → Float64Val}
    {E : (p : Fin 16) → Fin (n p) → Fin k → Fin 10 → ℝ} (E0 : ∀ p c j col, 0 ≤ E p c j col)
    (cell : ∀ p c j col, NonNegOrInf (S1 p c j col) ∧ ((S1 p c j col).IsFin →
      Real.sqrt (E p c j col) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (S1 p c j col).val) + 1 / 10 ^ 38))
    (cells : ∑ p, n p ≤ 10 ^ 5) (j : Fin k) (col : Fin 10)
    (fin : (dual_norm_bounds.norm M (dual_norm_bounds.total M (partSums M n S1) j col)).IsFin) :
    0 ≤ (dual_norm_bounds.norm M (dual_norm_bounds.total M (partSums M n S1) j col)).val ∧
    (dual_norm_bounds.norm M (dual_norm_bounds.total M (partSums M n S1) j col)).val ≤ bg 512 ∧
    exactNorm n E j col ≤
      (dual_norm_bounds.norm M (dual_norm_bounds.total M (partSums M n S1) j col)).val + 12 / 10 ^ 36 := by
  have tp := parts_total M n (fun p c j col => (cell p c j col).1) cells j col
  obtain ⟨sfin, n0, n1, low⟩ := norm_facts M tp.1 fin
  obtain ⟨S1fin, TS⟩ := tp.2 sfin
  have S10 : ∀ p c, 0 ≤ (S1 p c j col).val := fun p c => val_nonneg (cell p c j col).1
  have T0 : 0 ≤ ∑ p, ∑ c, (S1 p c j col).val :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun c _ => S10 p c
  have key := low _ T0 TS
  refine ⟨n0, n1, ?_⟩
  have card : (Fintype.card (Σ p : Fin 16, Fin (n p)) : ℝ) ≤ 10 ^ 5 := by
    have : Fintype.card (Σ p : Fin 16, Fin (n p)) ≤ 10 ^ 5 := by
      rw [Fintype.card_sigma]; simpa using cells
    exact_mod_cast this
  have mk : Real.sqrt (4 * Real.pi * ∑ i : (Σ p : Fin 16, Fin (n p)), E i.1 i.2 j col) ≤
      Real.sqrt (4 * Real.pi * (1 + 1 / 10 ^ 9) * ∑ i : (Σ p : Fin 16, Fin (n p)), (S1 i.1 i.2 j col).val)
        + 11211 / 10 * (1 / 10 ^ 38) :=
    minkowski (I := Σ p : Fin 16, Fin (n p)) (fun i => E i.1 i.2 j col)
      (fun i => (S1 i.1 i.2 j col).val) (fun i => S10 i.1 i.2) (fun i => E0 _ _ _ _)
      (fun i => (cell i.1 i.2 j col).2 (S1fin i.1 i.2)) card
  have eT : (∑ i : (Σ p : Fin 16, Fin (n p)), (S1 i.1 i.2 j col).val) = ∑ p, ∑ c, (S1 p c j col).val :=
    Fintype.sum_sigma _
  have eE : (∑ i : (Σ p : Fin 16, Fin (n p)), E i.1 i.2 j col) = ∑ p, ∑ c, E p c j col := Fintype.sum_sigma _
  rw [eT, eE] at mk
  have h5 : (11211 : ℝ) / 10 * (1 / 10 ^ 38) + 2 / 10 ^ 100 ≤ 12 / 10 ^ 36 := by norm_num
  unfold exactNorm
  linarith only [mk, key, h5]

/-! ### `box`, line 683 -/

/-- The product `spread * (N_V + grad)`. -/
lemma prod1 {rs x sp A : ℝ} (rs0 : 0 ≤ rs) (x0 : 0 ≤ x) (A0 : 0 ≤ A) (A514 : A ≤ bg 514)
    (splow : (1 - 1200 * u) * rs - etaMin / 2 ≤ sp) (lA : (1 - u) * x ≤ A) :
    (1 - 1210 * u) * (rs * x) - 1 / 10 ^ 140 ≤ sp * A := by
  have un := u_nonneg
  have eta := etaMin_nonneg
  have k1 : (0 : ℝ) ≤ 1 - 1200 * u := by
    have := mul_le_mul_of_nonneg_left u_le (show (0 : ℝ) ≤ 1200 by norm_num)
    linarith only [this, show (1200 : ℝ) * (1 / 10 ^ 15) ≤ 1 by norm_num]
  have h1 := mul_le_mul_of_nonneg_right splow A0
  have h2 : etaMin / 2 * A ≤ 1 / 10 ^ 150 := by
    have h3 := mul_le_mul_of_nonneg_left A514 (div_nonneg eta zero_le_two)
    have p := pow_eta (e := 514) (by norm_num)
    have : 0 ≤ bg 514 * etaMin := mul_nonneg (bg_nonneg _) eta
    linarith only [h3, p, this]
  have h4 := mul_le_mul_of_nonneg_left lA (mul_nonneg k1 rs0)
  have h5 : (1 - 1210 * u) * (rs * x) ≤ (1 - 1200 * u) * rs * ((1 - u) * x) := by
    have e : (1 - 1200 * u) * rs * ((1 - u) * x) = (1 - 1200 * u) * (1 - u) * (rs * x) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg rs0 x0)
    nlinarith only [un, mul_nonneg un un]
  have e : ((1 - 1200 * u) * rs - etaMin / 2) * A = (1 - 1200 * u) * rs * A - etaMin / 2 * A := by ring
  have h6 : (1 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 140 := by norm_num
  linarith only [h1, h4, h5, e, h2, h6]

/-- The product `shift * N_Gamma`. -/
lemma prod2 {Z x5 sh : ℝ} (Z0 : 0 ≤ Z) (p5 : 0 ≤ x5) (q5 : x5 ≤ bg 512)
    (shlow : (1 - 5 * u) * (Z / 2) - 600 * etaMin ≤ sh) :
    (1 - 5 * u) * (Z / 2 * x5) - 1 / 10 ^ 140 ≤ sh * x5 := by
  have eta := etaMin_nonneg
  have h1 := mul_le_mul_of_nonneg_right shlow p5
  have h2 : 600 * etaMin * x5 ≤ 1 / 10 ^ 150 := by
    have h3 := mul_le_mul_of_nonneg_left q5 (show 0 ≤ 600 * etaMin by linarith only [eta])
    have p := pow_eta (e := 522) (by norm_num)
    have e : bg 522 = bg 512 * 1024 := by rw [show 522 = 512 + 10 by norm_num, bg_add, bg_ten]
    have b0 : 0 ≤ bg 512 * etaMin := mul_nonneg (bg_nonneg _) eta
    have e' : bg 522 * etaMin = 1024 * (bg 512 * etaMin) := by rw [e]; ring
    have e'' : 600 * etaMin * bg 512 = 600 * (bg 512 * etaMin) := by ring
    linarith only [h3, p, e', e'', b0]
  have e : ((1 - 5 * u) * (Z / 2) - 600 * etaMin) * x5 = (1 - 5 * u) * (Z / 2 * x5) - 600 * etaMin * x5 := by
    ring
  have h6 : (1 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 140 := by norm_num
  linarith only [h1, h2, e, h6]

/-- The numerator of line 683. -/
lemma num_low (M : ArithModel) {spread shift A n5 : Float64Val} {P Q : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q)
    (sp0 : 0 ≤ spread.val) (A0 : 0 ≤ A.val) (sh0 : 0 ≤ shift.val) (p5 : 0 ≤ n5.val)
    (h1' : (1 - 1210 * u) * P - 1 / 10 ^ 140 ≤ spread.val * A.val)
    (h2' : (1 - 5 * u) * Q - 1 / 10 ^ 140 ≤ shift.val * n5.val)
    (numf : (M.add_rn (M.mul_rn spread A) (M.mul_rn shift n5)).IsFin) :
    0 ≤ (M.add_rn (M.mul_rn spread A) (M.mul_rn shift n5)).val ∧
    (1 - 1215 * u) * (P + Q) - 4 / 10 ^ 140 ≤ (M.add_rn (M.mul_rn spread A) (M.mul_rn shift n5)).val := by
  have un := u_nonneg
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  obtain ⟨P1f, P2f⟩ := add_rn_isFin_args M numf
  have v1 : (M.mul_rn spread A).val = M.rn (spread.val * A.val) := mul_rn_val M P1f
  have v2 : (M.mul_rn shift n5).val = M.rn (shift.val * n5.val) := mul_rn_val M P2f
  have l1 := rn_ge M (mul_nonneg sp0 A0)
  have l2 := rn_ge M (mul_nonneg sh0 p5)
  rw [← v1] at l1
  rw [← v2] at l2
  have P10 : 0 ≤ (M.mul_rn spread A).val := v1 ▸ rn_nonneg M (mul_nonneg sp0 A0)
  have P20 : 0 ≤ (M.mul_rn shift n5).val := v2 ▸ rn_nonneg M (mul_nonneg sh0 p5)
  have lnum := one_sub_mul_le_add_rn M numf (add_nonneg P10 P20)
  refine ⟨le_trans (mul_nonneg c0 (add_nonneg P10 P20)) lnum, ?_⟩
  generalize (M.mul_rn spread A).val = P1 at l1 P10 lnum
  generalize (M.mul_rn shift n5).val = P2 at l2 P20 lnum
  generalize (M.add_rn (M.mul_rn spread A) (M.mul_rn shift n5)).val = num at lnum ⊢
  generalize spread.val * A.val = sA at l1 h1'
  generalize shift.val * n5.val = sB at l2 h2'
  have h1 : (1 - 1211 * u) * P - (1 / 10 ^ 140 + etaMin / 2) ≤ P1 := by
    have h2 := mul_le_mul_of_nonneg_left h1' c0
    have h3 : (1 - 1211 * u) * P ≤ (1 - u) * ((1 - 1210 * u) * P) := by
      rw [← mul_assoc (1 - u)]
      refine mul_le_mul_of_nonneg_right ?_ P0
      nlinarith only [un, mul_nonneg un un]
    have h4 : (1 - u) * (1 / 10 ^ 140) ≤ 1 / 10 ^ 140 := mul_le_of_le_one_left (by norm_num) c1
    have e : (1 - u) * ((1 - 1210 * u) * P - 1 / 10 ^ 140) =
        (1 - u) * ((1 - 1210 * u) * P) - (1 - u) * (1 / 10 ^ 140) := by ring
    linarith only [h2, h3, h4, e, l1]
  have h5 : (1 - 1211 * u) * Q - (1 / 10 ^ 140 + etaMin / 2) ≤ P2 := by
    have h2 := mul_le_mul_of_nonneg_left h2' c0
    have h3 : (1 - 1211 * u) * Q ≤ (1 - u) * ((1 - 5 * u) * Q) := by
      rw [← mul_assoc (1 - u)]
      refine mul_le_mul_of_nonneg_right ?_ Q0
      nlinarith only [un, mul_nonneg un un]
    have h4 : (1 - u) * (1 / 10 ^ 140) ≤ 1 / 10 ^ 140 := mul_le_of_le_one_left (by norm_num) c1
    have e : (1 - u) * ((1 - 5 * u) * Q - 1 / 10 ^ 140) =
        (1 - u) * ((1 - 5 * u) * Q) - (1 - u) * (1 / 10 ^ 140) := by ring
    linarith only [h2, h3, h4, e, l2]
  have h6 : (1 - 1211 * u) * (P + Q) - (2 / 10 ^ 140 + etaMin) ≤ P1 + P2 := by
    have e : (1 - 1211 * u) * (P + Q) = (1 - 1211 * u) * P + (1 - 1211 * u) * Q := by ring
    have two : (2 : ℝ) / 10 ^ 140 = 1 / 10 ^ 140 + 1 / 10 ^ 140 := by ring
    linarith only [h1, h5, e, two]
  have h7 := mul_le_mul_of_nonneg_left h6 c0
  have h8 : (1 - 1215 * u) * (P + Q) ≤ (1 - u) * ((1 - 1211 * u) * (P + Q)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg P0 Q0)
    nlinarith only [un, mul_nonneg un un]
  have h9 : (1 - u) * (2 / 10 ^ 140 + etaMin) ≤ 2 / 10 ^ 140 + etaMin :=
    mul_le_of_le_one_left (add_nonneg (by norm_num) eta) c1
  have e : (1 - u) * ((1 - 1211 * u) * (P + Q) - (2 / 10 ^ 140 + etaMin)) =
      (1 - u) * ((1 - 1211 * u) * (P + Q)) - (1 - u) * (2 / 10 ^ 140 + etaMin) := by ring
  have h10 : etaMin ≤ 2 / 10 ^ 140 := by
    have : (1 : ℝ) / 10 ^ 200 ≤ 2 / 10 ^ 140 := by norm_num
    linarith only [eta_tiny, this]
  have four : (4 : ℝ) / 10 ^ 140 = 2 / 10 ^ 140 + 2 / 10 ^ 140 := by ring
  linarith only [h7, h8, h9, e, h10, four, lnum]

/-- The quotient of line 683 by `sqrt(w0)`. -/
lemma quot_box (M : ArithModel) {w num : Float64Val} {w0 X : ℝ} (hw : w0 = 39 / 50) (wf : w.IsFin)
    (whigh : w.val ≤ (1 + u) * w0) (whalf : 1 / 2 ≤ w.val) (wone : w.val ≤ 1) (X0 : 0 ≤ X) (num0 : 0 ≤ num.val)
    (numlow : (1 - 1215 * u) * X - 4 / 10 ^ 140 ≤ num.val) (boxf : (M.div_rn num (M.sqrt_rn w)).IsFin) :
    0 ≤ (M.div_rn num (M.sqrt_rn w)).val ∧
    (1 - 1300 * u) * (X / Real.sqrt w0) - 1 / 10 ^ 100 ≤ (M.div_rn num (M.sqrt_rn w)).val := by
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have numf : num.IsFin := div_rn_isFin_left M boxf
  have w00 : 0 ≤ w0 := by rw [hw]; norm_num
  have w0w : 0 ≤ w.val := le_trans (by norm_num) whalf
  have q88 : 88 / 100 ≤ Real.sqrt w0 := by
    rw [hw]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have swf : (M.sqrt_rn w).IsFin := by
    rw [sqrt_rn_finite M wf w0w, roundRNVal_isFin_iff, abs_of_nonneg (rn_nonneg M (Real.sqrt_nonneg _))]
    refine le_trans (rn_le_of_le M isFloat64Unbounded_one ?_) one_le_omegaMax
    rw [Real.sqrt_le_one]; exact wone
  have swv : (M.sqrt_rn w).val = M.rn (Real.sqrt w.val) := sqrt_rn_val M swf
  have rootn : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt w.val :=
    small_normal (le_trans (by norm_num : (1 : ℝ) / 10 ^ 200 ≤ 1 / 2)
      (Real.le_sqrt_of_sq_le (le_trans (by norm_num) whalf)))
  have swlow := rn_ge_of_normal M rootn
  have swhigh := rn_le_of_normal M rootn
  rw [← swv] at swlow swhigh
  have swpos : 0 < (M.sqrt_rn w).val := lt_of_lt_of_le (mul_pos one_sub_u_pos
    (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) whalf))) swlow
  have rootq : Real.sqrt w.val ≤ (1 + u) * Real.sqrt w0 := by
    rw [Real.sqrt_le_left (mul_nonneg (by linarith only [un]) (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt w00]
    refine whigh.trans (mul_le_mul_of_nonneg_right ?_ w00)
    nlinarith only [un, mul_nonneg un un]
  have boxv : (M.div_rn num (M.sqrt_rn w)).val = M.rn (num.val / (M.sqrt_rn w).val) :=
    div_rn_val M numf swf boxf
  generalize (M.sqrt_rn w).val = sw at swhigh swpos boxv
  generalize Real.sqrt w.val = rw' at swhigh rootq
  generalize Real.sqrt w0 = q at q88 rootq ⊢
  have qpos : 0 < q := lt_of_lt_of_le (by norm_num) q88
  have box0 : 0 ≤ (M.div_rn num (M.sqrt_rn w)).val := boxv ▸ rn_nonneg M (div_nonneg num0 swpos.le)
  refine ⟨box0, ?_⟩
  have lbox := rn_ge M (div_nonneg num0 swpos.le)
  rw [← boxv] at lbox
  generalize (M.div_rn num (M.sqrt_rn w)).val = box at lbox ⊢
  generalize num.val = nv at num0 numlow lbox
  have Y0 : 0 ≤ X / q := div_nonneg X0 qpos.le
  have quot : (1 - 3 * u) * (nv / q) ≤ nv / sw := by
    rw [← mul_div_assoc, div_le_div_iff₀ qpos swpos]
    have h1 : sw ≤ (1 + u) * ((1 + u) * q) :=
      swhigh.trans (mul_le_mul_of_nonneg_left rootq (by linarith only [un]))
    have h2 : (1 - 3 * u) * ((1 + u) * ((1 + u) * q)) ≤ q := by
      have : (1 - 3 * u) * ((1 + u) * (1 + u)) ≤ 1 := by
        nlinarith only [un, mul_nonneg un un, mul_nonneg (mul_nonneg un un) un]
      have h := mul_le_of_le_one_left qpos.le this
      have e : (1 - 3 * u) * ((1 + u) * ((1 + u) * q)) = (1 - 3 * u) * ((1 + u) * (1 + u)) * q := by ring
      linarith only [h, e]
    have h3 : (1 - 3 * u) * sw ≤ q :=
      (mul_le_mul_of_nonneg_left h1 (by linarith only [uu])).trans h2
    have := mul_le_mul_of_nonneg_left h3 num0
    have e : (1 - 3 * u) * nv * sw = nv * ((1 - 3 * u) * sw) := by ring
    linarith only [this, e]
  have h4 := mul_le_mul_of_nonneg_left quot c0
  have h5 : ((1 - 1215 * u) * X - 4 / 10 ^ 140) / q ≤ nv / q := div_le_div_of_nonneg_right numlow qpos.le
  have h6 : 4 / 10 ^ 140 / q ≤ 5 / 10 ^ 140 := by
    rw [div_le_iff₀ qpos]
    have := mul_le_mul_of_nonneg_left q88 (show (0 : ℝ) ≤ 5 / 10 ^ 140 by norm_num)
    have h : (4 : ℝ) / 10 ^ 140 ≤ 5 / 10 ^ 140 * (88 / 100) := by norm_num
    linarith only [this, h]
  have h7 : (1 - 1215 * u) * (X / q) - 5 / 10 ^ 140 ≤ nv / q := by
    have e : ((1 - 1215 * u) * X - 4 / 10 ^ 140) / q = (1 - 1215 * u) * (X / q) - 4 / 10 ^ 140 / q := by ring
    linarith only [e, h5, h6]
  have k3 : (0 : ℝ) ≤ 1 - 3 * u := by linarith only [uu]
  have k2 : (0 : ℝ) ≤ (1 - u) * (1 - 3 * u) := mul_nonneg c0 k3
  have h8 := mul_le_mul_of_nonneg_left h7 k2
  have h9 : (1 - 1300 * u) * (X / q) ≤ (1 - u) * (1 - 3 * u) * ((1 - 1215 * u) * (X / q)) := by
    rw [← mul_assoc ((1 - u) * (1 - 3 * u))]
    refine mul_le_mul_of_nonneg_right ?_ Y0
    have k4 : (0 : ℝ) ≤ 1 - 1215 * u := by
      have := mul_le_mul_of_nonneg_left u_le (show (0 : ℝ) ≤ 1215 by norm_num)
      linarith only [this, show (1215 : ℝ) * (1 / 10 ^ 15) ≤ 1 by norm_num]
    nlinarith only [un, mul_nonneg un un, mul_nonneg (mul_nonneg un un) k4]
  have h10 : (1 - u) * (1 - 3 * u) * (5 / 10 ^ 140) ≤ 5 / 10 ^ 140 := by
    refine mul_le_of_le_one_left (by norm_num) ?_
    exact (mul_le_of_le_one_left k3 c1).trans (by linarith only [un])
  have h11 : 5 / 10 ^ 140 + etaMin / 2 ≤ (1 : ℝ) / 10 ^ 100 := by
    have : 5 / 10 ^ 140 + 1 / 10 ^ 200 ≤ (1 : ℝ) / 10 ^ 100 := by norm_num
    linarith only [eta_tiny, this, etaMin_nonneg]
  have e : (1 - u) * ((1 - 3 * u) * (nv / q)) = (1 - u) * (1 - 3 * u) * (nv / q) := by ring
  have e' : (1 - u) * (1 - 3 * u) * ((1 - 1215 * u) * (X / q) - 5 / 10 ^ 140) =
      (1 - u) * (1 - 3 * u) * ((1 - 1215 * u) * (X / q)) - (1 - u) * (1 - 3 * u) * (5 / 10 ^ 140) := by ring
  linarith only [lbox, h4, h8, h9, h10, h11, e, e']

/-! ### `delta`, lines 677 and 684 -/

/-- The sum of the two terms times `UP`. -/
lemma delta_low (M : ArithModel) {base box : Float64Val} {K Y : ℝ} (K0 : 0 ≤ K) (Y0 : 0 ≤ Y)
    (base0 : 0 ≤ base.val) (baselow : K - 1 / 10 ^ 60 ≤ base.val) (box0 : 0 ≤ box.val)
    (boxlow : (1 - 1300 * u) * Y - 1 / 10 ^ 100 ≤ box.val)
    (dfin : (M.mul_rn (M.add_rn base box) (prepare.UP M)).IsFin) :
    (1 + 8 * u) * (K + Y) - 1 / 10 ^ 50 ≤ (M.mul_rn (M.add_rn base box) (prepare.UP M)).val := by
  have un := u_nonneg
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  obtain ⟨sumf, -⟩ := mul_rn_isFin_args M dfin
  obtain ⟨-, ulow, uhigh⟩ := up_facts M
  have dv : (M.mul_rn (M.add_rn base box) (prepare.UP M)).val =
      M.rn ((M.add_rn base box).val * (prepare.UP M).val) := mul_rn_val M dfin
  have lsum := one_sub_mul_le_add_rn M sumf (add_nonneg base0 box0)
  generalize (prepare.UP M).val = U at ulow uhigh dv
  have U0 : 0 ≤ U := le_trans (by norm_num) ulow
  have S0 : 0 ≤ (M.add_rn base box).val := le_trans (mul_nonneg c0 (add_nonneg base0 box0)) lsum
  have ld := rn_ge M (mul_nonneg S0 U0)
  rw [← dv] at ld
  generalize (M.mul_rn (M.add_rn base box) (prepare.UP M)).val = D at ld ⊢
  generalize (M.add_rn base box).val = S at lsum ld S0
  generalize base.val = bv at base0 baselow lsum
  generalize box.val = xv at box0 boxlow lsum
  have k3 : (0 : ℝ) ≤ 1 - 1300 * u := by
    have := mul_le_mul_of_nonneg_left u_le (show (0 : ℝ) ≤ 1300 by norm_num)
    linarith only [this, show (1300 : ℝ) * (1 / 10 ^ 15) ≤ 1 by norm_num]
  have h1 : (1 - 1300 * u) * (K + Y) - 2 / 10 ^ 60 ≤ bv + xv := by
    have h2 : (1 - 1300 * u) * K ≤ K := mul_le_of_le_one_left K0 (by linarith only [un])
    have h3 : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 60 := by norm_num
    have two : (2 : ℝ) / 10 ^ 60 = 1 / 10 ^ 60 + 1 / 10 ^ 60 := by ring
    have e : (1 - 1300 * u) * (K + Y) = (1 - 1300 * u) * K + (1 - 1300 * u) * Y := by ring
    linarith only [h2, h3, two, e, baselow, boxlow]
  have cU : 1 + 8 / 10 ^ 10 ≤ (1 - u) * (1 - u) * U := by
    have b : 1 - 1 / 10 ^ 14 ≤ (1 - u) * (1 - u) := by
      have s := mul_nonneg un un
      have e : (1 - u) * (1 - u) = 1 - 2 * u + u * u := by ring
      linarith only [s, e, u_le, show (2 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 14 by norm_num]
    refine le_trans ?_ (mul_le_mul b ulow (by norm_num) (mul_nonneg c0 c0))
    norm_num
  have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg c0 c0) U0)
  have h5 := mul_le_mul_of_nonneg_right lsum (mul_nonneg c0 U0)
  have h6 : (1 + 8 * u) * (K + Y) ≤ (1 - u) * (1 - u) * U * ((1 - 1300 * u) * (K + Y)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg K0 Y0)
    have h7 := mul_le_mul_of_nonneg_right cU k3
    refine le_trans ?_ h7
    have h8 : (1 + 8 / 10 ^ 10) * (1 - 1300 * u) = 1 + 8 / 10 ^ 10 - (1300 * (1 + 8 / 10 ^ 10)) * u := by ring
    rw [h8]
    linarith only [u_le, un, show (8 + 1300 * (1 + 8 / 10 ^ 10)) * (1 / 10 ^ 15) ≤ (8 : ℝ) / 10 ^ 10 by norm_num]
  have h8 : (1 - u) * (1 - u) * U * (2 / 10 ^ 60) ≤ 4 / 10 ^ 60 := by
    have h9 : (1 - u) * (1 - u) * U ≤ 2 :=
      (mul_le_of_le_one_left U0 (mul_le_one₀ c1 c0 c1)).trans (uhigh.trans (by norm_num))
    exact (mul_le_mul_of_nonneg_right h9 (by norm_num)).trans_eq (by ring)
  have h10 : 4 / 10 ^ 60 + etaMin / 2 ≤ (1 : ℝ) / 10 ^ 50 := by
    have : 4 / 10 ^ 60 + 1 / 10 ^ 200 ≤ (1 : ℝ) / 10 ^ 50 := by norm_num
    linarith only [eta_tiny, this, etaMin_nonneg]
  have e1 : (1 - u) * (1 - u) * U * ((1 - 1300 * u) * (K + Y) - 2 / 10 ^ 60) =
      (1 - u) * (1 - u) * U * ((1 - 1300 * u) * (K + Y)) - (1 - u) * (1 - u) * U * (2 / 10 ^ 60) := by ring
  have e2 : (1 - u) * (bv + xv) * ((1 - u) * U) = (1 - u) * (1 - u) * U * (bv + xv) := by ring
  have e3 : (1 - u) * (S * U) = S * ((1 - u) * U) := by ring
  linarith only [ld, h4, h5, h6, h8, h10, e1, e2, e3]

/-! ### The exact value -/

/-- The first term of `Delta`. -/
lemma first_le {w0 lam T Pn F Q x0 x1 x2 x3 x4 : ℝ} (hw : w0 = 39 / 50) (lam0 : 0 ≤ lam)
    (T0 : 0 ≤ T) (Pn0 : 0 ≤ Pn) (F0 : 0 ≤ F) (Q0 : 0 ≤ Q)
    (e0 : T ≤ x0 + lam) (e1 : Pn ≤ x1 + lam) (e2 : F ≤ x2 + lam) (eQ : Q ≤ x3 + x4 + 2 * lam) :
    Real.sqrt (T ^ 2 + (w0 * Pn + F + Q) ^ 2 / w0) ≤
      Real.sqrt (x0 ^ 2 + (w0 * x1 + x2 + x3 + x4) ^ 2 / w0) + 6 * lam := by
  have w00 : 0 ≤ w0 := by rw [hw]; norm_num
  have q88 : 88 / 100 ≤ Real.sqrt w0 := by
    rw [hw]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have qpos : 0 < Real.sqrt w0 := lt_of_lt_of_le (by norm_num) q88
  have w0q : ∀ z : ℝ, z ^ 2 / w0 = (z / Real.sqrt w0) ^ 2 := fun z => by rw [div_pow, Real.sq_sqrt w00]
  have eK : Real.sqrt (x0 ^ 2 + (w0 * x1 + x2 + x3 + x4) ^ 2 / w0) =
      hyp x0 ((w0 * x1 + x2 + x3 + x4) / Real.sqrt w0) := by rw [hyp, w0q]
  have eD : Real.sqrt (T ^ 2 + (w0 * Pn + F + Q) ^ 2 / w0) = hyp T ((w0 * Pn + F + Q) / Real.sqrt w0) := by
    rw [hyp, w0q]
  rw [eD, eK]
  generalize Real.sqrt w0 = q at q88 qpos ⊢
  have Lnn : 0 ≤ w0 * Pn + F + Q := add_nonneg (add_nonneg (mul_nonneg w00 Pn0) F0) Q0
  have Lle : w0 * Pn + F + Q ≤ (w0 * x1 + x2 + x3 + x4) + 4 * lam := by
    have h1 := mul_le_mul_of_nonneg_left e1 w00
    have h2 : w0 * lam ≤ lam := mul_le_of_le_one_left lam0 (by rw [hw]; norm_num)
    have e : w0 * (x1 + lam) = w0 * x1 + w0 * lam := by ring
    linarith only [h1, h2, e, e2, eQ]
  have Lq : (w0 * Pn + F + Q) / q ≤ (w0 * x1 + x2 + x3 + x4) / q + 5 * lam := by
    refine (div_le_div_of_nonneg_right Lle qpos.le).trans ?_
    rw [add_div]
    have : 4 * lam / q ≤ 5 * lam := by
      rw [div_le_iff₀ qpos]
      have := mul_le_mul_of_nonneg_left q88 (show 0 ≤ 5 * lam by linarith only [lam0])
      linarith only [this, lam0]
    linarith only [this]
  have h1 : hyp T ((w0 * Pn + F + Q) / q) ≤ hyp (x0 + lam) ((w0 * x1 + x2 + x3 + x4) / q + 5 * lam) :=
    hyp_mono T0 (div_nonneg Lnn qpos.le) e0 Lq
  have h2 := hyp_add x0 ((w0 * x1 + x2 + x3 + x4) / q) lam (5 * lam)
  have h3 := hyp_le_add lam0 (show 0 ≤ 5 * lam by linarith only [lam0])
  linarith only [h1, h2, h3]

/-- The second term of `Delta`. -/
lemma second_le {w0 lam rs Z V g Gam x5 x6 gc : ℝ} (hw : w0 = 39 / 50) (lam0 : 0 ≤ lam)
    (rs0 : 0 ≤ rs) (rs1000 : rs ≤ 1000) (Z0 : 0 ≤ Z) (Z49 : Z ≤ 49) (p5 : 0 ≤ x5) (p6 : 0 ≤ x6) (g0 : 0 ≤ gc)
    (e5 : Gam ≤ x5 + lam) (e6 : V ≤ x6 + lam) (eg : g ≤ (1 + 8 * u) * gc + 5 * lam) :
    (rs * (V + g) + Z / 2 * Gam) / Real.sqrt w0 ≤
      (1 + 8 * u) * ((rs * (x6 + gc) + Z / 2 * x5) / Real.sqrt w0) + 7000 * lam := by
  have un := u_nonneg
  have q88 : 88 / 100 ≤ Real.sqrt w0 := by
    rw [hw]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have qpos : 0 < Real.sqrt w0 := lt_of_lt_of_le (by norm_num) q88
  generalize Real.sqrt w0 = q at q88 qpos ⊢
  have k8 : (1 : ℝ) ≤ 1 + 8 * u := by linarith only [un]
  have Vg : V + g ≤ (1 + 8 * u) * (x6 + gc) + 6 * lam := by
    have h1 := le_mul_of_one_le_left p6 k8
    have e : (1 + 8 * u) * (x6 + gc) = (1 + 8 * u) * x6 + (1 + 8 * u) * gc := by ring
    linarith only [h1, e, e6, eg]
  have h1 := mul_le_mul_of_nonneg_left Vg rs0
  have h2 : rs * (6 * lam) ≤ 6000 * lam := by
    have := mul_le_mul_of_nonneg_right rs1000 (show 0 ≤ 6 * lam by linarith only [lam0])
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left e5 (div_nonneg Z0 zero_le_two)
  have h4 : Z / 2 * lam ≤ 25 * lam :=
    mul_le_mul_of_nonneg_right (by linarith only [Z49]) lam0
  have h5 : Z / 2 * x5 ≤ (1 + 8 * u) * (Z / 2 * x5) :=
    le_mul_of_one_le_left (mul_nonneg (div_nonneg Z0 zero_le_two) p5) k8
  have h6 : rs * (V + g) + Z / 2 * Gam ≤ (1 + 8 * u) * (rs * (x6 + gc) + Z / 2 * x5) + 6025 * lam := by
    have e : (1 + 8 * u) * (rs * (x6 + gc) + Z / 2 * x5) =
        rs * ((1 + 8 * u) * (x6 + gc)) + (1 + 8 * u) * (Z / 2 * x5) := by ring
    have e' : rs * ((1 + 8 * u) * (x6 + gc) + 6 * lam) =
        rs * ((1 + 8 * u) * (x6 + gc)) + rs * (6 * lam) := by ring
    have e'' : Z / 2 * (x5 + lam) = Z / 2 * x5 + Z / 2 * lam := by ring
    linarith only [h1, h2, h3, h4, h5, e, e', e'']
  refine (div_le_div_of_nonneg_right h6 qpos.le).trans ?_
  rw [add_div, mul_div_assoc]
  have : 6025 * lam / q ≤ 7000 * lam := by
    rw [div_le_iff₀ qpos]
    have := mul_le_mul_of_nonneg_left q88 (show 0 ≤ 7000 * lam by linarith only [lam0])
    linarith only [this, lam0]
  linarith only [this]

/-- Conclusion 2 for one adjoint, from the facts about the pieces of `delta`. -/
lemma delta_contract (M : ArithModel) {w0 m : ℝ} (hw : w0 = 39 / 50) (m3 : 3 ≤ m) (m6 : m ≤ 10 ^ 6)
    {N : Fin 10 → Float64Val} (hN : ∀ i, (N i).IsFin → 0 ≤ (N i).val ∧ (N i).val ≤ bg 512)
    {X : Fin 10 → ℝ} (X0 : ∀ i, 0 ≤ X i) (hX : ∀ i, (N i).IsFin → X i ≤ (N i).val + 12 / 10 ^ 36)
    (sharp : Prop) [Decidable sharp] {grad s t : Float64Val}
    (gcall : grad ∈ (if sharp then
        math_hypot (M.add_rn (N 8) (N 9)) (M.div_rn (N 7) (lit M (m - 1 / 2))) >>= fun h =>
          pure (if Float64Val.lt h (M.mul_rn float64Two (N 7)) then h else M.mul_rn float64Two (N 7))
      else pure (M.mul_rn float64Two (N 7)) : Prog Float64Val))
    {rs Z : ℝ} (rs0 : 0 ≤ rs) (rs1000 : rs ≤ 1000) (Z0 : 0 ≤ Z) (Z49 : Z ≤ 49)
    (spread : (M.sqrt_rn s).IsFin → 0 ≤ (M.sqrt_rn s).val ∧ (1 - 1200 * u) * rs - etaMin / 2 ≤ (M.sqrt_rn s).val)
    (shift : (M.div_rn t float64Two).IsFin → 0 ≤ (M.div_rn t float64Two).val ∧
      (1 - 5 * u) * (Z / 2) - 600 * etaMin ≤ (M.div_rn t float64Two).val)
    (dfin : (M.mul_rn (M.add_rn (dual_norm_bounds.base M (lit M w0) N)
      (dual_norm_bounds.box M (lit M w0) (M.sqrt_rn s) (M.div_rn t float64Two) grad N)) (prepare.UP M)).IsFin) :
    Delta w0 (X 0) (X 1) (X 2) (X 3 + X 4) (X 5) (X 6) (gExact sharp (X 7) (X 8 + X 9) m) rs Z ≤
      (M.mul_rn (M.add_rn (dual_norm_bounds.base M (lit M w0) N)
        (dual_norm_bounds.box M (lit M w0) (M.sqrt_rn s) (M.div_rn t float64Two) grad N)) (prepare.UP M)).val
        + 1 / 10 ^ 31 := by
  have un := u_nonneg
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  have lam0 : (0 : ℝ) ≤ 12 / 10 ^ 36 := by norm_num
  have lameta : 3 * etaMin ≤ 12 / 10 ^ 36 := by
    have h : (3 : ℝ) * (1 / 10 ^ 200) ≤ 12 / 10 ^ 36 := by norm_num
    linarith only [eta_tiny, h]
  obtain ⟨sumf, -⟩ := mul_rn_isFin_args M dfin
  obtain ⟨basef, boxf⟩ := add_rn_isFin_args M sumf
  obtain ⟨allf, base0, baselow⟩ := base_facts M hw hN basef
  obtain ⟨wf, -, whigh, whalf, wone⟩ := w_facts M hw
  have numf : (M.add_rn (M.mul_rn (M.sqrt_rn s) (M.add_rn (N 6) grad))
      (M.mul_rn (M.div_rn t float64Two) (N 5))).IsFin := div_rn_isFin_left M boxf
  obtain ⟨P1f, P2f⟩ := add_rn_isFin_args M numf
  obtain ⟨spf, Af⟩ := mul_rn_isFin_args M P1f
  obtain ⟨shf, n5f⟩ := mul_rn_isFin_args M P2f
  obtain ⟨n6f, gf⟩ := add_rn_isFin_args M Af
  obtain ⟨p5, q5⟩ := hN 5 n5f
  obtain ⟨p6, q6⟩ := hN 6 n6f
  obtain ⟨sp0, splow⟩ := spread spf
  obtain ⟨sh0, shlow⟩ := shift shf
  obtain ⟨-, g0, g513, gbound⟩ := grad_facts M m3 m6 lameta hN sharp gcall gf
  have gx0 : 0 ≤ (N 6).val + grad.val := add_nonneg p6 g0
  have lA := one_sub_mul_le_add_rn M Af gx0
  have A0 : 0 ≤ (M.add_rn (N 6) grad).val := le_trans (mul_nonneg c0 gx0) lA
  have A514 : (M.add_rn (N 6) grad).val ≤ bg 514 := by
    have v : (M.add_rn (N 6) grad).val = M.rn ((N 6).val + grad.val) := add_rn_val M Af
    have h : (N 6).val + grad.val ≤ (2 : ℝ) ^ (514 : ℤ) := by
      have e : (2 : ℝ) ^ (514 : ℤ) = bg 512 + bg 513 + bg 512 := by
        rw [show (514 : ℤ) = ((514 : ℕ) : ℤ) by norm_num, bg_zpow, show 514 = 2 + 512 by norm_num,
          show 513 = 1 + 512 by norm_num, bg_add, bg_add, bg_one, bg_two]
        ring
      linarith only [e, q6, g513, bg_nonneg 512]
    rw [v]
    refine (le_two_pow_of_rn M (by norm_num) gx0 h).trans_eq ?_
    rw [show (514 : ℤ) = ((514 : ℕ) : ℤ) by norm_num, bg_zpow]
  have Pp : 0 ≤ rs * ((N 6).val + grad.val) := mul_nonneg rs0 gx0
  have Qp : 0 ≤ Z / 2 * (N 5).val := mul_nonneg (div_nonneg Z0 zero_le_two) p5
  have pr1 := prod1 rs0 gx0 A0 A514 splow lA
  have pr2 := prod2 Z0 p5 q5 shlow
  obtain ⟨num0, numlow⟩ := num_low M Pp Qp sp0 A0 sh0 p5 pr1 pr2 numf
  obtain ⟨box0, boxlow⟩ := quot_box M hw wf whigh whalf wone (add_nonneg Pp Qp) num0 numlow boxf
  have w00 : 0 ≤ w0 := by rw [hw]; norm_num
  have Y0 : 0 ≤ (rs * ((N 6).val + grad.val) + Z / 2 * (N 5).val) / Real.sqrt w0 :=
    div_nonneg (add_nonneg Pp Qp) (Real.sqrt_nonneg _)
  have delta := delta_low M (Real.sqrt_nonneg _) Y0 base0 baselow box0 boxlow dfin
  have e0 := hX 0 (allf 0 (by decide))
  have e1 := hX 1 (allf 1 (by decide))
  have e2 := hX 2 (allf 2 (by decide))
  have e3 := hX 3 (allf 3 (by decide))
  have e4 := hX 4 (allf 4 (by decide))
  have e5 := hX 5 n5f
  have e6 := hX 6 n6f
  have eg := gbound (X 7) (X 8 + X 9) (X0 7) (add_nonneg (X0 8) (X0 9)) (fun f => hX 7 f)
    (fun f f' => by linarith only [hX 8 f, hX 9 f'])
  have first := first_le (Q := X 3 + X 4) (x3 := (N 3).val) (x4 := (N 4).val) hw lam0 (X0 0) (X0 1) (X0 2) (add_nonneg (X0 3) (X0 4)) e0 e1 e2
    (by linarith only [e3, e4])
  have second := second_le hw lam0 rs0 rs1000 Z0 Z49 p5 p6 g0 e5 e6 eg
  have total : 7006 * (12 / 10 ^ 36) + 1 / 10 ^ 50 ≤ (1 : ℝ) / 10 ^ 31 := by norm_num
  have h8 := le_mul_of_one_le_left (Real.sqrt_nonneg
    ((N 0).val ^ 2 + (w0 * (N 1).val + (N 2).val + (N 3).val + (N 4).val) ^ 2 / w0))
    (show (1 : ℝ) ≤ 1 + 8 * u by linarith only [un])
  rw [mul_add] at delta
  unfold Delta dual_norm_bounds.box
  linarith only [first, second, delta, total, h8]

end adjoint.adjoint_defect.dnb

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.dnb
open scoped Classical

theorem dual_norm_bounds.contract : dual_norm_bounds.Contract := by
  intro M k d n S1 E w0 m nsharp radius rho dbeta E0 cell cells out call
  unfold dual_norm_bounds at call
  obtain ⟨_, pfin, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, _, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, rfits, call⟩ := Prog.mem_bind.1 call
  obtain ⟨s, hs, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, bfits, call⟩ := Prog.mem_bind.1 call
  obtain ⟨t, ht, call⟩ := Prog.mem_bind.1 call
  obtain ⟨grad, hgrad, call⟩ := Prog.mem_bind.1 call
  obtain rfl := Prog.mem_pure.1 call
  dsimp only
  have ns := fun j col => norm_sum M n E0 cell cells j col
  refine ⟨fun j col => (good_norm M (good_total M pfin)).nonNegOrInf, fun j col fin => (ns j col fin).2.2, ?_⟩
  intro hw m3 m6 hd rho1 rlow rsize Z49 j dfin
  have rhop := fun i => (rho1 i).1
  have normal := normal_of_data rho1 rlow
  have x0 : ∀ i, 0 ≤ radius i ^ 2 / rho i := fun i => div_nonneg (sq_nonneg _) (rhop i).le
  have x1000 : ∀ i, radius i ^ 2 / rho i ≤ 1000 := fun i => (div_le_iff₀ (rhop i)).2 (rsize i)
  have Xsum : ∑ i, radius i ^ 2 / rho i ≤ 10 ^ 6 := by
    refine (Finset.sum_le_sum fun i _ => x1000 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have d' : (d : ℝ) ≤ 1000 := by exact_mod_cast hd
    exact (mul_le_mul_of_nonneg_right d' (by norm_num)).trans (by norm_num)
  have rs1000 : Real.sqrt (∑ i, radius i ^ 2 / rho i) ≤ 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; exact Xsum.trans (by norm_num)
  have Z0 : 0 ≤ ∑ i, |dbeta i * radius i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact delta_contract M (w0 := w0) (m := m) hw m3 m6 (fun i f => ⟨(ns j i f).1, (ns j i f).2.1⟩)
    (X := fun i => exactNorm n E j i) (fun i => Real.sqrt_nonneg _) (fun i f => (ns j i f).2.2)
    (j.val < nsharp) (hgrad j) (Real.sqrt_nonneg _) rs1000 Z0 Z49
    (fun f => spread_facts M hd (x := fun i => radius i ^ 2 / rho i) x0 rfits Xsum normal hs f)
    (fun f => shift_facts M hd (x := fun i => dbeta i * radius i) bfits ht f) dfin

end adjoint.adjoint_defect

#print axioms adjoint.adjoint_defect.dual_norm_bounds.contract
