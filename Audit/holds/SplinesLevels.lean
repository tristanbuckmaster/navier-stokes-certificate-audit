import Audit.holds.SplinesProducts

/-!
# Helpers of `splines.lean`: adding level by level, the value, the majorant and the weight `w`
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace holds.splines

/-! ### Adding level by level -/

lemma fold_err (M : ArithModel) : ∀ (l : List Float64Val) (a : Float64Val), (l.foldl M.add_rn a).IsFin →
    a.IsFin ∧ (∀ v ∈ l, v.IsFin) ∧ |(l.foldl M.add_rn a).val - (a.val + (l.map Float64Val.val).sum)|
      ≤ ((1 + u) ^ l.length - 1) * (|a.val| + (l.map fun v => |v.val|).sum) := by
  intro l
  induction l with
  | nil => intro a f; exact ⟨f, by simp, by simp⟩
  | cons v l ih =>
    intro a f
    obtain ⟨bf, lf, e⟩ := ih (M.add_rn a v) f
    obtain ⟨af, vf⟩ := add_rn_isFin_args M bf
    refine ⟨af, List.forall_mem_cons.2 ⟨vf, lf⟩, ?_⟩
    have u0 := u_nonneg
    have r := rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_val vf)
    rw [← add_rn_val M bf] at r
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    have T0 : 0 ≤ (l.map fun v => |v.val|).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
    have ab := abs_add_le a.val v.val
    have b1 : |(M.add_rn a v).val| ≤ (1 + u) * (|a.val| + |v.val|) := by
      have h1 := abs_sub_abs_le_abs_sub (M.add_rn a v).val (a.val + v.val)
      have h2 := mul_le_mul_of_nonneg_left ab (show 0 ≤ 1 + u by linarith only [u0])
      linarith only [h1, h2, r]
    have tn : 1 ≤ (1 + u) ^ l.length := one_le_pow₀ (by linarith only [u0])
    have tri := abs_sub_le (l.foldl M.add_rn (M.add_rn a v)).val
      ((M.add_rn a v).val + (l.map Float64Val.val).sum) (a.val + (v.val + (l.map Float64Val.val).sum))
    have e2 : (M.add_rn a v).val + (l.map Float64Val.val).sum - (a.val + (v.val + (l.map Float64Val.val).sum))
        = (M.add_rn a v).val - (a.val + v.val) := by ring
    rw [e2] at tri
    have r' := r.trans (mul_le_mul_of_nonneg_left ab u0)
    have s := mul_le_mul_of_nonneg_left (add_le_add b1 (le_refl (l.map fun v => |v.val|).sum))
      (show 0 ≤ (1 + u) ^ l.length - 1 by linarith only [tn])
    have ext : ((1 + u) ^ l.length - 1) * (l.map fun v => |v.val|).sum
        ≤ ((1 + u) ^ l.length * (1 + u) - 1) * (l.map fun v => |v.val|).sum := by
      refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ 1) T0
      exact le_mul_of_one_le_right (zero_le_one.trans tn) (by linarith only [u0])
    rw [pow_succ]
    have id : ((1 + u) ^ l.length - 1) * ((1 + u) * (|a.val| + |v.val|) + (l.map fun v => |v.val|).sum)
          + u * (|a.val| + |v.val|)
        = ((1 + u) ^ l.length * (1 + u) - 1) * (|a.val| + |v.val|)
          + ((1 + u) ^ l.length - 1) * (l.map fun v => |v.val|).sum := by ring
    have id2 : ((1 + u) ^ l.length * (1 + u) - 1) * (|a.val| + (|v.val| + (l.map fun v => |v.val|).sum))
        = ((1 + u) ^ l.length * (1 + u) - 1) * (|a.val| + |v.val|)
          + ((1 + u) ^ l.length * (1 + u) - 1) * (l.map fun v => |v.val|).sum := by ring
    linarith only [tri, e, s, r', id, id2, ext]

lemma add_up_err (M : ArithModel) {P : ℕ} (v : Fin P → Float64Val) (f : (add_up M v).IsFin) :
    (∀ l, (v l).IsFin) ∧ |(add_up M v).val - ∑ l, (v l).val| ≤ ((1 + u) ^ (P - 1) - 1) * ∑ l, |(v l).val| := by
  cases P with
  | zero => exact ⟨fun l => l.elim0, by simp [add_up, float64Zero, Float64Val.val]⟩
  | succ n =>
    have zadd : ∀ x : Float64Val, x.IsFin → M.add_rn float64Zero x = x := by
      intro x hx
      rcases x with ⟨w, hw⟩ | _ | _ | _
      · rw [add_rn_finite M isFin_float64Zero hx, val_float64Zero, zero_add]
        exact roundRNVal_eq_self M hw
      all_goals exact hx.elim
    unfold add_up at f ⊢
    rw [List.ofFn_succ, List.foldl_cons] at f ⊢
    have v0f := (add_rn_isFin_args M (fold_err M _ _ f).1).2
    rw [zadd _ v0f] at f ⊢
    obtain ⟨_, lf, e⟩ := fold_err M _ _ f
    refine ⟨Fin.cases v0f fun i => lf _ (List.mem_ofFn.2 ⟨i, rfl⟩), ?_⟩
    rw [List.length_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at e
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_sub_cancel]
    exact e

lemma add_up_nonneg (M : ArithModel) {P : ℕ} (v : Fin P → Float64Val) (h : ∀ l, NonNegOrInf (v l)) :
    NonNegOrInf (add_up M v) := by
  have fold : ∀ (l : List Float64Val) (a : Float64Val), NonNegOrInf a → (∀ w ∈ l, NonNegOrInf w) →
      NonNegOrInf (l.foldl M.add_rn a) := by
    intro l
    induction l with
    | nil => intro a ha _; exact ha
    | cons w l ih =>
      intro a ha hl
      exact ih _ (nonNegOrInf_add_rn M ha (hl w (by simp))) fun x hx => hl x (by simp [hx])
  refine fold _ _ nonNegOrInf_zero fun w hw => ?_
  obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hw
  exact h l

lemma sum3_le {P m : ℕ} (hP : P ≤ 21) (hm : m ≤ 12) {F G : Fin P → Fin m → Fin m → ℝ} {c d : ℝ} (d0 : 0 ≤ d)
    (h : ∀ l i j, F l i j ≤ c * G l i j + d) :
    ∑ l, ∑ i, ∑ j, F l i j ≤ c * (∑ l, ∑ i, ∑ j, G l i j) + 3024 * d := by
  refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h l i j).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have mR : (m : ℝ) ≤ 12 := by exact_mod_cast hm
  have PR : (P : ℝ) ≤ 21 := by exact_mod_cast hP
  have h1 : (P : ℝ) * ((m : ℝ) * ((m : ℝ) * d)) ≤ 21 * (12 * (12 * d)) :=
    mul_le_mul PR (mul_le_mul mR (mul_le_mul_of_nonneg_right mR d0) (mul_nonneg (Nat.cast_nonneg m) d0)
      (by norm_num)) (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (Nat.cast_nonneg m) d0)) (by norm_num)
  linarith only [h1]

/-- The value, added over the levels. -/
lemma value_err (M : ArithModel) {P m : ℕ} (hP : P ≤ 21) (hm : m ≤ 12) (r : Fin P → Float64Val)
    (S B : Fin P → ℝ) (Sx Bx e δ : ℝ) (e0 : 0 ≤ e) (δ0 : 0 ≤ δ)
    (lv : ∀ l, |(r l).val - S l| ≤ ((1 + u) ^ (2 * m) - 1) * B l + e) (SB : ∀ l, |S l| ≤ B l)
    (up : ∑ l, B l ≤ (1 + u) ^ 3 * Bx + δ) (close : |∑ l, S l - Sx| ≤ ((1 + u) ^ 3 - 1) * Bx + δ)
    (f : (add_up M r).IsFin) :
    |(add_up M r).val - Sx| ≤ ((1 + u) ^ (2 * m + 23) - 1) * Bx + 101 / 100 * (δ + 21 * e) := by
  have u0 := u_nonneg
  have one : (1 : ℝ) ≤ 1 + u := by linarith only [u0]
  have a' : |(add_up M r).val - ∑ l, (r l).val| ≤ ((1 + u) ^ 20 - 1) * ∑ l, |(r l).val| :=
    (add_up_err M r f).2.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (pow_le_pow_right₀ one (show P - 1 ≤ 20 by omega)) 1)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have each : ∀ l, |(r l).val| ≤ (1 + u) ^ (2 * m) * B l + e := by
    intro l
    have h := abs_sub_abs_le_abs_sub (r l).val (S l)
    linarith only [h, lv l, SB l]
  have A : ∑ l, |(r l).val| ≤ (1 + u) ^ (2 * m) * (∑ l, B l) + P * e := by
    refine (Finset.sum_le_sum fun l _ => each l).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have D : |∑ l, (r l).val - ∑ l, S l| ≤ ((1 + u) ^ (2 * m) - 1) * (∑ l, B l) + P * e := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => lv l).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have Pe : (P : ℝ) * e ≤ 21 * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hP) e0
  have Pe0 : 0 ≤ (P : ℝ) * e := mul_nonneg (Nat.cast_nonneg P) e0
  have p23 : (1 + u) ^ (2 * m + 23) = (1 + u) ^ (2 * m) * (1 + u) ^ 20 * (1 + u) ^ 3 := by
    rw [← pow_add, ← pow_add]
  have ab : (1 + u) ^ (2 * m) * (1 + u) ^ 20 ≤ 101 / 100 := by
    rw [← pow_add]; exact pow_small (by omega)
  have bs : (1 + u) ^ 20 ≤ 101 / 100 := pow_small (by omega)
  have a1 : 1 ≤ (1 + u) ^ (2 * m) := one_le_pow₀ one
  have b1 : 1 ≤ (1 + u) ^ 20 := one_le_pow₀ one
  rw [p23]
  generalize (1 + u) ^ (2 * m) = a at A D ab a1 ⊢
  generalize (1 + u) ^ 20 = b at a' ab bs b1 ⊢
  generalize (1 + u) ^ 3 = c at up close ⊢
  generalize ∑ l, B l = SB' at up A D
  have s1 : (b - 1) * ∑ l, |(r l).val| ≤ (b - 1) * (a * SB' + P * e) :=
    mul_le_mul_of_nonneg_left A (by linarith only [b1])
  have ab1 : 0 ≤ a * b - 1 := by
    have h := one_le_mul_of_one_le_of_one_le a1 b1
    linarith only [h]
  have s2 : (a * b - 1) * SB' ≤ (a * b - 1) * (c * Bx + δ) := mul_le_mul_of_nonneg_left up ab1
  have s3 : a * b * δ ≤ 101 / 100 * δ := mul_le_mul_of_nonneg_right ab δ0
  have s4 : b * ((P : ℝ) * e) ≤ 101 / 100 * (21 * e) := mul_le_mul bs Pe Pe0 (by norm_num)
  have tri1 := abs_sub_le (add_up M r).val (∑ l, (r l).val) Sx
  have tri2 := abs_sub_le (∑ l, (r l).val) (∑ l, S l) Sx
  have id : (b - 1) * (a * SB' + P * e) + ((a - 1) * SB' + P * e) = (a * b - 1) * SB' + b * (P * e) := by ring
  have id2 : (a * b - 1) * (c * Bx + δ) + ((c - 1) * Bx + δ) = (a * b * c - 1) * Bx + a * b * δ := by ring
  linarith only [tri1, tri2, a', D, close, s1, s2, s3, s4, id, id2]

/-- The majorant: a lower bound of the computed sum. -/
lemma major_ge (M : ArithModel) {P m : ℕ} (hP : P ≤ 21) (hm : m ≤ 12) (r : Fin P → Float64Val) (B : Fin P → ℝ)
    (Mx e δ : ℝ) (e0 : 0 ≤ e) (δ0 : 0 ≤ δ) (B0 : ∀ l, 0 ≤ B l) (Mx0 : 0 ≤ Mx)
    (lv : ∀ l, |(r l).val - B l| ≤ ((1 + u) ^ (2 * m) - 1) * B l + e) (low : (1 - u) ^ 4 * Mx - δ ≤ ∑ l, B l)
    (f : (add_up M r).IsFin) : (1 - 50 * u) * Mx - (δ + 101 / 100 * (21 * e)) ≤ (add_up M r).val := by
  have u0 := u_nonneg
  have us := u_le
  have one : (1 : ℝ) ≤ 1 + u := by linarith only [u0]
  have a' : |(add_up M r).val - ∑ l, (r l).val| ≤ ((1 + u) ^ 20 - 1) * ∑ l, |(r l).val| :=
    (add_up_err M r f).2.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (pow_le_pow_right₀ one (show P - 1 ≤ 20 by omega)) 1)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have each : ∀ l, |(r l).val| ≤ (1 + u) ^ (2 * m) * B l + e := by
    intro l
    have h := abs_sub_abs_le_abs_sub (r l).val (B l)
    rw [abs_of_nonneg (B0 l)] at h
    linarith only [h, lv l]
  have low' : ∀ l, (2 - (1 + u) ^ (2 * m)) * B l - e ≤ (r l).val := by
    intro l
    have h := (abs_le.1 (lv l)).1
    linarith only [h]
  have A : ∑ l, |(r l).val| ≤ (1 + u) ^ (2 * m) * (∑ l, B l) + P * e := by
    refine (Finset.sum_le_sum fun l _ => each l).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have L : (2 - (1 + u) ^ (2 * m)) * (∑ l, B l) - P * e ≤ ∑ l, (r l).val := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun l _ => low' l)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have Pe : (P : ℝ) * e ≤ 21 * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hP) e0
  have Pe0 : 0 ≤ (P : ℝ) * e := mul_nonneg (Nat.cast_nonneg P) e0
  have ab : (1 + u) ^ (2 * m) * (1 + u) ^ 20 ≤ 1 + 44 * u + 1936 * u ^ 2 := by
    rw [← pow_add]
    refine (pow_le_pow_right₀ one (show 2 * m + 20 ≤ 44 by omega)).trans ((pow_upper 44 (by norm_num)).trans ?_)
    push_cast
    exact le_of_eq (by ring)
  have bs : (1 + u) ^ 20 ≤ 101 / 100 := pow_small (by omega)
  have a1 : 1 ≤ (1 + u) ^ (2 * m) := one_le_pow₀ one
  have b1 : 1 ≤ (1 + u) ^ 20 := one_le_pow₀ one
  generalize (1 + u) ^ (2 * m) = a at A L ab a1
  generalize (1 + u) ^ 20 = b at a' ab bs b1
  generalize ∑ l, B l = SB' at low A L
  have SB0 : 0 ≤ (1 - u) ^ 4 := pow_nonneg one_sub_u_nonneg 4
  have s1 : (b - 1) * ∑ l, |(r l).val| ≤ (b - 1) * (a * SB' + P * e) :=
    mul_le_mul_of_nonneg_left A (by linarith only [b1])
  have uu : u ^ 2 ≤ u * (1 / 10 ^ 15) := by rw [sq]; exact mul_le_mul_of_nonneg_left us u0
  have cl : 1 - 44 * u - 1936 * u ^ 2 ≤ 2 - a * b := by linarith only [ab]
  have c0 : 0 ≤ 1 - 44 * u - 1936 * u ^ 2 := by linarith only [us, uu, u0]
  have c1 : 2 - a * b ≤ 1 := by
    have h := one_le_mul_of_one_le_of_one_le a1 b1
    linarith only [h]
  have c2 : 0 ≤ 2 - a * b := c0.trans cl
  have s2 : (2 - a * b) * ((1 - u) ^ 4 * Mx - δ) ≤ (2 - a * b) * SB' := mul_le_mul_of_nonneg_left low c2
  have four : 1 - 4 * u ≤ (1 - u) ^ 4 := by
    have id : (1 - u) ^ 4 = 1 - 4 * u + u ^ 2 * (6 - 4 * u + u ^ 2) := by ring
    rw [id]
    refine le_add_of_nonneg_right (mul_nonneg (sq_nonneg u) ?_)
    have := sq_nonneg u
    linarith only [this, us]
  have k : 1 - 50 * u ≤ (2 - a * b) * (1 - u) ^ 4 := by
    have h1 : (1 - 44 * u - 1936 * u ^ 2) * (1 - 4 * u) ≤ (2 - a * b) * (1 - u) ^ 4 :=
      mul_le_mul cl four (by linarith only [us]) c2
    refine le_trans ?_ h1
    have id : (1 - 44 * u - 1936 * u ^ 2) * (1 - 4 * u) = 1 - 50 * u + (2 * u - 1760 * u ^ 2 + 7744 * u ^ 3) := by
      ring
    rw [id]
    have u3 : 0 ≤ u ^ 3 := pow_nonneg u0 3
    exact le_add_of_nonneg_right (by linarith only [u3, uu, u0])
  have s3 := mul_le_mul_of_nonneg_right k Mx0
  have s4 : (2 - a * b) * δ ≤ δ := mul_le_of_le_one_left δ0 c1
  have s5 : b * ((P : ℝ) * e) ≤ 101 / 100 * (21 * e) := mul_le_mul bs Pe Pe0 (by norm_num)
  have h := (abs_le.1 a').1
  have id : (2 - a) * SB' - P * e - (b - 1) * (a * SB' + P * e) = (2 - a * b) * SB' - b * (P * e) := by ring
  have id2 : (2 - a * b) * ((1 - u) ^ 4 * Mx - δ) = (2 - a * b) * (1 - u) ^ 4 * Mx - (2 - a * b) * δ := by ring
  linarith only [h, L, s1, s2, s3, s4, s5, id, id2]

/-! ### The weight `w` -/

lemma weight_err (M : ArithModel) {h : Float64Val} (hf : h.IsFin) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ h.val)
    (h2000 : h.val ≤ 2000) {a b : ℕ} (ha : a ≤ 12) (hb : b ≤ 12) :
    (M.div_rn h (M.sqrt_rn (lit M ((2 * a + 1) * (2 * b + 1))))).IsFin ∧
    0 ≤ (M.div_rn h (M.sqrt_rn (lit M ((2 * a + 1) * (2 * b + 1))))).val ∧
    |(M.div_rn h (M.sqrt_rn (lit M ((2 * a + 1) * (2 * b + 1))))).val - h.val / Real.sqrt ((2 * a + 1) * (2 * b + 1))|
      ≤ (2 * u + 3 * u ^ 2) * (h.val / Real.sqrt ((2 * a + 1) * (2 * b + 1))) ∧
    0 ≤ h.val / Real.sqrt ((2 * a + 1) * (2 * b + 1)) ∧ h.val / Real.sqrt ((2 * a + 1) * (2 * b + 1)) ≤ 2000 := by
  have u0 := u_nonneg
  have us := u_le
  have hpos : 0 < h.val := lt_of_lt_of_le (zpow_pos two_pos _) h0
  have qint : (((2 * (a : ℤ) + 1) * (2 * (b : ℤ) + 1) : ℤ) : ℝ) = (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) := by
    norm_num
  have q625 : (2 * (a : ℤ) + 1) * (2 * (b : ℤ) + 1) ≤ 625 :=
    le_trans (mul_le_mul (show 2 * (a : ℤ) + 1 ≤ 25 by omega) (show 2 * (b : ℤ) + 1 ≤ 25 by omega)
      (by omega) (by norm_num)) (by norm_num)
  have q0 : 0 ≤ (2 * (a : ℤ) + 1) * (2 * (b : ℤ) + 1) := mul_nonneg (by omega) (by omega)
  have qf : IsFloat64 ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1)) := by
    rw [← qint]
    refine isFloat64_int ?_
    rw [abs_of_nonneg q0]
    exact q625.trans (by norm_num)
  have q1 : (1 : ℝ) ≤ (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) := by
    have x : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have y : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    exact one_le_mul_of_one_le_of_one_le (by linarith only [x]) (by linarith only [y])
  have qR : (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) ≤ 625 := by
    rw [← qint]; exact_mod_cast q625
  generalize (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) = q at qf q1 qR ⊢
  obtain ⟨lf, lv⟩ := lit_val M qf.2
  rw [rn_of_isFloat64 M qf] at lv
  have s1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 q1
  have s25 : Real.sqrt q ≤ 25 := by
    rw [Real.sqrt_le_left (by norm_num)]; exact qR.trans (by norm_num)
  have sq0 : 0 < Real.sqrt q := lt_of_lt_of_le one_pos s1
  have seq : M.sqrt_rn (lit M q) = roundRNVal M.rn M.rn_mem (Real.sqrt q) := by
    rw [sqrt_rn_finite M lf (by rw [lv]; linarith only [q1]), lv]
  have sf : (M.sqrt_rn (lit M q)).IsFin := by
    rw [seq, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M (le_omegaMax_of_le_two_zpow ?_)
    rw [abs_of_nonneg sq0.le]
    exact s25.trans (le_trans (show (25 : ℝ) ≤ 2 ^ (5 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have sv : (M.sqrt_rn (lit M q)).val = M.rn (Real.sqrt q) := by rw [sqrt_rn_val M sf, lv]
  have normal1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt q :=
    le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) s1
  have sge : (1 - u) * Real.sqrt q ≤ (M.sqrt_rn (lit M q)).val := sv ▸ rn_ge_of_normal M normal1
  have sle : (M.sqrt_rn (lit M q)).val ≤ (1 + u) * Real.sqrt q := sv ▸ rn_le_of_normal M normal1
  have um : 0 < 1 - u := one_sub_u_pos
  have spos : 0 < (M.sqrt_rn (lit M q)).val := lt_of_lt_of_le (mul_pos um sq0) sge
  have s32 : (M.sqrt_rn (lit M q)).val ≤ 32 :=
    sle.trans ((mul_le_mul (show 1 + u ≤ 26 / 25 by linarith only [us]) s25 sq0.le (by norm_num)).trans (by norm_num))
  generalize hs : M.sqrt_rn (lit M q) = s at sf sge sle spos s32 ⊢
  have normal2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ h.val / s.val := by
    rw [le_div_iff₀ spos]
    have h32 : s.val ≤ 2 ^ (5 : ℤ) := s32.trans (by norm_num)
    refine (mul_le_mul_of_nonneg_left h32 (zpow_pos two_pos _).le).trans (le_trans ?_ h0)
    rw [← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have W0 : 0 ≤ h.val / Real.sqrt q := div_nonneg hpos.le sq0.le
  have hi : h.val / s.val ≤ h.val / Real.sqrt q / (1 - u) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hpos.le (mul_pos sq0 um) ?_
    rw [mul_comm]; exact sge
  have lo : h.val / Real.sqrt q / (1 + u) ≤ h.val / s.val := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hpos.le spos ?_
    rw [mul_comm (Real.sqrt q)]; exact sle
  have big : h.val / s.val ≤ 4000 := by
    refine hi.trans ?_
    rw [div_le_iff₀ um]
    have h1 : h.val / Real.sqrt q ≤ 2000 := (div_le_self hpos.le s1).trans h2000
    have h2 : (2000 : ℝ) ≤ 4000 * (1 - u) := by linarith only [us]
    exact h1.trans h2
  have r0 : 0 ≤ h.val / s.val := div_nonneg hpos.le spos.le
  have deq : M.div_rn h s = roundRNVal M.rn M.rn_mem (h.val / s.val) := div_rn_finite M hf sf spos.ne'
  have df : (M.div_rn h s).IsFin := by
    rw [deq, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M (le_omegaMax_of_le_two_zpow ?_)
    rw [abs_of_nonneg r0]
    exact big.trans (le_trans (show (4000 : ℝ) ≤ 2 ^ (12 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have dv : (M.div_rn h s).val = M.rn (h.val / s.val) := div_rn_val M hf sf df
  have W2000 : h.val / Real.sqrt q ≤ 2000 := (div_le_self hpos.le s1).trans h2000
  have d0 : 0 ≤ (M.div_rn h s).val := by rw [dv]; exact rn_nonneg M r0
  refine ⟨df, d0, ?_, W0, W2000⟩
  generalize h.val / Real.sqrt q = W at W0 hi lo ⊢
  have up : (M.div_rn h s).val ≤ (1 + (2 * u + 3 * u ^ 2)) * W := by
    rw [dv]
    refine (rn_le_of_normal M normal2).trans ((mul_le_mul_of_nonneg_left hi (by linarith only [u0])).trans ?_)
    have k : (1 + u) / (1 - u) ≤ 1 + (2 * u + 3 * u ^ 2) := by
      rw [div_le_iff₀ um]
      have id : (1 + (2 * u + 3 * u ^ 2)) * (1 - u) = 1 + u + u ^ 2 * (1 - 3 * u) := by ring
      rw [id]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg u) (by linarith only [us]))
    have e : (1 + u) * (W / (1 - u)) = (1 + u) / (1 - u) * W := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right k W0
  have down : (1 - 2 * u) * W ≤ (M.div_rn h s).val := by
    rw [dv]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left lo um.le).trans (rn_ge_of_normal M normal2))
    have k : 1 - 2 * u ≤ (1 - u) / (1 + u) := by
      rw [le_div_iff₀ (by linarith only [u0])]
      have id : (1 - 2 * u) * (1 + u) = 1 - u - 2 * u ^ 2 := by ring
      rw [id]
      have := sq_nonneg u
      linarith only [this]
    have e : (1 - u) * (W / (1 + u)) = (1 - u) / (1 + u) * W := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right k W0
  rw [abs_le]
  have p : 0 ≤ u ^ 2 * W := mul_nonneg (sq_nonneg u) W0
  exact ⟨by linarith only [down, p], by linarith only [up]⟩

end holds.splines
