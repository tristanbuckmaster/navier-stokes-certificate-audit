import Audit.holds.SplinesDefs

/-!
# Helpers of `splines.lean`: one matrix product and `left @ X @ right.T`, also when products underflow
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace holds.splines

/-- One rounding of a number `≥ 0`, from below. -/
lemma rn_low (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : (1 - u) * x - etaMin / 2 ≤ M.rn x := by
  have h := (abs_le.1 (abs_rn_sub_le M x)).1
  rw [abs_of_nonneg x0] at h
  linarith only [h]

/-! ### A matrix product -/

/-- The error of a tree of rounded sums and products, also when products underflow (as in `models/cell_models.lean`). -/
lemma tree_err (M : ArithModel) : ∀ t : DotTree, (t.evalRN M).IsFin →
    1 ≤ (leafPairs t).length ∧ (∀ x ∈ leafPairs t, x.1.IsFin ∧ x.2.IsFin) ∧
    |(t.evalRN M).val - ((leafPairs t).map fun x => x.1.val * x.2.val).sum|
      ≤ ((1 + u) ^ (leafPairs t).length - 1) * ((leafPairs t).map fun x => |x.1.val * x.2.val|).sum
        + (leafPairs t).length * etaMin * (1 + u) ^ (leafPairs t).length ∧
    |((leafPairs t).map fun x => x.1.val * x.2.val).sum| ≤ ((leafPairs t).map fun x => |x.1.val * x.2.val|).sum := by
  have hu := u_nonneg
  have heta := etaMin_pos
  have one : (1 : ℝ) ≤ 1 + u := by linarith
  intro t
  induction t with
  | prod a b =>
    intro h
    simp only [DotTree.evalRN] at h ⊢
    have args := mul_rn_isFin_args M h
    simp only [leafPairs, List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_one, Nat.cast_one, one_mul, le_refl, List.mem_singleton, forall_eq, true_and]
    refine ⟨args, ?_, trivial⟩
    rw [mul_rn_val M h]
    refine (abs_rn_sub_le M _).trans (add_le_add (le_of_eq (by ring)) ?_)
    have := le_mul_of_one_le_right heta.le one
    linarith
  | add t₁ t₂ ih₁ ih₂ =>
    intro h
    simp only [DotTree.evalRN] at h ⊢
    have args := add_rn_isFin_args M h
    obtain ⟨n1, f1, e1, a1⟩ := ih₁ args.1
    obtain ⟨n2, f2, e2, a2⟩ := ih₂ args.2
    rw [add_rn_val M h]
    have r := rn_add_err M (isFloat64Unbounded_val args.1) (isFloat64Unbounded_val args.2)
    simp only [leafPairs, List.length_append, List.map_append, List.sum_append]
    set n := (leafPairs t₁).length with hn
    set m := (leafPairs t₂).length with hm
    set S1 := ((leafPairs t₁).map fun x => x.1.val * x.2.val).sum
    set S2 := ((leafPairs t₂).map fun x => x.1.val * x.2.val).sum
    set A1 := ((leafPairs t₁).map fun x => |x.1.val * x.2.val|).sum
    set A2 := ((leafPairs t₂).map fun x => |x.1.val * x.2.val|).sum
    set v1 := (t₁.evalRN M).val
    set v2 := (t₂.evalRN M).val
    refine ⟨by omega, fun x hx => ?_, ?_, (abs_add_le _ _).trans (add_le_add a1 a2)⟩
    · rcases List.mem_append.1 hx with h | h
      exacts [f1 x h, f2 x h]
    set P := (1 + u) ^ (n + m) with hP
    have p1 : (1 + u) * (1 + u) ^ n ≤ P := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one (by omega)
    have p2 : (1 + u) * (1 + u) ^ m ≤ P := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one (by omega)
    have A10 : 0 ≤ A1 := (abs_nonneg _).trans a1
    have A20 : 0 ≤ A2 := (abs_nonneg _).trans a2
    have key : ∀ (e A : ℝ) (k : ℕ), 0 ≤ A → (1 + u) * (1 + u) ^ k ≤ P →
        e ≤ ((1 + u) ^ k - 1) * A + k * etaMin * (1 + u) ^ k → (1 + u) * e + u * A ≤ (P - 1) * A + k * etaMin * P := by
      intro e A k A0 p he
      have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + u by linarith)
      have h2 := mul_le_mul_of_nonneg_right p A0
      have h3 := mul_le_mul_of_nonneg_left p (mul_nonneg (Nat.cast_nonneg k) heta.le : (0 : ℝ) ≤ k * etaMin)
      have e1 : (1 + u) * (((1 + u) ^ k - 1) * A + k * etaMin * (1 + u) ^ k) + u * A
          = (1 + u) * (1 + u) ^ k * A - A + k * etaMin * ((1 + u) * (1 + u) ^ k) := by ring
      have e2 : (P - 1) * A = P * A - A := by ring
      linarith
    have k1 := key _ A1 n A10 p1 e1
    have k2 := key _ A2 m A20 p2 e2
    have vs : |v1 + v2| ≤ A1 + A2 + |v1 - S1| + |v2 - S2| := by
      have h1 : |v1| ≤ |S1| + |v1 - S1| := by
        have := abs_sub_abs_le_abs_sub v1 S1; linarith
      have h2 : |v2| ≤ |S2| + |v2 - S2| := by
        have := abs_sub_abs_le_abs_sub v2 S2; linarith
      refine (abs_add_le _ _).trans ?_
      linarith
    have tri : |M.rn (v1 + v2) - (S1 + S2)| ≤ u * |v1 + v2| + |v1 - S1| + |v2 - S2| := by
      have e : M.rn (v1 + v2) - (S1 + S2) = (M.rn (v1 + v2) - (v1 + v2)) + (v1 - S1) + (v2 - S2) := by ring
      rw [e]
      exact (abs_add_three _ _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left vs hu
    have e3 : (((n + m : ℕ) : ℝ)) * etaMin * P = n * etaMin * P + m * etaMin * P := by push_cast; ring
    have e4 : (P - 1) * (A1 + A2) = (P - 1) * A1 + (P - 1) * A2 := by ring
    linarith
  | fma a b t ih =>
    intro h
    simp only [DotTree.evalRN] at h ⊢
    have args := fma_rn_isFin_args M h
    obtain ⟨n1, f1, e1, a1⟩ := ih args.2.2
    rw [fma_rn_val M h]
    simp only [leafPairs, List.length_cons, List.map_cons, List.sum_cons]
    set n := (leafPairs t).length with hn
    set S := ((leafPairs t).map fun x => x.1.val * x.2.val).sum
    set A := ((leafPairs t).map fun x => |x.1.val * x.2.val|).sum
    set v := (t.evalRN M).val
    set z := a.val * b.val with hz
    refine ⟨by omega, fun x hx => ?_, ?_, (abs_add_le _ _).trans (add_le_add le_rfl a1)⟩
    · rcases List.mem_cons.1 hx with h | h
      · subst h; exact ⟨args.1, args.2.1⟩
      · exact f1 x h
    set P := (1 + u) ^ (n + 1) with hP
    have p1 : (1 + u) * (1 + u) ^ n = P := by rw [hP, pow_succ']
    have A0 : 0 ≤ A := (abs_nonneg _).trans a1
    have Pu : u ≤ P - 1 := by
      have : (1 + u) ^ 1 ≤ P := pow_le_pow_right₀ one (by omega)
      rw [pow_one] at this; linarith
    have P1 : 1 ≤ P := one_le_pow₀ one
    have r : |M.rn (z + v) - (z + v)| ≤ u * |z + v| + etaMin / 2 := abs_rn_sub_le M _
    have tri : |M.rn (z + v) - (z + S)| ≤ u * |z + v| + etaMin / 2 + |v - S| := by
      have e : M.rn (z + v) - (z + S) = (M.rn (z + v) - (z + v)) + (v - S) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add r le_rfl)
    have zv : |z + v| ≤ |z| + A + |v - S| := by
      have h1 : |v| ≤ |S| + |v - S| := by
        have := abs_sub_abs_le_abs_sub v S; linarith
      exact (abs_add_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left zv hu
    have h5 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 + u by linarith)
    have e2 : (1 + u) * (((1 + u) ^ n - 1) * A + n * etaMin * (1 + u) ^ n) + u * A = (P - 1) * A + n * etaMin * P := by
      rw [← p1]; ring
    have h6 := mul_le_mul_of_nonneg_right Pu (abs_nonneg z)
    have h7 : etaMin / 2 ≤ etaMin * P := by
      have := le_mul_of_one_le_right heta.le P1
      linarith
    have e3 : (((n + 1 : ℕ) : ℝ)) * etaMin * P = n * etaMin * P + etaMin * P := by push_cast; ring
    have e4 : (P - 1) * (|z| + A) = (P - 1) * |z| + (P - 1) * A := by ring
    linarith

lemma matmul_err (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val}
    (h : IsMatmulRealResult M a b r) (rf : r.IsFin) :
    (∀ i, (a i).IsFin ∧ (b i).IsFin) ∧ |r.val - ∑ i, (a i).val * (b i).val|
      ≤ ((1 + u) ^ N - 1) * ∑ i, |(a i).val * (b i).val| + N * etaMin * (1 + u) ^ N := by
  obtain ⟨t, perm, rfl⟩ := h
  obtain ⟨_, fin, err, _⟩ := tree_err M t rf
  have len : (leafPairs t).length = N := by rw [perm.length_eq, List.length_ofFn]
  have sum : ∀ f : Float64Val × Float64Val → ℝ, ((leafPairs t).map f).sum = ∑ i, f (a i, b i) := by
    intro f
    rw [(perm.map f).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨fun i => fin (a i, b i) (perm.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩)), ?_⟩
  rw [len, sum, sum] at err
  exact err

/-- A sum of products of numbers that are never negative is never negative (it may be `+∞`). -/
lemma tree_nonneg (M : ArithModel) : ∀ t : DotTree, (∀ x ∈ leafPairs t, NonNegOrInf x.1 ∧ NonNegOrInf x.2) →
    NonNegOrInf (t.evalRN M) := by
  intro t
  induction t with
  | prod a b =>
    intro h
    have h1 := h (a, b) (by simp [leafPairs])
    exact nonNegOrInf_mul_rn M h1.1 h1.2
  | add t₁ t₂ ih₁ ih₂ =>
    intro h
    exact nonNegOrInf_add_rn M (ih₁ fun x hx => h x (List.mem_append_left _ hx))
      (ih₂ fun x hx => h x (List.mem_append_right _ hx))
  | fma a b t ih =>
    intro h
    have h1 := h (a, b) (by simp [leafPairs])
    exact nonNegOrInf_fma_rn M h1.1 h1.2 (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma dot_nonneg (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val}
    (h : IsMatmulRealResult M a b r) (ha : ∀ i, NonNegOrInf (a i)) (hb : ∀ i, NonNegOrInf (b i)) : NonNegOrInf r := by
  obtain ⟨t, perm, rfl⟩ := h
  refine tree_nonneg M t fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hx)
  exact ⟨ha i, hb i⟩

/-! ### Small facts -/

lemma pow_upper (k : ℕ) (hk : k ≤ 100) : (1 + u) ^ k ≤ 1 + k * u + (k : ℝ) ^ 2 * u ^ 2 := by
  have u0 := u_nonneg
  induction k with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) ≤ 100 := by exact_mod_cast (show n ≤ 100 by omega)
    have nu : (n : ℝ) * u ≤ 1 :=
      (mul_le_mul hn u_le u0 (by norm_num)).trans (by norm_num)
    have nnu : (n : ℝ) * ((n : ℝ) * u) ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) nu
    have h := mul_le_mul_of_nonneg_right (ih (by omega)) (show (0 : ℝ) ≤ 1 + u by linarith)
    rw [pow_succ]
    refine h.trans ?_
    have e : 1 + ((n + 1 : ℕ) : ℝ) * u + ((n + 1 : ℕ) : ℝ) ^ 2 * u ^ 2
        = (1 + n * u + (n : ℝ) ^ 2 * u ^ 2) * (1 + u) + u ^ 2 * ((n : ℝ) + 1 - (n : ℝ) * ((n : ℝ) * u)) := by
      push_cast; ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg u) (by linarith only [nnu]))

lemma pow_small {k : ℕ} (hk : k ≤ 100) : (1 + u) ^ k ≤ 101 / 100 := by
  have u0 := u_nonneg
  have hk' : (k : ℝ) ≤ 100 := by exact_mod_cast hk
  have ku : (k : ℝ) * u ≤ 1 / 1000 := (mul_le_mul hk' u_le u0 (by norm_num)).trans (by norm_num)
  have ku0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg k) u0
  have sq : ((k : ℝ) * u) ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ ku0 ku 2
  rw [mul_pow] at sq
  have c : ((1 : ℝ) / 1000) ^ 2 ≤ 1 / 1000 := by norm_num
  have h := pow_upper k hk
  linarith only [h, ku, sq, c]

/-- A table entry: rounded once from the exact one, maybe below the normal range. -/
lemma table_size {x y Λ : ℝ} (Λ1 : 1 ≤ Λ) (h : |x - y| ≤ u * |y| + (2 : ℝ) ^ (-1075 : ℤ)) (hy : |y| ≤ Λ) :
    |x - y| ≤ u * |y| + etaMin / 2 ∧ |x| ≤ 2 * Λ ∧ (1 - u) * |y| ≤ |x| + etaMin / 2 := by
  rw [← etaMin_half_eq] at h
  have u0 := u_nonneg
  have eta1 : etaMin ≤ 1 := by
    rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have uΛ : u * |y| ≤ 1 / 2 * Λ :=
    mul_le_mul (u_le.trans (by norm_num)) hy (abs_nonneg _) (by norm_num)
  have a := abs_sub_abs_le_abs_sub x y
  have b := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at b
  refine ⟨h, by linarith only [a, h, uΛ, hy, eta1, Λ1], by linarith only [b, h]⟩

/-- A product of three numbers, each near an exact one; the outer two may carry an absolute loss. -/
lemma prod3 {a b c a' b' c' Λ : ℝ} (Λ1 : 1 ≤ Λ) (ha : |a - a'| ≤ u * |a'| + etaMin / 2) (hb : |b - b'| ≤ u * |b'|)
    (hc : |c - c'| ≤ u * |c'| + etaMin / 2) (aΛ : |a'| ≤ Λ) (bβ : |b'| ≤ (2 : ℝ) ^ (138 : ℤ)) (cΛ : |c'| ≤ Λ) :
    |a * b * c - a' * b' * c'| ≤ ((1 + u) ^ 3 - 1) * |a' * b' * c'|
      + 9 / 8 * ((2 : ℝ) ^ (138 : ℤ) * etaMin * Λ) := by
  have u0 := u_nonneg
  have eta0 := etaMin_nonneg
  have β1 : (1 : ℝ) ≤ (2 : ℝ) ^ (138 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
  generalize (2 : ℝ) ^ (138 : ℤ) = β at bβ β1 ⊢
  have β0 : 0 ≤ β := zero_le_one.trans β1
  have Λ0 : 0 ≤ Λ := zero_le_one.trans Λ1
  have A0 := abs_nonneg a'
  have B0 := abs_nonneg b'
  have C0 := abs_nonneg c'
  have bnd : ∀ {x y r : ℝ}, |x - y| ≤ u * |y| + r → |x| ≤ (1 + u) * |y| + r := by
    intro x y r h
    have := abs_sub_abs_le_abs_sub x y
    linarith only [this, h]
  have na := bnd ha
  have nb := bnd (show |b - b'| ≤ u * |b'| + 0 by rw [add_zero]; exact hb)
  rw [add_zero] at nb
  have nc := bnd hc
  have e : a * b * c - a' * b' * c' = (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by ring
  have tri : |a * b * c - a' * b' * c'|
      ≤ |a - a'| * |b| * |c| + |a'| * |b - b'| * |c| + |a'| * |b'| * |c - c'| := by
    rw [e]
    simp only [← abs_mul]
    exact abs_add_three _ _ _
  rw [abs_mul (a' * b') c', abs_mul a' b']
  have h1 : 0 ≤ u * |a'| + etaMin / 2 := add_nonneg (mul_nonneg u0 A0) (div_nonneg eta0 zero_le_two)
  have h2 : 0 ≤ (1 + u) * |b'| := mul_nonneg (by linarith only [u0]) B0
  have h3 : 0 ≤ (1 + u) * |c'| + etaMin / 2 :=
    add_nonneg (mul_nonneg (by linarith only [u0]) C0) (div_nonneg eta0 zero_le_two)
  have t1 : |a - a'| * |b| * |c|
      ≤ (u * |a'| + etaMin / 2) * ((1 + u) * |b'|) * ((1 + u) * |c'| + etaMin / 2) :=
    mul_le_mul (mul_le_mul ha nb (abs_nonneg _) h1) nc (abs_nonneg _) (mul_nonneg h1 h2)
  have t2 : |a'| * |b - b'| * |c| ≤ |a'| * (u * |b'|) * ((1 + u) * |c'| + etaMin / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb A0) nc (abs_nonneg _) (mul_nonneg A0 (mul_nonneg u0 B0))
  have t3 : |a'| * |b'| * |c - c'| ≤ |a'| * |b'| * (u * |c'| + etaMin / 2) :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg A0 B0)
  have id : (u * |a'| + etaMin / 2) * ((1 + u) * |b'|) * ((1 + u) * |c'| + etaMin / 2)
        + |a'| * (u * |b'|) * ((1 + u) * |c'| + etaMin / 2) + |a'| * |b'| * (u * |c'| + etaMin / 2)
      = ((1 + u) ^ 3 - 1) * (|a'| * |b'| * |c'|) + etaMin / 2 * ((u * (1 + u) + u + 1) * (|a'| * |b'|)
          + (1 + u) ^ 2 * (|b'| * |c'|) + etaMin / 2 * (1 + u) * |b'|) := by ring
  have AB : |a'| * |b'| ≤ Λ * β := mul_le_mul aΛ bβ B0 Λ0
  have BC : |b'| * |c'| ≤ Λ * β := by rw [mul_comm Λ β]; exact mul_le_mul bβ cΛ C0 β0
  have Bs : |b'| ≤ Λ * β := bβ.trans (le_mul_of_one_le_left β0 Λ1)
  have c1 : u * (1 + u) + u + 1 ≤ 11 / 10 := by rw [u_eq]; norm_num
  have c2 : (1 + u) ^ 2 ≤ 11 / 10 := by rw [u_eq]; norm_num
  have c3 : etaMin / 2 * (1 + u) ≤ 1 / 20 := by
    have h4 : etaMin ≤ (2 : ℝ) ^ (-10 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h5 : etaMin / 2 ≤ 1 / 40 :=
      (div_le_div_of_nonneg_right h4 zero_le_two).trans (by rw [zpow_neg]; norm_num)
    exact (mul_le_mul h5 (show (1 : ℝ) + u ≤ 2 by have := u_lt_one; linarith only [this])
      (by linarith only [u0]) (by norm_num)).trans (by norm_num)
  have r1 := mul_le_mul c1 AB (mul_nonneg A0 B0) (by norm_num : (0 : ℝ) ≤ 11 / 10)
  have r2 := mul_le_mul c2 BC (mul_nonneg B0 C0) (by norm_num : (0 : ℝ) ≤ 11 / 10)
  have r3 := mul_le_mul c3 Bs B0 (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have rest : etaMin / 2 * ((u * (1 + u) + u + 1) * (|a'| * |b'|) + (1 + u) ^ 2 * (|b'| * |c'|)
        + etaMin / 2 * (1 + u) * |b'|) ≤ 9 / 8 * (β * etaMin * Λ) := by
    have s := add_le_add (add_le_add r1 r2) r3
    have s' := mul_le_mul_of_nonneg_left s (div_nonneg eta0 zero_le_two : 0 ≤ etaMin / 2)
    refine s'.trans (le_of_eq (by ring))
  linarith only [tri, t1, t2, t3, id, rest]

/-- One entry of `left @ X @ right.T`. -/
lemma sandwich_err (M : ArithModel) {m : ℕ} (hm : m ≤ 12) {l : Fin m → Float64Val} {X : Fin m → Fin m → Float64Val}
    {r : Fin m → Float64Val} {res : Float64Val} (h : res ∈ sandwich M l X r) (rf : res.IsFin) {Λ : ℝ} (Λ1 : 1 ≤ Λ)
    (rb : ∀ j, |(r j).val| ≤ 2 * Λ) :
    |res.val - ∑ i, ∑ j, (l i).val * (X i j).val * (r j).val|
      ≤ ((1 + u) ^ (2 * m) - 1) * (∑ i, ∑ j, |(l i).val * (X i j).val * (r j).val|) + 2 ^ 11 * etaMin * Λ := by
  unfold sandwich at h
  obtain ⟨A, hA, h⟩ := Prog.mem_bind.1 h
  have hA' : ∀ j, IsMatmulRealResult M l (fun i => X i j) (A j) := fun j => Prog.mem_any.1 (Prog.mem_each.1 hA j)
  obtain ⟨fin, err⟩ := matmul_err M (Prog.mem_any.1 h) rf
  have e1 := fun j => (matmul_err M (hA' j) (fin j).1).2
  have u0 := u_nonneg
  have eta0 := etaMin_nonneg
  have Λ0 : 0 ≤ Λ := zero_le_one.trans Λ1
  have one : (1 : ℝ) ≤ 1 + u := by linarith only [u0]
  have t1 : 1 ≤ (1 + u) ^ m := one_le_pow₀ one
  have ts : (1 + u) ^ m ≤ 101 / 100 := pow_small (by omega)
  have t2 : (1 + u) ^ (2 * m) = (1 + u) ^ m * (1 + u) ^ m := by rw [two_mul, pow_add]
  have d0 : 0 ≤ (m : ℝ) * etaMin * (1 + u) ^ m :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) eta0) (zero_le_one.trans t1)
  have mR : (m : ℝ) ≤ 12 := by exact_mod_cast hm
  have dle : (m : ℝ) * etaMin * (1 + u) ^ m ≤ 13 * etaMin := by
    have h1 : (m : ℝ) * etaMin * (1 + u) ^ m ≤ 12 * etaMin * (101 / 100) :=
      mul_le_mul (mul_le_mul_of_nonneg_right mR eta0) ts (zero_le_one.trans t1) (mul_nonneg (by norm_num) eta0)
    linarith only [h1, eta0]
  generalize (m : ℝ) * etaMin * (1 + u) ^ m = d at d0 dle err e1
  rw [t2]
  generalize (1 + u) ^ m = t at t1 ts err e1 ⊢
  have s1 : ∑ i, ∑ j, (l i).val * (X i j).val * (r j).val = ∑ j, (∑ i, (l i).val * (X i j).val) * (r j).val := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have s2 : ∑ i, ∑ j, |(l i).val * (X i j).val * (r j).val|
      = ∑ j, (∑ i, |(l i).val * (X i j).val|) * |(r j).val| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => abs_mul _ _
  rw [s1, s2]
  have SB : ∀ j, |∑ i, (l i).val * (X i j).val| ≤ ∑ i, |(l i).val * (X i j).val| :=
    fun j => Finset.abs_sum_le_sum_abs _ _
  have B0 : ∀ j, 0 ≤ ∑ i, |(l i).val * (X i j).val| := fun j => Finset.sum_nonneg fun i _ => abs_nonneg _
  have Ab : ∀ j, |(A j).val| ≤ t * (∑ i, |(l i).val * (X i j).val|) + d := by
    intro j
    have h1 := abs_sub_abs_le_abs_sub (A j).val (∑ i, (l i).val * (X i j).val)
    linarith only [h1, e1 j, SB j]
  have diff : |res.val - ∑ j, (∑ i, (l i).val * (X i j).val) * (r j).val|
      ≤ |res.val - ∑ j, (A j).val * (r j).val|
        + ∑ j, |(A j).val - ∑ i, (l i).val * (X i j).val| * |(r j).val| := by
    refine (abs_sub_le res.val (∑ j, (A j).val * (r j).val) _).trans (add_le_add le_rfl ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [← sub_mul, abs_mul]
  have p1 : ∑ j, |(A j).val * (r j).val|
      ≤ t * (∑ j, (∑ i, |(l i).val * (X i j).val|) * |(r j).val|) + d * ∑ j, |(r j).val| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (Ab j) (abs_nonneg _)).trans (le_of_eq (by ring))
  have p2 : ∑ j, |(A j).val - ∑ i, (l i).val * (X i j).val| * |(r j).val|
      ≤ (t - 1) * (∑ j, (∑ i, |(l i).val * (X i j).val|) * |(r j).val|) + d * ∑ j, |(r j).val| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_right (e1 j) (abs_nonneg _)).trans (le_of_eq (by ring))
  have R0 : 0 ≤ ∑ j, |(r j).val| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have R : ∑ j, |(r j).val| ≤ 24 * Λ := by
    refine (Finset.sum_le_sum fun j _ => rb j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right mR (show 0 ≤ 2 * Λ by linarith only [Λ0])
    linarith only [h1]
  have t0 : 0 ≤ t - 1 := by linarith only [t1]
  have err' := err.trans (add_le_add (mul_le_mul_of_nonneg_left p1 t0) le_rfl)
  have dR : d * ∑ j, |(r j).val| ≤ 13 * etaMin * (24 * Λ) :=
    mul_le_mul dle R R0 (mul_nonneg (by norm_num) eta0)
  have tdR : t * (d * ∑ j, |(r j).val|) ≤ 101 / 100 * (13 * etaMin * (24 * Λ)) :=
    mul_le_mul ts dR (mul_nonneg d0 R0) (by norm_num)
  have dΛ : d ≤ 13 * etaMin * Λ := dle.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) eta0) Λ1)
  have id : (t - 1) * (t * (∑ j, (∑ i, |(l i).val * (X i j).val|) * |(r j).val|) + d * ∑ j, |(r j).val|)
        + d + ((t - 1) * (∑ j, (∑ i, |(l i).val * (X i j).val|) * |(r j).val|) + d * ∑ j, |(r j).val|)
      = (t * t - 1) * (∑ j, (∑ i, |(l i).val * (X i j).val|) * |(r j).val|)
        + t * (d * ∑ j, |(r j).val|) + d := by ring
  have ηΛ : 0 ≤ etaMin * Λ := mul_nonneg eta0 Λ0
  have pw : (2 : ℝ) ^ 11 * etaMin * Λ = 2048 * (etaMin * Λ) := by ring
  linarith only [diff, err', p2, tdR, dΛ, id, ηΛ, pw]

lemma sandwich_nonneg (M : ArithModel) {m : ℕ} (hm : m ≤ 12) {l : Fin m → Float64Val}
    {X : Fin m → Fin m → Float64Val} {r : Fin m → Float64Val} {res : Float64Val} (h : res ∈ sandwich M l X r)
    (rf : res.IsFin) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (rb : ∀ j, |(r j).val| ≤ 2 * Λ) (l0 : ∀ i, 0 ≤ (l i).val)
    (X0 : ∀ i j, 0 ≤ (X i j).val) (r0 : ∀ j, 0 ≤ (r j).val) :
    |res.val - ∑ i, ∑ j, (l i).val * (X i j).val * (r j).val|
      ≤ ((1 + u) ^ (2 * m) - 1) * (∑ i, ∑ j, (l i).val * (X i j).val * (r j).val) + 2 ^ 11 * etaMin * Λ := by
  have e : ∑ i, ∑ j, |(l i).val * (X i j).val * (r j).val| = ∑ i, ∑ j, (l i).val * (X i j).val * (r j).val :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      abs_of_nonneg (mul_nonneg (mul_nonneg (l0 i) (X0 i j)) (r0 j))
  have h' := sandwich_err M hm h rf Λ1 rb
  rwa [e] at h'

end holds.splines
