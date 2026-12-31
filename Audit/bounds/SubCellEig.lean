import Audit.bounds.SubCellSingle

/-!
# `_sub_cell_suprema`, step 9: the eigenvalue at one matrix

The largest and the smallest eigenvalue bound the quadratic form (`rayleigh`). `eig_row` turns the contract of
`extreme_eigenvalues` for the stored symmetric part of nine stored numbers into bounds of the exact quadratic form.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

/-- The quadratic form of a symmetric matrix. -/
def form (a11 a12 a13 a22 a23 a33 : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  a11 * x 0 ^ 2 + a22 * x 1 ^ 2 + a33 * x 2 ^ 2 + 2 * a12 * (x 0 * x 1) + 2 * a13 * (x 0 * x 2) + 2 * a23 * (x 1 * x 2)

private lemma shift_nonneg {A B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsHermitian)
    (h : ∀ ν : ℝ, (ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) - B).det = 0 → 0 ≤ ν) (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ (B.mulVec x) := by
  have p : B.PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro k
    refine h _ ?_
    rw [eig.det_factor hB]
    fin_cases k <;> simp
  have := p.dotProduct_mulVec_nonneg x
  simpa using this

/-- The extreme zeros of `det (t - A)` bound the quadratic form. -/
lemma rayleigh {a11 a12 a13 a22 a23 a33 top bot : ℝ}
    (g : IsGreatest (eig.eigenvalues (eig.sym a11 a12 a13 a22 a23 a33)) top)
    (l : IsLeast (eig.eigenvalues (eig.sym a11 a12 a13 a22 a23 a33)) bot) (x : Fin 3 → ℝ) :
    bot * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ form a11 a12 a13 a22 a23 a33 x ∧
      form a11 a12 a13 a22 a23 a33 x ≤ top * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  set A := eig.sym a11 a12 a13 a22 a23 a33 with hA
  have H : A.IsHermitian := eig.hermitian _ _ _ _ _ _
  have one : (1 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := Matrix.isHermitian_one
  have sm : ∀ t : ℝ, (t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsHermitian := fun t => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  constructor
  · have h := shift_nonneg (A := A) (B := A - bot • 1) (H.sub (sm bot)) (fun ν hν => by
      have : ν + bot ∈ eig.eigenvalues A := by
        change ((ν + bot) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = 0
        rw [← hν]; congr 1; rw [add_smul]; abel
      linarith [l.2 this]) x
    simp [hA, eig.sym, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at h
    unfold form
    linarith
  · have h := shift_nonneg (A := A) (B := top • 1 - A) ((sm top).sub H) (fun ν hν => by
      have : top - ν ∈ eig.eigenvalues A := by
        change ((top - ν) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = 0
        have e : (top - ν) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A
            = -(ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (top • 1 - A)) := by rw [sub_smul]; abel
        rw [e, Matrix.det_neg, hν, mul_zero]
      linarith [g.2 this]) x
    simp [hA, eig.sym, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at h
    unfold form
    linarith

/-- The entries are not above the larger modulus of the two. -/
lemma entries_le {a11 a12 a13 a22 a23 a33 top bot m : ℝ}
    (h : ∀ x : Fin 3 → ℝ, bot * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ form a11 a12 a13 a22 a23 a33 x ∧
      form a11 a12 a13 a22 a23 a33 x ≤ top * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))
    (t : |top| ≤ m) (b : |bot| ≤ m) :
    |a11| ≤ m ∧ |a12| ≤ m ∧ |a13| ≤ m ∧ |a22| ≤ m ∧ |a23| ≤ m ∧ |a33| ≤ m := by
  have t1 := abs_le.1 t
  have b1 := abs_le.1 b
  have e1 := h ![1, 0, 0]
  have e2 := h ![0, 1, 0]
  have e3 := h ![0, 0, 1]
  have p12 := h ![1, 1, 0]
  have n12 := h ![1, -1, 0]
  have p13 := h ![1, 0, 1]
  have n13 := h ![1, 0, -1]
  have p23 := h ![0, 1, 1]
  have n23 := h ![0, 1, -1]
  simp [form] at e1 e2 e3 p12 n12 p13 n13 p23 n23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2,
    p12.1, p12.2, n12.1, n12.2, p13.1, p13.2, n13.1, n13.2, p23.1, p23.2, n23.1, n23.2, t1.1, t1.2, b1.1, b1.2]

/-! ## Six entries of nine numbers -/

def idx (i j : Fin 3) : Fin (partSize 2) := ⟨3 * i.val + j.val, by
  have := i.isLt
  have := j.isLt
  change 3 * i.val + j.val < 9
  omega⟩

variable (M : ArithModel)

/-- One entry of `sym_part`, line 509: `.5 * (grad[3u+v] + grad[3v+u])`. -/
noncomputable def symE (w : Fin (partSize 2) → Float64Val) (i j : Fin 3) : Float64Val :=
  M.mul_rn (lit M (1 / 2)) (M.add_rn (w (idx i j)) (w (idx j i)))

/-- `extreme_eigenvalues(sym_part(grad))` for one matrix. -/
noncomputable def eigRow (w : Fin (partSize 2) → Float64Val) : Prog (Float64Val × Float64Val) :=
  extreme_eigenvalues M (symE M w 0 0) (symE M w 0 1) (symE M w 0 2) (symE M w 1 1) (symE M w 1 2) (symE M w 2 2)

lemma half_val : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
  obtain ⟨f, v⟩ := lit_small M (x := 1 / 2) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  exact ⟨f, by rw [v, rn_of_unbounded M]; exact ⟨1, -1, by norm_num, by norm_num, by norm_num⟩⟩

lemma eta_tiny : etaMin ≤ 1 / 10 ^ 300 := by
  rw [etaMin_eq]
  exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (normal_of_ge le_rfl)

/-- Two roundings of `(a + b) / 2`, in terms of the result. -/
private lemma half_sum_err {s r e q η : ℝ} (q0 : 0 < q) (hη : η ≤ q) (h1 : |s - e| ≤ u * |e|)
    (h2 : |r - 1 / 2 * s| ≤ u * |1 / 2 * s| + η / 2) : |r - e / 2| ≤ 4 * u * |r| + q := by
  have u0 := u_pos
  have u1 : u ≤ 1 / 1000 := u_le16.trans (by norm_num)
  have r0 := abs_nonneg r
  have t0 := abs_nonneg s
  have w0 := abs_nonneg e
  have uq : u * q ≤ q / 1000 := by nlinarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  have a1 : |s| ≤ 201 / 100 * |r| + 2 * q := by
    have h3 : 1 / 2 * |s| ≤ |r| + (u * (1 / 2 * |s|) + η / 2) := by
      have := abs_sub_abs_le_abs_sub (1 / 2 * s) r
      rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    have : u * |s| ≤ 1 / 1000 * |s| := mul_le_mul_of_nonneg_right u1 t0
    linarith
  have a2 : |e| ≤ 101 / 100 * |s| := by
    have h3 : |e| ≤ |s| + u * |e| := by
      have := abs_sub_abs_le_abs_sub e s
      rw [abs_sub_comm] at this
      linarith
    have : u * |e| ≤ 1 / 1000 * |e| := mul_le_mul_of_nonneg_right u1 w0
    linarith
  have t : |r - e / 2| ≤ |r - 1 / 2 * s| + |s - e| / 2 := by
    have : r - e / 2 = (r - 1 / 2 * s) + (s - e) / 2 := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
  have m1 := mul_le_mul_of_nonneg_left a2 u0.le
  have m2 := mul_le_mul_of_nonneg_left a1 u0.le
  have ur : 0 ≤ u * |r| := by positivity
  linarith

lemma symE_err {w : Fin (partSize 2) → Float64Val} {i j : Fin 3} (f : (symE M w i j).IsFin) :
    |(symE M w i j).val - ((w (idx i j)).val + (w (idx j i)).val) / 2|
      ≤ 4 * u * |(symE M w i j).val| + 1 / 10 ^ 300 := by
  have f' := f
  unfold symE at f' ⊢
  obtain ⟨-, sf⟩ := mul_rn_isFin_args M f'
  have h1 := add_rn_rel_err M sf
  have h2 := abs_rn_sub_le M (1 / 2 * (M.add_rn (w (idx i j)) (w (idx j i))).val)
  rw [mul_rn_val M f', (half_val M).2]
  exact half_sum_err (by positivity) eta_tiny h1 h2

/-- Two quadratic forms with close entries. -/
private lemma form_close {a11 a12 a13 a22 a23 a33 b11 b12 b13 b22 b23 b33 δ : ℝ} {x : Fin 3 → ℝ} (δ0 : 0 ≤ δ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (d11 : |a11 - b11| ≤ δ) (d12 : |a12 - b12| ≤ δ) (d13 : |a13 - b13| ≤ δ)
    (d22 : |a22 - b22| ≤ δ) (d23 : |a23 - b23| ≤ δ) (d33 : |a33 - b33| ≤ δ) :
    |form a11 a12 a13 a22 a23 a33 x - form b11 b12 b13 b22 b23 b33 x| ≤ 3 * δ := by
  have term : ∀ d y : ℝ, |d| ≤ δ → |d * y| ≤ δ * |y| := fun d y hd => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg y)
  have t1 := abs_le.1 (term _ (x 0 ^ 2) d11)
  have t2 := abs_le.1 (term _ (x 1 ^ 2) d22)
  have t3 := abs_le.1 (term _ (x 2 ^ 2) d33)
  have t4 := abs_le.1 (term _ (x 0 * x 1) d12)
  have t5 := abs_le.1 (term _ (x 0 * x 2) d13)
  have t6 := abs_le.1 (term _ (x 1 * x 2) d23)
  rw [abs_of_nonneg (sq_nonneg _)] at t1 t2 t3
  have cs : ∀ y z : ℝ, 2 * |y * z| ≤ y ^ 2 + z ^ 2 := fun y z => by
    rw [abs_mul]; nlinarith [sq_nonneg (|y| - |z|), sq_abs y, sq_abs z]
  have a := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (cs (x 0) (x 1)) (cs (x 0) (x 2))) (cs (x 1) (x 2))) δ0
  have b : δ * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = δ := by rw [hx, mul_one]
  have e : form a11 a12 a13 a22 a23 a33 x - form b11 b12 b13 b22 b23 b33 x
      = (a11 - b11) * x 0 ^ 2 + (a22 - b22) * x 1 ^ 2 + (a33 - b33) * x 2 ^ 2 + 2 * ((a12 - b12) * (x 0 * x 1))
        + 2 * ((a13 - b13) * (x 0 * x 2)) + 2 * ((a23 - b23) * (x 1 * x 2)) := by unfold form; ring
  rw [e, abs_le]
  constructor
  · linarith only [t1.1, t2.1, t3.1, t4.1, t5.1, t6.1, a, b]
  · linarith only [t1.2, t2.2, t3.2, t4.2, t5.2, t6.2, a, b]

lemma quad_form (w : Fin (partSize 2) → ℝ) (x : Fin 3 → ℝ) :
    quad (WithLp.toLp 2 w) x = form ((w (idx 0 0) + w (idx 0 0)) / 2) ((w (idx 0 1) + w (idx 1 0)) / 2)
      ((w (idx 0 2) + w (idx 2 0)) / 2) ((w (idx 1 1) + w (idx 1 1)) / 2) ((w (idx 1 2) + w (idx 2 1)) / 2)
      ((w (idx 2 2) + w (idx 2 2)) / 2) x := by
  have e : quad (WithLp.toLp 2 w) x = ∑ i : Fin 3, ∑ j : Fin 3, x i * w (idx i j) * x j := rfl
  rw [e]
  unfold form
  simp only [Fin.sum_univ_three]
  ring

/-- The arithmetic of `eig_row`: `m` the exact larger modulus, `B` the stored one. -/
private lemma eig_arith {m B δ τ top bot l1 l2 q s : ℝ} (τ0 : 0 < τ) (m0 : 0 ≤ m)
    (hδ : δ = 4 * u * m + τ / 100)
    (mle : m ≤ B + (53 / 10 ^ 9 * m + τ)) (a1 : |l1 - top| ≤ 53 / 10 ^ 9 * m + τ)
    (a2 : |l2 - bot| ≤ 53 / 10 ^ 9 * m + τ) (r : bot ≤ s ∧ s ≤ top) (c : |s - q| ≤ 3 * δ) :
    q ≤ l1 + 54 / 10 ^ 9 * B + 10 * τ ∧ -q ≤ -l2 + 54 / 10 ^ 9 * B + 10 * τ := by
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  have um : u * m ≤ 1 / 10 ^ 15 * m := mul_le_mul_of_nonneg_right u1 m0
  norm_num at um mle a1 a2 ⊢
  have c := abs_le.1 c
  have a1 := abs_le.1 a1
  have a2 := abs_le.1 a2
  constructor
  · linarith only [c.1, a1.1, r.2, um, mle, m0, τ0, hδ]
  · linarith only [c.2, a2.2, r.1, um, mle, m0, τ0, hδ]

/-- The exact quadratic form of nine stored numbers, from the two results of `extreme_eigenvalues`. -/
lemma eig_row {w : Fin (partSize 2) → Float64Val} {out : Float64Val × Float64Val} (h : out ∈ eigRow M w)
    (f : out.1.IsFin) :
    out.2.IsFin ∧ -(1 / 10 ^ 138) ≤ max out.1.val (-out.2.val) ∧
    ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      quad (WithLp.toLp 2 fun i => (w i).val) x ≤ out.1.val + 54 / 10 ^ 9 * max out.1.val (-out.2.val) + 1 / 10 ^ 138 ∧
      -quad (WithLp.toLp 2 fun i => (w i).val) x
        ≤ -out.2.val + 54 / 10 ^ 9 * max out.1.val (-out.2.val) + 1 / 10 ^ 138 := by
  obtain ⟨-, both, -, fin⟩ := extreme_eigenvalues.contract M h
  obtain ⟨⟨f11, f12, f13, f22, f23, f33⟩, top, bot, g, l, e1, e2⟩ := fin f
  have ray := rayleigh g l
  set m := max |top| |bot| with hm
  obtain ⟨m11, m12, m13, m22, m23, m33⟩ := entries_le ray (le_max_left _ _) (le_max_right _ _)
  have m0 : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have bt : bot ≤ top := l.2 g.1
  have mB : m ≤ max top (-bot) := by
    refine max_le (abs_le.2 ⟨?_, le_max_left _ _⟩) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [le_max_right top (-bot)]
    · linarith [le_max_right top (-bot)]
    · exact bt.trans (le_max_left _ _)
  set B := max out.1.val (-out.2.val) with hB
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / 10 ^ 139 := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have p138 : (1 : ℝ) / 10 ^ 138 = 10 * τ := by
    rw [hτ, show (10 : ℝ) ^ 139 = 10 * 10 ^ 138 by ring]; field_simp
  have p300 : (1 : ℝ) / 10 ^ 300 ≤ τ / 100 := by
    rw [hτ, div_div, show (10 : ℝ) ^ 139 * 100 = 10 ^ 141 by norm_num]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [← hτ] at e1 e2
  rw [p138]
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have mle : m ≤ B + (53 / 10 ^ 9 * m + τ) := by
    refine mB.trans (max_le ?_ ?_)
    · linarith only [a1.1, le_max_left out.1.val (-out.2.val), hB]
    · linarith only [a2.2, le_max_right out.1.val (-out.2.val), hB]
  refine ⟨both.1 f, by norm_num at mle ⊢; linarith only [mle, m0, τ0], fun x hx => ?_⟩
  have r := ray x
  rw [Fin.sum_univ_three] at hx
  rw [hx, mul_one, mul_one] at r
  have u0 := u_pos
  have er : ∀ i j, (symE M w i j).IsFin → |(symE M w i j).val| ≤ m →
      |(symE M w i j).val - ((w (idx i j)).val + (w (idx j i)).val) / 2| ≤ 4 * u * m + τ / 100 := fun i j fij hij =>
    (symE_err M fij).trans (add_le_add (mul_le_mul_of_nonneg_left hij (by positivity)) p300)
  have close := form_close (x := x) (by positivity) hx (er 0 0 f11 m11) (er 0 1 f12 m12) (er 0 2 f13 m13)
    (er 1 1 f22 m22) (er 1 2 f23 m23) (er 2 2 f33 m33)
  rw [← quad_form (fun i => (w i).val) x] at close
  exact eig_arith τ0 m0 rfl mle e1 e2 r close

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.eig_row
