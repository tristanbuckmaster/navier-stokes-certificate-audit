import Audit.cells.FrequencyForm
import Audit.cells.FrequencyFormBlockAux
import Audit.cells.FrequencyFormGram

/-!
# Proof of `FrequencyForm.block.Contract` (statement in `FrequencyForm.lean`)

`L` is any factor. `Nn` encloses `N = X (W D W) X*` with `X` the matrix of `L` and `W` the diagonal of the weights,
and the line sums of `N` are at most `1 + eps`. So `u = W X* v / (1 + eps)` with `v = X W B z` gives
`2 Re u* B z - u* D u ≥ (1 - eps) |v|²`. The integers `q` differ from `t (X W B)ᵀ` (with `t = 1 - eps - 2⁻³⁶`) by the
radii of the balls and by the change of `quantise`, and the loss taken off the diagonal pays for that difference.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open cells.band_closing (LineSumsLe)
open scoped Matrix ComplexOrder

namespace cells.elimination

open cells.elimination.blockAux

/-! ### The steps -/

/-- Lines 473-476: the line sums of `N` are at most `1 + eps`, and `eps` is small. -/
private lemma line_bound (M : ArithModel) {nu : ℕ} (Nn : BallMat .complex nu nu) (V : Matrix (Fin nu) (Fin nu) ℂ)
    (eNn : EnclosesMat (k := .complex) Nn V) (norm : Float64Val) (hnorm : norm ∈ _line_sums_bound M Nn)
    (nu13 : nu < 8192) (vfin : (M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))).IsFin)
    (eps : ℝ) (heps : eps = max ((M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))).val - 1) 0)
    (eps6 : eps < (lit M (1 / 10 ^ 6)).val) : LineSumsLe V (1 + eps) ∧ eps ≤ 1 / 1024 := by
  have h40 : (lit M (1 + (2 : ℝ) ^ (-40 : ℤ))).IsFin
      ∧ (lit M (1 + (2 : ℝ) ^ (-40 : ℤ))).val = 1 + (2 : ℝ) ^ (-40 : ℤ) :=
    lit_exact M (2 ^ 40 + 1) (-40) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  have nfin : norm.IsFin := (mul_rn_isFin_args M vfin).1
  have vval : (M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))).val
      = M.rn (norm.val * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by rw [mul_rn_val M vfin, h40.2]
  have eps0 : 0 ≤ eps := heps ▸ le_max_right _ _
  have order : nu ≤ 2 ^ 20 := le_trans nu13.le (by norm_num)
  have big1 : (M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))).val ≤ 1 + eps := by
    have := le_max_left ((M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))).val - 1) 0
    linarith
  have lsc := (_line_sums_bound.contract M eNn order hnorm).2 nfin
  have mono : ∀ b : ℝ, b ≤ 1 + eps → LineSumsLe V b → LineSumsLe V (1 + eps) :=
    fun b hb h => ⟨fun i => (h.1 i).trans hb, fun j => (h.2 j).trans hb⟩
  constructor
  · rcases lt_or_ge norm.val ((2 : ℝ) ^ (-1022 : ℤ)) with small | big
    · have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      exact mono _ (by linarith) (lsc.2.2.1 small)
    · have h := lsc.2.2.2.2 nu13 big
      rw [← vval] at h
      exact mono _ big1 h
  · have l6 := lit_val M (x := 1 / 10 ^ 6) (le_omega (by rw [abs_of_pos (by norm_num)]; norm_num))
    have ten : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num
    rw [← ten]
    refine le_trans eps6.le (l6.2.le.trans (rn_le_of_le M ?_ (by norm_num)))
    exact (isFloat64_zpow (by norm_num) (by norm_num)).1

/-- The choice `u = W X* v / (1 + eps)` with `v = X W B z`. -/
private lemma choose_u {n nu : ℕ} (X W Dw D : Matrix (Fin nu) (Fin nu) ℂ) (B : Matrix (Fin nu) (Fin n) ℂ)
    (z : Fin n → ℂ) (eps : ℝ) (eps0 : 0 ≤ eps) (WH : Wᴴ = W) (DwW : Dw = W * D * W)
    (ls : LineSumsLe (X * Dw * Xᴴ) (1 + eps)) :
    ∃ uu : Fin nu → ℂ, (1 - eps) * ∑ i, ‖((X * (W * B)) *ᵥ z) i‖ ^ 2
      ≤ 2 * (star uu ⬝ᵥ (B *ᵥ z)).re - Cells.qf D uu := by
  obtain ⟨v, hv⟩ : ∃ v, v = (X * (W * B)) *ᵥ z := ⟨_, rfl⟩
  rw [← hv]
  set a : ℝ := 1 / (1 + eps) with ha
  have a0 : 0 ≤ a := by positivity
  have ne1 : (1 + eps) ≠ 0 := by positivity
  have a1 : a * (1 + eps) = 1 := by rw [ha]; field_simp
  have a2 : 1 - eps ≤ a := by
    rw [ha, le_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = Xᴴ *ᵥ v := ⟨_, rfl⟩
  set V2 : ℝ := ∑ i, ‖v i‖ ^ 2 with hV2
  have V0 : 0 ≤ V2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have vv : (star v ⬝ᵥ v).re = V2 := by
    rw [hV2]
    simp only [dotProduct, Pi.star_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have pull : ∀ (Q : Matrix (Fin nu) (Fin nu) ℂ) (p r : Fin nu → ℂ), star (Q *ᵥ p) ⬝ᵥ r = star p ⬝ᵥ (Qᴴ *ᵥ r) := by
    intro Q p r
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  refine ⟨(a : ℂ) • (W *ᵥ y), ?_⟩
  have cross : (star ((a : ℂ) • (W *ᵥ y)) ⬝ᵥ (B *ᵥ z)).re = a * V2 := by
    have h : star (W *ᵥ y) ⬝ᵥ (B *ᵥ z) = star v ⬝ᵥ v := by
      rw [pull, WH, hy, pull, Matrix.conjTranspose_conjTranspose]
      congr 1
      rw [hv]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [star_smul, smul_dotProduct, h, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.re_ofReal_mul, vv]
  have quad : Cells.qf D ((a : ℂ) • (W *ᵥ y)) ≤ a * V2 := by
    have h1 : Cells.qf D ((a : ℂ) • (W *ᵥ y)) = a ^ 2 * Cells.qf (X * Dw * Xᴴ) v := by
      have h2 : star (W *ᵥ y) ⬝ᵥ (D *ᵥ (W *ᵥ y)) = star v ⬝ᵥ ((X * Dw * Xᴴ) *ᵥ v) := by
        rw [pull, WH, hy, pull, Matrix.conjTranspose_conjTranspose, DwW]
        congr 1
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      unfold Cells.qf
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h2, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    have h3 := qf_le_of_line_sums ls v
    rw [h1]
    calc a ^ 2 * Cells.qf (X * Dw * Xᴴ) v ≤ a ^ 2 * ((1 + eps) * V2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = a * (a * (1 + eps)) * V2 := by ring
      _ = a * V2 := by rw [a1, mul_one]
  have s2 : (1 - eps) * V2 ≤ a * V2 := mul_le_mul_of_nonneg_right a2 V0
  rw [cross]
  linarith

/-- The columns of the integer factor against `t` times the exact one. -/
private lemma total_bound {m n : ℕ} (q Kex : Fin m → Fin n → ℂ) (v : Fin m → ℂ) (z : Fin n → ℂ) (eps : ℝ)
    (eps0 : 0 ≤ eps) (small : eps ≤ 1 / 1024) (loss : Fin n → ℝ)
    (Kz : ∀ a, ∑ i, Kex a i * z i = ((1 - eps - (2 : ℝ) ^ (-36 : ℤ) : ℝ) : ℂ) * v a)
    (col : ∀ i, (1 + 2 ^ 36) * n * (∑ a, ‖q a i - Kex a i‖ ^ 2) ≤ loss i) :
    ∑ a, ‖∑ i, q a i * z i‖ ^ 2 ≤ (1 - eps) * ∑ a, ‖v a‖ ^ 2 + ∑ i, loss i * ‖z i‖ ^ 2 := by
  have eta : (2 : ℝ) ^ (-36 : ℤ) = 1 / 68719476736 := by norm_num
  set t : ℝ := 1 - eps - (2 : ℝ) ^ (-36 : ℤ) with ht
  have t0 : 0 ≤ t := by rw [ht, eta]; linarith
  set η : ℝ := (2 : ℝ) ^ (-36 : ℤ) with hη
  have η0 : 0 < η := by positivity
  have Kq : ∀ a, ∑ i, q a i * z i = (t : ℂ) * v a + ∑ i, (q a i - Kex a i) * z i := by
    intro a
    rw [← Kz a, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have tfac : (1 + η) * t ^ 2 ≤ 1 - eps := by
    have h1 : (1 + η) * t ≤ 1 := by
      have : (1 + η) * t = 1 - eps - eps * η - η ^ 2 := by rw [ht]; ring
      rw [this]
      nlinarith [mul_nonneg eps0 η0.le, sq_nonneg η]
    have h2 : t ≤ 1 - eps := by rw [ht]; linarith
    calc (1 + η) * t ^ 2 = ((1 + η) * t) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right h1 t0
      _ ≤ 1 - eps := by rw [one_mul]; exact h2
  have inv : 1 + 1 / η = 1 + 2 ^ 36 := by
    show 1 + 1 / (2 : ℝ) ^ (-36 : ℤ) = 1 + 2 ^ 36
    norm_num
  have one : ∀ a, ‖∑ i, q a i * z i‖ ^ 2
      ≤ (1 - eps) * ‖v a‖ ^ 2 + (1 + 2 ^ 36) * ‖∑ i, (q a i - Kex a i) * z i‖ ^ 2 := by
    intro a
    rw [Kq a, ← inv]
    refine (norm_add_sq_split _ _ η η0).trans (add_le_add ?_ le_rfl)
    have nt : ‖(t : ℂ) * v a‖ = t * ‖v a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t0]
    rw [nt, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right tfac (sq_nonneg _)
  refine (Finset.sum_le_sum fun a _ => one a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have c := sum_column_bound (fun a i => q a i - Kex a i) z
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (col i) (sq_nonneg ‖z i‖)
  calc (1 + 2 ^ 36) * (n : ℝ) * (‖z i‖ ^ 2 * ∑ a, ‖q a i - Kex a i‖ ^ 2)
      = (1 + 2 ^ 36) * n * (∑ a, ‖q a i - Kex a i‖ ^ 2) * ‖z i‖ ^ 2 := by ring
    _ ≤ _ := h

open Classical in
/-- The loss of one column pays for the radii of the balls and for the change of `quantise`. -/
private lemma col_bound (M : ArithModel) {n nu : ℕ} (hn : n < 2 ^ 22) (K : BallMat .complex n nu)
    (Kex : Matrix (Fin n) (Fin nu) ℂ) (eK : EnclosesMat (k := .complex) K Kex) (e : Fin n → Float64Val)
    (he : e ∈ FrequencyForm.calls.row_norms M K) (Q : Fin n → Fin nu → ℂ) (qe : Fin n → Float64Val)
    (qfin : ∀ i a, (PairOf.ofBall (k := .complex) (K i a)).IsFin)
    (qerr : ∀ i, (qe i).IsFin →
      Real.sqrt (∑ a, ‖(PairOf.ofBall (k := .complex) (K i a)).val - Q i a‖ ^ 2) ≤ (qe i).val)
    (i : Fin n) (y x c : Float64Val)
    (hy : y = M.mul_rn (M.add_rn (e i) (qe i)) (lit M (1 + (2 : ℝ) ^ (-50 : ℤ))))
    (hc : c = lit M ((2 : ℝ) ^ (-600 : ℤ)))
    (hx : x = M.mul_rn (M.mul_rn y y)
      (M.mul_rn (M.mul_rn (lit M (201 / 100 * 2 ^ 36)) (lit M n)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))))
    (fin : (if x.lt c then c else x).IsFin) :
    (1 + 2 ^ 36) * n * (∑ a, ‖Q i a - Kex i a‖ ^ 2) ≤ (if x.lt c then c else x).val := by
  have e0 : (e i).IsFin → 0 ≤ (e i).val := fun h => le_trans (Real.sqrt_nonneg _) (FrequencyForm.calls.row_norms.contract M he i h).2
  have q0 : (qe i).IsFin → 0 ≤ (qe i).val := fun h => le_trans (Real.sqrt_nonneg _) (qerr i h)
  obtain ⟨ef, qf', bound⟩ := loss_ok M (n := n) (by have := i.isLt; omega) hn (e i) (qe i) e0 q0 y x c hy hc hx fin
  have rowE := FrequencyForm.calls.row_norms.contract M he i ef
  have sq_of : ∀ (S c : ℝ), 0 ≤ c → Real.sqrt S ≤ c → S ≤ c ^ 2 := fun S c hc h => (Real.sqrt_le_left hc).1 h
  have s1 : ∑ a, (K i a).rad.val ^ 2 ≤ (e i).val ^ 2 := sq_of _ _ (e0 ef) rowE.2
  have s2 : ∑ a, ‖(PairOf.ofBall (k := .complex) (K i a)).val - Q i a‖ ^ 2 ≤ (qe i).val ^ 2 :=
    sq_of _ _ (q0 qf') (qerr i qf')
  have one : ∀ a, ‖Q i a - Kex i a‖ ^ 2
      ≤ 2 * (‖(PairOf.ofBall (k := .complex) (K i a)).val - Q i a‖ ^ 2 + (K i a).rad.val ^ 2) := by
    intro a
    obtain ⟨p, hp⟩ : ∃ p, p = (PairOf.ofBall (k := .complex) (K i a)).val := ⟨_, rfl⟩
    rw [← hp]
    have er : ‖Kex i a - p‖ ≤ (K i a).rad.val := by
      rw [hp]
      exact ofBall_error (K i a) (Kex i a) (eK i a) (qfin i a) (rowE.1 a)
    have tri : ‖Q i a - Kex i a‖ ≤ ‖p - Q i a‖ + (K i a).rad.val := by
      have h := norm_sub_le_norm_sub_add_norm_sub (Q i a) p (Kex i a)
      rw [norm_sub_rev (Q i a) p, norm_sub_rev p (Kex i a)] at h
      linarith
    have r0 : 0 ≤ (K i a).rad.val := le_trans (norm_nonneg _) er
    nlinarith [mul_le_mul tri tri (norm_nonneg _) (add_nonneg (norm_nonneg _) r0),
      sq_nonneg (‖p - Q i a‖ - (K i a).rad.val)]
  have S : ∑ a, ‖Q i a - Kex i a‖ ^ 2 ≤ 2 * ((e i).val + (qe i).val) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun a _ => one a) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have eq0 := mul_nonneg (e0 ef) (q0 qf')
    have sq : ((e i).val + (qe i).val) ^ 2
        = (e i).val ^ 2 + 2 * ((e i).val * (qe i).val) + (qe i).val ^ 2 := by ring
    linarith
  exact (mul_le_mul_of_nonneg_left S (by positivity : (0 : ℝ) ≤ (1 + 2 ^ 36) * n)).trans bound

/-- `add_to_diagonal` changes the diagonal only. -/
private lemma form_diag {n : ℕ} (P G : PairMat .complex n n) (off : ∀ i j, j < i → (P i j).val = (G i j).val)
    (z : Fin n → ℂ) :
    Cells.qf P.herm z = Cells.qf G.herm z + ∑ i, ((P i i).val.re - (G i i).val.re) * ‖z i‖ ^ 2 := by
  have herm_eq : P.herm = G.herm + Matrix.diagonal (fun i => (((P i i).val.re - (G i i).val.re : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, PairMat.herm, Cells.herm, PairMat.exact]
    rcases lt_trichotomy j i with h | h | h
    · rw [if_pos h, if_pos h, Matrix.diagonal_apply_ne _ (ne_of_gt h), add_zero]
      exact off i j h
    · subst h
      simp only [lt_irrefl, if_false, Matrix.diagonal_apply_eq]
      push_cast
      ring
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_neg (not_lt.2 h.le), if_pos h,
        Matrix.diagonal_apply_ne _ (ne_of_lt h), add_zero, off j i h]
  rw [herm_eq, bqf_add, bqf_diag]

/-- `D(ω)` scaled by the weights: the two sides agree, because `C_2` has no entry between two frequencies. -/
private lemma scaled_D {nu : ℕ} (s w : Fin nu → ℂ) (F0 E0 H0 : Matrix (Fin nu) (Fin nu) ℂ)
    (blockH : ∀ i j, H0 i j ≠ 0 → s i = s j) :
    (Matrix.of fun i j => (s i * s i * H0 i j - F0 i j - s i * E0 i j - E0ᴴ i j * s j) * w i * w j)
      = Matrix.diagonal w * (Matrix.diagonal s * H0 * Matrix.diagonal s - F0 - Matrix.diagonal s * E0
          - E0ᴴ * Matrix.diagonal s) * Matrix.diagonal w := by
  ext i j
  have hh : s i * s i * H0 i j = s i * H0 i j * s j := by
    by_cases hz : H0 i j = 0
    · simp [hz]
    · rw [blockH i j hz]
      ring
  simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
  rw [hh]
  ring

/-! ### The function -/

theorem FrequencyForm.block.contract : FrequencyForm.block.Contract := by
  intro M Lb hO clampNaN hL6 frexpExp hFrexp hL11 B1 B2 fits1 fits2 n nu hn Bx Ut Cxt D0 Cu CuH C2 ω A0 U0 C0 F0 E0
    H0 hF0 hH0 blockH hBx eUt eCxt eD0 eCu eCuH eC2 Pm run Pfin Om B D z
  unfold FrequencyForm.block at run
  obtain ⟨o, ho, w, hw, Dm, hDm, L, -, LD, hLD, Nn, hNn, norm, hnorm, u1, vfin, u2, ⟨eps6, nu13⟩, Bt, hBt, K, hK,
    e, he, q, hq, G, hG, u3, hnf, PA, hP, heq⟩ := run
  rw [Prog.mem_pure, Prod.mk.injEq] at heq
  obtain ⟨rfl, flags⟩ := heq
  have fl := flags.symm
  simp only [Bool.or_eq_false_iff] at fl
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fl
  obtain ⟨s, hsdef⟩ : ∃ s : Fin nu → ℂ, s = fun i => ((ω i : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨ww, hww⟩ : ∃ ww : Fin nu → ℂ, ww = fun i => ((w i).val : ℂ) := ⟨_, rfl⟩
  have hs : ∀ i, BallOf.Encloses (k := .real) (o i) (s i) := fun i =>
    ⟨by rw [hsdef]; exact (arith.balls.rational_to_ball.contract M _ (ho i)).2.2.2.2.2.2.1, by rw [hsdef]; simp⟩
  have sreal : ∀ i, star (s i) = s i := fun i => by rw [hsdef]; exact Complex.conj_ofReal _
  have wreal : ∀ i, star (ww i) = ww i := fun i => by rw [hww]; exact Complex.conj_ofReal _
  have eOm : Om = Matrix.diagonal s := by rw [hsdef] <;> rfl
  have eB : B = U0 + Matrix.diagonal s * C0 := by rw [← eOm] <;> rfl
  have eD : D = Matrix.diagonal s * H0 * Matrix.diagonal s - F0 - Matrix.diagonal s * E0
      - E0ᴴ * Matrix.diagonal s := by rw [← eOm] <;> rfl
  have OmH : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext sreal)
  have WH : (Matrix.diagonal ww)ᴴ = Matrix.diagonal ww := by
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext wreal)
  have DH : D.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [eD]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, OmH, hF0.eq,
      hH0.eq, Matrix.mul_assoc]
    abel
  obtain ⟨Dw, hDw⟩ : ∃ Dw : Matrix (Fin nu) (Fin nu) ℂ, Dw = Matrix.of fun i j =>
      (s i * s i * H0 i j - F0 i j - s i * E0 i j - E0ᴴ i j * s j) * ((w i).val : ℂ) * ((w j).val : ℂ) := ⟨_, rfl⟩
  have eDm : EnclosesMat (k := .complex) Dm Dw := by
    rw [hDw]
    exact FrequencyForm.calls.evaluate_WDW.contract M hDm s F0 E0 E0ᴴ H0 hs eD0 eCu eCuH eC2
  have DwW : Dw = Matrix.diagonal ww * D * Matrix.diagonal ww := by
    have h := scaled_D s ww F0 E0 H0 (fun i j hz => by rw [hsdef]; simp only [blockH i j hz])
    rw [← eD] at h
    rw [hDw, ← h, hww] <;> rfl
  have DwH : Dw.IsHermitian := by
    have h := Matrix.isHermitian_mul_mul_conjTranspose (Matrix.diagonal ww) DH
    rwa [WH, ← DwW] at h
  have eL : EnclosesMat (BallBackend.data L) L.exact := (BallBackend.data.contract L).2.1
  have eDc : EnclosesMat (k := .complex) (fun i j => BallOf.conj (Dm i j)) (Dw.map star) :=
    fun i j => BallOf.conj_encloses (eDm i j)
  have eLc : EnclosesMat (k := .complex) (fun i j => BallOf.conj (BallBackend.data L i j)) (L.exact.map star) :=
    fun i j => BallOf.conj_encloses (eL i j)
  have eLD := (BallBackend.product_nt.contract M B1 fits1 hLD f1 eL eDc).1
  have tD : (Dw.map star)ᵀ = Dw := by
    ext i j
    have h := congrFun (congrFun DwH.eq i) j
    simpa using h
  rw [tD] at eLD
  have eNn := (BallBackend.product_nt.contract M B1 fits1 hNn f2 eLD eLc).1
  have tX : (L.exact.map star)ᵀ = L.exactᴴ := rfl
  rw [tX] at eNn
  -- the line sums
  obtain ⟨eps, heps⟩ : ∃ eps : ℝ, eps = max ((M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))).val - 1) 0 :=
    ⟨_, rfl⟩
  have eps0 : 0 ≤ eps := heps ▸ le_max_right _ _
  obtain ⟨ls, eps_small⟩ := line_bound M _ (L.exact * Dw * L.exactᴴ) eNn norm hnorm nu13 vfin eps heps
    (by rw [heps]; exact eps6)
  obtain ⟨uu, choice⟩ := choose_u L.exact (Matrix.diagonal ww) Dw D B z eps eps0 WH DwW ls
  -- the factor
  obtain ⟨Bex, hBex⟩ : ∃ Bex : Matrix (Fin n) (Fin nu) ℂ, Bex = Matrix.of fun a j =>
      (U0ᵀ a j + C0ᵀ a j * s j) * ((w j).val : ℂ) * ((1 - eps - (2 : ℝ) ^ (-36 : ℤ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have eBt : EnclosesMat (k := .complex) Bt Bex := by
    have et : (((1 - max (ratOf (M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))) - 1) 0 - 1 / 2 ^ 36 : ℚ)) : ℝ)
        = 1 - eps - (2 : ℝ) ^ (-36 : ℤ) := by
      rw [heps, zpow_neg, one_div]
      push_cast [ratOf_val]
      norm_num
    have h := FrequencyForm.calls.evaluate_Bt.contract M hBt s U0ᵀ C0ᵀ hs eUt eCxt
    rw [et] at h
    rw [hBex]
    exact h
  have eK := (BallBackend.product_nt.contract M B2 fits2 hK f3 eBt eL).1
  have KexB : Bex * L.exactᵀ
      = ((1 - eps - (2 : ℝ) ^ (-36 : ℤ) : ℝ) : ℂ) • (L.exact * (Matrix.diagonal ww * B))ᵀ := by
    have h1 : Bex = ((1 - eps - (2 : ℝ) ^ (-36 : ℤ) : ℝ) : ℂ) • (Matrix.diagonal ww * B)ᵀ := by
      ext a j
      rw [hBex, eB, hww]
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.diagonal_mul,
        Matrix.add_apply]
      ring
    rw [h1, Matrix.smul_mul, ← Matrix.transpose_mul]
  have Kz : ∀ a, ∑ i, (Bex * L.exactᵀ) i a * z i
      = ((1 - eps - (2 : ℝ) ^ (-36 : ℤ) : ℝ) : ℂ) * ((L.exact * (Matrix.diagonal ww * B)) *ᵥ z) a := by
    intro a
    rw [KexB]
    simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]
  -- the stored numbers
  obtain ⟨Gfin, off, diag⟩ := FrequencyForm.calls.add_to_diagonal.contract M hP Pfin
  have Bfin : Bx.LowerFin :=
    arith.front.gram_lower_bound.finite_addend M Lb hO clampNaN hL6 frexpExp hFrexp hL11 _ Bx 72 2 G hG Gfin
  obtain ⟨im0, below⟩ := hBx Bfin
  have gram := (arith.front.gram_lower_bound.contract M Lb hO clampNaN hL6 frexpExp hFrexp hL11 (k := .complex) hn
    (show nu < 2 ^ 31 from lt_trans nu13 (by norm_num)) (fun a i => q.1 i a) (some Bx) 72 2 G hG
    (fun e' he' i => by cases he'; exact im0 i) hnf Gfin).1 z
  have gE : ((some Bx).map PairMat.herm).getD 0 = Bx.herm := rfl
  rw [gE] at gram
  obtain ⟨qfin, qerr⟩ := FrequencyForm.calls.to_integers_quantise.contract M hq f4
  have col : ∀ i : Fin n, (1 + 2 ^ 36) * n * (∑ a, ‖(q.1 i a).val - (Bex * L.exactᵀ) i a‖ ^ 2)
      ≤ (G.mat i i).val.re - (Pm i i).val.re := by
    intro i
    obtain ⟨lf, lle⟩ := diag i
    have h := col_bound M hn K.1 (Bex * L.exactᵀ) eK e he (fun i a => (q.1 i a).val) q.2.1 qfin qerr i
      _ _ _ rfl rfl rfl lf
    dsimp only at lle h
    linarith
  have total := total_bound (fun a i => (q.1 i a).val) (fun a i => (Bex * L.exactᵀ) i a)
    ((L.exact * (Matrix.diagonal ww * B)) *ᵥ z) z eps eps0 eps_small
    (fun i => (G.mat i i).val.re - (Pm i i).val.re) Kz col
  have gram' : Cells.qf G.mat.herm z ≤ Cells.qf Bx.herm z + ∑ a, ‖∑ i, (q.1 i a).val * z i‖ ^ 2 := gram
  refine ⟨uu, ?_⟩
  have s1 : ∑ i, ((Pm i i).val.re - (G.mat i i).val.re) * ‖z i‖ ^ 2
      = -∑ i, ((G.mat i i).val.re - (Pm i i).val.re) * ‖z i‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have s3 := below z
  have t' : ∑ a, ‖∑ i, (q.1 i a).val * z i‖ ^ 2
      ≤ (1 - eps) * ∑ a, ‖((L.exact * (Matrix.diagonal ww * B)) *ᵥ z) a‖ ^ 2
        + ∑ i, ((G.mat i i).val.re - (Pm i i).val.re) * ‖z i‖ ^ 2 := total
  have c' : (1 - eps) * ∑ a, ‖((L.exact * (Matrix.diagonal ww * B)) *ᵥ z) a‖ ^ 2
      ≤ 2 * (star uu ⬝ᵥ (B *ᵥ z)).re - Cells.qf D uu := choice
  rw [form_diag Pm G.mat off z, s1]
  linarith only [gram', t', c', s3]

/-- The hypotheses of `block.Contract` on the two backend objects can hold. The others are those of
`block.exists_example`. -/
theorem FrequencyForm.block.exists_backends : ∃ B1 B2 : arith.MatrixCallsLong.Backend,
    arith.MatrixCallsLong.BackendFits B1 ∧ arith.MatrixCallsLong.BackendFits B2 := by
  obtain ⟨B1, -, h1⟩ := arith.MatrixCallsLong.BackendFits.exists_backend false
  exact ⟨B1, B1, h1, h1⟩

end cells.elimination

#print axioms arith.front.gram_lower_bound.finite_addend
#print axioms cells.elimination.FrequencyForm.block.contract
#print axioms cells.elimination.FrequencyForm.block.exists_backends
