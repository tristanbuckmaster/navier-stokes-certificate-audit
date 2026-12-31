import Audit.cells.FrequencyForm

/-!
# Proofs for `FrequencyForm` (`cells/elimination.py`), statements in `FrequencyForm.lean`

Proved: `FrequencyForm.blocks.contract` (the statement `blocks.Contract`), `FrequencyForm.__init__.member_contract`
(conclusion 4 of the page, the enclosures of one mode), and that the hypotheses of the statements can hold together.
Proved elsewhere: `__init__.Contract` in `FrequencyFormInit.lean` and `block.Contract` in `FrequencyFormBlock.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open scoped Matrix ComplexOrder

namespace cells.elimination

open private hermLower_encloses from Audit.cells.elimination

/-! ### Proofs -/

open arith.front (form_below_ball eliminate_front)

private lemma qf_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A + B) x = Cells.qf A x + Cells.qf B x := by
  simp [Cells.qf, Matrix.add_mulVec, dotProduct_add]

private lemma qf_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A - B) x = Cells.qf A x - Cells.qf B x := by
  simp [Cells.qf, Matrix.sub_mulVec, dotProduct_sub]

private lemma qf_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf ((c : ℂ) • A) x = c * Cells.qf A x := by
  simp [Cells.qf, Matrix.smul_mulVec, dotProduct_smul]

/-- `x* (B* W B) x = (B x)* W (B x)`. -/
private lemma qf_congr {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m) (Fin m) ℂ) (x : Fin n → ℂ) :
    Cells.qf (Bᴴ * W * B) x = Cells.qf W (B *ᵥ x) := by
  unfold Cells.qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

private lemma qf_gram {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (Zᴴ * Z) x = ∑ i, ‖(Z *ᵥ x) i‖ ^ 2 := by
  have h : star x ⬝ᵥ ((Zᴴ * Z) *ᵥ x) = star (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  unfold Cells.qf
  rw [h, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul']
  norm_cast

private lemma qf_append {k r : ℕ} {S : Matrix (Fin (k + r)) (Fin (k + r)) ℂ} (h : S.IsHermitian) (ξ : Fin k → ℂ)
    (y : Fin r → ℂ) :
    Cells.qf S (Fin.append ξ y) = Cells.qf (S.submatrix (Fin.castAdd r) (Fin.castAdd r)) ξ +
      2 * (star ξ ⬝ᵥ (S.submatrix (Fin.castAdd r) (Fin.natAdd k) *ᵥ y)).re +
      Cells.qf (S.submatrix (Fin.natAdd k) (Fin.natAdd k)) y := by
  have e : star (Fin.append ξ y) ⬝ᵥ (S *ᵥ Fin.append ξ y) =
      (star ξ ⬝ᵥ (S.submatrix (Fin.castAdd r) (Fin.castAdd r) *ᵥ ξ) +
        star ξ ⬝ᵥ (S.submatrix (Fin.castAdd r) (Fin.natAdd k) *ᵥ y)) +
      (star y ⬝ᵥ (S.submatrix (Fin.natAdd k) (Fin.castAdd r) *ᵥ ξ) +
        star y ⬝ᵥ (S.submatrix (Fin.natAdd k) (Fin.natAdd k) *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_add, Pi.star_apply, Fin.append_left, Fin.append_right,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    abel
  have cross : star y ⬝ᵥ (S.submatrix (Fin.natAdd k) (Fin.castAdd r) *ᵥ ξ) =
      star (star ξ ⬝ᵥ (S.submatrix (Fin.castAdd r) (Fin.natAdd k) *ᵥ y)) := by
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_submatrix, h.eq]
  unfold Cells.qf
  rw [e, cross]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private lemma qf_append_zero {k r : ℕ} {S : Matrix (Fin (k + r)) (Fin (k + r)) ℂ} (h : S.IsHermitian)
    (ξ : Fin k → ℂ) : Cells.qf S (Fin.append ξ 0) = Cells.qf (S.submatrix (Fin.castAdd r) (Fin.castAdd r)) ξ := by
  rw [qf_append h]
  simp [Cells.qf]

private lemma qf_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < Cells.qf A x :=
  (Complex.pos_iff.1 (hA.dotProduct_mulVec_pos hx)).1

private lemma posDef_of_qf {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (h : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < Cells.qf A x) : A.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx =>
    Complex.pos_iff.2 ⟨h x hx, (hA.im_star_dotProduct_mulVec_self x).symm⟩

private lemma append_ne_zero {k r : ℕ} {ξ : Fin k → ℂ} (h : ξ ≠ 0) (y : Fin r → ℂ) : Fin.append ξ y ≠ 0 :=
  fun e => h (funext fun i => by simpa using congrFun e (Fin.castAdd r i))

/-- A form that is below another one, block `ξξ` by block. -/
private lemma xi_posDef {k r : ℕ} {S W : Matrix (Fin (k + r)) (Fin (k + r)) ℂ} (hS : S.IsHermitian)
    (hW : W.IsHermitian) (le : ∀ ζ, Cells.qf S ζ ≤ Cells.qf W ζ)
    (pd : (S.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef) :
    (W.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := by
  refine posDef_of_qf (hW.submatrix _) fun ξ hξ => ?_
  rw [← qf_append_zero hW]
  exact lt_of_lt_of_le (by rw [qf_append_zero hS]; exact qf_pos pd hξ) (le _)

private lemma lt_one_of {e : Float64Val} (h : e.IsFin) (h' : e.val < 1) : e.lt float64One := by
  cases e with
  | finite x hx => exact h'
  | _ => exact (h.elim)

lemma batch_mul_multiplies (M : ArithModel) {nb n : ℕ} : Multiplies (batch_mul M (nb := nb) (n := n)) := by
  intro A B P hP X Y hX hY z
  obtain ⟨e, fin⟩ := arith.MatrixCalls.batch_plain.contract M hP X Y
    (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hX z))
    (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hY z)) z
  exact ⟨e, fun h i s => fin i i (h i i) s⟩

/-- `eps` below the constant of line 528: `eps` is finite, in `[0, 1/2]`, once it is known to be finite and `≥ 0`
where it is below 1. -/
private lemma small_eps (M : ArithModel) {e : Float64Val} (h : e.lt (lit M (1 / 10 ^ 17)))
    (c : e.lt float64One → e.IsFin ∧ 0 ≤ e.val ∧ e.val < 1) : e.lt float64One ∧ e.val ≤ 1 / 2 := by
  have h1 : |(1 / 10 ^ 17 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨fin, val⟩ := Common.lit_val M h1
  have le : (lit M (1 / 10 ^ 17)).val ≤ 1 / 2 := by
    rw [val]
    exact (rn_mono M (by norm_num : (1 / 10 ^ 17 : ℝ) ≤ 1 / 2)).trans_eq (rn_of_isFloat64 M isFloat64_half)
  generalize lit M (1 / 10 ^ 17) = l at h fin le
  cases l with
  | finite x hx =>
    have x2 : x ≤ 1 / 2 := le
    cases e with
    | finite v hv =>
      have vx : v < x := h
      exact ⟨show v < 1 by linarith, show v ≤ 1 / 2 by linarith⟩
    | negInf => exact ((c trivial).1).elim
    | posInf => exact h.elim
    | nan => exact h.elim
  | _ => exact fin.elim

/-- `2 * eps` of line 526 is exact. -/
private lemma two_eps (M : ArithModel) {e : Float64Val} (h : e.IsFin) (h0 : 0 ≤ e.val) (h1 : e.val ≤ 1 / 2) :
    (M.mul_rn (lit M 2) e).val = 2 * e.val := by
  have two : |(2 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    exact RoundingProductsAux.le_omegaMax_of_le_pow53 (by norm_num)
  obtain ⟨fin, val⟩ := Common.lit_val M two
  rw [rn_of_isFloat64 M isFloat64_two] at val
  cases e with
  | finite v hv =>
    have v0 : 0 ≤ v := h0
    have v1 : v ≤ 1 / 2 := h1
    have dbl : M.rn (2 * v) = 2 * v := by
      refine rn_of_unbounded M ?_
      obtain ⟨m, k, hm, hk, e⟩ := hv.1
      exact ⟨m, k + 1, hm, by omega, by rw [e, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring⟩
    have ev : (Float64Val.finite v hv).val = v := rfl
    rw [mul_rn_finite M fin h, val, ev]
    have fin2 : (roundRNVal M.rn M.rn_mem (2 * v)).IsFin := by
      rw [roundRNVal_isFin_iff, dbl, abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) one_le_omegaMax
    rw [roundRNVal_val M fin2, dbl]
  | _ => exact h.elim

private lemma ballOfPair_low {p : PairOf .complex} (h : p.Low (2 * u)) : EnclosesLow (ballOfPair p) p.val := by
  obtain ⟨⟨h1, h2⟩, ⟨l1, l2⟩⟩ := p
  obtain ⟨a, b⟩ := h
  refine ⟨⟨by simp [ballOfPair, float64Zero], fun _ => by simp [ballOfPair, float64Zero, Float64Val.val]⟩,
    fun _ f1 f2 => ⟨(a f1).1, (b f2).1, (a f1).2, (b f2).2, ?_⟩⟩
  have e : mid (ballOfPair ⟨(h1, h2), (l1, l2)⟩) = PairOf.val (k := .complex) ⟨(h1, h2), (l1, l2)⟩ := by
    apply Complex.ext <;> simp [mid, ballOfPair, PairOf.val, NumOf.val, ComplexF.val]
  rw [e, sub_self, norm_zero]
  simp [ballOfPair, float64Zero, Float64Val.val]

private lemma qf_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A.submatrix e e) (x ∘ e) = Cells.qf A x := by
  have h : (x ∘ e) ∘ e.symm = x := funext fun i => by simp
  unfold Cells.qf
  rw [Matrix.submatrix_mulVec_equiv, h]
  exact congrArg _ (comp_equiv_dotProduct_comp_equiv (star x) (A *ᵥ x) e)

/-- The second way: the Hermitian matrix `T` behind the pair that `eliminate_front` leaves. -/
private lemma second_spec {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb) {clampNaN : Float64Val}
    (hL6 : clampNaN = .nan) {frexpExp : ℝ → ℤ} (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v)
    (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) {kx r : ℕ} (size : kx + r + 256 < 2 ^ 32)
    {S : BallMat .complex (kx + r) (kx + r)} {S1 : Matrix (Fin (kx + r)) (Fin (kx + r)) ℂ} (hS1 : S1.IsHermitian)
    (enc : EnclosesMat (k := .complex) S S1) {out : BallMat .complex r r}
    (returned : out ∈ FrequencyForm.blocks.second M Lb clampNaN frexpExp S) :
    (S1.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef ∧
    ∃ T : Matrix (Fin r) (Fin r) ℂ, T.IsHermitian ∧ (∀ i j, j ≤ i → EnclosesLow (out i j) (T i j)) ∧
      (∀ i, EnclosesLow (zeroImag (out i i)) (T i i)) ∧
      ∀ (ξ : Fin kx → ℂ) (y : Fin r → ℂ), Cells.qf T y ≤ Cells.qf S1 (Fin.append ξ y) := by
  unfold FrequencyForm.blocks.second at returned
  simp only [Prog.mem_bind, Prog.mem_pure] at returned
  obtain ⟨w, -, P, hP, w2, -, rep, hrep, rfl⟩ := returned
  have hk : kx ≤ kx + r := Nat.le_add_right _ _
  obtain ⟨c1, c2, c3, c4, c5⟩ := arith.front.eliminate_front.contract M Lb hO (kd := .complex) P.1 kx hk _ 3 1 w2
    0 512 _ rep hrep
  have below := ((arith.front.form_below_ball.contract M Lb hO clampNaN hL6 frexpExp hFrexp hL11
    (k := .complex) size S 2 w P hP c1).2.2 S1 hS1 fun i j _ => enc i j).1
  refine ⟨?_, rep.mat.herm.submatrix (Fin.natAdd kx) (Fin.natAdd kx),
    (PairMat.herm_isHermitian _).submatrix _, fun i j hji => ?_, fun i => ?_, fun ξ y => ?_⟩
  · refine posDef_of_qf (hS1.submatrix _) fun ξ hξ => ?_
    have pos := c5 (Fin.append ξ 0) (fun i hi => ?_) (append_ne_zero hξ 0)
    · rw [← qf_append_zero hS1]
      exact lt_of_lt_of_le pos (below _)
    · refine Fin.addCases (motive := fun i => kx ≤ (i : ℕ) → Fin.append ξ (0 : Fin r → ℂ) i = 0)
        (fun a h => ?_) (fun a _ => by simp) i hi
      have := a.isLt
      simp at h
      omega
  · have le : Fin.natAdd kx j ≤ Fin.natAdd kx i := by
      rw [Fin.le_def]; simpa using hji
    have ge : kx ≤ (Fin.natAdd kx j : ℕ) := by simp
    have gi : kx ≤ (Fin.natAdd kx i : ℕ) := by simp
    have low := (c2 _ _ ge le).2.1
    have entry : (rep.mat.herm.submatrix (Fin.natAdd kx) (Fin.natAdd kx)) i j =
        (rep.mat (Fin.natAdd kx i) (Fin.natAdd kx j)).val := by
      simp only [Matrix.submatrix_apply, PairMat.herm, Cells.herm]
      split_ifs with a b
      · rfl
      · exact absurd (lt_of_lt_of_le b le) (lt_irrefl _)
      · have ij : Fin.natAdd kx i = Fin.natAdd kx j := le_antisymm (not_lt.1 a) (not_lt.1 b)
        rw [← ij]
        exact Complex.ext (by simp [PairMat.exact]) (by simpa [PairMat.exact] using (c3 _ gi).symm)
    rw [entry]
    exact ballOfPair_low low
  · have gi : kx ≤ (Fin.natAdd kx i : ℕ) := by simp
    have low := (c2 _ _ gi le_rfl).2.1
    set p := rep.mat (Fin.natAdd kx i) (Fin.natAdd kx i) with hp
    have low' : PairOf.Low (k := .complex) (2 * u)
        ⟨((p.hi : ComplexF).1, float64Zero), ((p.lo : ComplexF).1, float64Zero)⟩ :=
      ⟨low.1, fun _ => ⟨trivial, by simp [float64Zero, Float64Val.val]⟩⟩
    have im : p.val.im = 0 := c3 _ gi
    have entry : (rep.mat.herm.submatrix (Fin.natAdd kx) (Fin.natAdd kx)) i i =
        PairOf.val (k := .complex) ⟨((p.hi : ComplexF).1, float64Zero), ((p.lo : ComplexF).1, float64Zero)⟩ := by
      have e : (rep.mat.herm.submatrix (Fin.natAdd kx) (Fin.natAdd kx)) i i = p.val := by
        simp only [Matrix.submatrix_apply, PairMat.herm, Cells.herm, lt_irrefl, if_false]
        exact Complex.ext (by simp [PairMat.exact, hp]) (by simpa [PairMat.exact, hp] using im.symm)
      rw [e]
      apply Complex.ext
      · simp [PairOf.val, NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
      · rw [im]
        simp [PairOf.val, NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
    rw [entry]
    exact ballOfPair_low low'
  · set e : Fin (kx + r - kx) ≃ Fin r := finCongr (by omega) with he
    have rest : arith.front.eliminate_front.rest hk = Fin.natAdd kx ∘ e := by
      funext a
      exact Fin.ext (by simp [arith.front.eliminate_front.rest, he])
    have h := c4 (Fin.append ξ y)
    have x : Fin.append ξ y ∘ arith.front.eliminate_front.rest hk = y ∘ e := by
      funext a
      simp [rest]
    have T : rep.mat.herm.submatrix (arith.front.eliminate_front.rest hk) (arith.front.eliminate_front.rest hk) =
        (rep.mat.herm.submatrix (Fin.natAdd kx) (Fin.natAdd kx)).submatrix e e := by
      rw [rest, Matrix.submatrix_submatrix]
    rw [x, T, qf_reindex] at h
    refine le_trans (le_trans (le_add_of_nonneg_right ?_) h) (below _)
    positivity

/-- **`blocks`**, proved as stated. -/
theorem FrequencyForm.blocks.contract : FrequencyForm.blocks.Contract := by
  intro M Lb hO clampNaN hL6 frexpExp hFrexp hL11 ar fits dispatch smw nb kx r nu hn hkx hnu A U Cx D0 Cu CuH C2 ω A0 U0 C0 F0 E0 H0
    hA0 hF0 hH0 eA eU eC eD eCu eCuH eC2 S first out z
  unfold FrequencyForm.blocks at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at out
  obtain ⟨o, ho, Dm, hD, ⟨L, eps, f₁⟩, hL, Bu, hBu, Z, hZ, G, hG, Sm, hS, ⟨L2, eps2, f2⟩, hL2, Z2, hZ2, G2, hG2,
    T, hT, res, hres, heq⟩ := out
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, fl⟩ := heq
  have fl' := fl.symm
  simp only [Bool.or_eq_false_iff] at fl'
  obtain ⟨⟨⟨⟨⟨fl1, fl2⟩, -⟩, -⟩, -⟩, -⟩ := fl'
  have low : ∀ {a b : ℕ} {X : BallMat .complex a b} {Y : Matrix (Fin a) (Fin b) ℂ},
      EnclosesMat (k := .complex) X Y → arith.MatrixCalls.EnclosesLowMat X Y :=
    fun h => arith.MatrixCalls.enclosesLowMat_of_enclosesMat h
  -- the exact matrices
  set s : Fin nb → ℂ := fun z => ((ω z : ℝ) : ℂ) with hs
  set D : Fin nb → Matrix (Fin nu) (Fin nu) ℂ :=
    fun z => s z ^ 2 • H0 z - F0 z - s z • (E0 z + (E0 z)ᴴ) with hDdef
  set B : Fin nb → Matrix (Fin nu) (Fin (kx + r)) ℂ := fun z => U0 z + s z • C0 z with hBdef
  have oz : ∀ z, BallOf.Encloses (k := .real) (o z) (s z) := fun z =>
    ⟨(arith.balls.rational_to_ball.contract M _ (ho z)).2.2.2.2.2.2.1, by simp [hs]⟩
  have Dh : ∀ z, (D z).IsHermitian := fun z => by
    have sr : star (s z) = s z := Complex.conj_ofReal _
    unfold Matrix.IsHermitian
    simp only [hDdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, star_pow, sr, (hH0 z).eq, (hF0 z).eq, add_comm (E0 z)ᴴ]
  have eDm : ∀ z, EnclosesMat (k := .complex) (Dm z) (D z) := fun z =>
    FrequencyForm.calls.evaluate_D.contract M (hD z) (s z) _ _ _ _ (oz z) (eC2 z) (eD z) (eCu z) (eCuH z)
  obtain ⟨c1, c2, c3⟩ := inverse_factor.contract M ar fits dispatch smw (fun _ => batch_mul_multiplies M) eDm Dh hnu hL fl1
  set Lx : Fin nb → Matrix (Fin nu) (Fin nu) ℂ := fun z => exactMat (L z) with hLx
  set W : Fin nb → Matrix (Fin nu) (Fin (kx + r)) ℂ := fun z => Lx z * B z with hWdef
  set S1 : Fin nb → Matrix (Fin (kx + r)) (Fin (kx + r)) ℂ :=
    fun z => A0 z + ((1 - (eps z).val : ℝ) : ℂ) • ((W z)ᴴ * W z) with hS1def
  have S1h : ∀ z, (S1 z).IsHermitian := fun z => by
    refine (hA0 z).add ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, (Matrix.isHermitian_conjTranspose_mul_self (W z)).eq]
    exact congrArg (· • _) (Complex.conj_ofReal _)
  have Be : ∀ z, EnclosesMat (k := .complex) (Bu z) (B z) := fun z =>
    FrequencyForm.calls.evaluate_Bu.contract M (hBu z) (s z) (U0 z) (C0 z) (oz z) (eU z) (eC z)
  have Ze : ∀ z, EnclosesMat (k := .complex) (Z.1 z) (W z) := fun z =>
    (arith.MatrixCalls.batch_plain.contract M hZ Lx B (fun z => low fun i j => (c1 z i j).2)
      (fun z => low (Be z)) z).1
  have Ge : ∀ z, EnclosesMat (k := .complex) (G.1 z) ((W z)ᴴ * W z) := fun z =>
    arith.MatrixCalls.batch_adj.contract M hG W W (fun z => low (Ze z)) (fun z => low (Ze z)) z
  have Se : ∀ z, EnclosesMat (k := .complex) (Sm z) (S1 z) := fun z => by
    have h := FrequencyForm.calls.evaluate_S_first.contract M (hS z) _ (A0 z) _
      (BallOf.point_encloses (k := .real) (eps z)) (eA z) (Ge z)
    have e : A0 z + (W z)ᴴ * W z - NumOf.val (k := .real) (eps z) • ((W z)ᴴ * W z) = S1 z := by
      have v : NumOf.val (k := .real) (eps z) = (((eps z).val : ℝ) : ℂ) := rfl
      rw [v, hS1def]
      push_cast
      module
    rw [e] at h
    exact h
  set X2 : Fin nb → Matrix (Fin kx) (Fin kx) ℂ :=
    fun z => (S1 z).submatrix (Fin.castAdd r) (Fin.castAdd r) with hX2
  have X2h : ∀ z, (X2 z).IsHermitian := fun z => (S1h z).submatrix _
  obtain ⟨d1, -, d3⟩ := inverse_factor.contract M ar fits dispatch smw (fun _ => batch_mul_multiplies M)
    (H := fun z => hermLower fun i j => Sm z (Fin.castAdd r i) (Fin.castAdd r j)) (X := X2)
    (fun z => hermLower_encloses (X2h z) fun i j _ => Se z _ _) X2h hkx hL2 fl2
  -- the form of the member
  have e1 : (eps z).lt float64One := by
    obtain ⟨f, l⟩ := c2 rfl z
    exact lt_one_of f (lt_trans l (by norm_num))
  obtain ⟨-, ⟨-, e10, e11⟩, -, Dpd, bound⟩ := c3 z e1
  have vinv : ∀ ζ, Cells.qf (S1 z) ζ ≤ Cells.qf (A0 z) ζ + Cells.qf (D z)⁻¹ (B z *ᵥ ζ) := fun ζ => by
    have h := (bound (B z *ᵥ ζ)).1
    rw [Matrix.mulVec_mulVec] at h
    have q : Cells.qf (S1 z) ζ = Cells.qf (A0 z) ζ + (1 - (eps z).val) * ∑ i, ‖(W z *ᵥ ζ) i‖ ^ 2 := by
      rw [hS1def, qf_add, qf_smul, qf_gram]
    rw [q]
    refine add_le_add le_rfl (le_trans ?_ h)
    have nn : 0 ≤ ∑ i, ‖(W z *ᵥ ζ) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [le_div_iff₀ (by linarith)]
    calc (1 - (eps z).val) * (∑ i, ‖(W z *ᵥ ζ) i‖ ^ 2) * (1 + (eps z).val)
        = (∑ i, ‖(W z *ᵥ ζ) i‖ ^ 2) - (eps z).val ^ 2 * ∑ i, ‖(W z *ᵥ ζ) i‖ ^ 2 := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (sq_nonneg _) nn)
  set Aw := A0 z + (B z)ᴴ * (D z)⁻¹ * B z with hAw
  have Awh : Aw.IsHermitian := (hA0 z).add (Matrix.isHermitian_conjTranspose_mul_mul _ Dpd.inv.1)
  have S1le : ∀ ζ, Cells.qf (S1 z) ζ ≤ Cells.qf Aw ζ := fun ζ => by
    rw [hAw, qf_add (A0 z) ((B z)ᴴ * (D z)⁻¹ * B z), qf_congr]
    exact vinv ζ
  have sup : ∀ ζ, ∃ u' : Fin nu → ℂ, Cells.qf (S1 z) ζ ≤
      Cells.qf (A0 z) ζ + 2 * (star u' ⬝ᵥ (B z *ᵥ ζ)).re - Cells.qf (D z) u' := fun ζ => by
    refine ⟨(D z)⁻¹ *ᵥ (B z *ᵥ ζ), (vinv ζ).trans_eq ?_⟩
    have q := (Common.quadratic_completion nu (D z) (B z *ᵥ ζ) Dpd).2.1
    unfold Cells.qf at q ⊢
    linarith
  change FrequencyForm.blocks.Claim (A0 z) (B z) (D z) (res z).1 (res z).2
  -- it is enough to find `T` below `S1`
  suffices main : (X2 z).PosDef ∧ ∃ T' : Matrix (Fin r) (Fin r) ℂ, T'.IsHermitian ∧
      (∀ i j, j ≤ i → EnclosesLow ((res z).1 i j) (T' i j)) ∧
      ((res z).2 = true → EnclosesMat (k := .complex) (res z).1 T' ∧
        ∀ j, (∀ i, A0 z i (Fin.natAdd kx j) = 0) → (∀ i, B z i (Fin.natAdd kx j) = 0) →
          ∀ i, T' i j = 0 ∧ T' j i = 0) ∧
      (∀ i, EnclosesLow (zeroImag ((res z).1 i i)) (T' i i)) ∧
      ∀ (ξ : Fin kx → ℂ) (y : Fin r → ℂ), Cells.qf T' y ≤ Cells.qf (S1 z) (Fin.append ξ y) by
    obtain ⟨pd, T', Th, low, fst, dia, le⟩ := main
    refine ⟨Dpd, xi_posDef (S1h z) Awh S1le pd, T', Th, low, fst, dia, fun ξ y => ?_⟩
    obtain ⟨u', hu⟩ := sup (Fin.append ξ y)
    exact ⟨u', (le ξ y).trans hu⟩
  have way := hres z
  split_ifs at way with small
  · -- the first way
    have way : res z = (T z, true) := way
    obtain ⟨lt1, half⟩ := small_eps M small fun h => (d3 z h).2.1
    obtain ⟨-, ⟨fin2, e20, -⟩, -, X2pd, bound2⟩ := d3 z lt1
    set e2 := (eps2 z).val with he2
    set S12 := (S1 z).submatrix (Fin.castAdd r) (Fin.natAdd kx) with hS12
    set S22 := (S1 z).submatrix (Fin.natAdd kx) (Fin.natAdd kx) with hS22
    set V := exactMat (L2 z) * S12 with hV
    set T' := S22 - ((1 + 2 * e2 : ℝ) : ℂ) • (Vᴴ * V) with hT'
    have Th : T'.IsHermitian := by
      refine ((S1h z).submatrix _).sub ?_
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, (Matrix.isHermitian_conjTranspose_mul_self V).eq]
      exact congrArg (· • _) (Complex.conj_ofReal _)
    have Te : EnclosesMat (k := .complex) (T z) T' := by
      have Ve : ∀ z, EnclosesMat (k := .complex) (Z2.1 z)
          (exactMat (L2 z) * (S1 z).submatrix (Fin.castAdd r) (Fin.natAdd kx)) := fun z =>
        (arith.MatrixCalls.batch_plain.contract M hZ2 (fun z => exactMat (L2 z))
          (fun z => (S1 z).submatrix (Fin.castAdd r) (Fin.natAdd kx)) (fun z => low fun i j => (d1 z i j).2)
          (fun z => low fun i j => Se z _ _) z).1
      have Ge2 : EnclosesMat (k := .complex) (G2.1 z) (Vᴴ * V) :=
        arith.MatrixCalls.batch_adj.contract M hG2
          (fun z => exactMat (L2 z) * (S1 z).submatrix (Fin.castAdd r) (Fin.natAdd kx))
          (fun z => exactMat (L2 z) * (S1 z).submatrix (Fin.castAdd r) (Fin.natAdd kx))
          (fun z => low (Ve z)) (fun z => low (Ve z)) z
      have h := FrequencyForm.calls.evaluate_S_second.contract M (hT z) _ S22 _
        (BallOf.point_encloses (k := .real) (M.mul_rn (lit M 2) (eps2 z))) (fun i j => Se z _ _) Ge2
      have v : NumOf.val (k := .real) (M.mul_rn (lit M 2) (eps2 z)) = ((2 * e2 : ℝ) : ℂ) := by
        have t := two_eps M fin2 e20 half
        exact congrArg Complex.ofReal t
      have e : S22 - Vᴴ * V - NumOf.val (k := .real) (M.mul_rn (lit M 2) (eps2 z)) • (Vᴴ * V) = T' := by
        rw [v, hT']
        push_cast
        module
      rw [e] at h
      exact h
    rw [way]
    refine ⟨X2pd, T', Th, fun i j _ => enclosesLow_of_encloses (Te i j), fun _ => ⟨Te, fun j hA hB i => ?_⟩,
      fun i => zeroImag_low_of_encloses (Te i i) (Complex.conj_eq_iff_im.1 (Th.apply i i)), fun ξ y => ?_⟩
    · have W0 : ∀ a, W z a (Fin.natAdd kx j) = 0 := fun a => by
        simp [hWdef, Matrix.mul_apply, hB]
      have S0 : ∀ a, S1 z a (Fin.natAdd kx j) = 0 := fun a => by
        simp [hS1def, Matrix.mul_apply, hA, W0]
      have V0 : ∀ a, V a j = 0 := fun a => by
        simp [hV, hS12, Matrix.mul_apply, S0]
      have T0 : ∀ a, T' a j = 0 := fun a => by
        simp [hT', hS22, Matrix.mul_apply, S0, V0]
      exact ⟨T0 i, by rw [← Th.apply j i, T0 i, star_zero]⟩
    · rw [qf_append (S1h z)]
      set f := S12 *ᵥ y with hf
      have q := (Common.quadratic_completion kx (X2 z) f X2pd).1 (-ξ)
      have b := (bound2 f).2
      have s1 : (star (-ξ) ⬝ᵥ f).re = -(star ξ ⬝ᵥ f).re := by simp
      have s2 : (star (-ξ) ⬝ᵥ (X2 z).mulVec (-ξ)).re = Cells.qf (X2 z) ξ := by
        simp [Cells.qf, Matrix.mulVec_neg]
      rw [s1, s2] at q
      have V2 : exactMat (L2 z) *ᵥ f = V *ᵥ y := by rw [hf, hV, Matrix.mulVec_mulVec]
      rw [V2] at b
      set σ := ∑ i, ‖(V *ᵥ y) i‖ ^ 2 with hσ
      have nn : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have T2 : Cells.qf T' y = Cells.qf S22 y - (1 + 2 * e2) * σ := by
        rw [hT', qf_sub, qf_smul, qf_gram]
      have div : σ / (1 - e2) ≤ (1 + 2 * e2) * σ := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ e2 * (1 - 2 * e2) * σ := mul_nonneg (mul_nonneg e20 (by linarith)) nn
        linear_combination this
      have X2e : (S1 z).submatrix (Fin.castAdd r) (Fin.castAdd r) = X2 z := rfl
      rw [T2, X2e]
      linarith only [q, b, div]
  · -- the second way
    obtain ⟨S', hS', e⟩ := way
    have e : res z = (S', false) := e
    obtain ⟨pd, T', Th, low, le⟩ := second_spec hO hL6 hFrexp hL11 hn (S1h z) (Se z) hS'
    rw [e]
    exact ⟨pd, T', Th, low, fun h => (Bool.false_ne_true h).elim, le⟩

/-- **`__init__`, conclusion 4**, the enclosures of the pieces of one mode. -/
theorem FrequencyForm.__init__.member_contract : FrequencyForm.__init__.MemberContract := by
  intro n nu a τ n_cols s x t owner Fz C1 C2 hx ht hF eF eC1 eC2 P
  have lt : ∀ i j : Fin a, j ≤ i → Fin.castAdd nu (x j) ≤ Fin.castAdd nu (x i) := fun i j h => by
    have := hx.monotone h
    exact Fin.le_def.2 (by simpa using this)
  have lu : ∀ i j : Fin τ, j ≤ i → Fin.natAdd n (t j) ≤ Fin.natAdd n (t i) := fun i j h => by
    have := ht.monotone h
    exact Fin.le_def.2 (by simpa using this)
  have eCu : EnclosesMat (k := .complex) (fun i j => s.C1 (t i) (Fin.natAdd n (t j)))
      (C1.submatrix t (Fin.natAdd n ∘ t)) := fun i j => eC1 _ _
  refine ⟨?_, fun i j => eF _ _ ?_, ?_, fun i j => eC1 _ _, eCu,
    (BallBackend.adjoint.contract (k := .complex) _).1 _ eCu, fun i j => eC2 _ _⟩
  · refine hermLower_encloses ?_ fun i j h => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp only [Matrix.of_apply]
      by_cases c : owner = false ∧ a - n_cols ≤ i.val ∧ a - n_cols ≤ j.val
      · have c' : owner = false ∧ a - n_cols ≤ j.val ∧ a - n_cols ≤ i.val := ⟨c.1, c.2.2, c.2.1⟩
        rw [if_pos c, if_pos c', star_zero]
      · have c' : ¬(owner = false ∧ a - n_cols ≤ j.val ∧ a - n_cols ≤ i.val) := fun h => c ⟨h.1, h.2.2, h.2.1⟩
        rw [if_neg c, if_neg c']
        exact hF.apply _ _
    · simp only [Matrix.of_apply]
      split_ifs with c
      · have z := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
        have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
          apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
        rw [v] at z
        exact z
      · exact eF _ _ (lt i j h)
  · exact Fin.le_def.2 (by
      have := (x j).isLt
      simp only [Function.comp_apply, Fin.val_castAdd, Fin.val_natAdd]
      omega)
  · exact hermLower_encloses (hF.submatrix _) fun i j h => eF _ _ (lu i j h)

/-! ### The hypotheses of the statements can hold together -/

private lemma unknown_encloses_mat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    EnclosesMat (k := .complex) (fun _ _ => BallOf.unknown .complex) X :=
  fun _ _ => BallOf.unknown_encloses .complex fun h => by cases h

/-- Hypotheses of `blocks.Contract`, with `D = 1` for every frequency. -/
theorem FrequencyForm.blocks.exists_example :
    ∃ (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ), OutsideFactsV5 M Lb ∧
      (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) ∧ (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) ∧
      1 + 1 + 256 < 2 ^ 32 ∧ 1 ≤ 2 ^ 20 ∧
      ∃ (A : BallMat .complex (1 + 1) (1 + 1)) (U : BallMat .complex 1 (1 + 1)) (D : BallMat .complex 1 1),
        EnclosesMat (k := .complex) A 0 ∧ EnclosesMat (k := .complex) U 0 ∧
        EnclosesMat (k := .complex) D (-1) ∧ EnclosesMat (k := .complex) D 0 ∧
        (-1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian ∧
        ∃ ar : arith.MatrixCallsLong.Backend, arith.MatrixCallsLong.BackendFits ar := by
  obtain ⟨M, Lb, fr, -, -, hO, h1, h2, -⟩ := eliminate_y.exists_example
  obtain ⟨ar, -, fits⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  exact ⟨M, Lb, fr, hO, h1, h2, by norm_num, by norm_num, _, _, _, unknown_encloses_mat _, unknown_encloses_mat _,
    unknown_encloses_mat _, unknown_encloses_mat _, Matrix.isHermitian_one.neg, ar, fits⟩

/-- Hypotheses of `block.Contract`. -/
theorem FrequencyForm.block.exists_example :
    ∃ (Bx : PairMat .complex 1 1) (B : BallMat .complex 1 1), (Bx.LowerFin →
      (∀ i, arith.front.part (k := .complex) (Bx i i).hi 1 = float64Zero ∧
        arith.front.part (k := .complex) (Bx i i).lo 1 = float64Zero) ∧ ∀ x, Cells.qf Bx.herm x ≤ Cells.qf 0 x) ∧ EnclosesMat (k := .complex) B 0 ∧ EnclosesMat (k := .complex) B (-1) ∧
      (-1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian ∧
      ∀ i j : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℂ) i j ≠ 0 → (0 : ℚ) = 0 := by
  refine ⟨fun _ _ => ⟨(float64Zero, float64Zero), (float64Zero, float64Zero)⟩, fun _ _ => BallOf.unknown .complex,
    fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun x => le_of_eq ?_⟩, unknown_encloses_mat _, unknown_encloses_mat _, Matrix.isHermitian_one.neg,
    fun _ _ _ => rfl⟩
  have e : PairMat.herm (k := .complex) (n := 1)
      (fun _ _ => ⟨(float64Zero, float64Zero), (float64Zero, float64Zero)⟩) = 0 := by
    ext i j
    have z : PairOf.val (k := .complex) ⟨(float64Zero, float64Zero), (float64Zero, float64Zero)⟩ = 0 := by
      apply Complex.ext <;> simp [PairOf.val, NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
    simp [PairMat.herm, Cells.herm, PairMat.exact, z]
  rw [e]

/-- Hypotheses of `__init__.Contract` and `__init__.MemberContract` for one mode with one unknown of each kind. -/
theorem FrequencyForm.__init__.exists_example :
    ∃ (m : Fin 1 → FrequencyForm.Mode (1 + 1) 1) (F : BallMat .complex (1 + 1) (1 + 1)),
      (∀ p, (m p).b ≤ 2 ^ 20) ∧ (∀ p, StrictMono (m p).ii) ∧ (∀ p, Function.Injective (m p).t) ∧
      (∀ p, Function.Injective (m p).x) ∧ (∀ p a, (fun _ : Fin 1 => (0 : Fin 1)) ((m p).t a) = p) ∧
      (∀ i j, j ≤ i → (F i j).Encloses ((0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) i j)) ∧
      (∀ p, (1 : Matrix (Fin (m p).b) (Fin (m p).b) ℂ).IsHermitian) ∧
      (∀ p i j, j ≤ i → ((m p).H i j).Encloses ((1 : Matrix (Fin (m p).b) (Fin (m p).b) ℂ) i j)) ∧
      (∀ p, EnclosesMat (m p).G 0) ∧ (∀ p, EnclosesMat (m p).Y1 0) ∧ (∀ p, EnclosesMat (m p).Y2 0) ∧
      StrictMono (fun i : Fin 1 => i) := by
  let U : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => BallOf.unknown .complex
  refine ⟨fun _ => ⟨1, 1, 1, 1, fun _ => 0, fun _ => 0, fun _ => 0, U _ _, U _ _, U _ _, U _ _⟩, U _ _,
    fun _ => by norm_num, fun _ a b h => absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl _),
    fun _ => Function.injective_of_subsingleton _,
    fun _ => Function.injective_of_subsingleton _, fun p _ => Subsingleton.elim _ _,
    fun i j _ => unknown_encloses_mat _ i j, fun _ => Matrix.isHermitian_one,
    fun _ i j _ => unknown_encloses_mat _ i j, fun _ => unknown_encloses_mat _, fun _ => unknown_encloses_mat _,
    fun _ => unknown_encloses_mat _, strictMono_id⟩

/-- Hypotheses of `__init__.MemberContract`. -/
theorem FrequencyForm.__init__.member_exists_example :
    ∃ (s : FrequencyForm.State (1 + 1) 1) (x t : Fin 1 → Fin 1), StrictMono x ∧ StrictMono t ∧
      (0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ).IsHermitian ∧
      (∀ i j, j ≤ i → (s.F i j).Encloses ((0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) i j)) ∧
      EnclosesMat s.C1 0 ∧ EnclosesMat s.C2 0 :=
  ⟨⟨fun _ _ => BallOf.unknown .complex, fun _ _ => BallOf.unknown .complex, fun _ _ => BallOf.unknown .complex,
      false⟩, id, id, strictMono_id, strictMono_id, Matrix.isHermitian_zero,
    fun i j _ => unknown_encloses_mat _ i j, unknown_encloses_mat _, unknown_encloses_mat _⟩

end cells.elimination

#print axioms cells.elimination.FrequencyForm.blocks.contract
#print axioms cells.elimination.FrequencyForm.blocks.exists_example
#print axioms cells.elimination.FrequencyForm.block.exists_example
#print axioms cells.elimination.FrequencyForm.__init__.member_contract
#print axioms cells.elimination.FrequencyForm.__init__.exists_example
#print axioms cells.elimination.FrequencyForm.__init__.member_exists_example
