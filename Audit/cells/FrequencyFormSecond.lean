import Audit.cells.FrequencyFormSum

/-!
# `FrequencyForm.blocks`, conclusion 3: the diagonal of an added column after the second way

On the diagonal of a column that is exactly 0 for a mode, the second way leaves a centre at most `-2^-600`, so the
test of the caller fails, if the stored centre of `S` there is at most 0. The enclosures alone do not give this: they allow a stored centre above 0
(a ball with centre `2^-700` and radius `2^-700` encloses 0, and `2^-700 - 2^-600` is above `-2^-600`). What holds:

* `FrequencyForm.blocks.second_diagonal_le`: if the stored centre of `S` at the diagonal place is at most 0, then the
  result of the second way there has a centre at most `-2^-600` and a high word below 0. In the program a column of
  exact zeros gives the centre 0; no contract of the arithmetic of balls says so.
* `FrequencyForm.blocks.zero_column_le`: from the conclusions of `blocks` alone, `T j j <= 0` for a zero column.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open scoped Matrix ComplexOrder

namespace cells.elimination

private lemma qf_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a : Fin n) :
    Cells.qf A (Pi.single a 1) = (A a a).re := by
  unfold Cells.qf
  have e : star (Pi.single a (1 : ℂ) : Fin n → ℂ) = Pi.single a 1 := by
    funext i
    by_cases h : i = a
    · subst h
      simp
    · simp [h]
  rw [e, Matrix.mulVec_single_one, single_one_dotProduct]
  rfl

private lemma clamp_ge (lo X : Float64Val) (hlo : lo.IsFin) (h : (Rnd2bDefs.fClampMin lo X).IsFin) :
    lo.val ≤ (Rnd2bDefs.fClampMin lo X).val := by
  cases lo with
  | finite a ha =>
    cases X with
    | finite v hv =>
      simp only [Rnd2bDefs.fClampMin, Rnd2bDefs.fMax]
      split_ifs with c
      · exact c
      · exact le_rfl
    | negInf => exact le_rfl
    | posInf => exact h.elim
    | nan => exact h.elim
  | _ => exact hlo.elim

/-- **The second way on a diagonal place with stored centre at most 0.** -/
theorem FrequencyForm.blocks.second_diagonal_le (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {kx r : ℕ} (S : BallMat .complex (kx + r) (kx + r)) (out : BallMat .complex r r)
    (returned : out ∈ FrequencyForm.blocks.second M Lb clampNaN frexpExp S) (j : Fin r)
    (centre : (show ComplexBall from S (Fin.natAdd kx j) (Fin.natAdd kx j)).hi.val
      + (show ComplexBall from S (Fin.natAdd kx j) (Fin.natAdd kx j)).lo.val ≤ 0) :
    (show ComplexBall from out j j).hi.val + (show ComplexBall from out j j).lo.val ≤ -(2 : ℝ) ^ (-600 : ℤ) ∧
    (show ComplexBall from out j j).hi.val < 0 := by
  subst hL6
  unfold FrequencyForm.blocks.second at returned
  simp only [Prog.mem_bind, Prog.mem_pure] at returned
  obtain ⟨w, -, P, hP, w2, -, rep, hrep, rfl⟩ := returned
  have hk : kx ≤ kx + r := Nat.le_add_right _ _
  obtain ⟨c1, c2, -, c4, -⟩ := arith.front.eliminate_front.contract M Lb hO (kd := .complex) P.1 kx hk _ 3 1 w2
    0 512 _ rep hrep
  obtain ⟨-, eP⟩ := arith.front.mem_form_below_ball M Lb frexpExp hFrexp hL11 S 2 w P hP
  set jj : Fin (kx + r) := Fin.natAdd kx j with hjj
  set R := arith.front.fbbOld M Lb S 2 w with hR
  have Pfin := c1 jj jj le_rfl
  have entry : P.1 jj jj = ⟨arith.front.num .complex (R.1.hi jj jj), arith.front.num .complex (R.1.lo jj jj)⟩ := by
    rw [eP]
    rfl
  rw [entry] at Pfin
  have fh : (R.1.hi jj jj 0).IsFin := (arith.front.fin_num Pfin.1).1
  have fl : (R.1.lo jj jj 0).IsFin := (arith.front.fin_num Pfin.2).1
  have eh : arith.front.hiWords S jj jj 0 = (show ComplexBall from S jj jj).hi :=
    arith.front.words_apply (fun a b => arith.front.part (S a b).hi) jj jj 0
  have el : arith.front.loWords S jj jj 0 = (show ComplexBall from S jj jj).lo :=
    arith.front.words_apply (fun a b => arith.front.part (S a b).lo) jj jj 0
  have whi : R.1.hi jj jj 0 = (Rnd2aDefs.diagAdd M Lb
      ((show ComplexBall from S jj jj).hi, (show ComplexBall from S jj jj).lo) (R.2 jj) Rnd2aDefs.minusOne).1 := by
    rw [← eh, ← el, hR]
    unfold arith.front.fbbOld Rnd2bDefs.formBelowBall
    dsimp only [Rnd2bDefs.diagAddMat]
    rw [if_pos (show (jj : ℕ) = jj ∧ (0 : ℕ) = 0 ∧ (jj : ℕ) < kx + r from ⟨rfl, rfl, jj.isLt⟩)]
    simp [Rnd2bDefs.zeroDiagImag] <;> rfl
  have wlo : R.1.lo jj jj 0 = (Rnd2aDefs.diagAdd M Lb
      ((show ComplexBall from S jj jj).hi, (show ComplexBall from S jj jj).lo) (R.2 jj) Rnd2aDefs.minusOne).2 := by
    rw [← eh, ← el, hR]
    unfold arith.front.fbbOld Rnd2bDefs.formBelowBall
    dsimp only [Rnd2bDefs.diagAddMat]
    rw [if_pos (show (jj : ℕ) = jj ∧ (0 : ℕ) = 0 ∧ (jj : ℕ) < kx + r from ⟨rfl, rfl, jj.isLt⟩)]
    simp [Rnd2bDefs.zeroDiagImag] <;> rfl
  obtain ⟨-, -, vfin, down⟩ := NSOrbit.LapRnd121Asm.diagAdd_spec hO
    ((show ComplexBall from S jj jj).hi, (show ComplexBall from S jj jj).lo) (R.2 jj)
    (by rw [← whi]; exact fh) (by rw [← wlo]; exact fl)
  have floor : (2 : ℝ) ^ (-600 : ℤ) ≤ (R.2 jj).val := by
    have F : IsFloat64 ((2 : ℝ) ^ (-600 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have f64v : (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin ∧
        (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))).val = (2 : ℝ) ^ (-600 : ℤ) := by
      unfold Rnd2aDefs.f64
      rw [dif_pos F]
      exact ⟨trivial, rfl⟩
    obtain ⟨X, ev⟩ : ∃ X, R.2 jj = Rnd2bDefs.fClampMin (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))) X := ⟨_, rfl⟩
    rw [ev] at vfin ⊢
    have h := clamp_ge _ _ f64v.1 vfin
    rwa [f64v.2] at h
  have Pre : (P.1 jj jj).val.re ≤ -(2 : ℝ) ^ (-600 : ℤ) := by
    have e : (P.1 jj jj).val.re = (R.1.hi jj jj 0).val + (R.1.lo jj jj 0).val := by
      rw [entry]
      rfl
    have d := down (le_trans (by positivity) floor)
    rw [← whi, ← wlo] at d
    dsimp only at d centre
    rw [e]
    linarith
  have rest_inj : Function.Injective (arith.front.eliminate_front.rest hk) := by
    intro a b h
    have := congrArg Fin.val h
    simp only [arith.front.eliminate_front.rest] at this
    exact Fin.ext (by omega)
  set a : Fin (kx + r - kx) := ⟨j.val, by have := j.isLt; omega⟩ with ha
  have ra : arith.front.eliminate_front.rest hk a = jj := rfl
  have x : (Pi.single jj (1 : ℂ) : Fin (kx + r) → ℂ) ∘ arith.front.eliminate_front.rest hk = Pi.single a 1 := by
    funext b
    by_cases h : b = a
    · subst h
      simp [ra]
    · have : arith.front.eliminate_front.rest hk b ≠ jj := fun e => h (rest_inj (e.trans ra.symm))
      simp [h, this]
  have h4 := c4 (Pi.single jj 1)
  rw [x, qf_unit, qf_unit, Matrix.submatrix_apply, ra] at h4
  have hA : (P.1.herm jj jj).re = (P.1 jj jj).val.re := by
    simp [PairMat.herm, Cells.herm, PairMat.exact]
  have hT : (rep.mat.herm jj jj).re = (rep.mat jj jj).val.re := by
    simp [PairMat.herm, Cells.herm, PairMat.exact]
  rw [hA, hT] at h4
  have below : (rep.mat jj jj).val.re ≤ -(2 : ℝ) ^ (-600 : ℤ) :=
    le_trans (le_trans (le_add_of_nonneg_right (by positivity)) h4) Pre
  have eout : (show ComplexBall from ballOfPair (rep.mat jj jj)).hi.val
      + (show ComplexBall from ballOfPair (rep.mat jj jj)).lo.val = (rep.mat jj jj).val.re := rfl
  have c := c2 jj jj (by rw [hjj]; simp) le_rfl
  have low : |(show ComplexBall from ballOfPair (rep.mat jj jj)).lo.val|
      ≤ 2 * u * |(show ComplexBall from ballOfPair (rep.mat jj jj)).hi.val| := (c.2.1.1 c.1.1.1).2
  have neg : (rep.mat jj jj).val.re < 0 :=
    lt_of_le_of_lt below (neg_lt_zero.2 (zpow_pos (by norm_num) _))
  refine ⟨?_, ?_⟩
  · show (show ComplexBall from ballOfPair (rep.mat jj jj)).hi.val
      + (show ComplexBall from ballOfPair (rep.mat jj jj)).lo.val ≤ _
    rw [eout]
    exact below
  · show (show ComplexBall from ballOfPair (rep.mat jj jj)).hi.val < 0
    by_contra h
    have h0 := not_lt.1 h
    have two : 2 * u ≤ 1 := by unfold u; norm_num
    rw [abs_of_nonneg h0] at low
    have l := (abs_le.1 low).1
    have := mul_le_mul_of_nonneg_right two h0
    rw [← eout] at neg
    linarith

/-- **From the conclusions of `blocks` alone**: for a column of the form that is 0 for this mode, the diagonal of `T`
there is at most 0. -/
theorem FrequencyForm.blocks.zero_column_le {kx r nu : ℕ} (A0 : Matrix (Fin (kx + r)) (Fin (kx + r)) ℂ)
    (B : Matrix (Fin nu) (Fin (kx + r)) ℂ) (D : Matrix (Fin nu) (Fin nu) ℂ) (hD : D.PosDef)
    (T : Matrix (Fin r) (Fin r) ℂ)
    (below : ∀ (ξ : Fin kx → ℂ) (y : Fin r → ℂ), ∃ u : Fin nu → ℂ,
      Cells.qf T y ≤ Cells.qf A0 (Fin.append ξ y) + 2 * (star u ⬝ᵥ (B *ᵥ Fin.append ξ y)).re - Cells.qf D u)
    (j : Fin r) (zA : ∀ i, A0 i (Fin.natAdd kx j) = 0) (zB : ∀ i, B i (Fin.natAdd kx j) = 0) : (T j j).re ≤ 0 := by
  obtain ⟨u, h⟩ := below 0 (Pi.single j 1)
  have e : Fin.append (0 : Fin kx → ℂ) (Pi.single j (1 : ℂ)) = Pi.single (Fin.natAdd kx j) 1 := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have ne : Fin.castAdd r a ≠ Fin.natAdd kx j := fun h => by
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := a.isLt
        omega
      rw [Fin.append_left, Pi.single_eq_of_ne ne]
      rfl
    · rw [Fin.append_right]
      by_cases h : b = j
      · subst h
        simp
      · have ne : Fin.natAdd kx b ≠ Fin.natAdd kx j := fun e => h (Fin.natAdd_injective _ _ e)
        rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne ne]
  have bz : B *ᵥ (Pi.single (Fin.natAdd kx j) (1 : ℂ)) = 0 := by
    rw [Matrix.mulVec_single_one]
    exact funext zB
  have az : Cells.qf A0 (Pi.single (Fin.natAdd kx j) 1) = 0 := by
    rw [qf_unit, zA]
    rfl
  have dp : 0 ≤ Cells.qf D u := hD.posSemidef.re_dotProduct_nonneg u
  rw [e, qf_unit, az, bz, dotProduct_zero, Complex.zero_re] at h
  linarith

end cells.elimination

#print axioms cells.elimination.FrequencyForm.blocks.second_diagonal_le
#print axioms cells.elimination.FrequencyForm.blocks.zero_column_le
