import Audit.plane.admissible_charge
import Audit.weights.tail

/-!
# Joining the users of `weights/tail.py` with what is proved of it

`exterior_labels` and `admissible_charges` take facts of `weights/tail.py` as named hypotheses. Here some of them
follow from the conclusions that stand in `Audit/weights/tail.lean`, so the two sides are stated alike.

* `tailBounds_of_tail`: `TailBounds` from `ClassBounds` and `RowBounds`. These two are conclusions of
  `tail_enclosures.contract_of_finite_doubles`, which assumes more than the page (six doubles finite).
* `scaled_of_tail`, `scaled_of_tail_admissible`: the two hypotheses `scaled`, from the contract of
  `TailEnclosures.scaled_gradient`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace exterior.labels

/-- The hypothesis `tail` of `exterior_labels` at one point: the numbers of `enc` are those of `tail_enclosures`
(the class functions of the pair, the rows of side + for `l` and of side - for `q`). -/
theorem tailBounds_of_tail (M : ArithModel) (E : exterior_labels.Enc) (l q : ℕ) (Z : ℕ × ℕ) {nF nP nM : ℕ}
    {CF : weights.tail.Cell nF} {oF : weights.tail.Out} {g : weights.tail.Angle}
    (A : weights.tail.AtAngle CF g) (F : weights.tail.ClassBounds CF oF g)
    {CP : weights.tail.Cell nP} {oP : weights.tail.Out} {pP : weights.tail.Point nP}
    {CM : weights.tail.Cell nM} {oM : weights.tail.Out} {pM : weights.tail.Point nM} {a : ℝ}
    (P : weights.tail.RowBounds M CP oP pP a) (N : weights.tail.RowBounds M CM oM pM a)
    (cP : CP.c_mu.val ≤ 1) (cM : CM.c_mu.val ≤ 1)
    (thLo : E.thLo l q Z = oF.th_lo) (thUp : E.thUp l q Z = oF.th_up) (d2th : E.d2th l q Z = oF.th_d2)
    (vpLo : E.vpLo l q Z = oF.vp_lo) (vpUp : E.vpUp l q Z = oF.vp_up) (d2vp : E.d2vp l q Z = oF.vp_d2)
    (Up : E.Up l Z = ![oP.row0, oP.row1, oP.row2, oP.row3])
    (Um : E.Um q Z = ![oM.row0, oM.row1, oM.row2, oM.row3])
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1 - CF.t_lo.val) :
    exterior_labels.TailBounds E l q Z g.θ (s ^ 2 / CF.L0.val ^ 2 * g.D) g.ϖ g.D'
      (weights.tail.exactTh CP pP) (weights.tail.exactA CP pP CP.mF.val a) (weights.tail.exactAA CP pP)
      (weights.tail.exactB CP pP CP.mF.val a CP.c_mu.val)
      (weights.tail.exactTh CM pM) (weights.tail.exactA CM pM CM.mF.val a) (weights.tail.exactAA CM pM)
      (weights.tail.exactB CM pM CM.mF.val a CM.c_mu.val) := by
  have u0 := u_nonneg
  have pos : (0 : ℝ) < 1 + 20 * u := by linarith
  have size : ∀ x S : ℝ, |x| ≤ (1 + 20 * u) * S → 0 ≤ S := fun x S h =>
    nonneg_of_mul_nonneg_right ((abs_nonneg x).trans h) pos
  have S0 := size _ _ F.th_lo_size
  have T0 := size _ _ F.vp_lo_size
  have D2 : 0 ≤ s ^ 2 / CF.L0.val ^ 2 * g.D := mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) A.D0
  have less : ∀ x y m : ℝ, ∀ k : ℝ, x ≤ y - k * u * m → 0 ≤ k → 0 ≤ m → x ≤ y := fun x y m k h k0 m0 =>
    h.trans (sub_le_self _ (mul_nonneg (mul_nonneg k0 u0) m0))
  have row3 : ∀ {n : ℕ} {C : weights.tail.Cell n} {o : weights.tail.Out} {p : weights.tail.Point n},
      weights.tail.RowBounds M C o p a → C.c_mu.val ≤ 1 →
      o.row3.val ≤ weights.tail.exactB C p C.mF.val a C.c_mu.val := by
    intro n C o p R c1
    refine less _ _ _ _ (R.row3 C.c_mu.val c1 ?_) (by norm_num) (add_nonneg (abs_nonneg _) (sq_nonneg _))
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u0) (by linarith)
  have nn : ∀ x : ℝ, 0 ≤ |x| + 1 := fun x => add_nonneg (abs_nonneg x) zero_le_one
  constructor
  · rw [thLo]; exact less _ _ _ _ F.th_lo (by norm_num) S0
  · rw [thUp]; exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) u0) S0)) F.th_up
  · rw [d2th]
    refine le_trans (le_mul_of_one_le_left D2 (by linarith)) (F.th_d2 s s0 s1)
  · rw [vpLo]; exact less _ _ _ _ F.vp_lo (by norm_num) T0
  · rw [vpUp]; exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) u0) T0)) F.vp_up
  · rw [d2vp]; exact le_trans (le_mul_of_one_le_left A.D'0 (by linarith)) F.vp_d2
  · rw [Up, Um]; exact ⟨P.row0, N.row0⟩
  · rw [Up, Um]; exact ⟨P.th_nonneg.trans P.row0, N.th_nonneg.trans N.row0⟩
  · rw [Up, Um]; exact ⟨less _ _ _ _ P.row1 (by norm_num) (nn _), less _ _ _ _ N.row1 (by norm_num) (nn _)⟩
  · rw [Up, Um]; exact ⟨less _ _ _ _ P.row2 (by norm_num) (nn _), less _ _ _ _ N.row2 (by norm_num) (nn _)⟩
  · rw [Up, Um]; exact ⟨row3 P cP, row3 N cM⟩

/-- The hypothesis `scaled` of `PotBounds` (outside the square, so off the first ring). -/
theorem scaled_of_tail (M : ArithModel) {g t_lo t_up h L0sq : Float64Val} {L0 : ℝ}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hg : g.IsFin ∧ 0 ≤ g.val) (hh : h.IsFin ∧ 0 ≤ h.val) (hL : 0 < L0)
    (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (quiet : (weights.tail.scaledE false g (weights.tail.sOf M t_lo) (weights.tail.sOf M t_up) h
      (weights.tail.invT M t_lo) L0sq).Kept M)
    (off : 0 < t_lo.val) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1 - t_lo.val) (tlo : t_lo.val ≤ t) :
    let v := weights.tail.TailEnclosures.scaled_gradient M false g (weights.tail.sOf M t_lo)
      (weights.tail.sOf M t_up) h (weights.tail.invT M t_lo) L0sq
    v.IsFin → (1 - 4 * u) * (s * h.val / t) ≤ v.val := by
  intro v f
  exact (((weights.tail.TailEnclosures.scaled_gradient.contract M ht htu hg hh hL hq quiet).1 f).1 rfl off).2
    s t s0 s1 tlo

end exterior.labels

namespace plane.admissible_charge

/-- The hypothesis `scaled` of `PointBounds`, on the first ring and off it, from the bounds of the potentials. -/
theorem scaled_of_tail (M : ArithModel) {first : Bool} {g t_lo t_up h L0sq : Float64Val} {L0 : ℝ}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hg : g.IsFin ∧ 0 ≤ g.val) (hh : h.IsFin ∧ 0 ≤ h.val) (hL : 0 < L0)
    (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (quiet : (weights.tail.scaledE first g (weights.tail.sOf M t_lo) (weights.tail.sOf M t_up) h
      (weights.tail.invT M t_lo) L0sq).Kept M)
    (off : first = false → 0 < t_lo.val)
    {s t gp : ℝ} (s0 : 0 < s) (s1 : s ≤ 1 - t_lo.val) (s2 : 1 - t_up.val ≤ s) (tlo : t_lo.val ≤ t)
    (ring : first = true → gp ≤ g.val) (away : first = false → gp ≤ s ^ 3 * h.val / (L0 ^ 2 * t)) :
    let v := weights.tail.TailEnclosures.scaled_gradient M first g (weights.tail.sOf M t_lo)
      (weights.tail.sOf M t_up) h (weights.tail.invT M t_lo) L0sq
    v.IsFin → (L0 / s) ^ 2 * gp ≤ (1 + 21 * u) * v.val := by
  intro v f
  have c := (weights.tail.TailEnclosures.scaled_gradient.contract M ht htu hg hh hL hq quiet).1 f
  have u0 := u_nonneg
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have scale : 0 ≤ (L0 / s) ^ 2 := sq_nonneg _
  have absorb : ∀ x y k : ℝ, 0 ≤ y → 1 ≤ (1 + 21 * u) * (1 - k * u) → (1 - k * u) * x ≤ y → 0 ≤ x →
      x ≤ (1 + 21 * u) * y := by
    intro x y k _ one le x0
    have h1 := mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ 1 + 21 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_right one x0
    rw [one_mul, mul_assoc] at h2
    exact h2.trans h1
  have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu u0
  cases first with
  | false =>
    have t0 : 0 < t := lt_of_lt_of_le (off rfl) tlo
    have d := c.1 rfl (off rfl)
    have le := d.2 s t s0.le s1 tlo
    have x0 : 0 ≤ s * h.val / t := div_nonneg (mul_nonneg s0.le hh.2) t0.le
    refine le_trans ?_ (absorb _ _ 4 d.1 (by nlinarith) le x0)
    refine (mul_le_mul_of_nonneg_left (away rfl) scale).trans (le_of_eq ?_)
    have h2 : s ≠ 0 := s0.ne'
    have h3 : t ≠ 0 := t0.ne'
    have h4 : L0 ≠ 0 := hL.ne'
    field_simp
  | true =>
    have d := c.2 rfl
    have le := d.2.2 s s2
    have x0 : 0 ≤ L0 ^ 2 * g.val / s ^ 2 := div_nonneg (mul_nonneg (sq_nonneg _) hg.2) (sq_nonneg _)
    refine le_trans ?_ (absorb _ _ 20 d.2.1 (by nlinarith) le x0)
    refine (mul_le_mul_of_nonneg_left (ring rfl) scale).trans (le_of_eq ?_)
    rw [div_pow]; ring

/-- The hypotheses `s_up`, `s_lo`, `inv_t` of `PointBounds` from the rounded numbers of a mesh cell. -/
theorem rounded_cell_of_tail (M : ArithModel) {t_lo t_up : Float64Val}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    {s t : ℝ} (s1 : s ≤ 1 - t_lo.val) (s2 : 1 - t_up.val ≤ s) (tlo : t_lo.val ≤ t) :
    (1 - u) * s ≤ (weights.tail.sOf M t_lo).val ∧ (weights.tail.sOf M t_up).val ≤ (1 + u) * s ∧
    (0 < t_lo.val → (weights.tail.invT M t_lo).IsFin → (1 - u) * (1 / t) ≤ (weights.tail.invT M t_lo).val) := by
  have u0 := u_nonneg
  have u1 : 0 ≤ 1 - u := by
    have : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
    linarith
  obtain ⟨-, lo, -, -⟩ := weights.tail.sOf_facts M ht.1 ht.2.1 ht.2.2
  obtain ⟨f, -, -, -⟩ := weights.tail.sOf_facts M htu.1 htu.2.1 htu.2.2
  refine ⟨?_, ?_, fun pos fin => ?_⟩
  · have h := lo.1
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left s1 u1).trans h
  · have err : |(weights.tail.sOf M t_up).val - (float64One.val - t_up.val)| ≤ u * |float64One.val - t_up.val| :=
      sub_rn_rel_err M (a := float64One) f
    have x0 : 0 ≤ 1 - t_up.val := by linarith [htu.2.2]
    rw [val_float64One, abs_of_nonneg x0] at err
    have h := (abs_le.1 err).2
    have k := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  · have h := (weights.tail.invT_within M ht.1 pos ht.2.2 fin).1
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le pos tlo) u1).trans h

end plane.admissible_charge

#print axioms exterior.labels.tailBounds_of_tail
#print axioms exterior.labels.scaled_of_tail
#print axioms plane.admissible_charge.scaled_of_tail
#print axioms plane.admissible_charge.rounded_cell_of_tail
