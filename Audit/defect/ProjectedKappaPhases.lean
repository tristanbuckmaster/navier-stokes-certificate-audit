import Audit.defect.ProjectedKappaHuge

/-!
# `rounding_per_bound`: the phase term for every `beta > 0`

`phases = tilt * W * |beta| * 64 * u * (nu + 1 + lg)`. For a small `beta` the products are subnormal numbers, and no
relative bound holds. Used here: rounding is monotone, so the computed term grows with `beta`; and it is never below 0.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

open defect.projected.Rel

/-- The rounding of a number that is not below 0 is not below 0, or `+inf`. -/
lemma huge0_round (M : ArithModel) {t : ℝ} (ht : 0 ≤ t) : Huge 0 (roundRNVal M.rn M.rn_mem t) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact Huge.of_fin trivial (rn_nonneg M ht)
  · exact Huge.posInf _
  · have h0 : t = 0 := le_antisymm (le_of_not_gt h2) ht
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

lemma huge0_mul (M : ArithModel) {x y : Float64Val} (hx : Huge 0 x) (hy : y.IsFin) (y0 : 0 < y.val) :
    Huge 0 (M.mul_rn x y) := by
  rcases hx.cases with rfl | ⟨fx, vx⟩
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hy
    have v0 : 0 < v := y0
    have e : M.mul_rn .posInf (.finite v hv) = .posInf := by
      rw [M.mul_rn_eq]
      simp [ieeeMul, v0.ne', v0]
    rw [e]
    exact Huge.posInf _
  · rw [mul_rn_finite M fx hy]
    exact huge0_round M (mul_nonneg vx y0.le)

/-- The six factors of the phase term: the result is never below 0, also if it is not finite. -/
lemma phases_nonneg (M : ArithModel) {t w b c e br : Float64Val} (tf : t.IsFin) (t0 : 0 ≤ t.val) (wf : w.IsFin)
    (w0 : 0 ≤ w.val) (bf : b.IsFin) (b0 : 0 < b.val) (cf : c.IsFin) (c0 : 0 < c.val) (ef : e.IsFin)
    (e0 : 0 < e.val) (rf : br.IsFin) (r0 : 0 < br.val) :
    Huge 0 (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn t w) b) c) e) br) := by
  have h : Huge 0 (M.mul_rn t w) := by
    rw [mul_rn_finite M tf wf]
    exact huge0_round M (mul_nonneg t0 w0)
  exact huge0_mul M (huge0_mul M (huge0_mul M (huge0_mul M h bf b0) cf c0) ef e0) rf r0

/-! ### Rounding is monotone -/

/-- A rounding between two finite roundings is finite and lies between them. -/
lemma round_between (M : ArithModel) {s t s' : ℝ} (h1 : s ≤ t) (h2 : t ≤ s')
    (f1 : (roundRNVal M.rn M.rn_mem s).IsFin) (f2 : (roundRNVal M.rn M.rn_mem s').IsFin) :
    (roundRNVal M.rn M.rn_mem t).IsFin ∧
      (roundRNVal M.rn M.rn_mem s).val ≤ (roundRNVal M.rn M.rn_mem t).val ∧
      (roundRNVal M.rn M.rn_mem t).val ≤ (roundRNVal M.rn M.rn_mem s').val := by
  have a := rn_mono M h1
  have b := rn_mono M h2
  have f : (roundRNVal M.rn M.rn_mem t).IsFin := by
    have g1 := (abs_le.1 ((roundRNVal_isFin_iff M).1 f1)).1
    have g2 := (abs_le.1 ((roundRNVal_isFin_iff M).1 f2)).2
    exact (roundRNVal_isFin_iff M).2 (abs_le.2 ⟨g1.trans a, b.trans g2⟩)
  refine ⟨f, ?_, ?_⟩
  · rw [roundRNVal_val M f1, roundRNVal_val M f]
    exact a
  · rw [roundRNVal_val M f, roundRNVal_val M f2]
    exact b

/-- A product of numbers that are not below 0 is not larger than the product of larger numbers. -/
lemma mul_le_mul_rn (M : ArithModel) {a a' c c' : Float64Val} (h : (M.mul_rn a' c').IsFin) (af : a.IsFin)
    (cf : c.IsFin) (a0 : 0 ≤ a.val) (aa : a.val ≤ a'.val) (c0 : 0 ≤ c.val) (cc : c.val ≤ c'.val) :
    (M.mul_rn a c).IsFin ∧ 0 ≤ (M.mul_rn a c).val ∧ (M.mul_rn a c).val ≤ (M.mul_rn a' c').val := by
  obtain ⟨a'f, c'f⟩ := mul_rn_isFin_args M h
  rw [mul_rn_finite M a'f c'f] at h ⊢
  rw [mul_rn_finite M af cf]
  have z : (roundRNVal M.rn M.rn_mem 0).IsFin ∧ (roundRNVal M.rn M.rn_mem 0).val = 0 := lit_zero M
  obtain ⟨f, lo, hi⟩ := round_between M (mul_nonneg a0 c0) (mul_le_mul aa cc c0 (a0.trans aa)) z.1 h
  exact ⟨f, z.2 ▸ lo, hi⟩

/-- A sum with a second term between two others, both sums finite. -/
lemma add_rn_between_right (M : ArithModel) {c x y z : Float64Val} (hx : (M.add_rn c x).IsFin)
    (hz : (M.add_rn c z).IsFin) (yf : y.IsFin) (xy : x.val ≤ y.val) (yz : y.val ≤ z.val) :
    (M.add_rn c y).IsFin ∧ (M.add_rn c x).val ≤ (M.add_rn c y).val ∧ (M.add_rn c y).val ≤ (M.add_rn c z).val := by
  obtain ⟨cf, xf⟩ := add_rn_isFin_args M hx
  obtain ⟨_, zf⟩ := add_rn_isFin_args M hz
  rw [add_rn_finite M cf xf] at hx ⊢
  rw [add_rn_finite M cf zf] at hz ⊢
  rw [add_rn_finite M cf yf]
  exact round_between M (by linarith) (by linarith) hx hz

/-- The same for the first term. -/
lemma add_rn_between_left (M : ArithModel) {c x y z : Float64Val} (hx : (M.add_rn x c).IsFin)
    (hz : (M.add_rn z c).IsFin) (yf : y.IsFin) (xy : x.val ≤ y.val) (yz : y.val ≤ z.val) :
    (M.add_rn y c).IsFin ∧ (M.add_rn x c).val ≤ (M.add_rn y c).val ∧ (M.add_rn y c).val ≤ (M.add_rn z c).val := by
  obtain ⟨xf, cf⟩ := add_rn_isFin_args M hx
  obtain ⟨zf, _⟩ := add_rn_isFin_args M hz
  rw [add_rn_finite M xf cf] at hx ⊢
  rw [add_rn_finite M zf cf] at hz ⊢
  rw [add_rn_finite M yf cf]
  exact round_between M (by linarith) (by linarith) hx hz

end defect.projected
