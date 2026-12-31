import Audit.Common.BallExpr
import Audit.orbit.torus

/-!
# Three facts on the generated kernels of `arith/balls.py` (page `arith/balls.md`, `evaluate`, `FusedKernel.run`)

(a) `torusKernel_contract`: the formula `conj(a c) m`, as `BallExpr.eval` computes it, keeps
`orbit.torus.KernelContract`: it encloses, and its four output words are small, also where the radius is not finite.
(b) `floor_eval`: if a formula ends in a product or a scaling, or in sums and copies with such a term, its radius is
not finite or `≥ 2^-1000`. (c) `sumRows_encloses`: the `4 g` rows of a sum enclose numbers whose sum is the exact sum.
The model of (c) is read from the text of the kernel (`arith/balls.py`, `_kernel_text`): thread `e = 128 b + t` visits
`e, e + 128 g, ...`, adds with `ball_add` from `(0,0,0)`, then the 32 threads of a group join in five steps.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls

namespace Common.TorusKernel

/-! ## (a) the low words of the formula of `torus_matrix` -/

/-- One part of a product of two complex balls: two `pair_prod`, joined by `pair_sum`. -/
private lemma joined_small (M : ArithModel) {ah al bh bl p e ch cl dh dl q f q' f' h l : Float64Val}
    (hp : pair_prod M ah al bh bl = (p, e)) (hq : pair_prod M ch cl dh dl = (q, f))
    (sign : (q' = q ∧ f' = f) ∨ (q' = q.neg ∧ f' = f.neg)) (out : pair_sum M p e q' f' = (h, l))
    (sa : SmallLow ah al) (sb : SmallLow bh bl) (sc : SmallLow ch cl) (sd : SmallLow dh dl) : SmallLow h l := by
  intro fh
  obtain ⟨-, s2, s3⟩ := pair_sum.contract M out
  obtain ⟨-, fe, -, ff⟩ := s2 fh
  have g : f.IsFin ∧ |f'.val| = |f.val| := by
    rcases sign with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨ff, rfl⟩
    · exact ⟨isFin_neg_iff.1 ff, by rw [val_neg, abs_neg]⟩
  have a1 : |e.val| ≤ 2 ^ (1000 : ℤ) := by
    obtain ⟨-, -, -, -, -, r3, -, -⟩ := (pair_prod.contract M (α := 2) (β := 2) hp (by norm_num)
      (by norm_num) (fun h _ => (sa h).2) (fun h _ => (sb h).2)).1 fe
    exact r3
  have b1 : |f.val| ≤ 2 ^ (1000 : ℤ) := by
    obtain ⟨-, -, -, -, -, r3, -, -⟩ := (pair_prod.contract M (α := 2) (β := 2) hq (by norm_num)
      (by norm_num) (fun h _ => (sc h).2) (fun h _ => (sd h).2)).1 g.1
    exact r3
  obtain ⟨l1, l2, -, -⟩ := s3 fh a1 (g.2 ▸ b1)
  refine ⟨l1, l2.trans ?_⟩
  nlinarith [mul_nonneg u_nonneg (abs_nonneg h.val)]

/-- The product of two complex balls with small low words has small low words. -/
theorem mul_CC_small (M : ArithModel) (a b : ComplexBall) (sa : SmallLow a.hi a.lo) (sa' : SmallLow a.ihi a.ilo)
    (sb : SmallLow b.hi b.lo) (sb' : SmallLow b.ihi b.ilo) :
    SmallLow (ball_mul_CC M a b).hi (ball_mul_CC M a b).lo ∧
      SmallLow (ball_mul_CC M a b).ihi (ball_mul_CC M a b).ilo := by
  rcases h1 : pair_prod M a.hi a.lo b.hi b.lo with ⟨p₁, e₁⟩
  rcases h2 : pair_prod M a.ihi a.ilo b.ihi b.ilo with ⟨q₁, f₁⟩
  rcases h3 : pair_prod M a.hi a.lo b.ihi b.ilo with ⟨p₂, e₂⟩
  rcases h4 : pair_prod M a.ihi a.ilo b.hi b.lo with ⟨q₂, f₂⟩
  have out : pair_sum M p₁ e₁ q₁.neg f₁.neg = ((ball_mul_CC M a b).hi, (ball_mul_CC M a b).lo) := by
    rw [ball_mul_CC_def, h1, h2, h3, h4]
  have out' : pair_sum M p₂ e₂ q₂ f₂ = ((ball_mul_CC M a b).ihi, (ball_mul_CC M a b).ilo) := by
    rw [ball_mul_CC_def, h1, h2, h3, h4]
  exact ⟨joined_small M h1 h2 (Or.inr ⟨rfl, rfl⟩) out sa sb sa' sb',
    joined_small M h3 h4 (Or.inl ⟨rfl, rfl⟩) out' sa sb' sa' sb⟩

/-- A part of a complex ball times a real ball is the product of two real balls. -/
private lemma mul_CR_parts (M : ArithModel) (a : ComplexBall) (b : RealBall) (z : Float64Val) :
    ((ball_mul_CR M a b).hi = (ball_mul_RR M ⟨a.hi, a.lo, z⟩ b).hi ∧
      (ball_mul_CR M a b).lo = (ball_mul_RR M ⟨a.hi, a.lo, z⟩ b).lo) ∧
    ((ball_mul_CR M a b).ihi = (ball_mul_RR M ⟨a.ihi, a.ilo, z⟩ b).hi ∧
      (ball_mul_CR M a b).ilo = (ball_mul_RR M ⟨a.ihi, a.ilo, z⟩ b).lo) := by
  rcases hp : pair_prod M a.hi a.lo b.hi b.lo with ⟨p, e⟩
  rcases hq : pair_prod M a.ihi a.ilo b.hi b.lo with ⟨q, f⟩
  rw [ball_mul_CR_def, ball_mul_RR_def, ball_mul_RR_def]
  simp only [hp, hq, and_self]

private lemma mul_RR_small (M : ArithModel) (a b : RealBall) (sa : SmallLow a.hi a.lo) (sb : SmallLow b.hi b.lo) :
    SmallLow (ball_mul_RR M a b).hi (ball_mul_RR M a b).lo := by
  intro fh
  obtain ⟨-, -, g1, g2, -⟩ := (ball_mul_RR.contract M a b).2.2.2.1 sa sb fh
  refine ⟨g1, g2.trans ?_⟩
  nlinarith [mul_nonneg u_nonneg (abs_nonneg (ball_mul_RR M a b).hi.val)]

theorem mul_CR_small (M : ArithModel) (a : ComplexBall) (b : RealBall) (sa : SmallLow a.hi a.lo)
    (sa' : SmallLow a.ihi a.ilo) (sb : SmallLow b.hi b.lo) :
    SmallLow (ball_mul_CR M a b).hi (ball_mul_CR M a b).lo ∧
      SmallLow (ball_mul_CR M a b).ihi (ball_mul_CR M a b).ilo := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mul_CR_parts M a b float64Zero
  rw [h1, h2, h3, h4]
  exact ⟨mul_RR_small M _ _ sa sb, mul_RR_small M _ _ sa' sb⟩

private lemma small_neg {h l : Float64Val} (s : SmallLow h l) : SmallLow h.neg l.neg := by
  intro f
  obtain ⟨g1, g2⟩ := s (isFin_neg_iff.1 f)
  exact ⟨isFin_neg_iff.2 g1, by rwa [val_neg, val_neg, abs_neg, abs_neg]⟩

/-- `conj(a c) m`, the formula of `small_program(0)` (`orbit/torus.py`). -/
def torusExpr (a c : ComplexBall) (m : RealBall) : BallExpr Unit .complex :=
  .mul (.conj (.mul (.leaf (k := .complex) fun _ => a) (.leaf (k := .complex) fun _ => c)))
    (.leaf (k := .real) fun _ => m)

noncomputable def torusValue (M : ArithModel) (keepLow : Bool) (a c : ComplexBall) (m : RealBall) : ComplexBall :=
  (torusExpr a c m).eval M keepLow ()

lemma torusValue_eq (M : ArithModel) (keepLow : Bool) (a c : ComplexBall) (m : RealBall) :
    torusValue M keepLow a c m =
      ball_mul_CR M ⟨(ball_mul_CC M a c).hi, (ball_mul_CC M a c).lo, (ball_mul_CC M a c).ihi.neg,
        (ball_mul_CC M a c).ilo.neg, (ball_mul_CC M a c).rad⟩ m := rfl

theorem torusValue_spec (M : ArithModel) (keepLow : Bool) (a c : ComplexBall) (m : RealBall) (x y : ℂ) (w : ℝ)
    (ha : EnclosesC a x) (hc : EnclosesC c y) (hm : Encloses m w)
    (s1 : SmallLow a.hi a.lo) (s2 : SmallLow a.ihi a.ilo) (s3 : SmallLow c.hi c.lo) (s4 : SmallLow c.ihi c.ilo)
    (s5 : SmallLow m.hi m.lo) :
    EnclosesC (torusValue M keepLow a c m) (starRingEnd ℂ (x * y) * w) ∧
      SmallLow (torusValue M keepLow a c m).hi (torusValue M keepLow a c m).lo ∧
      SmallLow (torusValue M keepLow a c m).ihi (torusValue M keepLow a c m).ilo := by
  refine ⟨?_, ?_⟩
  · have m' : BallArr.Encloses (ι := Unit) (k := .real) (fun _ => m) (fun _ => (w : ℂ)) :=
      fun _ => ⟨by simpa using hm, by simp⟩
    have := BallExpr.eval_encloses M keepLow (torusExpr a c m)
      (X := fun _ => starRingEnd ℂ (x * y) * w) ⟨⟨trivial, trivial⟩, trivial⟩
      ⟨fun _ => starRingEnd ℂ (x * y), fun _ => (w : ℂ),
        ⟨fun _ => x * y, ⟨fun _ => x, fun _ => y, fun _ => ha, fun _ => hc, fun _ => rfl⟩, fun _ => rfl⟩,
        m', fun _ => rfl⟩
    exact this ()
  · obtain ⟨t1, t2⟩ := mul_CC_small M a c s1 s2 s3 s4
    rw [torusValue_eq]
    exact mul_CR_small M _ m t1 (small_neg t2) s5

/-- The generated kernel. The program sorts the two names of a product, so both orders of `a c` are allowed. -/
noncomputable def torusKernel (M : ArithModel) (keepLow : Bool) (a c : ComplexBall) (m : RealBall) :
    Prog ComplexBall :=
  Prog.any fun r => r = torusValue M keepLow a c m ∨ r = torusValue M keepLow c a m

/-- The two fields of `orbit.torus.KernelContract`, for the model of the kernel. -/
theorem torusKernel_contract (M : ArithModel) (keepLow : Bool) :
    orbit.torus.KernelContract (torusKernel M keepLow) := by
  refine ⟨fun a c m r hr x y w ha hc hm s1 s2 s3 s4 s5 => ?_, fun a c m => ⟨_, Or.inl rfl⟩⟩
  rcases hr with rfl | rfl
  · exact torusValue_spec M keepLow a c m x y w ha hc hm s1 s2 s3 s4 s5
  · rw [mul_comm x y]
    exact torusValue_spec M keepLow c a m y x w hc ha hm s3 s4 s1 s2 s5

/-! ## (b) the least radius -/

variable {ι : Type}

/-- The formula ends in a product or a scaling (a leaf: its own radius is paid), up to sums and copies. -/
def Paid : {k : Kind} → BallExpr ι k → Prop
  | _, .leaf a => ∀ i, (a i).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (a i).rad.val
  | _, .add a b => Paid a ∨ Paid b
  | _, .mul _ _ => True
  | _, .neg a => Paid a
  | _, .conj a => Paid a
  | _, .re a => Paid a
  | _, .im a => Paid a
  | _, .inv _ => False
  | _, .timesI a => Paid a
  | _, .toComplex a => Paid a
  | _, .scale2 _ _ => True

/-! ### The radius of each operation, on balls of a fixed kind -/

private lemma rad_add_RR (M : ArithModel) (a b : RealBall) : (ball_add_RR M a b).rad =
    M.fma_ru (M.add_ru (mag_R a) (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by
  rw [ball_add_RR_def]
private lemma rad_add_CC (M : ArithModel) (a b : ComplexBall) : (ball_add_CC M a b).rad =
    M.fma_ru (M.add_ru (mag_C M a) (mag_C M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by
  rw [ball_add_CC_def]
private lemma rad_add_CR (M : ArithModel) (a : ComplexBall) (b : RealBall) : (ball_add_CR M a b).rad =
    M.fma_ru (M.add_ru a.hi.abs (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by
  rw [ball_add_CR_def]
private lemma rad_add_RC (M : ArithModel) (a : RealBall) (b : ComplexBall) : (ball_add_RC M a b).rad =
    M.fma_ru (M.add_ru b.hi.abs (mag_R a)) float64Pow2Neg104 (M.add_ru b.rad a.rad) := by
  rw [ball_add_RC_def, ball_add_CR_def]
private lemma rad_mul_RR (M : ArithModel) (a b : RealBall) : (ball_mul_RR M a b).rad =
    product_radius M (mag_R a) a.rad (mag_R b) b.rad float64Pow2Neg103 := by
  rw [ball_mul_RR_def]
private lemma rad_mul_CC (M : ArithModel) (a b : ComplexBall) : (ball_mul_CC M a b).rad =
    product_radius M (mag_C M a) a.rad (mag_C M b) b.rad float64Pow2Neg102 := by
  rw [ball_mul_CC_def]
private lemma rad_mul_CR (M : ArithModel) (a : ComplexBall) (b : RealBall) : (ball_mul_CR M a b).rad =
    product_radius M (mag_C M a) a.rad (mag_R b) b.rad float64Pow2Neg103 := by
  rw [ball_mul_CR_def]
private lemma rad_mul_RC (M : ArithModel) (a : RealBall) (b : ComplexBall) : (ball_mul_RC M a b).rad =
    product_radius M (mag_C M b) b.rad (mag_R a) a.rad float64Pow2Neg103 := by
  rw [ball_mul_RC_def, ball_mul_CR_def]
private lemma rad_scale_R (M : ArithModel) (keepLow : Bool) (a : RealBall) (s : Float64Val) :
    (ball_scale2_R M keepLow a s).rad = M.fma_ru a.rad s.abs float64Pow2Neg1000 := by
  rw [ball_scale2_R_def]
private lemma rad_scale_C (M : ArithModel) (keepLow : Bool) (a : ComplexBall) (s : Float64Val) :
    (ball_scale2_C M keepLow a s).rad = M.fma_ru a.rad s.abs float64Pow2Neg1000 := by
  rw [ball_scale2_C_def]
private lemma nR (a : RealBall) : (ball_neg_R a).rad = a.rad := by rw [ball_neg_R_def]
private lemma nC (a : ComplexBall) : (ball_neg_C a).rad = a.rad := by rw [ball_neg_C_def]
private lemma reR (a : RealBall) : (ball_re_R a).rad = a.rad := by rw [ball_re_R_def]
private lemma reC (a : ComplexBall) : (ball_re_C a).rad = a.rad := by rw [ball_re_C_def]
private lemma imR (a : ComplexBall) : (ball_im a).rad = a.rad := by rw [ball_im_def]
private lemma tR (a : RealBall) : (ball_times_i_R a).rad = a.rad := by rw [ball_times_i_R_def]
private lemma tC (a : ComplexBall) : (ball_times_i_C a).rad = a.rad := by rw [ball_times_i_C_def]
private lemma cR (a : RealBall) : (ball_to_complex_R a).rad = a.rad := by rw [ball_to_complex_R_def]
private lemma cC (a : ComplexBall) : (ball_to_complex_C a).rad = a.rad := by rw [ball_to_complex_C_def]

private lemma sum_rad (M : ArithModel) {ma mb ra rb c : Float64Val} (h1 : NonNegOrInf ma) (h2 : NonNegOrInf mb)
    (h3 : NonNegOrInf ra) (h4 : NonNegOrInf rb) (hc : NonNegOrInf c)
    (f : (M.fma_ru (M.add_ru ma mb) c (M.add_ru ra rb)).IsFin) :
    ra.IsFin ∧ rb.IsFin ∧ ra.val ≤ (M.fma_ru (M.add_ru ma mb) c (M.add_ru ra rb)).val ∧
      rb.val ≤ (M.fma_ru (M.add_ru ma mb) c (M.add_ru ra rb)).val := by
  obtain ⟨f1, f2, f3⟩ := fma_ru_isFin_args M f
  obtain ⟨f4, f5⟩ := add_ru_isFin_args M f3
  have l1 := le_add_ru_val M f3
  have l2 := le_fma_ru_val M f
  have p := mul_nonneg ((nonNegOrInf_add_ru M h1 h2).2 f1) (hc.2 f2)
  have q1 := h3.2 f4
  have q2 := h4.2 f5
  exact ⟨f4, f5, by linarith, by linarith⟩

private lemma c104 : NonNegOrInf float64Pow2Neg104 :=
  nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)

/-- Through `ball_add`, in all four kinds: the radius of a finite sum is at least each added radius. -/
theorem add_rad (M : ArithModel) : {k₁ k₂ : Kind} → (a : BallOf k₁) → (b : BallOf k₂) →
    NonNegOrInf a.rad → NonNegOrInf b.rad → (BallOf.add M a b).rad.IsFin →
    a.rad.IsFin ∧ b.rad.IsFin ∧ a.rad.val ≤ (BallOf.add M a b).rad.val ∧ b.rad.val ≤ (BallOf.add M a b).rad.val
  | .real, .real, a, b, ha, hb, f => by
    have e : (BallOf.add M (k₁ := .real) (k₂ := .real) a b).rad =
        M.fma_ru (M.add_ru (mag_R a) (mag_R b)) float64Pow2Neg104 (M.add_ru (RealBall.rad a) (RealBall.rad b)) := by
      exact rad_add_RR M a b
    rw [e] at f ⊢
    exact sum_rad M (mag_R.contract a).1 (mag_R.contract b).1 ha hb c104 f
  | .complex, .complex, a, b, ha, hb, f => by
    have e : (BallOf.add M (k₁ := .complex) (k₂ := .complex) a b).rad = M.fma_ru (M.add_ru (mag_C M a) (mag_C M b))
        float64Pow2Neg104 (M.add_ru (ComplexBall.rad a) (ComplexBall.rad b)) := by
      exact rad_add_CC M a b
    rw [e] at f ⊢
    exact sum_rad M (mag_C.contract M a).1 (mag_C.contract M b).1 ha hb c104 f
  | .complex, .real, a, b, ha, hb, f => by
    have e : (BallOf.add M (k₁ := .complex) (k₂ := .real) a b).rad = M.fma_ru (M.add_ru (ComplexBall.hi a).abs
        (mag_R b)) float64Pow2Neg104 (M.add_ru (ComplexBall.rad a) (RealBall.rad b)) := by
      exact rad_add_CR M a b
    rw [e] at f ⊢
    exact sum_rad M (nonNegOrInf_abs _) (mag_R.contract b).1 ha hb c104 f
  | .real, .complex, a, b, ha, hb, f => by
    have e : (BallOf.add M (k₁ := .real) (k₂ := .complex) a b).rad = M.fma_ru (M.add_ru (ComplexBall.hi b).abs
        (mag_R a)) float64Pow2Neg104 (M.add_ru (ComplexBall.rad b) (RealBall.rad a)) := by
      exact rad_add_RC M a b
    rw [e] at f ⊢
    obtain ⟨g1, g2, g3, g4⟩ := sum_rad M (nonNegOrInf_abs _) (mag_R.contract a).1 hb ha c104 f
    exact ⟨g2, g1, g4, g3⟩

private lemma prod_rad (M : ArithModel) {ma ra mb rb c : Float64Val} (h1 : NonNegOrInf ma) (h2 : NonNegOrInf mb)
    (hc : NonNegOrInf c) (h3 : NonNegOrInf ra) (h4 : NonNegOrInf rb) (f : (product_radius M ma ra mb rb c).IsFin) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ (product_radius M ma ra mb rb c).val := by
  obtain ⟨-, r2, r3⟩ := product_radius.contract M (ra := ra) (rb := rb) h1 h2 hc
  obtain ⟨f1, f2, f3, f4, f5⟩ := r2 f
  refine le_trans ?_ (r3 h3 h4 f)
  have a := h1.2 f1
  have b := h3.2 f2
  have c' := h2.2 f3
  have d := h4.2 f4
  have e := hc.2 f5
  have u0 := u_nonneg
  have p1 : 0 ≤ (1 + 2 * u) * ma.val * ((1 + 2 * u) * mb.val * c.val + rb.val) := by positivity
  have p2 : 0 ≤ ((1 + 2 * u) * mb.val + rb.val) * ra.val := by positivity
  linarith

/-- A product has a radius that is not finite or `≥ 2^-1000`. -/
theorem mul_rad (M : ArithModel) : {k₁ k₂ : Kind} → (a : BallOf k₁) → (b : BallOf k₂) →
    NonNegOrInf a.rad → NonNegOrInf b.rad → (BallOf.mul M a b).rad.IsFin →
    (2 : ℝ) ^ (-1000 : ℤ) ≤ (BallOf.mul M a b).rad.val
  | .real, .real, a, b, ha, hb, f => by
    have e : (BallOf.mul M (k₁ := .real) (k₂ := .real) a b).rad =
        product_radius M (mag_R a) (RealBall.rad a) (mag_R b) (RealBall.rad b) float64Pow2Neg103 := by
      exact rad_mul_RR M a b
    rw [e] at f ⊢
    exact prod_rad M (mag_R.contract a).1 (mag_R.contract b).1
      (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)) ha hb f
  | .complex, .complex, a, b, ha, hb, f => by
    have e : (BallOf.mul M (k₁ := .complex) (k₂ := .complex) a b).rad = product_radius M (mag_C M a)
        (ComplexBall.rad a) (mag_C M b) (ComplexBall.rad b) float64Pow2Neg102 := by
      exact rad_mul_CC M a b
    rw [e] at f ⊢
    exact prod_rad M (mag_C.contract M a).1 (mag_C.contract M b).1
      (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)) ha hb f
  | .complex, .real, a, b, ha, hb, f => by
    have e : (BallOf.mul M (k₁ := .complex) (k₂ := .real) a b).rad = product_radius M (mag_C M a)
        (ComplexBall.rad a) (mag_R b) (RealBall.rad b) float64Pow2Neg103 := by
      exact rad_mul_CR M a b
    rw [e] at f ⊢
    exact prod_rad M (mag_C.contract M a).1 (mag_R.contract b).1
      (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)) ha hb f
  | .real, .complex, a, b, ha, hb, f => by
    have e : (BallOf.mul M (k₁ := .real) (k₂ := .complex) a b).rad = product_radius M (mag_C M b)
        (ComplexBall.rad b) (mag_R a) (RealBall.rad a) float64Pow2Neg103 := by
      exact rad_mul_RC M a b
    rw [e] at f ⊢
    exact prod_rad M (mag_C.contract M b).1 (mag_R.contract a).1
      (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)) hb ha f

private lemma scale_rad (M : ArithModel) {r f : Float64Val} (hr : NonNegOrInf r)
    (h : (M.fma_ru r f.abs float64Pow2Neg1000).IsFin) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.fma_ru r f.abs float64Pow2Neg1000).val := by
  obtain ⟨f1, f2, -⟩ := fma_ru_isFin_args M h
  refine le_trans ?_ (le_fma_ru_val M h)
  have p := mul_nonneg (hr.2 f1) ((nonNegOrInf_abs f).2 f2)
  have c : float64Pow2Neg1000.val = (2 : ℝ) ^ (-1000 : ℤ) := rfl
  rw [c]
  linarith

theorem scale2_rad (M : ArithModel) (keepLow : Bool) (s : Float64Val) : {k : Kind} → (a : BallOf k) →
    NonNegOrInf a.rad → (BallOf.scale2 M keepLow s a).rad.IsFin →
    (2 : ℝ) ^ (-1000 : ℤ) ≤ (BallOf.scale2 M keepLow s a).rad.val
  | .real, a, ha, f => by
    have e : (BallOf.scale2 M keepLow s (k := .real) a).rad =
        M.fma_ru (RealBall.rad a) s.abs float64Pow2Neg1000 := by
      exact rad_scale_R M keepLow a s
    rw [e] at f ⊢
    exact scale_rad M ha f
  | .complex, a, ha, f => by
    have e : (BallOf.scale2 M keepLow s (k := .complex) a).rad =
        M.fma_ru (ComplexBall.rad a) s.abs float64Pow2Neg1000 := by
      exact rad_scale_C M keepLow a s
    rw [e] at f ⊢
    exact scale_rad M ha f

private lemma rad_neg : {k : Kind} → (a : BallOf k) → (BallOf.neg a).rad = a.rad
  | .real, a => nR a
  | .complex, a => nC a

private lemma rad_re : {k : Kind} → (a : BallOf k) → (BallOf.re a).rad = a.rad
  | .real, a => reR a
  | .complex, a => reC a

private lemma rad_timesI : {k : Kind} → (a : BallOf k) → (BallOf.timesI a).rad = a.rad
  | .real, a => tR a
  | .complex, a => tC a

private lemma rad_toComplex : {k : Kind} → (a : BallOf k) → (BallOf.toComplex a).rad = a.rad
  | .real, a => cR a
  | .complex, a => cC a

/-- **The floor.** For a formula that is `Paid` and whose leaves enclose: a finite radius is at least `2^-1000`. -/
theorem floor_eval (M : ArithModel) (keepLow : Bool) {k : Kind} (e : BallExpr ι k) {X : ι → ℂ}
    (proper : e.Proper) (h : e.Denotes X) (paid : Paid e) (i : ι) (f : (e.eval M keepLow i).rad.IsFin) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ (e.eval M keepLow i).rad.val := by
  induction e generalizing X i with
  | leaf a => exact paid i f
  | add a b iha ihb =>
    obtain ⟨Y, Z, ha, hb, -⟩ := h
    have na := (BallExpr.eval_encloses M keepLow a proper.1 ha i).rad_nonneg
    have nb := (BallExpr.eval_encloses M keepLow b proper.2 hb i).rad_nonneg
    obtain ⟨fa, fb, la, lb⟩ := add_rad M _ _ na nb f
    rcases paid with p | p
    · exact le_trans (iha proper.1 ha p i fa) la
    · exact le_trans (ihb proper.2 hb p i fb) lb
  | mul a b _ _ =>
    obtain ⟨Y, Z, ha, hb, -⟩ := h
    have na := (BallExpr.eval_encloses M keepLow a proper.1 ha i).rad_nonneg
    have nb := (BallExpr.eval_encloses M keepLow b proper.2 hb i).rad_nonneg
    exact mul_rad M _ _ na nb f
  | neg a ih =>
    obtain ⟨Y, ha, -⟩ := h
    have r : ((BallExpr.neg a).eval M keepLow i).rad = (a.eval M keepLow i).rad := rad_neg _
    rw [r] at f ⊢; exact ih proper ha paid i f
  | conj a ih =>
    obtain ⟨Y, ha, -⟩ := h
    have r : ((BallExpr.conj a).eval M keepLow i).rad = (a.eval M keepLow i).rad := BallOf.rad_conj _
    rw [r] at f ⊢; exact ih proper ha paid i f
  | re a ih =>
    obtain ⟨Y, ha, -⟩ := h
    have r : ((BallExpr.re a).eval M keepLow i).rad = (a.eval M keepLow i).rad := rad_re _
    rw [r] at f ⊢; exact ih proper ha paid i f
  | im a ih =>
    obtain ⟨Y, ha, -⟩ := h
    have r : ((BallExpr.im a).eval M keepLow i).rad = (a.eval M keepLow i).rad := imR _
    rw [r] at f ⊢; exact ih proper ha paid i f
  | inv a _ => exact paid.elim
  | timesI a ih =>
    obtain ⟨Y, ha, -⟩ := h
    have r : ((BallExpr.timesI a).eval M keepLow i).rad = (a.eval M keepLow i).rad := rad_timesI _
    rw [r] at f ⊢; exact ih proper ha paid i f
  | toComplex a ih =>
    have r : ((BallExpr.toComplex a).eval M keepLow i).rad = (a.eval M keepLow i).rad := rad_toComplex _
    rw [r] at f ⊢; exact ih (X := X) proper h paid i f
  | scale2 s a _ =>
    obtain ⟨Y, ha, -⟩ := h
    exact scale2_rad M keepLow s _ (BallExpr.eval_encloses M keepLow a proper.2 ha i).rad_nonneg f

/-! ## (c) the rows of a sum -/

def zeroBall : RealBall := ⟨float64Zero, float64Zero, float64Zero⟩

/-- The running indices of thread `start` of `g` blocks of 128 threads. -/
def visits (n g start : ℕ) : List ℕ := (List.range n).filter fun e => e % (g * 128) = start

noncomputable def threadSum (M : ArithModel) (r : ℕ → RealBall) (l : List ℕ) : RealBall :=
  l.foldl (fun s e => ball_add_RR M s (r e)) zeroBall

/-- One step of the join: each lane adds the ball of the lane `lane xor m`. -/
noncomputable def shuffle (M : ArithModel) (V : ℕ → RealBall) (m : ℕ) : ℕ → RealBall :=
  fun lane => ball_add_RR M (V lane) (V (lane ^^^ m))

/-- Row `4 b + w`: the ball of lane 0 of group `w` of block `b` after the five steps. -/
noncomputable def sumRow (M : ArithModel) (r : ℕ → RealBall) (n g b w : ℕ) : RealBall :=
  [16, 8, 4, 2, 1].foldl (shuffle M) (fun lane => threadSum M r (visits n g (b * 128 + w * 32 + lane))) 0

private lemma zero_encloses : Encloses zeroBall 0 := by
  have z : float64Zero.val = 0 := rfl
  refine Encloses.of_finite trivial trivial trivial ?_ ?_ <;> simp [zeroBall, z]

private lemma fold_encloses (M : ArithModel) {r : ℕ → RealBall} {x : ℕ → ℝ} (l : List ℕ)
    (h : ∀ e ∈ l, Encloses (r e) (x e)) (s : RealBall) (a : ℝ) (hs : Encloses s a) :
    Encloses (l.foldl (fun s e => ball_add_RR M s (r e)) s) (a + (l.map x).sum) := by
  induction l generalizing s a with
  | nil => simpa using hs
  | cons e l ih =>
    have := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) _ _
      ((ball_add_RR.contract M s (r e)).1 a (x e) hs (h e List.mem_cons_self))
    simpa [add_assoc] using this

private lemma thread_encloses (M : ArithModel) {r : ℕ → RealBall} {x : ℕ → ℝ} {n g start : ℕ}
    (h : ∀ e < n, Encloses (r e) (x e)) :
    Encloses (threadSum M r (visits n g start))
      (∑ e ∈ (Finset.range n).filter (fun e => e % (g * 128) = start), x e) := by
  have nd : (visits n g start).Nodup := List.nodup_range.filter _
  have s : (visits n g start).toFinset = (Finset.range n).filter fun e => e % (g * 128) = start := by
    ext e; simp [visits]
  rw [← s, List.sum_toFinset x nd]
  have := fold_encloses M (x := x) (visits n g start)
    (fun e he => h e (List.mem_range.1 (List.mem_filter.1 he).1)) zeroBall 0 zero_encloses
  simpa [threadSum] using this

private lemma shuffle_encloses (M : ArithModel) {V : ℕ → RealBall} {Y : ℕ → ℝ} (m : ℕ)
    (h : ∀ lane, Encloses (V lane) (Y lane)) (lane : ℕ) :
    Encloses (shuffle M V m lane) (Y lane + Y (lane ^^^ m)) :=
  (ball_add_RR.contract M _ _).1 _ _ (h _) (h _)

private lemma five_steps (M : ArithModel) {V : ℕ → RealBall} {Y : ℕ → ℝ} (h : ∀ lane, Encloses (V lane) (Y lane)) :
    Encloses ([16, 8, 4, 2, 1].foldl (shuffle M) V 0) (∑ lane ∈ Finset.range 32, Y lane) := by
  have h1 := shuffle_encloses M 16 h
  have h2 := shuffle_encloses M 8 h1
  have h3 := shuffle_encloses M 4 h2
  have h4 := shuffle_encloses M 2 h3
  have h5 := shuffle_encloses M 1 h4 0
  have e : [16, 8, 4, 2, 1].foldl (shuffle M) V = shuffle M (shuffle M (shuffle M (shuffle M (shuffle M V 16) 8) 4) 2) 1 :=
    rfl
  rw [e]
  convert h5 using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_xor, Nat.reduceXor]
  ring

private lemma sum_blocks (F : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, F (i * b + j) = ∑ t ∈ Finset.range (a * b), F t := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, Nat.add_mul, one_mul, Finset.sum_range_add]

/-- **Conclusion 3 of `FusedKernel.run`.** There are numbers `X b w`, one for each of the `4 g` rows, with sum equal to
the exact sum over all `n` indices, and row `(b, w)` encloses `X b w`. -/
theorem sumRows_encloses (M : ArithModel) {r : ℕ → RealBall} {x : ℕ → ℝ} {n g : ℕ} (hg : 0 < g)
    (h : ∀ e < n, Encloses (r e) (x e)) :
    ∃ X : ℕ → ℕ → ℝ, (∑ b ∈ Finset.range g, ∑ w ∈ Finset.range 4, X b w = ∑ e ∈ Finset.range n, x e) ∧
      ∀ b w, Encloses (sumRow M r n g b w) (X b w) := by
  set F : ℕ → ℝ := fun t => ∑ e ∈ (Finset.range n).filter (fun e => e % (g * 128) = t), x e with hF
  refine ⟨fun b w => ∑ lane ∈ Finset.range 32, F (b * 128 + w * 32 + lane), ?_, fun b w => ?_⟩
  · have inner : ∀ b, ∑ w ∈ Finset.range 4, ∑ lane ∈ Finset.range 32, F (b * 128 + w * 32 + lane)
        = ∑ t ∈ Finset.range 128, F (b * 128 + t) := fun b => by
      have := sum_blocks (fun t => F (b * 128 + t)) 4 32
      simpa only [add_assoc] using this
    simp only [inner]
    rw [sum_blocks F g 128, hF]
    refine Finset.sum_fiberwise_of_maps_to (fun e _ => ?_) x
    exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
  · exact five_steps M fun lane => thread_encloses M h

/-- If all rows are finite, the exact sum differs from the sum of all `h` and `l` by at most the sum of all `r`. -/
theorem sumRows_error (M : ArithModel) {r : ℕ → RealBall} {x : ℕ → ℝ} {n g : ℕ} (hg : 0 < g)
    (h : ∀ e < n, Encloses (r e) (x e))
    (fin : ∀ b < g, ∀ w < 4, (sumRow M r n g b w).hi.IsFin ∧ (sumRow M r n g b w).rad.IsFin) :
    |∑ e ∈ Finset.range n, x e - ∑ b ∈ Finset.range g, ∑ w ∈ Finset.range 4,
        ((sumRow M r n g b w).hi.val + (sumRow M r n g b w).lo.val)| ≤
      ∑ b ∈ Finset.range g, ∑ w ∈ Finset.range 4, (sumRow M r n g b w).rad.val := by
  obtain ⟨X, sum, enc⟩ := sumRows_encloses M hg h
  rw [← sum]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  obtain ⟨f1, f2⟩ := fin b (Finset.mem_range.1 hb) w (Finset.mem_range.1 hw)
  exact ((enc b w).finite f2 f1).2.2

end Common.TorusKernel

#print axioms Common.TorusKernel.mul_CC_small
#print axioms Common.TorusKernel.mul_CR_small
#print axioms Common.TorusKernel.torusValue_spec
#print axioms Common.TorusKernel.torusKernel_contract
#print axioms Common.TorusKernel.add_rad
#print axioms Common.TorusKernel.mul_rad
#print axioms Common.TorusKernel.scale2_rad
#print axioms Common.TorusKernel.floor_eval
#print axioms Common.TorusKernel.sumRows_encloses
#print axioms Common.TorusKernel.sumRows_error
