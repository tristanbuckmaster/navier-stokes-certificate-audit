import Audit.orbit.tables
import Audit.arith.kernels.balls
import Audit.arith.balls
import NSOrbit.Proofs.Rnd311Main

/-!
# `orbit/torus.py`

Page: `torus.md`. So far: `roots_of_unity` (lines 31 and 34-35), `torus_matrix` (lines 59-60 and 66-67),
`torus_samples` (lines 111-113), `add_sums` (lines 153-169), `up_double`.

Supporting theorem used: `rnd_311` (the bound of one item of `add_sums`). The supporting theorems for the other functions (RND-18,
RND-29 V2, RND-31, RND-35, RND-308, RND-309, RND-312) speak of what a called function does, or of another function, or
assume more than the page does; see the notes at the functions.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common

namespace orbit.torus

open arith.kernels.balls

/-! ### `roots_of_unity` -/

/-- Lines 31 and 34-35 for one `a`: the two triples of `arb_to_ball` of the Arb balls of cosine and sine become the
complex ball `H = h1 + i h2`, `L = l1 + i l2`, `r = RN(RN(r1 + r2) (1 + 8u))`. -/
noncomputable irreducible_def root_ball (M : ArithModel) (c s : Arb) : Prog ComplexBall := do
  let p ← orbit.tables.arb_to_ball M c
  let q ← orbit.tables.arb_to_ball M s
  pure ⟨p.hi, p.lo, q.hi, q.lo, M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))⟩

/-- `orbit.torus.roots_of_unity`, the step on the values: `c a`, `s a` are the Arb balls
`(arb(2a)/N).cos_pi()` and `.sin_pi()` of line 31. -/
noncomputable irreducible_def roots_of_unity (M : ArithModel) {N : ℕ} (c s : Fin N → Arb) :
    Prog (Fin N → ComplexBall) :=
  Prog.each fun a => root_ball M (c a) (s a)

theorem root_ball.exists_result (M : ArithModel) (c s : Arb) : ∃ r, r ∈ root_ball M c s := by
  rw [root_ball_def]
  refine Prog.exists_bind (orbit.tables.arb_to_ball.exists_result M c) fun p _ => ?_
  exact Prog.exists_bind (orbit.tables.arb_to_ball.exists_result M s) fun q _ => Prog.exists_pure _

theorem roots_of_unity.exists_result (M : ArithModel) {N : ℕ} (c s : Fin N → Arb) :
    ∃ r, r ∈ roots_of_unity M c s := by
  rw [roots_of_unity_def]; exact Prog.exists_each fun _ => root_ball.exists_result M _ _

private lemma inn_of_sum (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) :
    NonNegOrInf (M.mul_rn (M.add_rn a b) (lit M (1 + 2 ^ (-50 : ℤ)))) := by
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  rw [show lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 from roundRNVal_eq_self M p8]
  exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M ha hb)
    ⟨by simp, fun _ => by change (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ); positivity⟩

/-- `RN(RN(r1 + r2) (1 + 8u)) ≥ r1 + r2` for finite radii `≥ 0`. -/
private lemma radius_sum (M : ArithModel) {a b : Float64Val}
    (fin : (M.mul_rn (M.add_rn a b) (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin) (a0 : NonNegOrInf a) (b0 : NonNegOrInf b) :
    a.IsFin ∧ b.IsFin ∧ a.val + b.val ≤ (M.mul_rn (M.add_rn a b) (lit M (1 + 2 ^ (-50 : ℤ)))).val := by
  have u0 : 0 ≤ u := u_nonneg
  have usmall : u ≤ 1 / 1000000 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 := roundRNVal_eq_self M p8
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have sfin : (M.add_rn a b).IsFin := (mul_rn_isFin_args M fin).1
  have hab := add_rn_isFin_args M sfin
  have av := a0.2 hab.1
  have bv := b0.2 hab.2
  refine ⟨hab.1, hab.2, ?_⟩
  have sval : (M.add_rn a b).val = M.rn (a.val + b.val) := add_rn_val M sfin
  set s := (M.add_rn a b).val with hs
  have s0 : 0 ≤ s := by rw [sval]; exact rn_nonneg M (add_nonneg av bv)
  have sdbl : IsFloat64Unbounded s := isFloat64Unbounded_val sfin
  have Eval : (M.mul_rn (M.add_rn a b) (lit M (1 + 2 ^ (-50 : ℤ)))).val = M.rn (s * (1 + 2 ^ (-50 : ℤ))) := by
    rw [mul_rn_val M fin, p8eq, ← hs]; rfl
  rw [Eval]
  have s1 : s ≤ s * (1 + 2 ^ (-50 : ℤ)) := le_mul_of_one_le_right s0 (by rw [e8]; linarith)
  rcases lt_or_ge s ((2 : ℝ) ^ (-1022 : ℤ)) with small | large
  · have sm : a.val + b.val < (2 : ℝ) ^ (-1022 : ℤ) := by
      by_contra c
      have := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (not_lt.1 c)
      linarith
    have ex : M.rn (a.val + b.val) = a.val + b.val := rn_of_unbounded M
      (isFloat64Unbounded_add_of_small (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
        (by rwa [abs_of_nonneg (add_nonneg av bv)]))
    rw [← ex, ← sval]; exact le_rn_of_le M sdbl s1
  have low : (1 - u) * (a.val + b.val) ≤ s := by
    rw [sval]
    exact rn_add_ge M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2) (add_nonneg av bv)
  have g : (1 - u) * (s * (1 + 2 ^ (-50 : ℤ))) ≤ M.rn (s * (1 + 2 ^ (-50 : ℤ))) :=
    rn_ge_of_normal M (large.trans s1)
  refine le_trans ?_ g
  rw [e8]
  have S0 : 0 ≤ a.val + b.val := add_nonneg av bv
  have fac : (1 : ℝ) ≤ (1 - u) * (1 + 8 * u) * (1 - u) := by
    have h1 : 1 + 6 * u ≤ (1 - u) * (1 + 8 * u) := by nlinarith
    have h2 : (1 : ℝ) ≤ (1 + 6 * u) * (1 - u) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  calc a.val + b.val ≤ (1 - u) * (1 + 8 * u) * (1 - u) * (a.val + b.val) := le_mul_of_one_le_left S0 fac
    _ = (1 - u) * (1 + 8 * u) * ((1 - u) * (a.val + b.val)) := by ring
    _ ≤ (1 - u) * (1 + 8 * u) * s := mul_le_mul_of_nonneg_left low (mul_nonneg (by linarith) (by linarith))
    _ = (1 - u) * (s * (1 + 8 * u)) := by ring

/-- One ball of `roots_of_unity`. `hc`, `hs`: the Arb balls contain `cos t`, `sin t` (`Assumptions.md`: Arb).
1. If the radius is finite, then `|e^{i t} - (H + L)| ≤ r`.
2. Read `float` as rounding to nearest (open on the page: L3). Then `|Re L| ≤ u |Re H|`, `|Im L| ≤ u |Im H|` (where
the part of `H` is finite), and the ball encloses `e^{i t}`.
3. If also the Arb balls have radius at most `10^-20` (open: L4), then the four words are finite and each part of `H`
is within `1.01 u` of `cos t`, `sin t`.
The old RND-308 gives 1. only with the distance to the high words of two exact balls, and RND-32 (c) gives 2. only for
midpoints away from 0; so they are not used here, but inside `arb_to_ball`. -/
theorem root_ball.contract (M : ArithModel) (c s : Arb) (t : ℝ) (hc : c.Contains (Real.cos t))
    (hs : s.Contains (Real.sin t)) (r : ComplexBall) (out : r ∈ root_ball M c s) :
    NonNegOrInf r.rad ∧
    (r.rad.IsFin →
      ‖Complex.exp (t * Complex.I) - ⟨r.hi.val + r.lo.val, r.ihi.val + r.ilo.val⟩‖ ≤ r.rad.val) ∧
    (r.hi = lit M c.mid → r.lo = lit M (c.mid - r.hi.val) → r.ihi = lit M s.mid → r.ilo = lit M (s.mid - r.ihi.val) →
      (LowWord u r.hi r.lo ∧ LowWord u r.ihi r.ilo ∧ EnclosesC r (Complex.exp (t * Complex.I))) ∧
      (c.rad ≤ 1 / 10 ^ 20 → s.rad ≤ 1 / 10 ^ 20 →
        (r.hi.IsFin ∧ r.lo.IsFin ∧ r.ihi.IsFin ∧ r.ilo.IsFin) ∧
        |r.hi.val - Real.cos t| ≤ 1.01 * u ∧ |r.ihi.val - Real.sin t| ≤ 1.01 * u)) := by
  rw [root_ball_def] at out
  obtain ⟨p, hp, q, hq, rfl⟩ := out
  have cp := orbit.tables.arb_to_ball.contract M c p hp
  have cq := orbit.tables.arb_to_ball.contract M s q hq
  have η0 : 0 < etaMin := etaMin_pos
  have u0 : 0 ≤ u := u_nonneg
  have rad0 := inn_of_sum M cp.1.1 cq.1.1
  have part1 : (M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin →
      ‖Complex.exp (t * Complex.I) - ⟨p.hi.val + p.lo.val, q.hi.val + q.lo.val⟩‖ ≤
        (M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))).val := by
    intro fin
    obtain ⟨pf, qf, le⟩ := radius_sum M fin cp.1.1 cq.1.1
    have wp := cp.1.2.2 pf
    have wq := cq.1.2.2 qf
    have a := (cp.2.1 wp.1 wp.2 pf _ hc).1
    have b := (cq.2.1 wq.1 wq.2 qf _ hs).1
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_trans (add_le_add ?_ ?_) le)
    · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]; change |Real.cos t - (p.hi.val + p.lo.val)| ≤ _
      linarith
    · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; change |Real.sin t - (q.hi.val + q.lo.val)| ≤ _
      linarith
  refine ⟨rad0, part1, fun e1 e2 e3 e4 => ?_⟩
  -- the low words are small as soon as the high words are finite
  have low : ∀ (v : Arb) (h l : Float64Val), h = lit M v.mid → l = lit M (v.mid - h.val) → LowWord u h l := by
    intro v h l eh el hf
    subst eh el
    exact orbit.tables.small_low M v.mid hf
  have low1 : LowWord u p.hi p.lo := low c p.hi p.lo e1 e2
  have low2 : LowWord u q.hi q.lo := low s q.hi q.lo e3 e4
  have enc : WideValidComplex ⟨p.hi, p.lo, q.hi, q.lo, M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))⟩
      (Complex.exp (t * Complex.I)) := by
    by_cases rf : (M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin
    swap
    · exact (EnclosesC.of_not_isFin (a := ⟨p.hi, p.lo, q.hi, q.lo, _⟩) _ rad0 rf).2
    obtain ⟨pf, qf, -⟩ := radius_sum M rf cp.1.1 cq.1.1
    have wp := cp.1.2.2 pf
    have wq := cq.1.2.2 qf
    have d := part1 rf
    obtain ⟨rv, hrv, re⟩ := exists_finite_of_isFin rf
    obtain ⟨h1, hh1, e1'⟩ := exists_finite_of_isFin wp.1
    obtain ⟨l1, hl1, e2'⟩ := exists_finite_of_isFin wp.2
    obtain ⟨h2, hh2, e3'⟩ := exists_finite_of_isFin wq.1
    obtain ⟨l2, hl2, e4'⟩ := exists_finite_of_isFin wq.2
    have s1 := (low1 wp.1).2
    have s2 := (low2 wq.1).2
    rw [re, e1', e2', e3', e4'] at d
    rw [e1', e2'] at s1
    rw [e3', e4'] at s2
    change |l1| ≤ u * |h1| at s1
    change |l2| ≤ u * |h2| at s2
    change ‖Complex.exp (t * Complex.I) - ⟨h1 + l1, h2 + l2⟩‖ ≤ rv at d
    have r0 : 0 ≤ rv := le_trans (norm_nonneg _) d
    have dist : √(((Complex.exp (t * Complex.I)).re - (h1 + l1)) ^ 2 +
        ((Complex.exp (t * Complex.I)).im - (h2 + l2)) ^ 2) ≤ rv := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im] at d
      exact d
    unfold WideValidComplex
    simp only [re, e1', e2', e3', e4']
    refine ⟨r0, ?_, ⟨hh1, hl1, hrv, r0, Or.inl s1⟩, ⟨hh2, hl2, hrv, r0, Or.inl s2⟩⟩
    simpa only [partErrSq, sub_sub] using dist
  refine ⟨⟨low1, low2, rad0, enc⟩, fun nc ns => ?_⟩
  -- one part: finite, near the exact value
  have part : ∀ (v : Arb) (x : ℝ) (h l : Float64Val), v.Contains x → |x| ≤ 1 → v.rad ≤ 1 / 10 ^ 20 →
      h = lit M v.mid → l = lit M (v.mid - h.val) → h.IsFin ∧ l.IsFin ∧ |h.val - x| ≤ 1.01 * u := by
    intro v x h l hv x1 narrow eh el
    have mx : |x - v.mid| ≤ 1 / 10 ^ 20 := le_trans hv narrow
    have mb : |v.mid| ≤ 1 + 1 / 10 ^ 20 := by
      have := abs_sub_abs_le_abs_sub v.mid x
      rw [abs_sub_comm] at this
      linarith
    have m2 : |v.mid| ≤ 2 := mb.trans (by norm_num)
    have two : IsFloat64Unbounded (2 : ℝ) := by
      simpa using isFloat64Unbounded_zpow (e := 1) (by norm_num)
    have rb : |M.rn v.mid| ≤ omegaMax := (abs_rn_le_of_abs_le M two m2).trans two_le_omegaMax
    have hfin : (lit M v.mid).IsFin := (roundRNVal_isFin_iff M).2 rb
    have hval : (lit M v.mid).val = M.rn v.mid := roundRNVal_val M hfin
    have sl := orbit.tables.small_low M v.mid hfin
    subst eh el
    refine ⟨hfin, sl.1, ?_⟩
    rw [hval]
    have err := abs_rn_sub_le M v.mid
    have tri : |M.rn v.mid - x| ≤ |M.rn v.mid - v.mid| + |x - v.mid| := by
      rw [abs_sub_comm x]; exact abs_sub_le _ _ _
    have uv : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
    have big : (1 : ℝ) / 10 ^ 16 ≤ u := by rw [uv]; norm_num
    have tiny : etaMin / 2 ≤ 1 / 10 ^ 30 := by
      have := bounds.arb_tables.etaMin_le
      linarith
    have um : u * |v.mid| ≤ u * (1 + 1 / 10 ^ 20) := mul_le_mul_of_nonneg_left mb u0
    linarith
  have A := part c _ p.hi p.lo hc (Real.abs_cos_le_one t) nc e1 e2
  have B := part s _ q.hi q.lo hs (Real.abs_sin_le_one t) ns e3 e4
  exact ⟨⟨A.1, A.2.1, B.1, B.2.1⟩, A.2.2, B.2.2⟩

/-- The premises of conclusions 2 and 3 can hold: `float` to the nearest double gives a result with these words. -/
theorem root_ball.exists_nearest (M : ArithModel) (c s : Arb) :
    ∃ r, r ∈ root_ball M c s ∧ r.hi = lit M c.mid ∧ r.lo = lit M (c.mid - r.hi.val) ∧ r.ihi = lit M s.mid ∧
      r.ilo = lit M (s.mid - r.ihi.val) := by
  obtain ⟨p, hp, ph, pl⟩ := orbit.tables.arb_to_ball.exists_nearest M c
  obtain ⟨q, hq, qh, ql⟩ := orbit.tables.arb_to_ball.exists_nearest M s
  refine ⟨⟨p.hi, p.lo, q.hi, q.lo, M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))⟩, ?_, ph, pl, qh, ql⟩
  rw [root_ball_def]
  exact ⟨p, hp, q, hq, rfl⟩

/-- `roots_of_unity`: entry `a` has the properties of `root_ball.contract` with `t = 2π a / N`. -/
theorem roots_of_unity.contract (M : ArithModel) {N : ℕ} (c s : Fin N → Arb)
    (hc : ∀ a : Fin N, (c a).Contains (Real.cos (2 * Real.pi * (a : ℕ) / N)))
    (hs : ∀ a : Fin N, (s a).Contains (Real.sin (2 * Real.pi * (a : ℕ) / N)))
    (r : Fin N → ComplexBall) (out : r ∈ roots_of_unity M c s) (a : Fin N) :
    let z := Complex.exp ((2 * Real.pi * (a : ℕ) / N : ℝ) * Complex.I)
    NonNegOrInf (r a).rad ∧
    ((r a).rad.IsFin →
      ‖z - ⟨(r a).hi.val + (r a).lo.val, (r a).ihi.val + (r a).ilo.val⟩‖ ≤ (r a).rad.val) ∧
    ((r a).hi = lit M (c a).mid → (r a).lo = lit M ((c a).mid - (r a).hi.val) → (r a).ihi = lit M (s a).mid →
      (r a).ilo = lit M ((s a).mid - (r a).ihi.val) →
      (LowWord u (r a).hi (r a).lo ∧ LowWord u (r a).ihi (r a).ilo ∧ EnclosesC (r a) z) ∧
      ((c a).rad ≤ 1 / 10 ^ 20 → (s a).rad ≤ 1 / 10 ^ 20 →
        ((r a).hi.IsFin ∧ (r a).lo.IsFin ∧ (r a).ihi.IsFin ∧ (r a).ilo.IsFin) ∧
        |(r a).hi.val - Real.cos (2 * Real.pi * (a : ℕ) / N)| ≤ 1.01 * u ∧
        |(r a).ihi.val - Real.sin (2 * Real.pi * (a : ℕ) / N)| ≤ 1.01 * u)) := by
  rw [roots_of_unity_def] at out
  exact root_ball.contract M (c a) (s a) _ (hc a) (hs a) (r a) (out a)

/-! ### `torus_matrix` -/

/-- The multiplicity of a key: 1 for `(0,0)`, else 2. -/
def mult (j : ℤ × ℤ) : ℝ := if j = 0 then 1 else 2

/-- The place `(s j) mod N` of line 59, in `0, ..., N - 1` also for negative `j` (`Assumptions.md`, section 8, N16). -/
def phase {N : ℕ} (hN : 0 < N) (s : ℕ) (j : ℤ) : Fin N :=
  ⟨((s * j) % (N : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (s * j) (show (N : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (s * j) (show (0 : ℤ) < N by omega)
    omega⟩

/-- The factor `m` of lines 62-65 as a number: `2 - [j = (0,0)]`, or `mu`. -/
def factor (mu : Option Float64Val) (j : ℤ × ℤ) : Float64Val :=
  mu.getD (if j = 0 then .finite 1 isFloat64_one else .finite 2 (by
    simpa using isFloat64_zpow (e := 1) (by norm_num) (by norm_num)))

/-- `orbit.torus.torus_matrix`, lines 59-60 and 66-67. `roots1`, `roots2` are the balls of `roots_of_unity`,
`kernel` is `FusedKernel.run` of `small_program(0)`, the formula `conj(a c) m`, for one place. The second number of
samples `n2` is `N2` if not given. Row `(s1, s2)` stands at `s1 n2 + s2`. -/
def torus_matrix (M : ArithModel) (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall) {K N1 N2 : ℕ}
    (N1pos : 0 < N1) (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ) (mu : Option Float64Val) (n2 : ℕ)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall) : Prog (Fin (N1 * n2) → Fin K → ComplexBall) :=
  Prog.each fun row => Prog.each fun k =>
    let s := finProdFinEquiv.symm row
    let m := factor mu (keys k)
    let z := M.mul_rn float64Zero m
    kernel (roots1 (phase N1pos s.1 (keys k).1)) (roots2 (phase N2pos s.2 (keys k).2)) ⟨m, z, z⟩

/-- What is assumed of the kernel: conclusion 1 of `FusedKernel.run` (`arith/balls.md`, `arith/balls.py:634-674`),
which no Lean file defines yet. As on that page, it speaks only of inputs that enclose the numbers meant and have
small low words. -/
structure KernelContract (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall) : Prop where
  run : ∀ a c m r, r ∈ kernel a c m → ∀ (x y : ℂ) (w : ℝ), EnclosesC a x → EnclosesC c y → Encloses m w →
    SmallLow a.hi a.lo → SmallLow a.ihi a.ilo → SmallLow c.hi c.lo → SmallLow c.ihi c.ilo → SmallLow m.hi m.lo →
    EnclosesC r (starRingEnd ℂ (x * y) * w) ∧ SmallLow r.hi r.lo ∧ SmallLow r.ihi r.ilo
  exists_result : ∀ a c m, ∃ r, r ∈ kernel a c m

/-- The kernel that answers every call with radius `+∞` keeps the contract: the assumption can hold. -/
example : KernelContract fun _ _ _ => Prog.any fun r => r = ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩ :=
  ⟨fun _ _ _ r h _ _ _ _ _ _ _ _ _ _ _ => by
    subst h
    have z : float64Zero.val = 0 := rfl
    have small : SmallLow float64Zero float64Zero := fun _ => ⟨trivial, by simp [z]⟩
    exact ⟨.of_not_isFin _ ⟨by simp, fun h => h.elim⟩ (fun h => h), small, small⟩,
   fun _ _ _ => ⟨_, rfl⟩⟩

theorem torus_matrix.exists_result (M : ArithModel) {kernel} (kc : KernelContract kernel) {K N1 N2 : ℕ}
    (N1pos : 0 < N1) (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ) (mu : Option Float64Val) (n2 : ℕ)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall) :
    ∃ T, T ∈ torus_matrix M kernel N1pos N2pos keys mu n2 roots1 roots2 :=
  Prog.exists_each fun _ => Prog.exists_each fun _ => kc.exists_result _ _ _

private lemma exp_phase {N : ℕ} (hN : 0 < N) (s : ℕ) (j : ℤ) :
    Complex.exp ((2 * Real.pi * (phase hN s j : ℕ) / N : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (j * s) / N : ℝ) * Complex.I) := by
  have h1 := Int.emod_nonneg (s * j) (show (N : ℤ) ≠ 0 by omega)
  have val : ((phase hN s j : ℕ) : ℤ) = (s * j) % N := Int.toNat_of_nonneg h1
  have split : (j : ℤ) * s = (phase hN s j : ℕ) + N * ((s * j) / N) := by
    rw [val, mul_comm j]; exact (Int.emod_add_mul_ediv _ _).symm
  have splitR : (j : ℝ) * s = (phase hN s j : ℕ) + N * (((s * j) / N : ℤ) : ℝ) := by exact_mod_cast split
  have N0 : (N : ℝ) ≠ 0 := by positivity
  have e : (2 * Real.pi * (j * s) / N : ℝ) =
      2 * Real.pi * (phase hN s j : ℕ) / N + (((s * j) / N : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [splitR]; field_simp
  rw [e, Complex.ofReal_add, add_mul, Complex.exp_add]
  have one : Complex.exp ((((((s * j) / N : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((((s * j) / N : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (((s * j) / N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [one, mul_one]

/-- The number that the entry of row `(s1, s2)` and key `j` stands for. -/
noncomputable def entry (N1 N2 : ℕ) (j : ℤ × ℤ) (s1 s2 : ℕ) : ℂ :=
  Complex.exp (-(((2 * Real.pi * (j.1 * s1) / N1 + 2 * Real.pi * (j.2 * s2) / N2 : ℝ) : ℂ) * Complex.I))

/-- `torus_matrix`. `h1`, `h2`: the balls of the roots enclose the roots, and `small1`, `small2`: their low words are
small (`roots_of_unity`, conclusions 1 and 2).
`mu_fin`: `mu`, if given, is finite (by the callers it is 1).
1., 2. The entry of row `s1 n2 + s2` and key `j` encloses `m_j e^{-2πi (j1 s1/N1 + j2 s2/N2)}` with `m_j = mult j`,
or `mu`. 3. All low words are small. -/
theorem torus_matrix.contract (M : ArithModel) {kernel} (kc : KernelContract kernel) {K N1 N2 : ℕ} (N1pos : 0 < N1)
    (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ) (mu : Option Float64Val) (n2 : ℕ) (roots1 : Fin N1 → ComplexBall)
    (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    (mu_fin : ∀ v, mu = some v → v.IsFin) (T : Fin (N1 * n2) → Fin K → ComplexBall)
    (out : T ∈ torus_matrix M kernel N1pos N2pos keys mu n2 roots1 roots2) :
    ∀ (s1 : Fin N1) (s2 : Fin n2) (k : Fin K),
      EnclosesC (T (finProdFinEquiv (s1, s2)) k)
        ((if mu = none then mult (keys k) else (factor mu (keys k)).val) * entry N1 N2 (keys k) s1 s2) ∧
      SmallLow (T (finProdFinEquiv (s1, s2)) k).hi (T (finProdFinEquiv (s1, s2)) k).lo ∧
      SmallLow (T (finProdFinEquiv (s1, s2)) k).ihi (T (finProdFinEquiv (s1, s2)) k).ilo := by
  intro s1 s2 k
  have o := out (finProdFinEquiv (s1, s2)) k
  simp only [Equiv.symm_apply_apply] at o
  have mfin : (factor mu (keys k)).IsFin := by
    unfold factor
    cases mu with
    | none => simp only [Option.getD_none]; split_ifs <;> trivial
    | some v => exact mu_fin v rfl
  have mval : (factor mu (keys k)).val = (if mu = none then mult (keys k) else (factor mu (keys k)).val) := by
    cases mu with
    | none =>
      simp only [if_true]
      unfold factor mult
      simp only [Option.getD_none]
      split_ifs <;> rfl
    | some v => simp
  have z : M.mul_rn float64Zero (factor mu (keys k)) = float64Zero := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin mfin
    have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
    rw [e, show float64Zero = .finite 0 z0 from rfl, bounds.arb_tables.mul_rn_fin, zero_mul]
    exact roundRNVal_eq_self M z0
  have point : Encloses ⟨factor mu (keys k), M.mul_rn float64Zero (factor mu (keys k)),
      M.mul_rn float64Zero (factor mu (keys k))⟩ (factor mu (keys k)).val := by
    rw [z]; exact encloses_point mfin
  have x : EnclosesC (roots1 (phase N1pos s1 (keys k).1))
      (Complex.exp ((2 * Real.pi * ((keys k).1 * (s1 : ℕ)) / N1 : ℝ) * Complex.I)) := by
    rw [← exp_phase N1pos s1 (keys k).1]; exact h1 _
  have y : EnclosesC (roots2 (phase N2pos s2 (keys k).2))
      (Complex.exp ((2 * Real.pi * ((keys k).2 * (s2 : ℕ)) / N2 : ℝ) * Complex.I)) := by
    rw [← exp_phase N2pos s2 (keys k).2]; exact h2 _
  have msmall : SmallLow (factor mu (keys k)) (M.mul_rn float64Zero (factor mu (keys k))) := by
    rw [z]
    have z0 : float64Zero.val = 0 := rfl
    exact fun _ => ⟨trivial, by
      rw [z0, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)⟩
  obtain ⟨E, sa, sb⟩ := kc.run _ _ _ _ o _ _ _ x y point (small1 _).1 (small1 _).2 (small2 _).1 (small2 _).2 msmall
  refine ⟨?_, sa, sb⟩
  have e : starRingEnd ℂ (Complex.exp ((2 * Real.pi * ((keys k).1 * (s1 : ℕ)) / N1 : ℝ) * Complex.I) *
      Complex.exp ((2 * Real.pi * ((keys k).2 * (s2 : ℕ)) / N2 : ℝ) * Complex.I)) = entry N1 N2 (keys k) s1 s2 := by
    unfold entry
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  refine (congrArg (EnclosesC _) ?_).mp E
  rw [← mval, e]
  exact mul_comm _ _

/-! ### `torus_samples` -/

/-- What `ball_product` computes before its radius (`arith/balls.py`, lines 831-836), for `n` rows and `S` columns:
the two words of the product of the middles and the norms. -/
structure Middles (n S : ℕ) where
  h : Arr .real n S
  l : Arr .real n S
  row1 : Fin n → Float64Val
  row2 : Fin n → Float64Val
  radA : Fin n → Float64Val
  col1 : Fin S → Float64Val
  col2 : Fin S → Float64Val
  radB : Fin S → Float64Val

/-- What is assumed of this part of `ball_product` for two complex operands read as real rows: the premises of
`arith.balls.ball_product.contract_real`, if no bit of the fault word was reported. Their suppliers: `arith/balls.md`
(`ball_product`, Assumes) and `arith/residue_product.md` (`to_integers`, `product_of_integers`, `error_bound`,
`row_norms`). The composition of these calls is not defined in a Lean file. -/
def MiddlesContract {n S K : ℕ}
    (middles : (Fin n → Fin K → ComplexBall) → (Fin S → Fin K → ComplexBall) → Prog (Middles n S)) : Prop :=
  ∀ a b o, o ∈ middles a b → ∀ (A : Fin n → Fin K → ℂ) (B : Fin S → Fin K → ℂ),
    (∀ i k, EnclosesC (a i k) (A i k)) → (∀ j k, EnclosesC (b j k) (B j k)) →
    arith.balls.RowsFit (k := .complex) a A o.radA ∧ arith.balls.RowsFit (k := .complex) b B o.radB ∧
    arith.balls.MiddleFits (k := .real) o.h o.l o.row1 o.row2 o.col1 o.col2 (fun i j =>
      ∑ t : Fin K ⊕ Fin K,
        ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (a i k)).re)
          (fun k => (arith.balls.midpoint (k := .complex) (a i k)).im) t : ℝ) : ℂ) *
        ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (b j k)).re)
          (fun k => (arith.balls.midpoint (k := .complex) (b j k)).im) t : ℝ) : ℂ)) ∧
    (∀ i, ∑ t, ‖arith.balls.midpoint (k := .complex) (a i t)‖ ^ 2 ≤ (o.row2 i).val ^ 2) ∧
    (∀ j, ∑ t, ‖arith.balls.midpoint (k := .complex) (b j t)‖ ^ 2 ≤ (o.col1 j).val ^ 2)

/-- `orbit.torus.torus_samples`, lines 111-113 and the matrix of line 106: for one name, the rows of amplitude balls
`amps` (nodes times keys) times the torus matrix, both read as real rows. The radius is that of
`arith.balls.ball_product`; `middles` is what it computes before. -/
noncomputable def torus_samples (M : ArithModel) (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall)
    {n K N1 N2 n2 : ℕ}
    (middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * n2) → Fin K → ComplexBall) → Prog (Middles n (N1 * n2)))
    (N1pos : 0 < N1) (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ) (roots1 : Fin N1 → ComplexBall)
    (roots2 : Fin N2 → ComplexBall) (amps : Fin n → Fin K → ComplexBall) : Prog (Fin n → Fin (N1 * n2) → RealBall) := do
  let T ← torus_matrix M kernel N1pos N2pos keys none n2 roots1 roots2
  let o ← middles amps T
  pure (arith.balls.ball_product M (k := .real) o.h o.l o.row1 o.row2 o.radA o.col1 o.col2 o.radB)

/-- There is a result if `middles` has one for the torus matrices that occur. (It cannot be asked for all inputs:
`MiddlesContract` forbids a result for a row with a high word that is not finite.) -/
theorem torus_samples.exists_result (M : ArithModel) {kernel} (kc : KernelContract kernel) {n K N1 N2 n2 : ℕ}
    {middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * n2) → Fin K → ComplexBall) → Prog (Middles n (N1 * n2))}
    (N1pos : 0 < N1) (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall) (amps : Fin n → Fin K → ComplexBall)
    (mid : ∀ T, T ∈ torus_matrix M kernel N1pos N2pos keys none n2 roots1 roots2 → ∃ o, o ∈ middles amps T) :
    ∃ r, r ∈ torus_samples M kernel middles N1pos N2pos keys roots1 roots2 amps :=
  Prog.exists_bind (torus_matrix.exists_result M kc ..) fun T hT =>
    Prog.exists_bind (mid T hT) fun _ _ => Prog.exists_pure _

/-- `torus_samples`. `amps` encloses the amplitudes `A_k(ν)` (conclusion 2 of `evaluate_batch`, or zeros), `h1`, `h2`:
the roots, `small1`, `small2`: their low words are small (`roots_of_unity`). The entry of node `ν` and sample
`s = (s1, s2)` encloses `Σ_k mult_k Re(A_k(ν) e^{i k·a_s})` with `a_s = (2π s1/N1, 2π s2/N2)`; its low word is small
(`|lo| ≤ u |hi|`), and a finite radius implies finite amplitudes and radii of the row. Bits of the fault word are not
modelled: `MiddlesContract` speaks of results of runs that set none. -/
theorem torus_samples.contract (M : ArithModel) {kernel} (kc : KernelContract kernel) {n K N1 N2 n2 : ℕ}
    {middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * n2) → Fin K → ComplexBall) → Prog (Middles n (N1 * n2))}
    (mc : MiddlesContract middles) (N1pos : 0 < N1) (N2pos : 0 < N2)
    (keys : Fin K → ℤ × ℤ) (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    (amps : Fin n → Fin K → ComplexBall) (A : Fin n → Fin K → ℂ) (hA : ∀ ν k, EnclosesC (amps ν k) (A ν k))
    (r : Fin n → Fin (N1 * n2) → RealBall)
    (out : r ∈ torus_samples M kernel middles N1pos N2pos keys roots1 roots2 amps) :
    ∀ (ν : Fin n) (s1 : Fin N1) (s2 : Fin n2),
      Encloses (r ν (finProdFinEquiv (s1, s2)))
        (∑ k, mult (keys k) * (A ν k * Complex.exp (((2 * Real.pi * ((keys k).1 * (s1 : ℕ)) / N1 +
          2 * Real.pi * ((keys k).2 * (s2 : ℕ)) / N2 : ℝ) : ℂ) * Complex.I)).re) ∧
      LowWord u (r ν (finProdFinEquiv (s1, s2))).hi (r ν (finProdFinEquiv (s1, s2))).lo ∧
      ((r ν (finProdFinEquiv (s1, s2))).rad.IsFin →
        ∀ k, (amps ν k).hi.IsFin ∧ (amps ν k).lo.IsFin ∧ (amps ν k).ihi.IsFin ∧ (amps ν k).ilo.IsFin ∧
          (amps ν k).rad.IsFin) := by
  intro ν s1 s2
  obtain ⟨T, hT, o, ho, out⟩ := out
  obtain rfl : r = _ := out
  have mat := torus_matrix.contract M kc N1pos N2pos keys none n2 roots1 roots2 h1 h2 small1 small2 (by simp) T hT
  have hB : ∀ (j : Fin (N1 * n2)) (k : Fin K), EnclosesC (T j k)
      (mult (keys k) * entry N1 N2 (keys k) (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := fun j k => by
    have := (mat (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 k).1
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
    simpa using this
  obtain ⟨fa, fb, fits, na, nb⟩ := mc _ _ _ ho A _ hA hB
  obtain ⟨⟨-, -, low⟩, -, fin, enc⟩ := arith.balls.ball_product.contract_real M fa fb fits na nb ν
    (finProdFinEquiv (s1, s2))
  refine ⟨?_, ?_, fun f k => ?_⟩
  · have E := enc.1
    rw [Complex.ofReal_re] at E
    refine Eq.mp (congrArg _ ?_) E
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have c : starRingEnd ℂ (entry N1 N2 (keys k) s1 s2) = Complex.exp (((2 * Real.pi * ((keys k).1 * (s1 : ℕ)) / N1 +
        2 * Real.pi * ((keys k).2 * (s2 : ℕ)) / N2 : ℝ) : ℂ) * Complex.I) := by
      unfold entry
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    rw [Equiv.symm_apply_apply, map_mul, Complex.conj_ofReal, c, mul_left_comm, Complex.re_ofReal_mul]
  · exact low
  · have hf := fa.finite ν k
    have rk := (fin f k).1
    have sl := (hA ν k).smallLow rk
    exact ⟨hf.1, (sl.1 hf.1).1, hf.2, (sl.2 hf.2).1, rk⟩

/-- `MiddlesContract` can hold, with a result: rows whose words are all zero, norms of the radii `+∞`. -/
theorem middlesContract_can_hold (n S K : ℕ) :
    ∃ middles : (Fin n → Fin K → ComplexBall) → (Fin S → Fin K → ComplexBall) → Prog (Middles n S),
    MiddlesContract middles ∧ ∀ a b,
      (∀ i k, (a i k).hi = float64Zero ∧ (a i k).lo = float64Zero ∧ (a i k).ihi = float64Zero ∧
        (a i k).ilo = float64Zero) →
      (∀ j k, (b j k).hi = float64Zero ∧ (b j k).lo = float64Zero ∧ (b j k).ihi = float64Zero ∧
        (b j k).ilo = float64Zero) → ∃ o, o ∈ middles a b := by
  have z : float64Zero.val = 0 := rfl
  refine ⟨fun a b => Prog.any fun o =>
      (∀ i k, (a i k).hi = float64Zero ∧ (a i k).lo = float64Zero ∧ (a i k).ihi = float64Zero ∧
        (a i k).ilo = float64Zero) ∧
      (∀ j k, (b j k).hi = float64Zero ∧ (b j k).lo = float64Zero ∧ (b j k).ihi = float64Zero ∧
        (b j k).ilo = float64Zero) ∧
      o = ⟨fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, fun _ => .posInf,
        fun _ => float64Zero, fun _ => float64Zero, fun _ => .posInf⟩, ?_, fun a b ha hb => ⟨_, ha, hb, rfl⟩⟩
  rintro a b o ⟨ha, hb, rfl⟩ A B hA hB
  have mz : ∀ x : ComplexBall, x.hi = float64Zero → x.lo = float64Zero → x.ihi = float64Zero → x.ilo = float64Zero →
      arith.balls.midpoint (k := .complex) x = 0 := by
    intro x e1 e2 e3 e4
    refine Complex.ext ?_ ?_ <;>
      simp [arith.balls.midpoint, BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val, e1, e2, e3, e4, z]
  have ma := fun i k => mz _ (ha i k).1 (ha i k).2.1 (ha i k).2.2.1 (ha i k).2.2.2
  have mb := fun j k => mz _ (hb j k).1 (hb j k).2.1 (hb j k).2.2.1 (hb j k).2.2.2
  have rows : ∀ {m : ℕ} (c : Fin m → Fin K → ComplexBall) (C : Fin m → Fin K → ℂ),
      (∀ i k, EnclosesC (c i k) (C i k)) → (∀ i k, (c i k).hi = float64Zero ∧ (c i k).lo = float64Zero ∧
        (c i k).ihi = float64Zero ∧ (c i k).ilo = float64Zero) →
      arith.balls.RowsFit (k := .complex) c C (fun _ => .posInf) := fun c C hC hc =>
    ⟨hC, fun i k => by
      have e1 := (hc i k).1
      have e3 := (hc i k).2.2.1
      change (c i k).hi.IsFin ∧ (c i k).ihi.IsFin
      rw [e1, e3]; exact ⟨trivial, trivial⟩,
     fun _ => ⟨by simp, fun h => h.elim⟩, fun _ h => h.elim⟩
  refine ⟨rows a A hA ha, rows b B hB hb, ⟨fun _ => ⟨⟨trivial, z.ge⟩, trivial, z.ge⟩, fun _ => ⟨⟨trivial, z.ge⟩, trivial, z.ge⟩,
    fun _ _ => ?_, fun _ _ _ => ?_⟩, fun i => ?_, fun j => ?_⟩
  · exact fun _ => ⟨trivial, by change |float64Zero.val| ≤ u * |float64Zero.val|; simp [z]⟩
  · have s0 : ∀ i j, (∑ t : Fin K ⊕ Fin K,
        ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (a i k)).re)
          (fun k => (arith.balls.midpoint (k := .complex) (a i k)).im) t : ℝ) : ℂ) *
        ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (b j k)).re)
          (fun k => (arith.balls.midpoint (k := .complex) (b j k)).im) t : ℝ) : ℂ)) = 0 := fun i j =>
      Finset.sum_eq_zero fun t _ => by cases t <;> simp [ma]
    rw [s0]
    simp [NumOf.val, NumOf.size, z]
  · simp [ma, z]
  · simp [mb, z]

/-- All assumptions of `torus_samples.contract` can hold together, with a result. -/
theorem torus_samples.assumptions_hold (M : ArithModel) (n K : ℕ) {N1 N2 n2 : ℕ} (N1pos : 0 < N1) (N2pos : 0 < N2)
    (keys : Fin K → ℤ × ℤ) :
    ∃ (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall)
      (middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * n2) → Fin K → ComplexBall) → Prog (Middles n (N1 * n2)))
      (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall) (amps : Fin n → Fin K → ComplexBall),
      KernelContract kernel ∧ MiddlesContract middles ∧
      (∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I))) ∧
      (∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I))) ∧
      (∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo) ∧
      (∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo) ∧
      (∀ ν k, EnclosesC (amps ν k) 0) ∧
      ∃ r, r ∈ torus_samples M kernel middles N1pos N2pos keys roots1 roots2 amps := by
  let z : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩
  have enc : ∀ w : ℂ, EnclosesC z w := fun w => .of_not_isFin _ ⟨by simp [z], fun h => h.elim⟩ (fun h => h)
  have z0 : float64Zero.val = 0 := rfl
  have small : SmallLow float64Zero float64Zero := fun _ => ⟨trivial, by simp [z0]⟩
  have kc : KernelContract fun _ _ _ => Prog.any fun r => r = z :=
    ⟨fun _ _ _ r h _ _ _ _ _ _ _ _ _ _ _ => by
      have e : r = z := h
      rw [e]; exact ⟨enc _, small, small⟩, fun _ _ _ => ⟨z, rfl⟩⟩
  obtain ⟨middles, mc, total⟩ := middlesContract_can_hold n (N1 * n2) K
  refine ⟨_, middles, fun _ => z, fun _ => z, fun _ _ => z, kc, mc, fun _ => enc _, fun _ => enc _,
    fun _ => ⟨small, small⟩, fun _ => ⟨small, small⟩, fun _ _ => enc _, ?_⟩
  refine torus_samples.exists_result M kc N1pos N2pos keys _ _ _ fun T hT => ?_
  refine total _ _ (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) fun j k => ?_
  have h : T j k = z := hT j k
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### `add_sums` -/

/-- One item of `items`: its key, the number of its rows, the rows `(h, l, r)` of the partial sums, its divisor. -/
structure SumItem (Key : Type) where
  key : Key
  count : ℕ
  rows : Fin count → RealBall
  div : ℕ

/-- Lines 153-157: the two proposals `a` and `c` for one item. The sums of PyTorch are in an unknown order. -/
noncomputable def proposals (M : ArithModel) {n : ℕ} (rows : Fin n → RealBall) : Prog (Float64Val × Float64Val) := do
  let a ← Assume.torch.sum M (Fin.append (fun i => (rows i).hi) (fun i => (rows i).lo))
  let moduli ← Assume.torch.sum M (Fin.append (fun i => (rows i).hi.abs) (fun i => (rows i).lo.abs))
  let radii ← Assume.torch.sum M (fun i => (rows i).rad)
  pure (a, M.add_rn (M.mul_rn (M.add_rn radii (M.mul_rn moduli (lit M ((2 * n + 2 : ℕ) * 2 ^ (-53 : ℤ)))))
    (lit M (1 + (2 * n + 8 : ℕ) * 2 ^ (-52 : ℤ)))) (lit M (1 / 10 ^ 300)))

/-- Lines 150-169 for one item. `exact_sums` returns the exact sum of an array of doubles (lines 119-137, used here as
a function). The test of line 165 is made with exact numbers. -/
noncomputable def add_item (M : ArithModel) (exact_sums : (n : ℕ) → (Fin n → Float64Val) → ℝ) {Key : Type}
    [DecidableEq Key] (acc : Key → Option (ℝ × ℝ)) (y : SumItem Key) : Prog (Key → Option (ℝ × ℝ)) := do
  Prog.require (y.count < 10 ^ 6)
  Prog.require (∀ i, (y.rows i).hi.IsFin ∧ (y.rows i).lo.IsFin ∧ (y.rows i).rad.IsFin)
  let p ← proposals M y.rows
  Prog.require (p.1.IsFin ∧ p.2.IsFin)
  Prog.require (|exact_sums _ (Fin.append (fun i => (y.rows i).hi) (fun i => (y.rows i).lo)) - p.1.val| +
    exact_sums _ (fun i => (y.rows i).rad) ≤ p.2.val)
  Prog.require (y.div ≠ 0)
  let old := (acc y.key).getD (0, 0)
  pure (Function.update acc y.key (some (old.1 + p.1.val / y.div, old.2 + p.2.val / y.div)))

/-- `orbit.torus.add_sums`, lines 150-169. The program treats the items with equally many rows together; the
additions to `acc` are exact, so their order does not matter, and they are taken in the order of the list here. The
call of `raise_if_fault` (line 145) is not part of this step. -/
noncomputable def add_sums (M : ArithModel) (exact_sums : (n : ℕ) → (Fin n → Float64Val) → ℝ) {Key : Type}
    [DecidableEq Key] (items : List (SumItem Key)) (acc : Key → Option (ℝ × ℝ)) : Prog (Key → Option (ℝ × ℝ)) :=
  items.foldlM (add_item M exact_sums) acc

theorem proposals.exists_result (M : ArithModel) {n : ℕ} (rows : Fin n → RealBall) : ∃ p, p ∈ proposals M rows := by
  unfold proposals
  refine Prog.exists_bind (Assume.torch.exists_sum M _) fun a _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_sum M _) fun m _ => ?_
  exact Prog.exists_bind (Assume.torch.exists_sum M _) fun r _ => Prog.exists_pure _

/-- The exact sum of one item: the sum of the numbers `X_k` that its rows enclose. -/
def itemSum {Key : Type} (X : (y : SumItem Key) → Fin y.count → ℝ) (y : SumItem Key) : ℝ := ∑ k, X y k

private lemma add_item_facts (M : ArithModel) (exact_sums : (n : ℕ) → (Fin n → Float64Val) → ℝ)
    (exact : ∀ n x, (∀ i, (x i).IsFin) → exact_sums n x = ∑ i, (x i).val) {Key : Type} [DecidableEq Key]
    (X : (y : SumItem Key) → Fin y.count → ℝ) (acc acc' : Key → Option (ℝ × ℝ)) (y : SumItem Key)
    (enc : ∀ k, Encloses (y.rows k) (X y k)) (out : acc' ∈ add_item M exact_sums acc y) :
    (∀ i, (y.rows i).hi.IsFin ∧ (y.rows i).lo.IsFin ∧ (y.rows i).rad.IsFin) ∧
    ∃ a c : ℝ, |itemSum X y / y.div - a / y.div| ≤ c / y.div ∧ M.rn (1 / 10 ^ 300) ≤ c ∧
      acc' = Function.update acc y.key
        (some (((acc y.key).getD (0, 0)).1 + a / y.div, ((acc y.key).getD (0, 0)).2 + c / y.div)) := by
  unfold add_item at out
  obtain ⟨⟨⟩, cnt, ⟨⟩, fin, p, hp, ⟨⟩, pfin, ⟨⟩, test, ⟨⟩, d0, out⟩ := out
  refine ⟨fin, p.1.val, p.2.val, ?_, ?_, out⟩
  · have app : ∀ i, (Fin.append (fun i => (y.rows i).hi) (fun i => (y.rows i).lo) i).IsFin := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact (fin j).1
      · rw [Fin.append_right]; exact (fin j).2.1
    rw [exact _ _ app, exact _ _ (fun i => (fin i).2.2), Fin.sum_univ_add] at test
    simp only [Fin.append_left, Fin.append_right] at test
    rw [← Finset.sum_add_distrib] at test
    -- the old RND-311 takes it from here
    have hold : ∀ i, NSOrbit.Rnd4a.HoldsReal (y.rows i) (X y i) := fun i =>
      ⟨(fin i).1, (fin i).2.1, (fin i).2.2, (enc i).1.2 (fin i).2.2,
        by rw [sub_sub]; exact ((enc i).finite (fin i).2.2 (fin i).1).2.2⟩
    exact NSOrbit.rnd_311 y.rows (X y) p.1 p.2 y.div (Nat.pos_of_ne_zero d0) hold ⟨cnt, fin, pfin.1, pfin.2, test⟩
  · -- the proposal `c` is at least the last number added
    unfold proposals at hp
    obtain ⟨a, -, moduli, hm, radii, hr, hp⟩ := hp
    obtain rfl := Prog.mem_pure.1 hp
    have absn : ∀ v : Float64Val, v.IsFin → NonNegOrInf v.abs := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hv
      exact ⟨by simp [Float64Val.abs], fun _ => by change (0 : ℝ) ≤ |w|; positivity⟩
    have m0 : NonNegOrInf moduli := (Assume.torch.sum_lower M hm fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact absn _ (fin j).1
      · rw [Fin.append_right]; exact absn _ (fin j).2.1).1
    have r0 : NonNegOrInf radii := (Assume.torch.sum_lower M hr fun i => (enc i).1).1
    have litn : ∀ x : ℝ, 0 ≤ x → NonNegOrInf (lit M x) := fun x hx => by
      unfold lit roundRNVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
      · exact ⟨by simp, fun h => h.elim⟩
      · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
        rw [h0, rn_zero, abs_zero] at h1
        exact absurd omegaMax_nonneg h1
    have w0 := nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M r0 (nonNegOrInf_mul_rn M m0
      (litn ((2 * y.count + 2 : ℕ) * 2 ^ (-53 : ℤ)) (by positivity))))
      (litn (1 + (2 * y.count + 8 : ℕ) * 2 ^ (-52 : ℤ)) (by positivity))
    have cfin := pfin.2
    change (M.add_rn _ _).IsFin at cfin
    have args := add_rn_isFin_args M cfin
    have tval : (lit M (1 / 10 ^ 300)).val = M.rn (1 / 10 ^ 300) := roundRNVal_val M args.2
    change _ ≤ (M.add_rn _ _).val
    rw [add_rn_val M cfin, tval]
    exact le_rn_of_le M (M.rn_mem _) (le_add_of_nonneg_left (w0.2 args.1))

/-- `add_sums`. `exact`: `exact_sums` returns exact sums (lines 119-137; open on the page: `frexp`, L11). `enc`: row
`k` of an item encloses `X_k` (conclusion 3 of `FusedKernel.run`, which holds without a fault, line 145).
If the call returns: every row was finite, and for each key with the pair `[M, P]` before (or `[0, 0]`) and `[M', P']`
after: if `|S - M| ≤ P` then `|S + Σ X/d - M'| ≤ P'`, the sum over the items with this key; `P'` grows by at least
`RN(10^-300)/d` for each of them; and the key has an entry if and only if it had one or an item has it. -/
theorem add_sums.contract (M : ArithModel) (exact_sums : (n : ℕ) → (Fin n → Float64Val) → ℝ)
    (exact : ∀ n x, (∀ i, (x i).IsFin) → exact_sums n x = ∑ i, (x i).val) {Key : Type} [DecidableEq Key]
    (X : (y : SumItem Key) → Fin y.count → ℝ) (items : List (SumItem Key))
    (enc : ∀ y ∈ items, ∀ k, Encloses (y.rows k) (X y k)) (acc acc' : Key → Option (ℝ × ℝ))
    (out : acc' ∈ add_sums M exact_sums items acc) :
    (∀ y ∈ items, ∀ i, (y.rows i).hi.IsFin ∧ (y.rows i).lo.IsFin ∧ (y.rows i).rad.IsFin) ∧
    ∀ key : Key,
      (∀ S : ℝ, |S - ((acc key).getD (0, 0)).1| ≤ ((acc key).getD (0, 0)).2 →
        |S + ((items.filter fun y => y.key = key).map fun y => itemSum X y / y.div).sum - ((acc' key).getD (0, 0)).1| ≤
          ((acc' key).getD (0, 0)).2) ∧
      ((acc key).getD (0, 0)).2 +
        ((items.filter fun y => y.key = key).map fun y => M.rn (1 / 10 ^ 300) / y.div).sum ≤ ((acc' key).getD (0, 0)).2 ∧
      ((acc' key).isSome ↔ (acc key).isSome ∨ ∃ y ∈ items, y.key = key) := by
  induction items generalizing acc with
  | nil =>
    obtain rfl := Prog.mem_pure.1 out
    exact ⟨by simp, fun key => ⟨fun S h => by simpa using h, by simp, by simp⟩⟩
  | cons y l ih =>
    unfold add_sums at out
    rw [List.foldlM_cons] at out
    obtain ⟨mid, hmid, out⟩ := out
    obtain ⟨fin, a, c, step, low, e⟩ :=
      add_item_facts M exact_sums exact X acc mid y (enc y List.mem_cons_self) hmid
    obtain ⟨fins, rest⟩ := ih (fun z hz => enc z (List.mem_cons_of_mem _ hz)) mid out
    refine ⟨fun z hz => ?_, fun key => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact fin
      · exact fins z hz
    obtain ⟨r1, r2, r3⟩ := rest key
    have d0 : (0 : ℝ) ≤ y.div := Nat.cast_nonneg _
    by_cases hk : y.key = key
    · subst hk
      have m : (mid y.key).getD (0, 0) =
          (((acc y.key).getD (0, 0)).1 + a / y.div, ((acc y.key).getD (0, 0)).2 + c / y.div) := by
        rw [e, Function.update_self]; rfl
      have f : ((y :: l).filter fun z => z.key = y.key) = y :: l.filter fun z => z.key = y.key := by
        rw [List.filter_cons_of_pos (by simp)]
      rw [f]
      refine ⟨fun S h => ?_, ?_, ?_⟩
      · have h' : |S + itemSum X y / y.div - ((mid y.key).getD (0, 0)).1| ≤ ((mid y.key).getD (0, 0)).2 := by
          rw [m]
          change |S + itemSum X y / y.div - (((acc y.key).getD (0, 0)).1 + a / y.div)| ≤ _
          rw [add_sub_add_comm]
          exact (abs_add_le _ _).trans (add_le_add h step)
        have := r1 _ h'
        rwa [List.map_cons, List.sum_cons, ← add_assoc]
      · rw [m] at r2
        rw [List.map_cons, List.sum_cons, ← add_assoc]
        refine le_trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right low d0)) le_rfl) r2
      · rw [r3, e, Function.update_self]
        simp
    · have m : mid key = acc key := by rw [e, Function.update_of_ne (Ne.symm hk)]
      have f : ((y :: l).filter fun z => z.key = key) = l.filter fun z => z.key = key := by
        rw [List.filter_cons_of_neg (by simpa using hk)]
      rw [f]
      rw [m] at r1 r2 r3
      refine ⟨r1, r2, r3.trans ?_⟩
      simp [hk]

/-! ### `up_double` -/

/-- `float(v.upper())` of line 174, as the page assumes it (`Assumptions.md`, section 8, L3): a finite result has a
relative error of at most `6u`. `upper` is `none` if the ball is not finite; then the result is not finite. -/
def float_of_upper (upper : Option ℝ) : Prog Float64Val := Prog.any fun f =>
  match upper with
  | none => ¬ f.IsFin
  | some y => f.IsFin → |f.val - y| ≤ 6 * u * |y|

theorem float_of_upper.exists_result (upper : Option ℝ) : ∃ f, f ∈ float_of_upper upper := by
  refine ⟨.posInf, ?_⟩
  rcases upper with _ | y
  · exact fun h => h
  · exact fun h => h.elim

/-- `orbit.torus.up_double`, lines 172-174. `upper` is the upper end `v.upper()` of the Arb ball, `none` if the ball is
not finite. -/
noncomputable irreducible_def up_double (M : ArithModel) (upper : Option ℝ) : Prog Float64Val := do
  let f ← float_of_upper upper
  pure (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ))))

theorem up_double.exists_result (M : ArithModel) (upper : Option ℝ) : ∃ w, w ∈ up_double M upper := by
  rw [up_double_def]
  exact Prog.exists_bind (float_of_upper.exists_result upper) fun _ _ => Prog.exists_pure _

/-- `up_double`. `z` is a number of the ball, `0 ≤ z`, and `upper` returns a number not below it. `size`: the upper end
is 0 or at least `2^-1022` (the callers, see the page).
If `w` is finite, then `z ≤ w`; if the ball is not finite, `w` is not finite.
The old RND-309 wants a relative error `2u` of `float`; the page gives `6u`, so the proof is new. -/
theorem up_double.contract (M : ArithModel) (upper : Option ℝ) (w : Float64Val) (out : w ∈ up_double M upper) :
    (upper = none → ¬ w.IsFin) ∧
    ∀ y z : ℝ, upper = some y → 0 ≤ z → z ≤ y → (y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ y) → w.IsFin → z ≤ w.val := by
  rw [up_double_def] at out
  obtain ⟨f, hf, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  refine ⟨fun h fin => ?_, fun y z h z0 zy size fin => ?_⟩
  · subst h; exact hf (mul_rn_isFin_args M fin).1
  subst h
  have u0 : 0 ≤ u := u_nonneg
  have usmall : u ≤ 1 / 1000000 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have ffin : f.IsFin := (mul_rn_isFin_args M fin).1
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 := roundRNVal_eq_self M p8
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have wval : (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val = M.rn (f.val * (1 + 8 * u)) := by
    rw [mul_rn_val M fin, p8eq, ← e8]; rfl
  rw [wval]
  have err := hf ffin
  have y0 : 0 ≤ y := z0.trans zy
  rw [abs_of_nonneg y0] at err
  rcases size with rfl | big
  · have f0 : f.val = 0 := by
      have : |f.val| ≤ 0 := by simpa using err
      exact abs_nonpos_iff.1 this
    rw [f0, zero_mul, rn_zero]; exact zy
  have flow : (1 - 6 * u) * y ≤ f.val := by
    have := (abs_le.1 err).1; linarith
  have k1 : y ≤ f.val * (1 + 8 * u) := by
    have h1 : (1 : ℝ) ≤ (1 - 6 * u) * (1 + 8 * u) := by nlinarith
    have h2 : y ≤ (1 - 6 * u) * y * (1 + 8 * u) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right flow (by linarith))
  refine zy.trans (le_trans ?_ (rn_ge_of_normal M (big.trans k1)))
  have fac : (1 : ℝ) ≤ (1 - u) * ((1 - 6 * u) * (1 + 8 * u)) := by
    nlinarith [mul_le_mul_of_nonneg_left usmall u0, pow_nonneg u0 3]
  calc y ≤ (1 - u) * ((1 - 6 * u) * (1 + 8 * u)) * y := le_mul_of_one_le_left y0 fac
    _ = (1 - u) * ((1 - 6 * u) * y * (1 + 8 * u)) := by ring
    _ ≤ (1 - u) * (f.val * (1 + 8 * u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right flow (by linarith)) (by linarith)

/-! ### The assumptions can all hold -/

/-- `roots_of_unity.contract`: exact Arb balls. -/
example (N : ℕ) : ∃ c s : Fin N → Arb,
    (∀ a : Fin N, (c a).Contains (Real.cos (2 * Real.pi * (a : ℕ) / N))) ∧
    (∀ a : Fin N, (s a).Contains (Real.sin (2 * Real.pi * (a : ℕ) / N))) :=
  ⟨fun a => ⟨Real.cos (2 * Real.pi * (a : ℕ) / N), 0, le_rfl⟩,
   fun a => ⟨Real.sin (2 * Real.pi * (a : ℕ) / N), 0, le_rfl⟩,
   fun a => show |_ - _| ≤ (0 : ℝ) by rw [sub_self, abs_zero],
   fun a => show |_ - _| ≤ (0 : ℝ) by rw [sub_self, abs_zero]⟩

/-- Balls that enclose the roots, as `torus_matrix.contract` and `torus_samples.contract` assume: radius `+∞`. -/
example (z : ℂ) : EnclosesC ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩ z :=
  .of_not_isFin _ ⟨by simp, fun h => h.elim⟩ (fun h => h)

/-- There is a result for an item without rows, with the exact sum: the assumptions of `add_sums.contract` can hold. -/
theorem add_sums.exists_result (M : ArithModel) : ∃ (items : List (SumItem Unit)) (X : (y : SumItem Unit) → Fin y.count → ℝ),
    (∀ y ∈ items, ∀ k, Encloses (y.rows k) (X y k)) ∧
    ∃ acc', acc' ∈ add_sums M (fun _ x => ∑ i, (x i).val) items (fun _ => none) := by
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have e0 : float64Zero = .finite 0 z0 := rfl
  have zv : float64Zero.val = 0 := rfl
  refine ⟨[⟨(), 0, Fin.elim0, 1⟩], fun _ _ => 0, fun y hy k => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 hy
    exact k.elim0
  have tl : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
    rw [abs_of_pos (by positivity)]
    have h : (1 : ℝ) / 10 ^ 300 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    exact h.trans (le_trans one_le_two two_le_omegaMax)
  have t := lit_val M tl
  have l0 : ∀ x : ℝ, x = 0 → lit M x = float64Zero := fun x h => by
    rw [h]; exact roundRNVal_eq_self M z0
  have add0 : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [M.add_rn_eq]
    change lit M (0 + 0) = _
    exact l0 _ (add_zero 0)
  have mul0 : ∀ x : ℝ, |x| ≤ omegaMax → M.mul_rn float64Zero (lit M x) = float64Zero := fun x hx => by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin (lit_val M hx).1
    rw [e, M.mul_rn_eq]
    change lit M (0 * v) = _
    exact l0 _ (zero_mul v)
  have b2 : ∀ x : ℝ, |x| ≤ 2 → |x| ≤ omegaMax := fun x h => h.trans two_le_omegaMax
  have c1 : M.mul_rn float64Zero (lit M ((2 * (0 : ℕ) + 2 : ℕ) * 2 ^ (-53 : ℤ))) = float64Zero :=
    mul0 _ (b2 _ (by norm_num))
  have c2 : M.mul_rn float64Zero (lit M (1 + (2 * (0 : ℕ) + 8 : ℕ) * 2 ^ (-52 : ℤ))) = float64Zero :=
    mul0 _ (b2 _ (by norm_num))
  have c3 : M.add_rn float64Zero (lit M (1 / 10 ^ 300)) = lit M (1 / 10 ^ 300) := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin t.1
    have vr : v = M.rn (1 / 10 ^ 300) := by
      have := t.2; rw [e] at this; exact this
    rw [e, M.add_rn_eq]
    change lit M (0 + v) = _
    rw [zero_add]; exact roundRNVal_eq_self M hv
  have empty : float64Zero ∈ Assume.torch.sum M (n := 0 + 0) (Fin.append (fun i : Fin 0 => i.elim0) (fun i => i.elim0)) :=
    Or.inr ⟨rfl, rfl⟩
  have tpos : 0 ≤ (lit M (1 / 10 ^ 300)).val := by rw [t.2]; exact rn_nonneg M (by positivity)
  obtain ⟨a, ha⟩ : ∃ a, a ∈ add_item M (fun _ x => ∑ i, (x i).val) (fun _ => none)
      (⟨(), 0, Fin.elim0, 1⟩ : SumItem Unit) := by
    unfold add_item proposals
    refine ⟨_, (), show (0 : ℕ) < 10 ^ 6 by norm_num, (), fun i => i.elim0, (float64Zero, lit M (1 / 10 ^ 300)), ?_, (),
      ⟨trivial, t.1⟩, (), ?_, (), one_ne_zero, rfl⟩
    · refine ⟨float64Zero, Or.inr ⟨rfl, rfl⟩, float64Zero, Or.inr ⟨rfl, rfl⟩, float64Zero, Or.inr ⟨rfl, rfl⟩, ?_⟩
      beta_reduce
      rw [c1, add0, c2, c3]
      exact rfl
    · change |(∑ i : Fin (0 + 0), _) - float64Zero.val| + (∑ i : Fin 0, _) ≤ (lit M (1 / 10 ^ 300)).val
      simpa [zv] using tpos
  exact ⟨a, a, ha, rfl⟩

/-- `up_double.contract`: the upper end 0 and a finite result. -/
example (M : ArithModel) : ∃ w, w ∈ up_double M (some 0) ∧ w.IsFin := by
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  refine ⟨M.mul_rn float64Zero (lit M (1 + 2 ^ (-50 : ℤ))), ?_, ?_⟩
  · rw [up_double_def]
    refine ⟨float64Zero, fun _ => ?_, rfl⟩
    change |(0 : ℝ) - 0| ≤ 6 * u * |(0 : ℝ)|
    simp
  · rw [show lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 from roundRNVal_eq_self M p8,
      show float64Zero = .finite 0 z0 from rfl, bounds.arb_tables.mul_rn_fin, zero_mul,
      show lit M 0 = .finite 0 z0 from roundRNVal_eq_self M z0]
    trivial

end orbit.torus

#print axioms orbit.torus.roots_of_unity.contract
#print axioms orbit.torus.torus_matrix.contract
#print axioms orbit.torus.torus_samples.contract
#print axioms orbit.torus.add_sums.contract
#print axioms orbit.torus.up_double.contract
