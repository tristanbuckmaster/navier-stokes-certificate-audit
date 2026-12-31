import Audit.Common.Lengths.TorusData
import Audit.Common.TorusKernel

/-!
# Part C: the roots of a run and the torus matrix

The parts of `TorusOk` (`TorusData.lean`) that are about the roots: enclosure, small low words, and the radius of the
torus matrix. They rest on the text of `arb_to_ball` and `roots_of_unity` with the library facts L3 and L4, as
`TightBall` and `RootsRun` state them. Also: the kernel of the card has the formula of `TorusData`
(`kernel_formula`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables bounds.arb_tables

namespace Common.Lengths.PartC

/-- The kernel of `Common/TorusKernel.lean` computes `conj(a c) m` in the sense of `KernelFormula`. -/
lemma kernel_formula (M : ArithModel) : KernelFormula M (Common.TorusKernel.torusKernel M false) := by
  intro a c m r hr
  have h : r = Common.TorusKernel.torusValue M false a c m ∨ r = Common.TorusKernel.torusValue M false c a m := hr
  have key : ∀ p : ComplexBall, r = ball_mul_CR M (ball_conj_C p) m →
      r ∈ AnyOrder.mul M ({ball_conj_C p} : Set (BallOf .complex)) ({m} : Set (BallOf .real)) :=
    fun p e => ⟨_, rfl, m, rfl, Or.inl e⟩
  have conj : ∀ x y : ComplexBall, Common.TorusKernel.torusValue M false x y m =
      ball_mul_CR M (ball_conj_C (ball_mul_CC M x y)) m := by
    intro x y
    rw [(ball_conj_C.contract _).1]
    rfl
  rcases h with h | h
  · refine ⟨ball_mul_CC M a c, ?_, key _ (h.trans (conj a c))⟩
    exact ⟨a, rfl, c, rfl, Or.inl rfl⟩
  · refine ⟨ball_mul_CC M c a, ?_, key _ (h.trans (conj c a))⟩
    exact ⟨a, rfl, c, rfl, Or.inr rfl⟩

variable (M : ArithModel)

lemma lit_le {x : ℝ} (h : |x| ≤ 100) : Le (lit M x) (2 * |x|) := by
  have om : |x| ≤ omegaMax := le_trans h (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  obtain ⟨f, v⟩ := lit_val M om
  refine ⟨f, ?_⟩
  rw [v]
  have n := M.rn_nearest x 0 isFloat64Unbounded_zero
  rw [zero_sub, abs_neg] at n
  have := abs_sub_abs_le_abs_sub (M.rn x) x
  linarith

private lemma big_ge : (10 : ℝ) ^ 30 ≤ big := by
  have : (2 : ℝ) ^ (100 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact le_trans (by norm_num) this

/-- A tight root ball: it is a result of `root_ball`, and what it encloses and its sizes. -/
lemma tight_root {c s : Arb} {r : ComplexBall} {t : ℝ} (hc : c.Contains (Real.cos t)) (hs : s.Contains (Real.sin t))
    (rc : c.rad ≤ 1 / 10 ^ 20) (rs : s.rad ≤ 1 / 10 ^ 20) (h : TightRootBall M c s r) :
    r ∈ orbit.torus.root_ball M c s ∧ EnclosesC r (Complex.exp (t * Complex.I)) ∧ SmallLow r.hi r.lo ∧
      SmallLow r.ihi r.ilo ∧ BoundC r 5 ∧ r.rad.val ≤ 1 / 10 ^ 8 := by
  obtain ⟨p, q, ⟨ph, pl, y, yb, yt, pr⟩, ⟨qh, ql, z, zb, zt, qr⟩, rfl⟩ := h
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have η1 := eta_le_one
  -- the words are finite
  have mid : ∀ (v : Arb) (w : ℝ), v.Contains w → |w| ≤ 1 → v.rad ≤ 1 / 10 ^ 20 → |v.mid| ≤ 2 := by
    intro v w hw w1 hv
    have h1 : |v.mid - w| ≤ v.rad := by rw [abs_sub_comm]; exact hw
    have := abs_sub_abs_le_abs_sub v.mid w
    linarith [show (1 : ℝ) / 10 ^ 20 ≤ 1 by norm_num]
  have finw : ∀ (v : Arb) (h : Float64Val) (l : Float64Val), |v.mid| ≤ 2 → h = lit M v.mid →
      l = lit M (v.mid - h.val) → h.IsFin ∧ l.IsFin := by
    intro v h l hv eh el
    have a := lit_le M (x := v.mid) (le_trans hv (by norm_num))
    rw [← eh] at a
    have d : |v.mid - h.val| ≤ 100 := by
      have := abs_sub v.mid h.val
      linarith [a.2]
    have b := lit_le M d
    rw [← el] at b
    exact ⟨a.1, b.1⟩
  have cm := mid c _ hc (Real.abs_cos_le_one t) rc
  have sm := mid s _ hs (Real.abs_sin_le_one t) rs
  obtain ⟨phf, plf⟩ := finw c p.hi p.lo cm ph pl
  obtain ⟨qhf, qlf⟩ := finw s q.hi q.lo sm qh ql
  -- the radius of one real ball, given that `y` is small
  have y0 : 0 ≤ y := le_trans (abs_nonneg _) (yb _ hc)
  have z0 : 0 ≤ z := le_trans (abs_nonneg _) (zb _ hs)
  -- membership
  have mem : ∀ (v : Arb) (p : RealBall) (y : ℝ), 0 ≤ y → p.hi.IsFin → p.lo.IsFin →
      (∀ x, v.Contains x → |x - p.hi.val - p.lo.val| ≤ y) → p.rad = pair_radius M (lit M y) →
      p ∈ orbit.tables.arb_to_ball M v := by
    intro v p y y0 f1 f2 b e
    rw [orbit.tables.arb_to_ball_def]
    rw [ball_pair_def]
    refine ⟨p.hi, trivial, p.lo, trivial, y, b, lit M y, ⟨lit_mem_float_nonneg M y0, fun c => (c ⟨f1, f2⟩).elim⟩, ?_⟩
    dsimp only
    rw [← e]
    rfl
  have pm := mem c p y y0 phf plf yb pr
  have qm := mem s q z z0 qhf qlf zb qr
  set r : ComplexBall := ⟨p.hi, p.lo, q.hi, q.lo, M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))⟩ with hr
  have out : r ∈ orbit.torus.root_ball M c s := by
    rw [orbit.torus.root_ball_def]
    exact ⟨p, pm, q, qm, rfl⟩
  have con := orbit.torus.root_ball.contract M c s t hc hs r out
  obtain ⟨⟨low1, low2, enc⟩, fin⟩ := con.2.2 ph pl qh ql
  obtain ⟨-, e1, e2⟩ := fin rc rs
  have small : ∀ h l : Float64Val, LowWord u h l → SmallLow h l := by
    intro h l w
    refine (smallLow_iff h l).2 ?_
    intro fh
    obtain ⟨g, le⟩ := w fh
    exact ⟨g, le.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
  -- sizes
  have word : ∀ (v : Arb) (h l : Float64Val) (w : ℝ), v.Contains w → |w| ≤ 1 → v.rad ≤ 1 / 10 ^ 20 →
      |h.val - w| ≤ 1.01 * u → l = lit M (v.mid - h.val) → h.IsFin → LowWord u h l →
      |h.val| ≤ 11 / 10 ∧ |l.val| ≤ 2 * u ∧ |v.mid - h.val - l.val| ≤ 2 * u := by
    intro v h l w hw w1 hv d el hf lw
    have h1 : |h.val| ≤ 11 / 10 := by
      have := abs_sub_abs_le_abs_sub h.val w
      linarith
    have h2 : |v.mid - h.val| ≤ 3 / 2 * u := by
      have a : |v.mid - w| ≤ v.rad := by rw [abs_sub_comm]; exact hw
      have b := abs_sub_le v.mid w h.val
      rw [abs_sub_comm w] at b
      have c : (1 : ℝ) / 10 ^ 20 ≤ u / 10 := by
        rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
      linarith
    have h3 : |l.val| ≤ 2 * u := by
      obtain ⟨-, le⟩ := lw hf
      have := mul_le_mul_of_nonneg_left h1 u0
      linarith
    have h4 : |v.mid - h.val - l.val| ≤ 2 * u := by
      have om : |v.mid - h.val| ≤ omegaMax := le_trans h2 (le_trans (by linarith) two_le_omegaMax)
      obtain ⟨-, lv⟩ := lit_val M om
      rw [← el] at lv
      rw [lv]
      have n := M.rn_nearest (v.mid - h.val) 0 isFloat64Unbounded_zero
      rw [zero_sub, abs_neg, abs_sub_comm] at n
      linarith
    exact ⟨h1, h3, h4⟩
  obtain ⟨a1, a2, a3⟩ := word c p.hi p.lo _ hc (Real.abs_cos_le_one t) rc e1 pl phf low1
  obtain ⟨b1, b2, b3⟩ := word s q.hi q.lo _ hs (Real.abs_sin_le_one t) rs e2 ql qhf low2
  have radius : ∀ (v : Arb) (p : RealBall) (y : ℝ), 0 ≤ y → y ≤ |v.mid - p.hi.val - p.lo.val| + v.rad + 1 / 10 ^ 30 →
      |v.mid - p.hi.val - p.lo.val| ≤ 2 * u → v.rad ≤ 1 / 10 ^ 20 → p.rad = pair_radius M (lit M y) →
      Le p.rad (1 / 10 ^ 10) := by
    intro v p y y0 yt d hv e
    have ys : y ≤ 1 / 10 ^ 12 := by
      have : 2 * u ≤ 1 / 10 ^ 13 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
      linarith [show (1 : ℝ) / 10 ^ 13 + 1 / 10 ^ 20 + 1 / 10 ^ 30 ≤ 1 / 10 ^ 12 by norm_num]
    have f : Le (lit M y) (2 / 10 ^ 12) := by
      refine (lit_le M (x := y) (by rw [abs_of_nonneg y0]; exact ys.trans (by norm_num))).mono ?_
      rw [abs_of_nonneg y0]; linarith
    have k : Le (lit M (1 + 2 ^ (-50 : ℤ))) 3 := by
      refine (lit_le M (x := 1 + 2 ^ (-50 : ℤ)) (by norm_num)).mono ?_
      norm_num
    have small : (1 : ℝ) / 10 ^ 320 ≤ 1 / 10 ^ 256 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have pos : (0 : ℝ) ≤ 1 / 10 ^ 320 := by positivity
    have t : Le (lit M (1 / 10 ^ 320)) (1 / 10 ^ 200) := by
      refine (lit_le M (x := 1 / 10 ^ 320)
        (by rw [abs_of_nonneg pos]; exact small.trans (by norm_num))).mono ?_
      rw [abs_of_nonneg pos]
      have h : 2 * (1 / 10 ^ 256 : ℝ) ≤ 1 / 10 ^ 200 := by norm_num
      exact (mul_le_mul_of_nonneg_left small (by norm_num)).trans h
    have m := mul_rn_le M f k (le_trans (by norm_num) big_ge)
    have m' : Le (M.mul_rn (lit M y) (lit M (1 + 2 ^ (-50 : ℤ)))) (1 / 10 ^ 11) := by
      refine m.mono ?_
      have : etaMin ≤ 1 / 10 ^ 30 := by
        refine le_trans etaMin_le ?_
        norm_num
      have v1 : (1 + u) * (2 / 10 ^ 12 * 3) ≤ 7 / 10 ^ 12 := by
        have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 11 / 10 by linarith) (show (0 : ℝ) ≤ 2 / 10 ^ 12 * 3 by norm_num)
        refine this.trans (by norm_num)
      linarith [show (7 : ℝ) / 10 ^ 12 + 1 / 10 ^ 30 ≤ 1 / 10 ^ 11 by norm_num]
    have a := (add_rn_le M m' t (le_trans (by norm_num) big_ge)).1
    rw [e]
    refine a.mono ?_
    have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 11 / 10 by linarith)
      (show (0 : ℝ) ≤ 1 / 10 ^ 11 + 1 / 10 ^ 200 by positivity)
    refine this.trans (by norm_num)
  have rp := radius c p y y0 yt a3 rc pr
  have rq := radius s q z z0 zt b3 rs qr
  have rr : Le r.rad (1 / 10 ^ 8) := by
    have k : Le (lit M (1 + 2 ^ (-50 : ℤ))) 3 := by
      refine (lit_le M (x := 1 + 2 ^ (-50 : ℤ)) (by norm_num)).mono ?_
      norm_num
    have a := (add_rn_le M rp rq (le_trans (by norm_num) big_ge)).1
    have a' : Le (M.add_rn p.rad q.rad) (3 / 10 ^ 10) := by
      refine a.mono ?_
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 11 / 10 by linarith)
        (show (0 : ℝ) ≤ 1 / 10 ^ 10 + 1 / 10 ^ 10 by positivity)
      refine this.trans (by norm_num)
    have m := mul_rn_le M a' k (le_trans (by norm_num) big_ge)
    refine m.mono ?_
    have : etaMin ≤ 1 / 10 ^ 30 := by
      refine le_trans etaMin_le ?_
      norm_num
    have v1 : (1 + u) * (3 / 10 ^ 10 * 3) ≤ 1 / 10 ^ 9 := by
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 11 / 10 by linarith) (show (0 : ℝ) ≤ 3 / 10 ^ 10 * 3 by norm_num)
      refine this.trans (by norm_num)
    linarith [show (1 : ℝ) / 10 ^ 9 + 1 / 10 ^ 30 ≤ 1 / 10 ^ 8 by norm_num]
  have r0 : 0 ≤ r.rad.val := con.1.2 rr.1
  have rv : r.rad.val ≤ 1 / 10 ^ 8 := le_trans (le_abs_self _) rr.2
  refine ⟨out, enc, small _ _ low1, small _ _ low2, ⟨phf, plf, qhf, qlf, rr.1, r0, ?_⟩, rv⟩
  change |p.hi.val| + |q.hi.val| + |p.lo.val| + |q.lo.val| + r.rad.val ≤ 5
  have : (1 : ℝ) / 10 ^ 8 ≤ 1 := by norm_num
  linarith

/-- What `tight_root` gives for all roots of a run. -/
lemma tight_roots {N : ℕ} {roots : Fin N → ComplexBall} (h : RootsRun M roots) (a : Fin N) :
    EnclosesC (roots a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N : ℝ) * Complex.I)) ∧
      SmallLow (roots a).hi (roots a).lo ∧ SmallLow (roots a).ihi (roots a).ilo ∧ BoundC (roots a) 5 ∧
      (roots a).rad.val ≤ 1 / 10 ^ 8 := by
  obtain ⟨c, s, h⟩ := h
  obtain ⟨hc, hs, rc, rs, t⟩ := h a
  exact (tight_root M hc hs rc rs t).2

/-! ### The torus matrix -/

private lemma p400 : (10 : ℝ) ^ 100 ≤ P400 := by
  have : (2 : ℝ) ^ (400 : ℤ) = P400 := rfl
  rw [← this]
  have e : (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
  rw [← pow_mul] at e
  exact e.trans (le_of_eq (zpow_natCast (2 : ℝ) 400).symm)

private lemma mag_up {a : ComplexBall} (h1 : a.hi.IsFin) (h2 : a.ihi.IsFin) {A : ℝ}
    (h : |a.hi.val| + |a.ihi.val| ≤ A) (hA : A ≤ 1000) : Up (mag_C M a) (2 * A + 1) := by
  have u1 := u_tiny
  have η1 := eta_le_one
  have A0 : 0 ≤ A := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) h
  rw [mag_C_def]
  refine (add_ru_up M (up_abs ⟨h1, le_rfl⟩) (up_abs ⟨h2, le_rfl⟩)
    (h.trans (hA.trans (le_trans (by norm_num) big_ge)))).1.mono ?_
  have := mul_le_mul (show 1 + 2 * u ≤ 2 by linarith) h (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  linarith

private lemma rad_up {ma ra mb rb c : Float64Val} {Ma Ra Mb Rb C : ℝ} (h1 : Up ma Ma) (h2 : Up ra Ra) (h3 : Up mb Mb)
    (h4 : Up rb Rb) (h5 : Up c C) (b1 : Ma ≤ 100) (b2 : Ra ≤ 1 / 10 ^ 5) (b3 : Mb ≤ 100) (b4 : Rb ≤ 1 / 10 ^ 5)
    (b5 : C ≤ 2 ^ (-100 : ℤ)) : Up (product_radius M ma ra mb rb c) (101 * (Ra + Rb) + 1 / 10 ^ 9) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have p4 := p400
  have m0 := h1.nonneg
  have r0 := h2.nonneg
  have n0 := h3.nonneg
  have s0 := h4.nonneg
  have c0 := h5.nonneg
  have big4 : (100 : ℝ) ≤ 4 * P400 := le_trans (by norm_num) (mul_le_mul_of_nonneg_left p4 (by norm_num))
  have small : (1 : ℝ) / 10 ^ 5 ≤ 100 := by norm_num
  refine (product_radius_le M h1 h2 h3 h4 h5 (b1.trans big4) (b2.trans (small.trans big4)) (b3.trans big4)
    (b4.trans (small.trans big4)) b5).mono ?_
  have q : Q998 * (1 + Ma + Mb + Ra + Rb) ≤ 1 / 10 ^ 20 := by
    have q0 : (0 : ℝ) ≤ Q998 := zpow_nonneg (by norm_num) _
    have s : 1 + Ma + Mb + Ra + Rb ≤ 300 := by linarith
    refine (mul_le_mul_of_nonneg_left s q0).trans ?_
    have : Q998 ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)
  have c1 : Ma * Mb * C ≤ 1 / 10 ^ 20 := by
    have h := mul_le_mul (mul_le_mul b1 b3 n0 (by norm_num)) b5 c0 (by norm_num)
    exact h.trans (by norm_num)
  have t1 : Ma * Rb ≤ 100 * Rb := mul_le_mul_of_nonneg_right b1 s0
  have t2 : Mb * Ra ≤ 100 * Ra := mul_le_mul_of_nonneg_right b3 r0
  have t3 : Ra * Rb ≤ 1 / 10 ^ 5 * Rb := mul_le_mul_of_nonneg_right b2 s0
  have inner : Ma * Mb * C + Ma * Rb + Mb * Ra + Ra * Rb ≤ 100 * Ra + (100 + 1 / 10 ^ 5) * Rb + 1 / 10 ^ 20 := by
    linarith
  have inner0 : 0 ≤ Ma * Mb * C + Ma * Rb + Mb * Ra + Ra * Rb := by positivity
  have h := mul_le_mul (show 1 + 20 * u ≤ 1 + 1 / 10 ^ 13 by linarith) inner inner0 (by positivity)
  have e : (1 + 1 / 10 ^ 13) * (100 * Ra + (100 + 1 / 10 ^ 5) * Rb + 1 / 10 ^ 20) ≤
      101 * (Ra + Rb) + 1 / 10 ^ 10 := by
    linarith
  have : (1 : ℝ) / 10 ^ 10 + 1 / 10 ^ 20 ≤ 1 / 10 ^ 9 := by norm_num
  linarith

/-- **The radius of the torus matrix**, from two roots and the multiplier of a key. -/
lemma kernel_rad {kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall} (formula : KernelFormula M kernel)
    {a c : ComplexBall} {m : RealBall} (ha : BoundC a 5) (hc : BoundC c 5) (ra : a.rad.val ≤ 1 / 10 ^ 8)
    (rc : c.rad.val ≤ 1 / 10 ^ 8) (hm : BoundR m 2) (rm : m.rad.val = 0) {r : ComplexBall} (out : r ∈ kernel a c m) :
    r.rad.IsFin ∧ r.rad.val ≤ 1 / 100 ∧ 0 ≤ r.rad.val := by
  have p4 := p400
  have five : (5 : ℝ) ≤ P400 := le_trans (by norm_num) p4
  have two : (2 : ℝ) ≤ P400 := le_trans (by norm_num) p4
  have hund : (100 : ℝ) ≤ P400 := le_trans (by norm_num) p4
  have c102 : Up float64Pow2Neg102 (2 ^ (-100 : ℤ)) := by
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 2 ^ (-102 : ℤ); positivity
    · change (2 : ℝ) ^ (-102 : ℤ) ≤ 2 ^ (-100 : ℤ)
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have c103 : Up float64Pow2Neg103 (2 ^ (-100 : ℤ)) := by
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 2 ^ (-103 : ℤ); positivity
    · change (2 : ℝ) ^ (-103 : ℤ) ≤ 2 ^ (-100 : ℤ)
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have mags : ∀ x : ComplexBall, BoundC x 30 → Up (mag_C M x) 61 := by
    intro x hx
    obtain ⟨h1, -, h3, -, -, r0, s⟩ := hx
    unfold sizeC at s
    refine (mag_up M h1 h3 (A := 30) ?_ (by norm_num)).mono (by norm_num)
    linarith [abs_nonneg x.lo.val, abs_nonneg x.ilo.val]
  have rup : ∀ (x : ComplexBall) (B R : ℝ), BoundC x B → x.rad.val ≤ R → Up x.rad R :=
    fun x B R hx h => ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1, h⟩
  have big30 : ∀ x : ComplexBall, BoundC x 5 → BoundC x 30 := fun x h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans (by norm_num)⟩
  -- the first product
  have first : ∀ x y : ComplexBall, BoundC x 5 → BoundC y 5 → x.rad.val ≤ 1 / 10 ^ 8 → y.rad.val ≤ 1 / 10 ^ 8 →
      BoundC (ball_mul_CC M x y) 30 ∧ (ball_mul_CC M x y).rad.val ≤ 1 / 10 ^ 5 := by
    intro x y hx hy rx ry
    have size : BoundC (ball_mul_CC M x y) 30 := by
      have h := mul_CC_size M hx hy five five
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans ?_⟩
      have g : grow ≤ 101 / 100 := by unfold grow; norm_num
      have t : tiny ≤ 1 / 100 := by
        unfold tiny
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-990 : ℤ) ≤ -7 by norm_num)) (by norm_num)
      linarith
    refine ⟨size, ?_⟩
    have e : (ball_mul_CC M x y).rad =
        product_radius M (mag_C M x) x.rad (mag_C M y) y.rad float64Pow2Neg102 := by rw [ball_mul_CC_def]
    have h := rad_up M (mags x (big30 x hx)) (rup x _ _ hx rx) (mags y (big30 y hy)) (rup y _ _ hy ry) c102
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    rw [e]
    exact h.2.2.trans (by norm_num)
  -- the second product
  have second : ∀ p : ComplexBall, BoundC p 30 → p.rad.val ≤ 1 / 10 ^ 5 →
      (ball_mul_CR M (ball_conj_C p) m).rad.IsFin ∧ (ball_mul_CR M (ball_conj_C p) m).rad.val ≤ 1 / 100 ∧
        0 ≤ (ball_mul_CR M (ball_conj_C p) m).rad.val := by
    intro p hp rp
    have e : (ball_mul_CR M (ball_conj_C p) m).rad = product_radius M (mag_C M (ball_conj_C p)) (ball_conj_C p).rad
        (mag_R m) m.rad float64Pow2Neg103 := by rw [ball_mul_CR_def]
    have con := (ball_conj_C.contract p).1
    have conj : BoundC (ball_conj_C p) 30 := by
      obtain ⟨h1, h2, h3, h4, h5, r0, s⟩ := hp
      rw [con]
      refine ⟨h1, h2, isFin_neg_iff.2 h3, isFin_neg_iff.2 h4, h5, r0, ?_⟩
      unfold sizeC at s ⊢
      simpa [val_neg, abs_neg] using s
    have rconj : (ball_conj_C p).rad.val ≤ 1 / 10 ^ 5 := by rw [con]; exact rp
    have mm : Up (mag_R m) 2 := by
      have h1 := hm.1
      have s := hm.2.2.2.2
      have v := mag_R.contract m
      refine ⟨v.2.1.2 h1, by rw [v.2.2]; exact abs_nonneg _, ?_⟩
      rw [v.2.2]
      unfold sizeR at s
      linarith [abs_nonneg m.lo.val, hm.2.2.2.1]
    have mr : Up m.rad 0 := ⟨hm.2.2.1, hm.2.2.2.1, le_of_eq rm⟩
    have h := rad_up M (mags _ conj) (rup _ _ _ conj rconj) mm mr c103 (by norm_num) le_rfl (by norm_num)
      (by positivity) le_rfl
    rw [e]
    exact ⟨h.1, h.2.2.trans (by norm_num), h.2.1⟩
  obtain ⟨p, hp, hr⟩ := formula a c m r out
  have prod : BoundC p 30 ∧ p.rad.val ≤ 1 / 10 ^ 5 := by
    obtain ⟨x, hx, y, hy, h⟩ := hp
    have ex : x = a := hx
    have ey : y = c := hy
    rw [ex, ey] at h
    rcases h with rfl | rfl
    · exact first a c ha hc ra rc
    · exact first c a hc ha rc ra
  obtain ⟨x, hx, y, hy, h⟩ := hr
  have ex : x = ball_conj_C p := hx
  have ey : y = m := hy
  rw [ex, ey] at h
  have e : r = ball_mul_CR M (ball_conj_C p) m := by
    rcases h with h | h
    · exact h
    · exact h.trans (ball_mul_RC.contract M m (ball_conj_C p)).1
  rw [e]
  exact second p prod.1 prod.2

/-- `rad_roots` of `TorusOk` for a run. -/
theorem rad_roots_of_tight {T : TorusRun} (data : TorusData M T) :
    ∀ E ∈ T.matrices M, ∀ r k, (E r k).rad.IsFin ∧ (E r k).rad.val ≤ 1 / 100 ∧ 0 ≤ (E r k).rad.val := by
  intro E hE r k
  have out := hE r k
  dsimp only at out
  set j := T.keys k with hj
  set s := finProdFinEquiv.symm r with hs
  have a := tight_roots M data.roots1 (orbit.torus.phase T.N1pos s.1 j.1)
  have c := tight_roots M data.roots2 (orbit.torus.phase T.N2pos s.2 j.2)
  set m := orbit.torus.factor none j with hm
  have mv : m.IsFin ∧ |m.val| ≤ 2 := by
    rw [hm]
    unfold orbit.torus.factor
    simp only [Option.getD_none]
    split
    · exact ⟨trivial, by change |(1 : ℝ)| ≤ 2; norm_num⟩
    · exact ⟨trivial, by change |(2 : ℝ)| ≤ 2; norm_num⟩
  have z : M.mul_rn float64Zero m = float64Zero := by
    have z00 : IsFloat64 (0 : ℝ) := isFloat64_zero
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin mv.1
    rw [e, show float64Zero = .finite 0 z00 from rfl, mul_rn_fin, zero_mul]
    exact roundRNVal_eq_self M z00
  have z0 : float64Zero.val = 0 := rfl
  have mb : BoundR ⟨m, M.mul_rn float64Zero m, M.mul_rn float64Zero m⟩ 2 := by
    rw [z]
    refine ⟨mv.1, trivial, trivial, le_of_eq z0.symm, ?_⟩
    change |m.val| + |float64Zero.val| + float64Zero.val ≤ 2
    rw [z0, abs_zero, add_zero, add_zero]
    exact mv.2
  refine kernel_rad M data.formula a.2.2.2.1 c.2.2.2.1 a.2.2.2.2 c.2.2.2.2 mb ?_ out
  change (M.mul_rn float64Zero m).val = 0
  rw [z]; exact z0

end Common.Lengths.PartC
