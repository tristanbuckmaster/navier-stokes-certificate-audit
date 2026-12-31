import Audit.exterior.labels

/-!
# The hypotheses of `exterior_labels.contract` can hold together

One certificate cell `[0,1] x [0,1]`, `L = lb = Jmax = 0`, `m = 2`. A mesh of two rings (`BT = 0, 1/2, 1`) and one
column (`BX = 0, 1`), `L0 = 1`, `H = 2`, `kappa = SQRT_7_2 = 2`. All enclosures, table entries, charges and exact functions
are 0; `ell = 1`, `cex = 1`. The second ring is outside the square, so the hypotheses on marked cells ask something.
The first test passes at every label, so `pair_kept` asks nothing here.

The theorem `exterior_labels.hypotheses_hold` applies the contract to these data: Lean checks every hypothesis.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace exterior.labels

namespace Example

/-! ### Intervals of floating-point numbers -/

private lemma fl {x : ℝ} (m e : ℤ) (h : x = (m : ℝ) * (2 : ℝ) ^ e := by norm_num)
    (hm : |m| ≤ 2 ^ 53 - 1 := by norm_num) (h1 : (-1074 : ℤ) ≤ e := by norm_num) (h2 : e ≤ 971 := by norm_num) :
    IsFloat64 x := by
  rw [h]; exact isFloat64_dyadic hm h1 h2

private lemma f0 : IsFloat64 0 := fl 0 0
private lemma f1 : IsFloat64 1 := fl 1 0
private lemma f2 : IsFloat64 2 := fl 1 1
private lemma f4 : IsFloat64 4 := fl 1 2
private lemma fh : IsFloat64 (1 / 2) := fl 1 (-1)

/-- `v` is finite and lies in `[lo, hi]`. -/
private def Btw (v : Float64Val) (lo hi : ℝ) : Prop := v.IsFin ∧ lo ≤ v.val ∧ v.val ≤ hi

private lemma ev {x : Float64Val} {v : ℝ} (h : Btw x v v) : x.val = v := le_antisymm h.2.2 h.2.1

private lemma btw_rn (M : ArithModel) {z lo hi : ℝ} (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (h1 : lo ≤ z)
    (h2 : z ≤ hi) : Btw (roundRNVal M.rn M.rn_mem z) lo hi := by
  have a : lo ≤ M.rn z := (rn_of_isFloat64 M flo).symm.le.trans (rn_mono M h1)
  have b : M.rn z ≤ hi := (rn_mono M h2).trans (rn_of_isFloat64 M fhi).le
  have f : (roundRNVal M.rn M.rn_mem z).IsFin :=
    (roundRNVal_isFin_iff M).2 (abs_le.2 ⟨(abs_le.1 flo.2).1.trans a, b.trans (abs_le.1 fhi.2).2⟩)
  refine ⟨f, ?_⟩
  rw [roundRNVal_val M f]
  exact ⟨a, b⟩

private lemma btw_add (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (h1 : lo ≤ al + bl) (h2 : ah + bh ≤ hi) : Btw (M.add_rn a b) lo hi := by
  rw [add_rn_finite M A.1 B.1]
  exact btw_rn M flo fhi (h1.trans (add_le_add A.2.1 B.2.1)) ((add_le_add A.2.2 B.2.2).trans h2)

private lemma btw_sub (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (h1 : lo ≤ al - bh) (h2 : ah - bl ≤ hi) : Btw (M.sub_rn a b) lo hi := by
  rw [sub_rn_finite M A.1 B.1]
  exact btw_rn M flo fhi (h1.trans (sub_le_sub A.2.1 B.2.2)) ((sub_le_sub A.2.2 B.2.1).trans h2)

private lemma btw_mul (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (a0 : 0 ≤ al) (b0 : 0 ≤ bl) (h1 : lo ≤ al * bl) (h2 : ah * bh ≤ hi) :
    Btw (M.mul_rn a b) lo hi := by
  rw [mul_rn_finite M A.1 B.1]
  exact btw_rn M flo fhi (h1.trans (mul_le_mul A.2.1 B.2.1 b0 (a0.trans A.2.1)))
    ((mul_le_mul A.2.2 B.2.2 (b0.trans B.2.1) (a0.trans (A.2.1.trans A.2.2))).trans h2)

private lemma btw_div (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (a0 : 0 ≤ al) (b0 : 0 < bl) (h1 : lo ≤ al / bh) (h2 : ah / bl ≤ hi) :
    Btw (M.div_rn a b) lo hi := by
  have bpos : 0 < b.val := lt_of_lt_of_le b0 B.2.1
  rw [div_rn_finite M A.1 B.1 bpos.ne']
  exact btw_rn M flo fhi (h1.trans (div_le_div₀ (a0.trans A.2.1) A.2.1 bpos B.2.2))
    ((div_le_div₀ (a0.trans (A.2.1.trans A.2.2)) A.2.2 b0 B.2.1).trans h2)

private lemma btw_sqrt (M : ArithModel) {a : Float64Val} {v w : ℝ} (A : Btw a v v) (v0 : 0 ≤ v) (h : Real.sqrt v = w)
    (fw : IsFloat64 w) : Btw (M.sqrt_rn a) w w := by
  rw [sqrt_rn_finite M A.1 (v0.trans A.2.1), ev A, h]
  exact btw_rn M fw fw le_rfl le_rfl

private lemma bZ : Btw float64Zero 0 0 := ⟨isFin_float64Zero, val_float64Zero.ge, val_float64Zero.le⟩
private lemma bO : Btw float64One 1 1 := ⟨isFin_float64One, val_float64One.ge, val_float64One.le⟩
private lemma bT : Btw float64Two 2 2 := ⟨isFin_float64Two, val_float64Two.ge, val_float64Two.le⟩

/-! ### Exact zeros -/

private lemma eq_zero {a : Float64Val} (h : Btw a 0 0) : a = float64Zero :=
  eq_of_isFin_val h.1 isFin_float64Zero (by rw [ev h, val_float64Zero])

private lemma mz (M : ArithModel) {a : Float64Val} (h : a.IsFin) : M.mul_rn float64Zero a = float64Zero :=
  mul_rn_zero_left M h

private lemma zm (M : ArithModel) {a : Float64Val} (h : a.IsFin) : M.mul_rn a float64Zero = float64Zero :=
  mul_rn_zero_right M h

private lemma nz : float64Zero.neg = float64Zero :=
  eq_zero ⟨isFin_neg_iff.2 isFin_float64Zero, by rw [val_neg, val_float64Zero, neg_zero],
    by rw [val_neg, val_float64Zero, neg_zero]⟩

private lemma absz : float64Zero.abs = float64Zero :=
  eq_zero ⟨isFin_abs_iff.2 isFin_float64Zero, by rw [val_abs, val_float64Zero, abs_zero],
    by rw [val_abs, val_float64Zero, abs_zero]⟩

private lemma dz (M : ArithModel) {b : Float64Val} {lo hi : ℝ} (B : Btw b lo hi) (h : 0 < lo) :
    M.div_rn float64Zero b = float64Zero := by
  have hb : 0 < b.val := lt_of_lt_of_le h B.2.1
  have d : M.div_rn float64Zero b = roundRNVal M.rn M.rn_mem 0 := by
    rw [div_rn_finite M isFin_float64Zero B.1 hb.ne', val_float64Zero, zero_div]
  rw [d]
  exact eq_zero (btw_rn M f0 f0 le_rfl le_rfl)

private lemma az (M : ArithModel) {a : Float64Val} (h : a.IsFin) : M.add_rn a float64Zero = a := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rw [add_rn_finite M (a := .finite v hv) trivial isFin_float64Zero, val_float64Zero]
  change roundRNVal M.rn M.rn_mem (v + 0) = _
  rw [add_zero, roundRNVal_eq_self M hv]

private lemma za (M : ArithModel) {a : Float64Val} (h : a.IsFin) : M.add_rn float64Zero a = a := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rw [add_rn_finite M (b := .finite v hv) isFin_float64Zero trivial, val_float64Zero]
  change roundRNVal M.rn M.rn_mem (0 + v) = _
  rw [zero_add, roundRNVal_eq_self M hv]

private lemma sz (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero]
  exact eq_zero (btw_rn M f0 f0 le_rfl le_rfl)

/-! ### `lowered` -/

private lemma bdelta (M : ArithModel) : Btw (delta M) (1 / 2 ^ 37) (1 / 2 ^ 36) :=
  btw_rn M (fl 1 (-37)) (fl 1 (-36)) (by norm_num) (by norm_num)

private lemma bU (M : ArithModel) : Btw (UPWARD M) 1 2 :=
  btw_add M bO (bdelta M) f1 f2 (by norm_num) (by norm_num)

private lemma fold_zeros (M : ArithModel) (f : Float64Val → Float64Val) (hf : f float64Zero = float64Zero)
    (a : Float64Val) (ha : a.IsFin) :
    ∀ ts : List Float64Val, (∀ t ∈ ts, t = float64Zero) → ts.foldl (fun acc t => M.add_rn acc (f t)) a = a := by
  intro ts
  induction ts with
  | nil => intro _; rfl
  | cons t l ih =>
    intro h
    rw [List.foldl_cons, h t List.mem_cons_self, hf, az M ha]
    exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)

private lemma size0 (M : ArithModel) {ts : List Float64Val} (h : ∀ t ∈ ts, t = float64Zero) :
    lowered.size M ts = float64Zero :=
  fold_zeros M Float64Val.abs absz _ isFin_float64Zero ts h

private lemma low0 (M : ArithModel) {ts : List Float64Val} (h : ∀ t ∈ ts, t = float64Zero) :
    lowered M ts = float64Zero := by
  have h1 : lowered.total M ts = float64Zero := fold_zeros M (fun t => t) rfl _ isFin_float64Zero ts h
  unfold lowered
  rw [h1, size0 M h, zm M (bdelta M).1, sz M]

private lemma quiet0 {x : ℝ} {r : Float64Val} (h : x = 0) : Monitor.small x r = false :=
  (Monitor.small_eq_false _ _).2 fun _ _ => h

private lemma ql {a : ℝ} {r : Float64Val} : Monitor.small (float64Zero.val * a) r = false :=
  quiet0 (by rw [val_float64Zero, zero_mul])

private lemma qr {a : ℝ} {r : Float64Val} : Monitor.small (a * float64Zero.val) r = false :=
  quiet0 (by rw [val_float64Zero, mul_zero])

private lemma qd {a : ℝ} {r : Float64Val} : Monitor.small (float64Zero.val / a) r = false :=
  quiet0 (by rw [val_float64Zero, zero_div])

private lemma quietB {x lo hi : ℝ} {r : Float64Val} (R : Btw r lo hi) (h : 1 / 2 ^ 100 ≤ lo) :
    Monitor.small x r = false := by
  refine (Monitor.small_eq_false _ _).2 fun _ hs => absurd hs (not_lt.2 (le_trans ?_ (le_abs_self _)))
  have e : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  have k : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact (k.trans e.le).trans (h.trans R.2.1)

private lemma quietN {x : ℝ} {r : Float64Val} (R : Btw r (-2) (-1)) : Monitor.small x r = false := by
  refine (Monitor.small_eq_false _ _).2 fun _ hs => absurd hs (not_lt.2 ?_)
  have k : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  refine k.trans ?_
  rw [abs_of_nonpos (by linarith [R.2.2])]
  linarith [R.2.2]

private lemma kept0 (M : ArithModel) {ts : List Float64Val} (h : ∀ t ∈ ts, t = float64Zero) : lowered.Kept M ts := by
  refine quiet0 ?_
  rw [size0 M h, val_float64Zero, mul_zero]

/-- `lowered` of one number in `[lo, hi]` and zeros. -/
private lemma low_head (M : ArithModel) {a : Float64Val} {ts : List Float64Val} {lo hi : ℝ} (A : Btw a lo hi)
    (flo : IsFloat64 (lo / 2)) (fhi : IsFloat64 hi) (l8 : 1 / 8 ≤ lo) (h1 : hi ≤ 1)
    (h : ∀ t ∈ ts, t = float64Zero) : lowered.Kept M (a :: ts) ∧ Btw (lowered M (a :: ts)) (lo / 2) hi := by
  have a0 : 0 ≤ a.val := le_trans (le_trans (by norm_num) l8) A.2.1
  have aab : Btw a.abs lo hi := by
    refine ⟨isFin_abs_iff.2 A.1, ?_⟩
    rw [val_abs, abs_of_nonneg a0]
    exact A.2
  have t : lowered.total M (a :: ts) = a := by
    unfold lowered.total
    rw [List.foldl_cons, za M A.1]
    exact fold_zeros M (fun t => t) rfl a A.1 ts h
  have s : lowered.size M (a :: ts) = a.abs := by
    unfold lowered.size
    rw [List.foldl_cons, za M aab.1]
    exact fold_zeros M Float64Val.abs absz a.abs aab.1 ts h
  have hm : Btw (M.mul_rn (delta M) a.abs) (1 / 2 ^ 40) (1 / 2 ^ 36) := by
    refine btw_mul M (bdelta M) aab (fl 1 (-40)) (fl 1 (-36)) (by norm_num) (le_trans (by norm_num) l8) ?_ ?_
    · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left l8 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 37))
    · exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 36)) (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold lowered.Kept
    rw [s]
    exact quietB hm (by norm_num)
  · unfold lowered
    rw [t, s]
    have e36 : (1 : ℝ) / 2 ^ 36 ≤ 1 / 16 := by norm_num
    have e40 : (0 : ℝ) ≤ 1 / 2 ^ 40 := by positivity
    exact btw_sub M A hm flo fhi (by linarith) (by linarith)

/-! ### Library results -/

private lemma inR {y : ℝ} (h0 : y = 0 ∨ 1 / 64 ≤ y) (h1 : y ≤ 64) : InRange y := by
  have y0 : 0 ≤ y := by
    rcases h0 with h | h
    · exact h.ge
    · exact le_trans (by norm_num) h
  refine ⟨h0.imp id fun h => ?_, ?_⟩
  · rw [abs_of_nonneg y0]
    have k : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (k.trans (by norm_num)).trans h
  · rw [abs_of_nonneg y0]
    have k : (10 : ℝ) ^ 100 ≤ omegaMax := ten_pow_100_le_omegaMax
    have k2 : (128 : ℝ) ≤ 10 ^ 100 := by norm_num
    linarith

private lemma nr {y : ℝ} (h0 : y = 0 ∨ 1 / 64 ≤ y) (h1 : y ≤ 64) : NSOrbit.Rnd5aB.InNormRange y :=
  ⟨(inR h0 h1).1, (inR h0 h1).2.trans (by linarith [omegaMax_nonneg])⟩

private lemma relB {ok : Prop} {e v lo hi : ℝ} {p : Float64Val} (h : p ∈ Lib.rel ok e v) (hok : ok) (v0 : 1 / 64 ≤ v)
    (v64 : v ≤ 64) (h1 : lo ≤ (1 - e) * v) (h2 : (1 + e) * v ≤ hi) : Btw p lo hi := by
  have s := rel_spec h hok (inR (Or.inr v0) v64) (le_trans (by norm_num) v0)
  exact ⟨s.1, h1.trans s.2.1, s.2.2.trans h2⟩

/-- The two numbers `x` for `k = 0, 1` and a radius in `[1, 2]`. -/
private lemma x_data (M : ArithModel) {k : ℕ} (hk : k ≤ 1) {r : Float64Val} (R : Btw r 1 2) :
    exterior_labels.XKept M k r ∧ ∀ x ∈ exterior_labels.x_of M k r, Btw x 0 4 := by
  have r1 : 1 ≤ r.val ^ 2 := one_le_pow₀ R.2.1
  have r4 : r.val ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (zero_le_one.trans R.2.1) R.2.2 2).trans (by norm_num)
  have rr : InRange (r.val ^ 2) := inR (Or.inr (le_trans (by norm_num) r1)) (r4.trans (by norm_num))
  have klit : (lit M k).val = (k : ℝ) :=
    ev (btw_rn M (isFloat64_natCast (by omega)) (isFloat64_natCast (by omega)) le_rfl le_rfl)
  have e1 : (1 : ℝ) / 2 ≤ 1 - npErr := by unfold npErr; norm_num
  have e2 : 1 + npErr ≤ 2 := by unfold npErr; norm_num
  have main : ∀ p ∈ Lib.rel True npErr ((lit M k).val ^ 2), ∀ q ∈ Lib.rel r.IsFin npErr (r.val ^ 2),
      (Monitor.small (p.val / q.val) (M.div_rn p q) = false ∧
        Monitor.small ((M.div_rn p q).val / (UPWARD M).val) (M.div_rn (M.div_rn p q) (UPWARD M)) = false) ∧
      Btw (M.div_rn (M.div_rn p q) (UPWARD M)) 0 4 := by
    intro p hp q hq
    rw [klit] at hp
    have Q : Btw q (1 / 2) 8 := by
      have s := rel_spec hq R.1 rr (sq_nonneg _)
      refine ⟨s.1, le_trans ?_ s.2.1, s.2.2.trans ?_⟩
      · exact le_trans (by norm_num) (mul_le_mul e1 r1 zero_le_one (le_trans (by norm_num) e1))
      · exact (mul_le_mul e2 r4 (sq_nonneg _) (by norm_num)).trans (by norm_num)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · have P : Btw p 0 0 := by
        have s := rel_spec hp trivial (inR (Or.inl (by norm_num)) (by norm_num)) (sq_nonneg _)
        have z : ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
        rw [z, mul_zero, mul_zero] at s
        exact s
      have d : Btw (M.div_rn p q) 0 0 :=
        btw_div M P Q f0 f0 le_rfl (by norm_num) (by norm_num) (by norm_num)
      have d2 : Btw (M.div_rn (M.div_rn p q) (UPWARD M)) 0 4 :=
        btw_div M d (bU M) f0 f4 le_rfl (by norm_num) (by norm_num) (by norm_num)
      refine ⟨⟨quiet0 ?_, quiet0 ?_⟩, d2⟩
      · rw [ev P, zero_div]
      · rw [ev d, zero_div]
    · have one : ((1 : ℕ) : ℝ) ^ 2 = 1 := by simp
      have P : Btw p (1 / 2) 2 := by
        have s := rel_spec hp trivial (inR (Or.inr (by rw [one]; norm_num)) (by rw [one]; norm_num)) (sq_nonneg _)
        rw [one, mul_one, mul_one] at s
        exact ⟨s.1, e1.trans s.2.1, s.2.2.trans e2⟩
      have d : Btw (M.div_rn p q) (1 / 16) 4 :=
        btw_div M P Q (fl 1 (-4)) f4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have d2 : Btw (M.div_rn (M.div_rn p q) (UPWARD M)) (1 / 32) 4 :=
        btw_div M d (bU M) (fl 1 (-5)) f4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact ⟨⟨quietB d (by norm_num), quietB d2 (by norm_num)⟩, d2.1, le_trans (by norm_num) d2.2.1, d2.2.2⟩
  refine ⟨⟨rr, fun p hp q hq => (main p hp q hq).1⟩, fun x hx => ?_⟩
  obtain ⟨p, hp, q, hq, e⟩ := hx
  change x = _ at e
  rw [e]
  exact (main p hp q hq).2

/-! ### The test with zero data -/

private lemma zero_test (M : ArithModel) {x1 x2 κ : Float64Val} (X1 : Btw x1 0 4) (X2 : Btw x2 0 4)
    (Kp : Btw κ 2 4) :
    exterior_labels.TestKept M float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero
      float64Zero float64One float64Zero float64Zero float64Zero float64Zero x1 x2 κ ∧
    ∀ r ∈ pointwise_test M float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero
      float64Zero float64One float64Zero float64Zero float64Zero float64Zero x1 x2 κ, r := by
  have hU := bU M
  have four4 : Btw (four M) 4 4 := btw_rn M f4 f4 le_rfl le_rfl
  have hhalf : (half M).neg.IsFin ∧ (half M).neg.val = -(1 / 2) :=
    ⟨isFin_neg_iff.2 (half_value M).1, by rw [val_neg, (half_value M).2]⟩
  have mh : Btw (M.mul_rn (half M).neg κ) (-2) (-1) := by
    rw [mul_rn_finite M hhalf.1 Kp.1, hhalf.2]
    exact btw_rn M (fl (-2) 0) (fl (-1) 0) (by linarith [Kp.2.2]) (by linarith [Kp.2.1])
  have hKG : pointwise_test.halfKG M κ float64Zero = float64Zero := by
    unfold pointwise_test.halfKG
    exact zm M mh.1
  have htA : pointwise_test.termA M κ float64Zero float64One = float64Zero := by
    unfold pointwise_test.termA
    rw [hKG, mz M bO.1, mz M hU.1]
  have htB : pointwise_test.termB M κ float64Zero float64One = float64Zero := by
    unfold pointwise_test.termB
    rw [hKG, dz M bO one_pos, mz M hU.1]
  have hAom : pointwise_test.A_om M float64Zero float64Zero float64Zero float64Zero x1 = float64Zero := by
    refine low0 M fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, nz, mz M X1.1] at ht
    rcases ht with h | h | h | h <;> exact h
  have hmin : npMin0 float64Zero = float64Zero := by
    unfold npMin0
    split_ifs <;> rfl
  have hA : pointwise_test.A M float64Zero float64Zero float64Zero float64Zero float64Zero float64Zero float64One
      float64Zero float64Zero float64Zero x1 x2 κ = float64Zero := by
    refine low0 M fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, htA, hAom, hmin, nz, zm M bT.1, mz M X2.1] at ht
    rcases ht with h | h | h | h | h | h <;> exact h
  have hB : pointwise_test.B M float64Zero float64Zero float64One float64Zero κ = float64Zero := by
    refine low0 M fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, htB, nz] at ht
    rcases ht with h | h | h <;> exact h
  have hC : pointwise_test.C M κ float64Zero = float64Zero := by
    unfold pointwise_test.C
    rw [zm M Kp.1, mz M hU.1]
  have hroot : Btw (M.sqrt_rn x1) 0 4 := by
    rw [sqrt_rn_finite M X1.1 X1.2.1]
    refine btw_rn M f0 f4 (Real.sqrt_nonneg _) ?_
    rw [Real.sqrt_le_left (by norm_num)]
    exact X1.2.2.trans (by norm_num)
  have hm2 : ∀ m2 ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2), m2.IsFin := by
    intro m2 hm
    have l : 1 ≤ (UPWARD M).val ^ 2 := one_le_pow₀ hU.2.1
    have h : (UPWARD M).val ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (zero_le_one.trans hU.2.1) hU.2.2 2).trans (by norm_num)
    exact (rel_spec hm trivial (inR (Or.inr (le_trans (by norm_num) l)) (h.trans (by norm_num))) (sq_nonneg _)).1
  have htC : ∀ m2 : Float64Val, m2.IsFin → pointwise_test.termC M m2 κ float64Zero x1 = float64Zero := by
    intro m2 h
    unfold pointwise_test.termC
    rw [hC, nz, mz M hroot.1, mz M h]
  have le00 : float64Zero.le float64Zero := le_refl (0 : ℝ)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · constructor
    case eom_x1 => exact ql
    case low_om =>
      refine kept0 M fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, nz, mz M X1.1] at ht
      rcases ht with h | h | h | h <;> exact h
    case half_kappa => exact quietN mh
    case times_gp => exact qr
    case times_ell =>
      rw [hKG]
      exact ql
    case up_A =>
      rw [hKG, mz M bO.1]
      exact ql
    case two_min =>
      rw [hAom, hmin]
      exact qr
    case e_x2 => exact ql
    case low_A =>
      refine kept0 M fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, htA, hAom, hmin, nz, zm M bT.1, mz M X2.1] at ht
      rcases ht with h | h | h | h | h | h <;> exact h
    case by_ell =>
      rw [hKG]
      exact qd
    case up_B =>
      rw [hKG, dz M bO one_pos]
      exact ql
    case low_B =>
      refine kept0 M fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, htB, nz] at ht
      rcases ht with h | h | h <;> exact h
    case kappa_g0 => exact qr
    case up_C =>
      rw [zm M Kp.1]
      exact ql
    case A_x1 =>
      rw [hA]
      exact ql
    case C_sqrt =>
      rw [hC, nz]
      exact ql
    case C_sqrt_up =>
      intro m _
      rw [hC, nz, mz M hroot.1]
      exact ql
    case low_one =>
      refine kept0 M fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, hA, hB, nz, mz M X1.1] at ht
      rcases ht with h | h <;> exact h
    case low_two =>
      intro m hm
      refine kept0 M fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, hA, hB, htC m (hm2 m hm), mz M X1.1] at ht
      rcases ht with h | h | h <;> exact h
    case C_C =>
      rw [hC]
      exact ql
    case C_C_up =>
      intro m _
      rw [hC, mz M bZ.1]
      exact ql
    case four_A =>
      rw [hA]
      exact qr
    case four_A_B =>
      rw [hB]
      exact qr
  · intro _ _
    rw [hA, hB, zm M four4.1, mz M bZ.1]
    exact isFin_float64Zero
  · intro r hr
    obtain ⟨m2, _, m2', hm', e⟩ := hr
    change r = _ at e
    rw [e]
    unfold pointwise_test.verdict
    refine ⟨le00, le00, Or.inr ?_⟩
    rw [hA, hB, hC, mz M bZ.1, mz M (hm2 m2' hm'), zm M four4.1, mz M bZ.1]
    exact ⟨le00, le00, le00⟩

/-! ### The data -/

private noncomputable def halfD : Float64Val := .finite (1 / 2) fh

private lemma bH : Btw halfD (1 / 2) (1 / 2) := ⟨trivial, le_rfl, le_rfl⟩

noncomputable def G : exterior_labels.Mesh where
  nt := 2
  nx := 1
  BT := fun i => if i = 0 then float64Zero else if i = 1 then halfD else float64One
  BX := fun q => if q = 0 then float64Zero else float64One
  L0 := float64One
  L0sq := float64One
  Qup := fun _ => float64One
  H := float64Two

noncomputable def E : exterior_labels.Enc where
  encLam := fun _ => float64Zero
  encG0 := fun _ => float64Zero
  encGp := fun _ => float64Zero
  thLo := fun _ _ _ => float64Zero
  thUp := fun _ _ _ => float64Zero
  d2th := fun _ _ _ => float64Zero
  vpLo := fun _ _ _ => float64Zero
  vpUp := fun _ _ _ => float64Zero
  d2vp := fun _ _ _ => float64Zero
  Up := fun _ _ _ => float64Zero
  Um := fun _ _ _ => float64Zero
  Pgp := fun _ => float64Zero
  Pg0 := fun _ => float64Zero
  sg := fun _ => float64Zero
  c := float64Zero
  w0 := float64Zero
  cex := float64One

noncomputable def T : exterior_labels.Table :=
  ⟨fun _ _ _ => float64Zero, fun _ _ => float64Zero, fun _ _ => float64Zero⟩

noncomputable def K : exterior_labels.Cell where
  r1 := float64Zero
  r2 := float64One
  z1 := float64Zero
  z2 := float64One
  ell := float64One
  lam := float64Zero
  g0 := float64Zero
  gp := float64Zero
  gD := float64Zero
  aD := fun _ => float64Zero
  aDlow := fun _ => float64Zero
  Nlow := 0
  J := 0

/-- A point is `(rho, z)`; all the functions are 0. -/
def X : exterior_labels.Exact (ℝ × ℝ) where
  rho := fun p => p.1
  z := fun p => p.2
  lam := fun _ => 0
  gp := fun _ => 0
  g0 := fun _ => 0
  th := fun _ _ _ => 0
  dth := fun _ _ _ => 0
  vp := fun _ _ _ => 0
  dvp := fun _ _ _ => 0
  thP := fun _ _ => 0
  apP := fun _ _ => 0
  aaP := fun _ _ => 0
  bP := fun _ _ => 0
  thM := fun _ _ => 0
  apM := fun _ _ => 0
  aaM := fun _ _ => 0
  bM := fun _ _ => 0

/-! ### The corners of the two mesh cells -/

private lemma bc12 (M : ArithModel) : Btw (NSOrbit.Rnd5a.c12 M) (1 / 2 ^ 40) (1 / 2 ^ 39) :=
  btw_rn M (fl 1 (-40)) (fl 1 (-39)) (by norm_num) (by norm_num)

private lemma bhi (M : ArithModel) : Btw (NSOrbit.Rnd5a.oneAdd1e12 M) 1 (3 / 2) :=
  btw_add M bO (bc12 M) f1 (fl 3 (-1)) (by norm_num) (by norm_num)

private lemma blo (M : ArithModel) : Btw (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)) (1 / 2) 1 :=
  btw_sub M bO (bc12 M) fh f1 (by norm_num) (by norm_num)

private lemma a1 (M : ArithModel) : Btw (M.mul_rn float64One float64Zero) 0 0 :=
  btw_mul M bO bZ f0 f0 (by norm_num) le_rfl (by norm_num) (by norm_num)

private lemma a2 (M : ArithModel) : Btw (M.sub_rn float64One float64Zero) 1 1 :=
  btw_sub M bO bZ f1 f1 (by norm_num) (by norm_num)

private lemma a3 (M : ArithModel) : Btw (M.mul_rn float64One halfD) (1 / 2) (1 / 2) :=
  btw_mul M bO bH fh fh (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma a4 (M : ArithModel) : Btw (M.sub_rn float64One halfD) (1 / 2) (1 / 2) :=
  btw_sub M bO bH fh fh (by norm_num) (by norm_num)

private lemma rLo0 (M : ArithModel) :
    Btw (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero)) 0 0 :=
  btw_div M (a1 M) (a2 M) f0 f0 le_rfl one_pos (by norm_num) (by norm_num)

private lemma rOne (M : ArithModel) :
    Btw (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) 1 1 :=
  btw_div M (a3 M) (a4 M) f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma m11 (M : ArithModel) : Btw (M.mul_rn float64One float64One) 1 1 :=
  btw_mul M bO bO f1 f1 zero_le_one zero_le_one (by norm_num) (by norm_num)

private lemma m00 (M : ArithModel) : Btw (M.mul_rn float64Zero float64Zero) 0 0 :=
  btw_mul M bZ bZ f0 f0 le_rfl le_rfl (by norm_num) (by norm_num)

private lemma mNext (M : ArithModel) : Btw (M.sub_rn float64One (M.mul_rn float64One float64One)) 0 0 :=
  btw_sub M bO (m11 M) f0 f0 (by norm_num) (by norm_num)

private lemma mLow (M : ArithModel) : Btw (M.sub_rn float64One (M.mul_rn float64Zero float64Zero)) 1 1 :=
  btw_sub M bO (m00 M) f1 f1 (by norm_num) (by norm_num)

private lemma s0 (M : ArithModel) :
    Btw (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One))) 0 0 :=
  btw_sqrt M (mNext M) le_rfl Real.sqrt_zero f0

private lemma s1 (M : ArithModel) :
    Btw (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero))) 1 1 :=
  btw_sqrt M (mLow M) zero_le_one Real.sqrt_one f1

private lemma nip {a : Float64Val} (h : a.IsFin) : NSOrbit.Rnd5a.nanToInfPos a = a := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rfl

private lemma niz {a : Float64Val} (h : a.IsFin) : NSOrbit.Rnd5a.nanToInfZero a = a := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rfl

private lemma mpos (M : ArithModel) {b : Float64Val} {lo hi : ℝ} (B : Btw b lo hi) (h : 0 < lo) :
    M.mul_rn .posInf b = .posInf := by
  have h0 : 0 < b.val := lt_of_lt_of_le h B.2.1
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin B.1
  have v0 : 0 < v := h0
  rw [M.mul_rn_eq]
  simp [ieeeMul, v0.ne', v0]

private lemma c0 (M : ArithModel) :
    Btw (exterior_labels.corners M G (0, 0)).1 0 0 ∧ Btw (exterior_labels.corners M G (0, 0)).2.1 1 (3 / 2) ∧
    Btw (exterior_labels.corners M G (0, 0)).2.2.1 0 0 ∧
    Btw (exterior_labels.corners M G (0, 0)).2.2.2 1 (3 / 2) := by
  have e : exterior_labels.corners M G (0, 0)
      = NSOrbit.Rnd5a.meshCorners M float64One float64Zero halfD float64Zero float64One false := rfl
  rw [e]
  have p1 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero)))) 1 1 :=
    btw_mul M (rOne M) (s1 M) f1 f1 zero_le_one zero_le_one (by norm_num) (by norm_num)
  have p2 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) float64One) 1 1 :=
    btw_mul M (rOne M) bO f1 f1 zero_le_one zero_le_one (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have q : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
        (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))) 0 0 :=
      btw_mul M (rLo0 M) (s0 M) f0 f0 le_rfl le_rfl (by norm_num) (by norm_num)
    exact btw_mul M q (blo M) f0 f0 le_rfl (by norm_num) (by norm_num) (by norm_num)
  · show Btw (M.mul_rn (NSOrbit.Rnd5a.nanToInfPos (M.mul_rn
      (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero))))) (NSOrbit.Rnd5a.oneAdd1e12 M)) 1 (3 / 2)
    rw [nip p1.1]
    exact btw_mul M p1 (bhi M) f1 (fl 3 (-1)) zero_le_one zero_le_one (by norm_num) (by norm_num)
  · have q : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
        float64Zero) 0 0 :=
      btw_mul M (rLo0 M) bZ f0 f0 le_rfl le_rfl (by norm_num) (by norm_num)
    exact btw_mul M q (blo M) f0 f0 le_rfl (by norm_num) (by norm_num) (by norm_num)
  · show Btw (M.mul_rn (NSOrbit.Rnd5a.nanToInfZero (M.mul_rn
      (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) float64One))
      (NSOrbit.Rnd5a.oneAdd1e12 M)) 1 (3 / 2)
    rw [niz p2.1]
    exact btw_mul M p2 (bhi M) f1 (fl 3 (-1)) zero_le_one zero_le_one (by norm_num) (by norm_num)

private lemma c1 (M : ArithModel) :
    Btw (exterior_labels.corners M G (1, 0)).1 0 0 ∧ (exterior_labels.corners M G (1, 0)).2.1 = .posInf ∧
    Btw (exterior_labels.corners M G (1, 0)).2.2.1 0 0 ∧ (exterior_labels.corners M G (1, 0)).2.2.2 = .posInf := by
  have e : exterior_labels.corners M G (1, 0)
      = NSOrbit.Rnd5a.meshCorners M float64One halfD float64One float64Zero float64One true := rfl
  rw [e]
  have hi0 : 0 < (1 : ℝ) := one_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have q : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
        (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))) 0 0 :=
      btw_mul M (rOne M) (s0 M) f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num)
    exact btw_mul M q (blo M) f0 f0 le_rfl (by norm_num) (by norm_num) (by norm_num)
  · show M.mul_rn (NSOrbit.Rnd5a.nanToInfPos (M.mul_rn .posInf
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero))))) (NSOrbit.Rnd5a.oneAdd1e12 M) = .posInf
    rw [mpos M (s1 M) hi0]
    exact mpos M (bhi M) hi0
  · have q : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
        float64Zero) 0 0 :=
      btw_mul M (rOne M) bZ f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num)
    exact btw_mul M q (blo M) f0 f0 le_rfl (by norm_num) (by norm_num) (by norm_num)
  · show M.mul_rn (NSOrbit.Rnd5a.nanToInfZero (M.mul_rn .posInf float64One)) (NSOrbit.Rnd5a.oneAdd1e12 M) = .posInf
    rw [mpos M bO hi0]
    exact mpos M (bhi M) hi0

private lemma not_out (M : ArithModel) : ¬ exterior_labels.outside M G (0, 0) := by
  intro h
  unfold exterior_labels.outside NSOrbit.Rnd5a.meshOutside at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have c := c0 M
  have hH : G.H = float64Two := rfl
  rw [hH] at h
  have no : ∀ x : Float64Val, Btw x 1 (3 / 2) → x.IsFin ∧ x.val ≤ 3 / 2 := fun x hx => ⟨hx.1, hx.2.2⟩
  have two : float64Two.val = 2 := val_float64Two
  rcases h with h | h
  · obtain ⟨f, le⟩ := no _ c.2.1
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin f
    rw [e] at h le
    have le' : v ≤ 3 / 2 := le
    rcases h with h | ⟨h, _⟩
    · have h' : (2 : ℝ) < v := h
      linarith
    · have h' : float64Two.val = v := congrArg Float64Val.val h
      linarith
  · obtain ⟨f, le⟩ := no _ c.2.2.2
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin f
    rw [e] at h le
    have le' : v ≤ 3 / 2 := le
    rcases h with h | ⟨h, _⟩
    · have h' : (2 : ℝ) < v := h
      linarith
    · have h' : float64Two.val = v := congrArg Float64Val.val h
      linarith

private lemma cells {Z : ℕ × ℕ} (h1 : Z.1 < G.nt) (h2 : Z.2 < G.nx) : Z = (0, 0) ∨ Z = (1, 0) := by
  obtain ⟨i, q⟩ := Z
  change i < 2 at h1
  change q < 1 at h2
  obtain rfl : q = 0 := by omega
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [Or.inl rfl, Or.inr rfl]

private lemma marked_eq (M : ArithModel) {Z : ℕ × ℕ} (h : Z ∈ exterior_labels.marked M G) : Z = (1, 0) := by
  unfold exterior_labels.marked at h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases cells h1 h2 with rfl | rfl
  · exact absurd h3 (not_out M)
  · rfl

private lemma mesh (M : ArithModel) : exterior_labels.MeshTests M G := by
  constructor
  case bt_fin =>
    intro i _
    simp only [G]
    split_ifs
    exacts [isFin_float64Zero, trivial, isFin_float64One]
  case bx_fin =>
    intro q _
    simp only [G]
    split_ifs
    exacts [isFin_float64Zero, isFin_float64One]
  case bt_zero => exact val_float64Zero
  case bt_one => exact val_float64One
  case bt_step =>
    intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change float64Zero.val < halfD.val
      rw [val_float64Zero, ev bH]; norm_num
    · change halfD.val < float64One.val
      rw [val_float64One, ev bH]; norm_num
  case bx_zero => exact val_float64Zero
  case bx_one => exact val_float64One
  case bx_step =>
    intro q hq
    change q < 1 at hq
    obtain rfl : q = 0 := by omega
    change float64Zero.val < float64One.val
    rw [val_float64Zero, val_float64One]; norm_num
  case far_from_one =>
    intro q hq h
    change q ≤ 1 at hq
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · change 1 / 10 ^ 4 ≤ 1 - float64Zero.val
      rw [val_float64Zero]; norm_num
    · change float64One.val < 1 at h
      rw [val_float64One] at h
      exact absurd h (lt_irrefl _)
  case L0_fin => exact isFin_float64One
  case L0_pos =>
    change 0 < float64One.val
    rw [val_float64One]; norm_num
  case L0sq_fin => exact isFin_float64One
  case L0sq_near =>
    change |float64One.val - float64One.val ^ 2| ≤ 8 * u * float64One.val ^ 2
    rw [val_float64One, one_pow, sub_self, abs_zero]
    have := u_nonneg
    linarith
  case H_fin => exact isFin_float64Two
  case first_ring =>
    intro q hq
    change q < 1 at hq
    obtain rfl : q = 0 := by omega
    exact not_out M

private lemma corners_kept (M : ArithModel) (Z : ℕ × ℕ) (h1 : Z.1 < G.nt) (h2 : Z.2 < G.nx) :
    exterior_labels.CornersKept M G Z := by
  have zero : float64Zero.val = 0 := val_float64Zero
  have one : float64One.val = 1 := val_float64One
  have hf : halfD.val = 1 / 2 := ev bH
  have hi := bhi M
  have small : ∀ {y : ℝ}, y = 0 → NSOrbit.Rnd5aB.InNormRange y := fun h => nr (Or.inl h) (by rw [h]; norm_num)
  have unit : ∀ {y : ℝ}, y = 1 → NSOrbit.Rnd5aB.InNormRange y :=
    fun h => nr (Or.inr (by rw [h]; norm_num)) (by rw [h]; norm_num)
  have halfr : ∀ {y : ℝ}, y = 1 / 2 → NSOrbit.Rnd5aB.InNormRange y :=
    fun h => nr (Or.inr (by rw [h]; norm_num)) (by rw [h]; norm_num)
  rcases cells h1 h2 with rfl | rfl
  · have c := c0 M
    have p1 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
        (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero)))) 1 1 :=
      btw_mul M (rOne M) (s1 M) f1 f1 zero_le_one zero_le_one (by norm_num) (by norm_num)
    have p2 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) float64One) 1 1 :=
      btw_mul M (rOne M) bO f1 f1 zero_le_one zero_le_one (by norm_num) (by norm_num)
    have q1 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
        (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))) 0 0 :=
      btw_mul M (rLo0 M) (s0 M) f0 f0 le_rfl le_rfl (by norm_num) (by norm_num)
    have q2 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
        float64Zero) 0 0 :=
      btw_mul M (rLo0 M) bZ f0 f0 le_rfl le_rfl (by norm_num) (by norm_num)
    have withHi : ∀ {a : Float64Val}, a.val = 1 →
        NSOrbit.Rnd5aB.InNormRange (a.val * (NSOrbit.Rnd5a.oneAdd1e12 M).val) := by
      intro a h
      rw [h, one_mul]
      exact nr (Or.inr (le_trans (by norm_num) hi.2.1)) (hi.2.2.trans (by norm_num))
    constructor
    case low_fin => exact ⟨c.1.1, c.2.2.1.1⟩
    case high =>
      intro _
      refine ⟨c.2.1.1, c.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change NSOrbit.Rnd5aB.InNormRange (float64One.val * halfD.val)
        exact halfr (by rw [one, hf, one_mul])
      · change NSOrbit.Rnd5aB.InNormRange
          ((M.mul_rn float64One halfD).val / (M.sub_rn float64One halfD).val)
        exact unit (by rw [ev (a3 M), ev (a4 M)]; norm_num)
      · change NSOrbit.Rnd5aB.InNormRange
          ((M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)).val
            * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero))).val)
        exact unit (by rw [ev (rOne M), ev (s1 M), mul_one])
      · change NSOrbit.Rnd5aB.InNormRange
          ((M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
            (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64Zero float64Zero)))).val
              * (NSOrbit.Rnd5a.oneAdd1e12 M).val)
        exact withHi (ev p1)
      · change NSOrbit.Rnd5aB.InNormRange
          ((M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)).val * float64One.val)
        exact unit (by rw [ev (rOne M), one, mul_one])
      · change NSOrbit.Rnd5aB.InNormRange
          ((M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) float64One).val
              * (NSOrbit.Rnd5a.oneAdd1e12 M).val)
        exact withHi (ev p2)
    case r_num =>
      change NSOrbit.Rnd5aB.InNormRange (float64One.val * float64Zero.val)
      exact small (by rw [zero, mul_zero])
    case r_quot =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.mul_rn float64One float64Zero).val / (M.sub_rn float64One float64Zero).val)
      exact small (by rw [ev (a1 M), zero_div])
    case sq_next =>
      change NSOrbit.Rnd5aB.InNormRange (float64One.val * float64One.val)
      exact unit (by rw [one, mul_one])
    case sq_low =>
      change NSOrbit.Rnd5aB.InNormRange (float64Zero.val * float64Zero.val)
      exact small (by rw [zero, mul_zero])
    case root_next =>
      change NSOrbit.Rnd5aB.InNormRange
        (Real.sqrt (M.sub_rn float64One (M.mul_rn float64One float64One)).val)
      exact small (by rw [ev (mNext M), Real.sqrt_zero])
    case root_low =>
      change NSOrbit.Rnd5aB.InNormRange
        (Real.sqrt (M.sub_rn float64One (M.mul_rn float64Zero float64Zero)).val)
      exact unit (by rw [ev (mLow M), Real.sqrt_one])
    case rho_1 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero)).val
          * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One))).val)
      exact small (by rw [ev (rLo0 M), zero_mul])
    case rho_2 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
          (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))).val
            * (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)).val)
      exact small (by rw [ev q1, zero_mul])
    case z_1 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero)).val * float64Zero.val)
      exact small (by rw [zero, mul_zero])
    case z_2 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
          float64Zero).val * (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)).val)
      exact small (by rw [ev q2, zero_mul])
  · have c := c1 M
    have q1 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
        (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))) 0 0 :=
      btw_mul M (rOne M) (s0 M) f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num)
    have q2 : Btw (M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) float64Zero) 0 0 :=
      btw_mul M (rOne M) bZ f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num)
    constructor
    case low_fin => exact ⟨c.1.1, c.2.2.1.1⟩
    case high => exact fun h => (h rfl).elim
    case r_num =>
      change NSOrbit.Rnd5aB.InNormRange (float64One.val * halfD.val)
      exact halfr (by rw [one, hf, one_mul])
    case r_quot =>
      change NSOrbit.Rnd5aB.InNormRange ((M.mul_rn float64One halfD).val / (M.sub_rn float64One halfD).val)
      exact unit (by rw [ev (a3 M), ev (a4 M)]; norm_num)
    case sq_next =>
      change NSOrbit.Rnd5aB.InNormRange (float64One.val * float64One.val)
      exact unit (by rw [one, mul_one])
    case sq_low =>
      change NSOrbit.Rnd5aB.InNormRange (float64Zero.val * float64Zero.val)
      exact small (by rw [zero, mul_zero])
    case root_next =>
      change NSOrbit.Rnd5aB.InNormRange
        (Real.sqrt (M.sub_rn float64One (M.mul_rn float64One float64One)).val)
      exact small (by rw [ev (mNext M), Real.sqrt_zero])
    case root_low =>
      change NSOrbit.Rnd5aB.InNormRange
        (Real.sqrt (M.sub_rn float64One (M.mul_rn float64Zero float64Zero)).val)
      exact unit (by rw [ev (mLow M), Real.sqrt_one])
    case rho_1 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)).val
          * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One))).val)
      exact small (by rw [ev (s0 M), mul_zero])
    case rho_2 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD))
          (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))).val
            * (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)).val)
      exact small (by rw [ev q1, zero_mul])
    case z_1 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)).val * float64Zero.val)
      exact small (by rw [zero, mul_zero])
    case z_2 =>
      change NSOrbit.Rnd5aB.InNormRange
        ((M.mul_rn (M.div_rn (M.mul_rn float64One halfD) (M.sub_rn float64One halfD)) float64Zero).val
          * (M.sub_rn float64One (NSOrbit.Rnd5a.c12 M)).val)
      exact small (by rw [ev q2, zero_mul])

/-! ### The first test -/

private lemma row0 (M : ArithModel) (l q : ℕ) : exterior_labels.row M 0 T l q = fun _ => float64Zero := by
  have g : exterior_labels.add_graded M (fun _ => float64Zero) (fun _ => float64Zero) = fun _ => float64Zero := by
    have m : M.mul_rn float64Two float64Zero = float64Zero := zm M bT.1
    funext i
    unfold exterior_labels.add_graded
    fin_cases i <;> simp [m, add_rn_zero_zero]
  unfold exterior_labels.row
  dsimp only [T]
  split_ifs <;> simp only [g]

private lemma k7 (M : ArithModel) : Btw (exterior_labels.kappa7 M float64Two) 2 4 :=
  btw_mul M bT (bU M) f2 f4 zero_le_two zero_le_one (by norm_num) (by norm_num)

private lemma first_data (M : ArithModel) (side : Bool) :
    exterior_labels.FirstKept M 2 0 (exterior_labels.row M 0 T 0 (exterior_labels.partner 0 0 1 side)) K
      float64Two 0 1 ∧
    ∀ r ∈ exterior_labels.first_test M 2 0 (exterior_labels.row M 0 T 0 (exterior_labels.partner 0 0 1 side)) K
      float64Two 0 1, r := by
  have hU := bU M
  have ch : ∀ q, exterior_labels.charge M K 1 q = float64Zero := by
    intro q
    unfold exterior_labels.charge
    have h : (if 1 ≤ K.Nlow then K.aDlow q else K.aD q) = float64Zero := by split_ifs <;> rfl
    rw [h]
    exact mz M hU.1
  have gam : exterior_labels.gamma M 0 0 K.gD = float64Zero := by
    unfold exterior_labels.gamma
    change M.mul_rn (M.mul_rn float64Zero (UPWARD M)) (if 0 ≤ 0 then float64One else float64Zero) = _
    rw [mz M hU.1, if_pos le_rfl]
    exact mz M bO.1
  have R : Btw K.r2 1 2 := ⟨isFin_float64One, val_float64One.ge, le_trans val_float64One.le one_le_two⟩
  have X1 := x_data M (k := 1 * 2 - 1) (by norm_num) R
  have X2 := x_data M (k := 1 * 2 - 2) (by norm_num) R
  refine ⟨⟨X1.1, X2.1, fun x1 h1 x2 h2 => ?_⟩, fun r hr => ?_⟩
  · rw [row0, ch 0, ch 1, ch 2, gam]
    exact (zero_test M (X1.2 x1 h1) (X2.2 x2 h2) (k7 M)).1
  · obtain ⟨x1, h1, x2, h2, call⟩ := hr
    rw [row0, ch 0, ch 1, ch 2, gam] at call
    exact (zero_test M (X1.2 x1 h1) (X2.2 x2 h2) (k7 M)).2 r call

/-! ### The marked cell -/

private lemma bS (M : ArithModel) : Btw (exterior_labels.sUp M G 1) (1 / 2) (1 / 2) := a4 M

private lemma bI (M : ArithModel) : Btw (exterior_labels.invT M G 1) 2 2 :=
  btw_div M bO bH f2 f2 zero_le_one (by norm_num) (by norm_num) (by norm_num)

private lemma bS2 (M : ArithModel) {s : Float64Val}
    (h : s ∈ Lib.rel (exterior_labels.sUp M G 1).IsFin npErr ((exterior_labels.sUp M G 1).val ^ 2)) :
    Btw s (1 / 8) (1 / 2) := by
  have e : (exterior_labels.sUp M G 1).val ^ 2 = 1 / 4 := by rw [ev (bS M)]; norm_num
  rw [e] at h
  exact relB h (bS M).1 (by norm_num) (by norm_num) (by unfold npErr; norm_num) (by unfold npErr; norm_num)

private lemma bm2 (M : ArithModel) {m : Float64Val} (h : m ∈ Lib.rel True (1000 * u) ((UPWARD M).val ^ 2)) :
    Btw m (1 / 2) 8 := by
  have hU := bU M
  have l : 1 ≤ (UPWARD M).val ^ 2 := one_le_pow₀ hU.2.1
  have r : (UPWARD M).val ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (zero_le_one.trans hU.2.1) hU.2.2 2).trans (by norm_num)
  have e1 : (1 : ℝ) / 2 ≤ 1 - 1000 * u := by unfold u; norm_num
  have e2 : 1 + 1000 * u ≤ 2 := by unfold u; norm_num
  refine relB h trivial (le_trans (by norm_num) l) (r.trans (by norm_num)) ?_ ?_
  · exact le_trans (by norm_num) (mul_le_mul e1 l zero_le_one (le_trans (by norm_num) e1))
  · exact (mul_le_mul e2 r (sq_nonneg _) (by norm_num)).trans (by norm_num)

private lemma brad (M : ArithModel) : Btw (exterior_labels.radius M G E (1, 0)) 1 2 :=
  btw_mul M (m11 M) (bU M) f1 f2 zero_le_one zero_le_one (by norm_num) (by norm_num)

private lemma bhalfSq (M : ArithModel) : Btw (exterior_labels.halfSq M float64Two) 1 1 := by
  have h : Btw (half M) (1 / 2) (1 / 2) :=
    ⟨(half_value M).1, (half_value M).2.ge, (half_value M).2.le⟩
  exact btw_mul M h bT f1 f1 (by norm_num) zero_le_two (by norm_num) (by norm_num)

private lemma v_up (M : ArithModel) :
    M.mul_rn (M.add_rn float64Zero float64Zero).neg (UPWARD M) = float64Zero := by
  rw [add_rn_zero_zero, nz]
  exact mz M (bU M).1

private lemma v_cw (M : ArithModel) : M.mul_rn float64Zero.neg float64Zero = float64Zero := by
  rw [nz]
  exact mz M bZ.1

private lemma v_shift (M : ArithModel) : exterior_labels.shift M E = float64Zero := by
  change M.mul_rn (M.mul_rn float64Zero.neg float64Zero) (UPWARD M) = float64Zero
  rw [v_cw]
  exact mz M (bU M).1

private lemma v_lam (M : ArithModel) (Z : ℕ × ℕ) : exterior_labels.lamExt M E Z = float64Zero :=
  mz M (bU M).1

private lemma v_grad (M : ArithModel) {s2 : Float64Val} (h : s2.IsFin) :
    exterior_labels.gradPot M G E s2 (1, 0) = float64Zero := by
  change M.div_rn (M.mul_rn (M.mul_rn s2 float64Zero) (exterior_labels.invT M G 1)) float64One = float64Zero
  rw [zm M h, mz M (bI M).1]
  exact dz M bO one_pos

private lemma v_gpExt (M : ArithModel) {s2 : Float64Val} (h : s2.IsFin) :
    exterior_labels.gpExt M G E float64Two s2 (1, 0) = float64Zero := by
  unfold exterior_labels.gpExt
  rw [v_grad M h, zm M (bhalfSq M).1]
  change M.mul_rn (M.mul_rn float64Zero float64One) (UPWARD M) = float64Zero
  rw [mz M bO.1]
  exact mz M (bU M).1

private lemma v_ssg (M : ArithModel) :
    M.mul_rn (exterior_labels.sUp M G (1, 0).1) (E.sg (1, 0)) = float64Zero :=
  zm M (bS M).1

private lemma v_gpDual (M : ArithModel) : exterior_labels.gpDual M G E float64Two (1, 0) = float64Zero := by
  unfold exterior_labels.gpDual
  rw [v_ssg, zm M (bhalfSq M).1]
  change M.mul_rn (M.div_rn float64Zero float64One) (UPWARD M) = float64Zero
  rw [dz M bO one_pos]
  exact mz M (bU M).1

private lemma quarterB (M : ArithModel) : Btw (exterior_labels.quarter M) (1 / 4) (1 / 4) :=
  btw_rn M (fl 1 (-2)) (fl 1 (-2)) le_rfl le_rfl

private lemma oA_om_data (M : ArithModel) (l q : ℕ) :
    lowered.Kept M [exterior_labels.quarter M, E.Up l (1, 0) 1, E.Um q (1, 0) 1, (E.vpUp l q (1, 0)).neg,
      (exterior_labels.lamExt M E (1, 0)).neg] ∧
    npMin0 (exterior_labels.oA_om M E l q (1, 0)) = float64Zero := by
  have z : ∀ t ∈ [E.Up l (1, 0) 1, E.Um q (1, 0) 1, (E.vpUp l q (1, 0)).neg,
      (exterior_labels.lamExt M E (1, 0)).neg], t = float64Zero := by
    intro t ht
    rw [v_lam] at ht
    change t ∈ [float64Zero, float64Zero, float64Zero.neg, float64Zero.neg] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, nz] at ht
    rcases ht with h | h | h | h <;> exact h
  have h := low_head M (quarterB M) (show IsFloat64 (1 / 4 / 2) from fl 1 (-3)) (fl 1 (-2)) (by norm_num)
    (by norm_num) z
  refine ⟨h.1, ?_⟩
  have b : Btw (exterior_labels.oA_om M E l q (1, 0)) (1 / 4 / 2) (1 / 4) := h.2
  obtain ⟨v, hv, e⟩ := exists_finite_of_isFin b.1
  have v0 : 0 ≤ v := by
    have := b.2.1
    rw [e] at this
    exact le_trans (by norm_num) this
  rw [e]
  unfold npMin0
  rw [if_neg]
  rintro (h | h)
  · cases h
  · exact absurd (show v < 0 from h) (not_lt.2 v0)

private lemma v_oA (M : ArithModel) {s2 : Float64Val} (h : s2.IsFin) (l q : ℕ) :
    exterior_labels.oA M G E float64Two s2 l q (1, 0) = float64Zero := by
  unfold exterior_labels.oA
  refine low0 M fun t ht => ?_
  rw [v_shift, v_gpExt M h, (oA_om_data M l q).2, zm M bT.1] at ht
  change t ∈ [float64Zero, float64Zero.neg, float64Zero, float64Zero, float64Zero, float64Zero.neg,
    float64Zero] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, nz] at ht
  rcases ht with h | h | h | h | h | h | h <;> exact h

private lemma v_oB (M : ArithModel) (l q : ℕ) :
    exterior_labels.oB M G E float64Two l q (1, 0) = float64Zero := by
  unfold exterior_labels.oB
  refine low0 M fun t ht => ?_
  rw [v_gpDual] at ht
  change t ∈ [float64Zero, float64Zero, float64Zero.neg, float64Zero.neg] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, nz] at ht
  rcases ht with h | h | h | h <;> exact h

private lemma coef (M : ArithModel) {s2 : Float64Val} (S : Btw s2 (1 / 8) (1 / 2)) (l q : ℕ) :
    exterior_labels.CoefKept M G E float64Two s2 l q (1, 0) := by
  have hg := v_grad M S.1
  have hs := bS M
  constructor
  case s2_range =>
    change InRange ((exterior_labels.sUp M G 1).val ^ 2)
    rw [ev hs]
    exact inR (Or.inr (by norm_num)) (by norm_num)
  case low_om =>
    change lowered.Kept M [float64One, M.mul_rn (M.add_rn float64Zero float64Zero).neg (UPWARD M), float64Zero.neg]
    rw [v_up, nz]
    exact (low_head M (ts := [float64Zero, float64Zero]) bO (show IsFloat64 (1 / 2) from fh) f1 (by norm_num)
      le_rfl (by simp)).1
  case low_ao => exact (oA_om_data M l q).1
  case low_A =>
    refine kept0 M fun t ht => ?_
    rw [v_shift, v_gpExt M S.1, (oA_om_data M l q).2, zm M bT.1] at ht
    change t ∈ [float64Zero, float64Zero.neg, float64Zero, float64Zero, float64Zero, float64Zero.neg,
      float64Zero] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, nz] at ht
    rcases ht with h | h | h | h | h | h | h <;> exact h
  case low_B =>
    refine kept0 M fun t ht => ?_
    rw [v_gpDual] at ht
    change t ∈ [float64Zero, float64Zero, float64Zero.neg, float64Zero.neg] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, nz] at ht
    rcases ht with h | h | h | h <;> exact h
  case up_om =>
    change Monitor.small ((M.add_rn float64Zero float64Zero).neg.val * (UPWARD M).val) _ = false
    rw [add_rn_zero_zero, nz]
    exact ql
  case cw => exact qr
  case cw_up =>
    change Monitor.small ((M.mul_rn float64Zero.neg float64Zero).val * (UPWARD M).val) _ = false
    rw [v_cw]
    exact ql
  case lam_up => exact ql
  case two =>
    rw [(oA_om_data M l q).2]
    exact qr
  case inv => exact quietB (bI M) (by norm_num)
  case g1 => exact qr
  case g2 =>
    change Monitor.small ((M.mul_rn s2 float64Zero).val * (exterior_labels.invT M G 1).val) _ = false
    rw [zm M S.1]
    exact ql
  case g3 =>
    change Monitor.small ((M.mul_rn (M.mul_rn s2 float64Zero) (exterior_labels.invT M G 1)).val / float64One.val)
      _ = false
    rw [zm M S.1, mz M (bI M).1]
    exact qd
  case hk => exact quietB (bhalfSq M) (by norm_num)
  case e1 =>
    rw [hg]
    exact qr
  case e2 =>
    rw [hg, zm M (bhalfSq M).1]
    exact ql
  case e3 =>
    rw [hg, zm M (bhalfSq M).1]
    change Monitor.small ((M.mul_rn float64Zero float64One).val * (UPWARD M).val) _ = false
    rw [mz M bO.1]
    exact ql
  case d1 => exact qr
  case d2 =>
    rw [v_ssg]
    exact qr
  case d3 =>
    rw [v_ssg, zm M (bhalfSq M).1]
    exact qd
  case d4 =>
    rw [v_ssg, zm M (bhalfSq M).1]
    change Monitor.small ((M.div_rn float64Zero float64One).val * (UPWARD M).val) _ = false
    rw [dz M bO one_pos]
    exact ql

private lemma v_cbase (M : ArithModel) {s : Float64Val} (S : Btw s (1 / 8) (1 / 2)) :
    exterior_labels.cbase M G E float64Two s (1, 0) = float64Zero := by
  have p : Btw (M.mul_rn float64Two s) (1 / 4) 1 :=
    btw_mul M bT S (fl 1 (-2)) f1 zero_le_two (by norm_num) (by norm_num) (by norm_num)
  change M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn float64Two s) float64Zero) (exterior_labels.invT M G 1))
    float64One = float64Zero
  rw [zm M p.1, mz M (bI M).1]
  exact dz M bO one_pos

private lemma cbase_kept (M : ArithModel) {s : Float64Val} (S : Btw s (1 / 8) (1 / 2)) :
    exterior_labels.CbaseKept M G E float64Two s (1, 0) := by
  have p : Btw (M.mul_rn float64Two s) (1 / 4) 1 :=
    btw_mul M bT S (fl 1 (-2)) f1 zero_le_two (by norm_num) (by norm_num) (by norm_num)
  constructor
  case c1 => exact quietB p (by norm_num)
  case c2 => exact qr
  case inv => exact quietB (bI M) (by norm_num)
  case c3 =>
    change Monitor.small ((M.mul_rn (M.mul_rn float64Two s) float64Zero).val * (exterior_labels.invT M G 1).val)
      _ = false
    rw [zm M p.1]
    exact ql
  case c4 =>
    change Monitor.small ((M.mul_rn (M.mul_rn (M.mul_rn float64Two s) float64Zero)
      (exterior_labels.invT M G 1)).val / float64One.val) _ = false
    rw [zm M p.1, mz M (bI M).1]
    exact qd

private lemma hold_zero (M : ArithModel) (e : Float64Val) {x : Float64Val} (X0 : Btw x 0 4) :
    exterior_labels.HoldKept M e float64Zero float64Zero float64Zero x := by
  have four4 : Btw (four M) 4 4 := btw_rn M f4 f4 le_rfl le_rfl
  have sx : Btw (M.sqrt_rn x) 0 4 := by
    rw [sqrt_rn_finite M X0.1 X0.2.1]
    refine btw_rn M f0 f4 (Real.sqrt_nonneg _) ?_
    rw [Real.sqrt_le_left (by norm_num)]
    exact X0.2.2.trans (by norm_num)
  constructor
  case Ax => exact ql
  case Cs =>
    rw [nz]
    exact ql
  case Csu =>
    rw [nz, mz M sx.1]
    exact ql
  case low1 =>
    refine kept0 M fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, mz M X0.1, nz] at ht
    rcases ht with h | h <;> exact h
  case low2 =>
    refine kept0 M fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, mz M X0.1, nz, mz M sx.1, mz M (bU M).1] at ht
    rcases ht with h | h | h <;> exact h
  case CC => exact ql
  case CCu =>
    rw [mz M bZ.1]
    exact ql
  case fourA => exact qr
  case fourAB => exact qr
  case no_overflow =>
    intro _ _
    rw [zm M four4.1, mz M bZ.1]
    exact isFin_float64Zero

private lemma out_data (M : ArithModel) (q : ℕ) (hq : q ≤ 1) {s2 s2e m2 x : Float64Val}
    (S : Btw s2 (1 / 8) (1 / 2)) (Se : Btw s2e (1 / 8) (1 / 2)) (Mm : Btw m2 (1 / 2) 8)
    (hx : x ∈ exterior_labels.x_of M (exterior_labels.n0 0 q * 2 - 1) (exterior_labels.radius M G E (1, 0))) :
    exterior_labels.OutKept M G E float64Two 2 0 q (1, 0) s2 s2e m2 x := by
  have k : exterior_labels.n0 0 q * 2 - 1 ≤ 1 := by
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals decide
  have X0 := x_data M k (brad M)
  have bx := X0.2 x hx
  have hcb := v_cbase M Se
  have hcE : exterior_labels.cExt M G E float64Two s2e m2 (1, 0) = float64Zero := by
    unfold exterior_labels.cExt
    rw [hcb]
    exact mz M Mm.1
  constructor
  case cbase => exact cbase_kept M Se
  case s2e_range =>
    change InRange ((exterior_labels.sUp M G 1).val ^ 2)
    rw [ev (bS M)]
    exact inR (Or.inr (by norm_num)) (by norm_num)
  case cm2 =>
    rw [hcb]
    exact ql
  case hold =>
    rw [v_oA M S.1, v_oB M, hcE]
    exact hold_zero M _ bx
  case x_kept => exact X0.1
  case x_fin => exact bx.1
  case rad_fin => exact (brad M).1
  case rad1 => exact quietB (m11 M) (by norm_num)
  case rad2 => exact quietB (brad M) (by norm_num)

private lemma npMax_zz : npMax float64Zero float64Zero = float64Zero := by
  unfold npMax
  rw [if_neg, ite_self]
  have f : float64Zero.IsFin := isFin_float64Zero
  rintro (h | h) <;> (rw [h] at f; exact f)

private lemma fold_max (ts : List Float64Val) (h : ∀ t ∈ ts, t = float64Zero) :
    ts.foldl npMax float64Zero = float64Zero := by
  induction ts with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a List.mem_cons_self, npMax_zz]
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

private lemma zero_data (M : ArithModel) {t2 s2 : ℕ × ℕ → Float64Val} {m2c m2n r2 : Float64Val}
    (T2 : (t2 (1, 0)).IsFin) (S : Btw (s2 (1, 0)) (1 / 8) (1 / 2)) (Mc : m2c.IsFin) (R2 : Btw r2 1 2) :
    exterior_labels.ZeroKept M G E 0 float64Two t2 s2 m2c m2n r2 := by
  have hbz : ∀ l, ∀ Z ∈ exterior_labels.marked M G, exterior_labels.bz M G E float64Two t2 l Z = float64Zero := by
    intro l Z hZ
    obtain rfl := marked_eq M hZ
    unfold exterior_labels.bz
    rw [v_oB, nz, npMax_zz]
    exact mz M T2
  have hcT : ∀ Z ∈ exterior_labels.marked M G, exterior_labels.cT M G E float64Two s2 Z = float64Zero := by
    intro Z hZ
    obtain rfl := marked_eq M hZ
    unfold exterior_labels.cT
    rw [v_cbase M S]
    exact mz M bO.1
  have fb : (exterior_labels.diagonal M G 0 (exterior_labels.bz M G E float64Two t2)).foldl npMax float64Zero
      = float64Zero := by
    refine fold_max _ fun t ht => ?_
    unfold exterior_labels.diagonal at ht
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at ht
    obtain ⟨l, _, Z, hZ, rfl⟩ := ht
    exact hbz l Z hZ
  have fc : ((exterior_labels.marked M G).toList.map (exterior_labels.cT M G E float64Two s2)).foldl npMax
      float64Zero = float64Zero := by
    refine fold_max _ fun t ht => ?_
    simp only [List.mem_map, Finset.mem_toList] at ht
    obtain ⟨Z, hZ, rfl⟩ := ht
    exact hcT Z hZ
  have hb0 : exterior_labels.b_0 M G E 0 float64Two t2 = float64Zero := by
    unfold exterior_labels.b_0
    rw [fb]
    exact mz M (bU M).1
  have hc0 : exterior_labels.c_0 M G E float64Two s2 m2c = float64Zero := by
    unfold exterior_labels.c_0
    rw [fc]
    exact mz M Mc
  constructor
  case t_range =>
    intro Z hZ
    obtain rfl := marked_eq M hZ
    change InRange (float64One.val ^ 2)
    rw [val_float64One]
    exact inR (Or.inr (by norm_num)) (by norm_num)
  case bz_fin =>
    intro l _ Z hZ
    rw [hbz l Z hZ]
    exact isFin_float64Zero
  case bz_q =>
    intro l _ Z hZ
    obtain rfl := marked_eq M hZ
    rw [v_oB, nz, npMax_zz]
    exact ql
  case cbase =>
    intro Z hZ
    obtain rfl := marked_eq M hZ
    exact cbase_kept M S
  case s2_range =>
    intro Z hZ
    obtain rfl := marked_eq M hZ
    change InRange ((exterior_labels.sUp M G 1).val ^ 2)
    rw [ev (bS M)]
    exact inR (Or.inr (by norm_num)) (by norm_num)
  case cT_fin =>
    intro Z hZ
    rw [hcT Z hZ]
    exact isFin_float64Zero
  case cT_q =>
    intro Z hZ
    obtain rfl := marked_eq M hZ
    rw [v_cbase M S]
    exact ql
  case b0_q =>
    rw [fb]
    exact ql
  case c0_q =>
    rw [fc]
    exact ql
  case half_q =>
    rw [hb0]
    exact qd
  case root_q =>
    rw [hc0]
    exact qd
  case need_q =>
    rw [hb0, hc0, dz M bT two_pos, dz M R2 one_pos, add_rn_zero_zero]
    exact ql

private lemma test90 (M : ArithModel) : ∃ s35 ∈ Lib.rel True (2 * u) (Real.sqrt (7 / 2)),
    (M.mul_rn s35 (UPWARD M)).le (exterior_labels.kappa7 M float64Two) := by
  have u0 := u_nonneg
  have hU := bU M
  obtain ⟨s, hs⟩ := Lib.exists_rel (ok := True) (y := Real.sqrt (7 / 2)) (show u ≤ 2 * u by linarith)
  have l : 1 ≤ Real.sqrt (7 / 2) := Real.one_le_sqrt.2 (by norm_num)
  have r : Real.sqrt (7 / 2) ≤ 19 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e1 : (0 : ℝ) ≤ 1 - 2 * u := by unfold u; norm_num
  have e2 : (1 + 2 * u) * (19 / 10) ≤ 2 := by unfold u; norm_num
  have S : Btw s 0 2 := by
    have h := rel_spec hs trivial (inR (Or.inr (le_trans (by norm_num) l)) (r.trans (by norm_num)))
      (Real.sqrt_nonneg _)
    refine ⟨h.1, le_trans (mul_nonneg e1 (Real.sqrt_nonneg _)) h.2.1, h.2.2.trans ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_left r (by linarith)) e2
  have a : Btw (M.mul_rn s (UPWARD M)) 0 4 :=
    btw_mul M S hU f0 f4 le_rfl zero_le_one (by norm_num) (by norm_num)
  have b := k7 M
  have v : (M.mul_rn s (UPWARD M)).val ≤ (exterior_labels.kappa7 M float64Two).val := by
    have b' : (M.mul_rn float64Two (UPWARD M)).IsFin := b.1
    unfold exterior_labels.kappa7
    rw [mul_rn_val M a.1, mul_rn_val M b', val_float64Two]
    exact rn_mono M (mul_le_mul_of_nonneg_right S.2.2 (zero_le_one.trans hU.2.1))
  refine ⟨s, hs, ?_⟩
  obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin a.1
  obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin b.1
  rw [ex, ey] at v ⊢
  exact v

end Example

open Example in
/-- **The hypotheses of `exterior_labels.contract` can hold together**: for the data of `Example` the function has a
result, there are points in the cell and outside the square, and the contract applies. -/
theorem exterior_labels.hypotheses_hold (M : ArithModel) :
    ∃ o ∈ exterior_labels M Example.G Example.E Example.T Example.K 2 0 0 0 float64Two float64Two,
      (∃ p, exterior_labels.InCell Example.X Example.K p) ∧ (∃ p, exterior_labels.Beyond Example.X Example.G p) ∧
      ∀ rho z : ℝ, 0 < rho → 0 ≤ z → ∃ Z, exterior_labels.InZ Example.G Z rho z := by
  obtain ⟨o, ho⟩ := exterior_labels.exists_result M G E T K 2 0 0 0 float64Two float64Two (test90 M)
  have pass : ∀ side, o.first side 0 1 := by
    intro side
    have ho' := ho
    obtain ⟨_, _, _, _, first, hfirst,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := ho'
    change o = _ at e
    rw [e]
    exact (first_data M side).2 _ (hfirst (side, 0, 1))
  have zero : float64Zero.val = 0 := val_float64Zero
  have one : float64One.val = 1 := val_float64One
  have two : float64Two.val = 2 := val_float64Two
  refine ⟨o, ho, ⟨(1 / 2, 1 / 2), ?_⟩, ⟨(3, 0), ?_⟩, ?_⟩
  · constructor
    case rho_pos => change (0 : ℝ) < 1 / 2; norm_num
    case z_nonneg => change (0 : ℝ) ≤ 1 / 2; norm_num
    case r1 => change float64Zero.val ≤ 1 / 2; rw [zero]; norm_num
    case r2 => change 1 / 2 ≤ float64One.val; rw [one]; norm_num
    case z1 => change float64Zero.val ≤ 1 / 2; rw [zero]; norm_num
    case z2 => change 1 / 2 ≤ float64One.val; rw [one]; norm_num
  · constructor
    case rho_pos => change (0 : ℝ) < 3; norm_num
    case z_nonneg => change (0 : ℝ) ≤ 0; exact le_rfl
    case far =>
      left
      change float64Two.val ≤ 3
      rw [two]; norm_num
  · refine (exterior_labels.contract M (G := G) (E := E) (T := T) (K := K) (m := 2) (L := 0) (lb := 0) (Jmax := 0)
      (kappa := float64Two) (sq := float64Two) X (cform := 0) ?data (mesh M) le_rfl ?memory le_rfl ?c_ge ?w00 ?cex0
      isFin_float64One ?sq0 ?sq2 ?enc0 ?suprema ?table ?tail ?field ?pot ?first_kept (corners_kept M) ?coef_kept
      ?out_kept ?zero_kept ho ?pair_kept).1
    case data =>
      constructor
      case r1_fin => exact isFin_float64Zero
      case r2_fin => exact isFin_float64One
      case z1_fin => exact isFin_float64Zero
      case z2_fin => exact isFin_float64One
      case r2_pos => change 0 < float64One.val; rw [one]; norm_num
      case ell_pos => change 0 < float64One.val; rw [one]; norm_num
      case g0_nonneg => exact zero.ge
      case gp_nonneg => exact zero.ge
      case gD_nonneg => exact zero.ge
      case charges_nonneg => exact fun _ => ⟨zero.ge, zero.ge⟩
      case last_pays =>
        intro l hl
        obtain rfl : l = 0 := by omega
        left
        decide
      case J_le => exact le_rfl
    case memory => norm_num
    case c_ge => exact zero.ge
    case w00 => exact zero.ge
    case cex0 => change 0 < float64One.val; rw [one]; norm_num
    case sq0 => rw [two]; norm_num
    case sq2 => rw [two]; norm_num
    case enc0 => exact fun _ _ _ => ⟨zero.ge, zero.ge, zero.ge, zero.ge⟩
    case suprema =>
      intro p _
      exact ⟨zero.ge, le_rfl, zero.ge, le_rfl, zero.ge⟩
    case table =>
      intro p _ l _ q _
      rw [row0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · norm_num [zero, exterior_labels.Exact.h, X, E]
      · norm_num [zero, exterior_labels.Exact.e, X, E]
      · norm_num [zero, exterior_labels.Exact.as, exterior_labels.Exact.aw, X, E]
      · norm_num [zero, exterior_labels.Exact.vB, exterior_labels.Exact.B, X, E]
    case tail =>
      intro Z p _ _ _ l _ q _
      refine ⟨?_, le_rfl⟩
      constructor <;> simp [E, X, zero]
    case field =>
      intro Z p _ _ _
      simp [E, X, zero]
    case pot =>
      intro Z p _ hb
      have rho : 0 < p.1 := hb.rho_pos
      constructor
      case gp_nonneg => exact le_rfl
      case g0_nonneg => exact le_rfl
      case P_gp_nonneg => exact zero.ge
      case P_g0_nonneg => exact zero.ge
      case gp_le => simp [E, X, zero]
      case g0_le => simp [E, X, zero]
      case scaled =>
        intro _
        simp [E, zero]
      case Q_le =>
        change p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ float64One.val
        rw [one]
        have h : p.1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
        exact div_le_one_of_le₀ h (Real.sqrt_nonneg _)
    case first_kept =>
      intro side l hl n n1 n2
      obtain rfl : l = 0 := by omega
      change n ≤ 1 at n2
      obtain rfl : n = 1 := by omega
      exact (first_data M side).1
    case coef_kept =>
      intro l _ q _ Z hZ s2 hs
      obtain rfl := marked_eq M hZ
      exact coef M (bS2 M hs) l q
    case out_kept =>
      intro l hl q hq _ Z hZ s2 hs s2e hse m2 hm x hx
      obtain rfl := marked_eq M hZ
      obtain rfl : l = 0 := by omega
      exact out_data M q hq (bS2 M hs) (bS2 M hse) (bm2 M hm) hx
    case zero_kept =>
      intro t2 s2 ht hs m2c hm2c m2n _ r2 hr2
      have T2 : (t2 (1, 0)).IsFin := by
        have h := ht (1, 0)
        change t2 (1, 0) ∈ Lib.rel float64One.IsFin npErr (float64One.val ^ 2) at h
        rw [one, one_pow] at h
        exact (relB (lo := 0) (hi := 2) h isFin_float64One (by norm_num) (by norm_num) (by unfold npErr; norm_num)
          (by unfold npErr; norm_num)).1
      have R2 : Btw r2 1 2 := by
        have l : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have r : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have e1 : (5 : ℝ) / 7 ≤ 1 - 2 * u := by unfold u; norm_num
        have e2 : 1 + 2 * u ≤ 4 / 3 := by unfold u; norm_num
        refine relB hr2 trivial (le_trans (by norm_num) l) (r.trans (by norm_num)) ?_ ?_
        · exact le_trans (by norm_num) (mul_le_mul e1 l (by norm_num) (le_trans (by norm_num) e1))
        · exact (mul_le_mul e2 r (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
      exact zero_data M T2 (bS2 M (hs (1, 0))) (bm2 M hm2c).1 R2
    case pair_kept =>
      intro side l hl n n1 n2 _ nofirst Z _ _ _
      obtain rfl : l = 0 := by omega
      change n ≤ 1 at n2
      obtain rfl : n = 1 := by omega
      exact absurd (pass side) nofirst

end exterior.labels

#print axioms exterior.labels.exterior_labels.hypotheses_hold
