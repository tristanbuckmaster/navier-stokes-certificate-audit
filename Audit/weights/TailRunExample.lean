import Audit.weights.TailEnclosuresFull
import Audit.weights.TailExamplesBase

/-!
# `weights/tail.py`: a run of `tail_enclosures` that passes

`tail_enclosures.Contract` assumes that the entry of the class `L+1` of the same cell passes. Here is one data set for
which all its assumptions hold together: a cell with one harmonic and zero potentials, `c0 = 1/2`, `cw = 1`. The run
of the class `L+1` and the run of a class below have results.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)
open scoped Classical

namespace weights.tail

open private two four half areaF velF gradF scaledF sEps sUp2 a1E a2E a3E b1E b2E th2E th1E innerE c1E c2s c2E c3E
  c4E d1E d2E f1E f2E f3s f3E f4E f5E f6E thetaE AE TAE AAE TAAE BE TBE zeroE one15 c11_near c14_near
  from Audit.weights.tail
open private small_le mul_fin from Audit.weights.TailEnclosuresFull

namespace RunEx

open tail_tests.Ex (In)

variable {M : ArithModel}

/-! ### Zeros in an expression tree -/

lemma zleaf : In M (.f float64Zero) 0 0 := tail_tests.Ex.leaf trivial val_float64Zero

lemma oleaf : In M (.f float64One) 1 1 := tail_tests.Ex.leaf trivial val_float64One

lemma zero_of {e : FE} (h : In M e 0 0) : (e.ev M).val = 0 := le_antisymm h.2.2.2 h.2.2.1

lemma eq_zero {x : Float64Val} (f : x.IsFin) (v : x.val = 0) : x = float64Zero := by
  cases x with
  | finite y hy =>
    change y = 0 at v
    subst v
    rfl
  | posInf => exact f.elim
  | negInf => exact f.elim
  | nan => exact f.elim

lemma eq_one {x : Float64Val} (f : x.IsFin) (v : x.val = 1) : x = float64One := by
  cases x with
  | finite y hy =>
    change y = 1 at v
    subst v
    rfl
  | posInf => exact f.elim
  | negInf => exact f.elim
  | nan => exact f.elim

lemma zadd {a b : FE} (ha : In M a 0 0) (hb : In M b 0 0) : In M (.add a b) 0 0 :=
  tail_tests.Ex.add ha hb 0 0 isFloat64_zero isFloat64_zero (by norm_num) (by norm_num)

lemma zsub {a b : FE} (ha : In M a 0 0) (hb : In M b 0 0) : In M (.sub a b) 0 0 :=
  tail_tests.Ex.sub ha hb 0 0 isFloat64_zero isFloat64_zero (by norm_num) (by norm_num)

private lemma zprod {a b : FE} (ha : a.Kept M ∧ (a.ev M).IsFin) (hb : b.Kept M ∧ (b.ev M).IsFin)
    (p : (a.ev M).val * (b.ev M).val = 0) : In M (.mul a b) 0 0 := by
  have e : (FE.mul a b).ev M = roundRNVal M.rn M.rn_mem ((a.ev M).val * (b.ev M).val) := mul_rn_finite M ha.2 hb.2
  have r := tail_tests.Ex.of_round M isFloat64_zero isFloat64_zero (x := (a.ev M).val * (b.ev M).val) p.ge p.le
  rw [← e] at r
  exact ⟨⟨ha.1, hb.1, tail_tests.Ex.zero_small p⟩, r⟩

lemma zmul {a b : FE} {l h : ℝ} (ha : In M a 0 0) (hb : In M b l h) : In M (.mul a b) 0 0 :=
  zprod ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ (by rw [zero_of ha, zero_mul])

lemma mulz {a b : FE} {l h : ℝ} (ha : In M a l h) (hb : In M b 0 0) : In M (.mul a b) 0 0 :=
  zprod ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ (by rw [zero_of hb, mul_zero])

lemma zdiv {a b : FE} {l h : ℝ} (ha : In M a 0 0) (hb : In M b l h) (l0 : 0 < l) : In M (.div a b) 0 0 := by
  have y0 : (b.ev M).val ≠ 0 := (lt_of_lt_of_le l0 hb.2.2.1).ne'
  have p : (a.ev M).val / (b.ev M).val = 0 := by rw [zero_of ha, zero_div]
  have e : (FE.div a b).ev M = roundRNVal M.rn M.rn_mem ((a.ev M).val / (b.ev M).val) :=
    div_rn_finite M ha.2.1 hb.2.1 y0
  have r := tail_tests.Ex.of_round M isFloat64_zero isFloat64_zero (x := (a.ev M).val / (b.ev M).val) p.ge p.le
  rw [← e] at r
  exact ⟨⟨ha.1, hb.1, tail_tests.Ex.zero_small p⟩, r⟩

/-- A number plus a zero. -/
lemma addz {a b : FE} {v : ℝ} (ha : In M a v v) (hb : In M b 0 0) (fv : IsFloat64 v) : In M (.add a b) v v :=
  tail_tests.Ex.add ha hb v v fv fv (by rw [add_zero]) (by rw [add_zero])

/-- A zero plus a number. -/
lemma zaddv {a b : FE} {v : ℝ} (ha : In M a 0 0) (hb : In M b v v) (fv : IsFloat64 v) : In M (.add a b) v v :=
  tail_tests.Ex.add ha hb v v fv fv (by rw [zero_add]) (by rw [zero_add])

lemma s_one : In M (.mul (.f float64One) (.f float64One)) 1 1 :=
  tail_tests.Ex.mul oleaf oleaf 1 1 isFloat64_one isFloat64_one zero_le_one zero_le_one (by norm_num) (by norm_num)
    (Or.inl (by norm_num))

/-! ### The held numbers of the cell -/

/-- The held numbers: `s = 1`, the first ring, all potentials and sums 0, the constants 1. -/
noncomputable def zh (L0v Sq A : Float64Val) (b : Bool) : Held where
  s_up := float64One
  s_lo := float64One
  t_up := float64Zero
  inv := float64Zero
  L0 := L0v
  L0sq := Sq
  eps_up := float64Zero
  eps_lo := float64Zero
  mu_up := float64Zero
  mu_lo := float64Zero
  gradE := float64Zero
  gradM := float64Zero
  eps_on := float64Zero
  mu_on := float64Zero
  th1 := float64One
  rho := float64One
  ell := float64One
  DD := float64One
  th2 := float64One
  t0 := float64One
  t1 := float64One
  t2 := float64One
  t3 := float64One
  t4 := float64One
  eta := float64One
  c_mu := float64One
  omega_sup := float64Zero
  g := float64Zero
  P := float64Zero
  cubeP := float64One
  cubeB := float64One
  frame := float64Zero
  a_up := A
  OmegaN := float64Zero
  Wf := float64Zero
  gWf := float64Zero
  oWf := float64Zero
  gGf := float64Zero
  Wb := float64Zero
  gWb := float64Zero
  oWb := float64Zero
  gGb := float64Zero
  gAll := float64Zero
  flagF := float64Zero
  flagB := float64Zero
  lam := float64Zero
  first := true
  member := b

/-- All sums of the rows are 0. -/
lemma terms {L0v Sq A : Float64Val} (b : Bool) (hL : In M (.f L0v) 32 32) (hS : In M (.f Sq) 1024 1024)
    (hA : A.IsFin) :
    In M (thetaE (zh L0v Sq A b)) 0 0 ∧ In M (AE M (zh L0v Sq A b)) 0 0 ∧ In M (TAE M (zh L0v Sq A b)) 0 0 ∧
    In M (AAE (zh L0v Sq A b)) 0 0 ∧ In M (TAAE (zh L0v Sq A b)) 0 0 ∧ In M (BE M (zh L0v Sq A b)) 0 0 ∧
    In M (TBE M (zh L0v Sq A b)) 0 0 ∧ In M (zeroE (zh L0v Sq A b)) 0 0 := by
  have zz : In M (.f float64Zero) 0 0 := zleaf
  have oo : In M (.f float64One) 1 1 := oleaf
  set h := zh L0v Sq A b with hh
  have ss : In M (sUp2 h) 1 1 := s_one
  have se : In M (sEps h) 0 0 := mulz oo zz
  have ar : In M (areaF h float64Zero) 0 0 := zdiv (mulz ss zz) hL (by norm_num)
  have ve : In M (velF h float64Zero) 0 0 := zmul (zmul zz oo) zz
  have gr : ∀ c x : Float64Val, In M (gradF h c x) 0 0 := fun _ _ => zz
  have sc : ∀ x : Float64Val, In M (scaledF h x) 0 0 := fun _ => zdiv (zmul zz hS) s_one (by norm_num)
  have tw : In M (.mul two (.f float64One)) 2 2 :=
    tail_tests.Ex.mul (M := M) (tail_tests.Ex.leaf (x := float64Two) trivial val_float64Two) oo 2 2 tail_tests.Ex.f2
      tail_tests.Ex.f2 (by norm_num) zero_le_one (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have l4 := tail_tests.PW.lit_exact M tail_tests.PW.four_float
  have fo : In M (.mul (four M) (.f float64One)) 4 4 :=
    tail_tests.Ex.mul (tail_tests.Ex.leaf l4.1 l4.2) oo 4 4 tail_tests.Ex.f4 tail_tests.Ex.f4 (by norm_num)
      zero_le_one (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have l2 := tail_tests.PW.lit_exact M tail_tests.PW.half_float
  have hf : In M (half M) (1 / 2) (1 / 2) := tail_tests.Ex.leaf l2.1 l2.2
  have a1 : In M (a1E h) 0 0 := zdiv (zmul se ar) tw (by norm_num)
  have a2 : In M (a2E h) 0 0 := zdiv (zmul se ar) tw (by norm_num)
  have a3 : In M (a3E h) 0 0 := zdiv (zmul (mulz ss zz) ve) tw (by norm_num)
  have b1 : In M (b1E h) 0 0 := zdiv (zmul (zmul se (sc _)) zz) tw (by norm_num)
  have b2 : In M (b2E h) 0 0 := zdiv (zmul (mulz ss zz) zz) tw (by norm_num)
  have th2 : In M (th2E h) 0 0 := zdiv (zmul (zmul (mulz oo zz) zz) zz) oo one_pos
  have th1 : In M (th1E h) 0 0 := mulz oo zz
  have aa : In M (.f A) A.val A.val := tail_tests.Ex.leaf hA rfl
  have fA : IsFloat64 A.val := isFloat64_val hA
  have h12 : In M (.add (.f float64One) (.f float64One)) 2 2 :=
    tail_tests.Ex.add oo oo 2 2 tail_tests.Ex.f2 tail_tests.Ex.f2 (by norm_num) (by norm_num)
  have k1 : In M (.mul (half M) (.add (.f float64One) (.f float64One))) 1 1 :=
    tail_tests.Ex.mul hf h12 1 1 isFloat64_one isFloat64_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num))
  have k2 : In M (.mul (half M) (.f float64One)) (1 / 2) (1 / 2) :=
    tail_tests.Ex.mul hf oo (1 / 2) (1 / 2) tail_tests.Ex.f12 tail_tests.Ex.f12 (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have inn : In M (innerE M h) 0 0 :=
    zmul se (addz (addz (addz (addz aa (mulz k1 ar) fA) (mulz k2 ar) fA) (mulz (mulz k2 (gr _ _)) zz) fA)
      (mulz k2 ar) fA)
  have c1 : In M (c1E h) 0 0 := mulz (mulz oo zz) zz
  have cs : In M (c2s h) 0 0 := zadd (mulz zz zz) (zdiv (mulz ss zz) hL (by norm_num))
  have c2 : In M (c2E M h) 0 0 := zdiv (zmul cs cs) fo (by norm_num)
  have c3 : In M (c3E M h) 0 0 := zdiv (zmul (zmul (zmul (zmul se se) oo) oo) ve) fo (by norm_num)
  have c4 : In M (c4E M h) 0 0 := zmul (zmul (mulz hf zz) oo) (gr _ _)
  have d1 : In M (d1E h) 0 0 := zdiv (zmul se ar) tw (by norm_num)
  have d2 : In M (d2E h) 0 0 := mulz oo zz
  have f1 : In M (f1E h) 0 0 := zdiv (zmul (zmul se oo) (sc _)) tw (by norm_num)
  have om : In M (.sub (.f float64One) (.f float64One)) 0 0 :=
    tail_tests.Ex.sub oo oo 0 0 isFloat64_zero isFloat64_zero (by norm_num) (by norm_num)
  have f2 : In M (f2E h) 0 0 := mulz (mulz (zmul om hS) zz) zz
  have fs : In M (f3s h) 0 0 := zadd (mulz (mulz hL zz) zz) (mulz ss zz)
  have f3 : In M (f3E M h) 0 0 := zdiv (zmul fs fs) fo (by norm_num)
  have f4 : In M (f4E M h) 0 0 := zmul (mulz hS zz) (addz aa (mulz k2 ve) fA)
  have f512 : IsFloat64 (512 : ℝ) := by simpa using tail_tests.Ex.fn 512
  have k3 : In M (.mul (.mul (.mul (half M) (.f float64One)) (.f Sq)) (sUp2 h)) 512 512 :=
    tail_tests.Ex.mul (tail_tests.Ex.mul k2 hS 512 512 f512 f512 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num))) ss 512 512 f512 f512 (by norm_num) zero_le_one (by norm_num)
      (by norm_num) (Or.inl (by norm_num))
  have f5 : In M (f5E M h) 0 0 := mulz k3 (mulz zz zz)
  have f6 : In M (f6E h) 0 0 := zdiv (mulz ss (mulz zz zz)) tw (by norm_num)
  have t0 : In M (.add (.f float64Zero) (th2E h)) 0 0 := zadd zz th2
  have ze : In M (zeroE h) 0 0 := zmul zz ar
  have x1 : In M (.sub (.f float64Zero) (a1E h)) 0 0 := zsub zz a1
  have y1 : In M (.add (.f float64Zero) (a1E h)) 0 0 := zadd zz a1
  have x2 : In M (.sub (.sub (.f float64Zero) (a2E h)) (a3E h)) 0 0 := zsub (zsub zz a2) a3
  have y2 : In M (.add (.add (.f float64Zero) (a2E h)) (a3E h)) 0 0 := zadd (zadd zz a2) a3
  have x3 : In M (.sub (.sub (.f float64Zero) (b1E h)) (b2E h)) 0 0 := zsub (zsub zz b1) b2
  have y3 : In M (.add (.add (.f float64Zero) (b1E h)) (b2E h)) 0 0 := zadd (zadd zz b1) b2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ze⟩
  · cases b
    · exact t0
    · exact zadd t0 th1
  · cases b
    · exact x1
    · exact zsub (zsub (zsub (zsub (zadd x1 c1) c2) c3) inn) c4
  · cases b
    · exact y1
    · exact zadd (zadd (zadd (zadd (zadd y1 c1) c2) c3) inn) c4
  · cases b
    · exact x2
    · exact zsub (zsub x2 d1) d2
  · cases b
    · exact y2
    · exact zadd (zadd y2 d1) d2
  · cases b
    · exact x3
    · exact zsub (zsub (zsub (zsub (zadd (zsub x3 f1) f2) f3) f4) f5) f6
  · cases b
    · exact y3
    · exact zadd (zadd (zadd (zadd (zadd (zadd y3 f1) f2) f3) f4) f5) f6

/-! ### The rows and the quotients -/

private lemma c11_in : In M (.f (c11 M)) ((2 : ℝ) ^ (-40 : ℤ)) 1 := by
  have c := c11_near M
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  refine ⟨trivial, c.1, le_trans ?_ c.2.1, le_trans c.2.2 ?_⟩
  · exact le_trans (show (2 : ℝ) ^ (-40 : ℤ) ≤ (1 - 1 / 1000000) * (1 / 10 ^ 11) by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  · exact le_trans (mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (by norm_num)) (by norm_num)

private lemma c14_in : In M (.f (c14 M)) ((2 : ℝ) ^ (-60 : ℤ)) 1 := by
  have c := c14_near M
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  refine ⟨trivial, c.1, le_trans ?_ c.2.1, le_trans c.2.2 ?_⟩
  · exact le_trans (show (2 : ℝ) ^ (-60 : ℤ) ≤ (1 - 1 / 1000000) * (1 / 10 ^ 14) by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  · exact le_trans (mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (by norm_num)) (by norm_num)

private lemma f1024 : IsFloat64 (1024 : ℝ) := by simpa using tail_tests.Ex.fn 1024

/-- `c11 (|X| + f)` for `X = 0` and `1 ≤ f ≤ 1024`. -/
private lemma small_part {X : FE} {f : Float64Val} {v : ℝ} (hX : In M X 0 0) (hf : In M (.f f) v v) (v1 : 1 ≤ v)
    (v2 : v ≤ 1024) : In M (.mul (.f (c11 M)) (.add (.abs X) (.f f))) ((2 : ℝ) ^ (-40 : ℤ)) 1024 := by
  have fv : IsFloat64 v := by
    have h := isFloat64_val (x := f) hf.2.1
    rwa [show f.val = v from le_antisymm hf.2.2.2 hf.2.2.1] at h
  have F := zaddv (tail_tests.Ex.abs hX le_rfl) hf fv
  have p : (0 : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) := zpow_nonneg zero_le_two _
  refine tail_tests.Ex.mul c11_in F _ _ (tail_tests.Ex.fz (-40)) f1024 p (le_trans zero_le_one v1)
    (le_mul_of_one_le_right p v1) (by rw [one_mul]; exact v2) (Or.inl ?_)
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

private lemma row_ok {X Z : FE} {f : Float64Val} {v : ℝ} (hX : In M X 0 0) (hZ : In M Z 0 0) (hf : In M (.f f) v v)
    (v1 : 1 ≤ v) (v2 : v ≤ 1024) :
    In M (.add (.sub X (.mul (.f (c11 M)) (.add (.abs X) (.f f)))) Z) (-1024) 0 := by
  have m := small_part hX hf v1 v2
  have n : IsFloat64 (-1024 : ℝ) := isFloat64_neg f1024
  have p : (0 : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) := zpow_nonneg zero_le_two _
  have s : In M (.sub X (.mul (.f (c11 M)) (.add (.abs X) (.f f)))) (-1024) 0 :=
    tail_tests.Ex.sub hX m (-1024) 0 n isFloat64_zero (by norm_num) (by rw [zero_sub]; exact neg_nonpos.2 p)
  exact tail_tests.Ex.add s hZ (-1024) 0 n isFloat64_zero (by norm_num) (by norm_num)

private lemma quot_ok {X T Z : FE} {f : Float64Val} {v : ℝ} (hX : In M X 0 0) (hT : In M T 0 0) (hZ : In M Z 0 0)
    (hf : In M (.f f) v v) (v1 : 1 ≤ v) (v2 : v ≤ 1024) :
    In M (.div (.mul (.f (c14 M)) (.add T Z)) (.mul (.f (c11 M)) (.add (.abs (.add X Z)) (.f f)))) 0 0 :=
  zdiv (mulz c14_in (zadd hT hZ)) (small_part (zadd hX hZ) hf v1 v2) (zpow_pos two_pos _)

/-! ### The data -/

/-- One harmonic with zero sums, the mesh points 0, `L0 = 32`, all potentials 0, `c0 = 1/2`, `cw = 1`. `b` is
`member`. -/
noncomputable def runCell (M : ArithModel) (b : Bool) : Cell 1 where
  t_lo := float64Zero
  t_up := float64Zero
  L0 := lit M ((2 : ℝ) ^ (5 : ℤ))
  c_mu := float64One
  th2 := float64One
  t0 := float64One
  t1 := float64One
  t2 := float64One
  t3 := float64One
  t4 := float64One
  eta := float64One
  th1 := float64One
  rho := float64One
  ell := float64One
  DD := float64One
  eps := (float64Zero, float64Zero)
  mu := (float64Zero, float64Zero)
  G := float64Zero
  G' := float64Zero
  eps_on := float64Zero
  mu_on := float64Zero
  lam := float64Zero
  omega_sup := float64Zero
  P := float64Zero
  g := float64Zero
  V := float64Zero
  XW := fun _ => float64Zero
  Xg := fun _ => float64Zero
  Xo := fun _ => float64Zero
  XG := fun _ => float64Zero
  conj := fun _ => float64One
  fwd := fun _ => float64Zero
  bwd := fun _ => float64Zero
  member := b
  N := float64Zero
  a_lo := float64One
  a_hi := float64One
  a_pot := float64One
  mF := float64One
  c0 := lit M (1 / 2)
  cw := float64One
  thp := (float64Zero, float64Zero)
  vpp := (float64Zero, float64Zero)
  thN := float64Zero
  vpN := float64Zero

noncomputable def runExtra : Extra := ⟨0, [], float64One, float64Zero, float64Zero⟩

private lemma zv : (float64Zero : Float64Val).val = 0 := val_float64Zero

private lemma L0_val (M : ArithModel) :
    (lit M ((2 : ℝ) ^ (5 : ℤ))).IsFin ∧ (lit M ((2 : ℝ) ^ (5 : ℤ))).val = 32 := by
  have h := tail_tests.PW.lit_exact M (tail_tests.Ex.fz 5)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

private lemma sOf_zero (M : ArithModel) : sOf M float64Zero = float64One := by
  have e : sOf M float64Zero = roundRNVal M.rn M.rn_mem ((float64One : Float64Val).val - (float64Zero : Float64Val).val) :=
    sub_rn_finite M trivial trivial
  have r := tail_tests.Ex.of_round M isFloat64_one isFloat64_one
    (x := (float64One : Float64Val).val - (float64Zero : Float64Val).val)
    (by rw [val_float64One, zv, sub_zero]) (by rw [val_float64One, zv, sub_zero])
  rw [← e] at r
  exact eq_one r.1 (le_antisymm r.2.2 r.2.1)

private lemma mul_zero_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (p : a.val * b.val = 0) : M.mul_rn a b = float64Zero := by
  have r := tail_tests.Ex.of_round M isFloat64_zero isFloat64_zero (x := a.val * b.val) p.ge p.le
  rw [← mul_rn_finite M ha hb] at r
  exact eq_zero r.1 (le_antisymm r.2.2 r.2.1)

private lemma add_zz (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  have p : (float64Zero : Float64Val).val + (float64Zero : Float64Val).val = 0 := by rw [zv, add_zero]
  have r := tail_tests.Ex.of_round M isFloat64_zero isFloat64_zero
    (x := (float64Zero : Float64Val).val + (float64Zero : Float64Val).val) p.ge p.le
  rw [← add_rn_finite M (a := float64Zero) (b := float64Zero) trivial trivial] at r
  exact eq_zero r.1 (le_antisymm r.2.2 r.2.1)

private lemma sub_zz (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  have p : (float64Zero : Float64Val).val - (float64Zero : Float64Val).val = 0 := by rw [sub_self]
  have r := tail_tests.Ex.of_round M isFloat64_zero isFloat64_zero
    (x := (float64Zero : Float64Val).val - (float64Zero : Float64Val).val) p.ge p.le
  rw [← sub_rn_finite M (a := float64Zero) (b := float64Zero) trivial trivial] at r
  exact eq_zero r.1 (le_antisymm r.2.2 r.2.1)

private lemma tiny_le (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) : |x| ≤ omegaMax := by
  rw [abs_of_nonneg x0]; exact x1.trans one_le_omegaMax

private lemma upper_fin (M : ArithModel) :
    (weights.functions.real_upper M ((float64Zero, float64Zero) : _root_.MidRad .real)).IsFin := by
  have e : weights.functions.real_upper M ((float64Zero, float64Zero) : _root_.MidRad .real)
      = M.add_rn (M.mul_rn (M.add_rn (M.add_rn float64Zero float64Zero) float64Zero)
        (M.add_rn float64One (lit M (1 / 10 ^ 15)))) (lit M (1 / 10 ^ 300)) := rfl
  have L := one15 M
  have t := lit_val M (tiny_le (1 / 10 ^ 300) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)))
  have m : M.mul_rn float64Zero (M.add_rn float64One (lit M (1 / 10 ^ 15))) = float64Zero :=
    mul_zero_fin M trivial L.2.1 (by rw [zv, zero_mul])
  rw [e, add_zz, add_zz, m]
  have ft := isFloat64_val t.1
  have r := tail_tests.Ex.of_round M ft ft (x := (float64Zero : Float64Val).val + (lit M (1 / 10 ^ 300)).val)
    (by rw [zv, zero_add]) (by rw [zv, zero_add])
  rw [← add_rn_finite M (a := float64Zero) trivial t.1] at r
  exact r.1

private lemma lower_zero (M : ArithModel) :
    weights.functions.real_lower M ((float64Zero, float64Zero) : _root_.MidRad .real) = float64Zero := by
  have e : weights.functions.real_lower M ((float64Zero, float64Zero) : _root_.MidRad .real)
      = M.sub_rn (M.sub_rn (M.sub_rn float64Zero float64Zero) float64Zero)
        (M.mul_rn (lit M (1 / 10 ^ 15)) float64Zero.abs) := rfl
  have t := lit_val M (tiny_le (1 / 10 ^ 15) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)))
  have af : (float64Zero : Float64Val).abs.IsFin := isFin_abs_iff.2 trivial
  have m : M.mul_rn (lit M (1 / 10 ^ 15)) float64Zero.abs = float64Zero :=
    mul_zero_fin M t.1 af (by rw [val_abs, zv, abs_zero, mul_zero])
  rw [e, sub_zz, sub_zz, m, sub_zz]

private lemma graded_zero (M : ArithModel) {k : Float64Val} (kf : k.IsFin) :
    float64Zero ∈ graded M (fun _ : Fin 1 => k) (fun _ => float64Zero) := by
  have mg := margin_facts M
  have a : M.mul_rn k float64Zero = float64Zero := mul_zero_fin M kf trivial (by rw [zv, mul_zero])
  have b : M.mul_rn float64Zero (margin M) = float64Zero := mul_zero_fin M trivial mg.1 (by rw [zv, zero_mul])
  refine Prog.mem_bind.2 ⟨M.mul_rn k float64Zero, Prog.mem_any.2 ⟨.prod k float64Zero, ?_, rfl⟩,
    Prog.mem_pure.2 (by rw [a, b])⟩
  simp [leafPairs, List.ofFn_succ]

private lemma step {α β : Type} {p : Prog α} {f : α → Prog β} (a : α) (ha : a ∈ p) (h : ∃ b, b ∈ f a) :
    ∃ b, b ∈ p >>= f :=
  h.imp fun _ hb => Prog.mem_bind.2 ⟨a, ha, hb⟩

/-- The run of `tail_enclosures` on `runCell` has a result, for a member and for another class. -/
lemma run_exists (M : ArithModel) (b : Bool) : ∃ o, o ∈ tail_enclosures M (runCell M b) := by
  have l32 := L0_val M
  have l1024 := tail_tests.PW.lit_exact M (tail_tests.Ex.fz 10)
  have hL : In M (.f (lit M ((2 : ℝ) ^ (5 : ℤ)))) 32 32 := tail_tests.Ex.leaf l32.1 l32.2
  have hS : In M (.f (lit M ((2 : ℝ) ^ (10 : ℤ)))) 1024 1024 :=
    tail_tests.Ex.leaf l1024.1 (l1024.2.trans (by norm_num))
  have mg := margin_facts M
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have m1 : 1 ≤ (margin M).val := le_trans (by linarith) mg.2.1
  have m2 : (margin M).val ≤ 2 := le_trans mg.2.2 (by linarith)
  have fm : IsFloat64 (margin M).val := isFloat64_val mg.1
  -- `a_up`
  have hA : (M.mul_rn float64One (margin M)).IsFin ∧ (M.mul_rn float64One (margin M)).val = (margin M).val := by
    have r := tail_tests.Ex.of_round M fm fm (x := (float64One : Float64Val).val * (margin M).val)
      (by rw [val_float64One, one_mul]) (by rw [val_float64One, one_mul])
    rw [← mul_rn_finite M (a := float64One) trivial mg.1] at r
    exact ⟨r.1, le_antisymm r.2.2 r.2.1⟩
  have s1 := sOf_zero M
  have mzz : M.mul_rn float64Zero float64Zero = float64Zero :=
    mul_zero_fin M trivial trivial (by rw [zv, zero_mul])
  have eUp : M.mul_rn (weights.functions.real_upper M ((float64Zero, float64Zero) : _root_.MidRad .real))
      float64Zero = float64Zero := mul_zero_fin M (upper_fin M) trivial (by rw [zv, mul_zero])
  have eLo : max0 (weights.functions.real_lower M ((float64Zero, float64Zero) : _root_.MidRad .real))
      = float64Zero := by
    rw [lower_zero]; unfold max0; split_ifs <;> rfl
  have eFl : flag (fun _ : Fin 1 => float64Zero) = float64Zero := by
    unfold flag
    rw [if_neg]
    rintro ⟨_, h⟩
    rw [zv] at h
    exact lt_irrefl _ h
  -- the frame
  have oo : M.mul_rn float64One float64One = float64One := by
    have r := tail_tests.Ex.of_round M isFloat64_one isFloat64_one
      (x := (float64One : Float64Val).val * (float64One : Float64Val).val)
      (by rw [val_float64One, one_mul]) (by rw [val_float64One, one_mul])
    rw [← mul_rn_finite M (a := float64One) (b := float64One) trivial trivial] at r
    exact eq_one r.1 (le_antisymm r.2.2 r.2.1)
  have subOne : M.sub_rn float64One float64One = float64Zero := by
    have p : (float64One : Float64Val).val - (float64One : Float64Val).val = 0 := by rw [sub_self]
    have r := tail_tests.Ex.of_round M isFloat64_zero isFloat64_zero
      (x := (float64One : Float64Val).val - (float64One : Float64Val).val) p.ge p.le
    rw [← sub_rn_finite M (a := float64One) (b := float64One) trivial trivial] at r
    exact eq_zero r.1 (le_antisymm r.2.2 r.2.1)
  have eSh : shiftMax M (runCell M b) = float64Zero := by
    change pyMax (M.sub_rn float64One float64One) (M.sub_rn float64One float64One) = float64Zero
    rw [subOne]; unfold pyMax; split_ifs <;> rfl
  have eSL : M.mul_rn (shiftMax M (runCell M b)) (runCell M b).L0 = float64Zero := by
    rw [eSh]; exact mul_zero_fin M trivial l32.1 (by rw [zv, zero_mul])
  have eShift : shift M (runCell M b) = float64Zero := by
    unfold shift
    rw [eSL]
    exact mul_zero_fin M trivial mg.1 (by rw [zv, zero_mul])
  have eF : frameOf M (runCell M b) = float64Zero := by
    unfold frameOf
    rw [eShift]
    exact add_zz M
  have eA : aUp M (runCell M b) = M.mul_rn float64One (margin M) := rfl
  have eO : omega1 M (runCell M b) = M.div_rn float64One (margin M) := by
    change M.div_rn (M.mul_rn float64One float64One) (margin M) = M.div_rn float64One (margin M)
    rw [oo]
  have O1 : (M.div_rn float64One (margin M)).IsFin ∧ 1 / 2 ≤ (M.div_rn float64One (margin M)).val := by
    have m0 : 0 < (margin M).val := lt_of_lt_of_le one_pos m1
    have r := tail_tests.Ex.of_round M tail_tests.Ex.f12 isFloat64_one
      (x := (float64One : Float64Val).val / (margin M).val)
      (by rw [val_float64One]; exact one_div_le_one_div_of_le m0 m2)
      (by rw [val_float64One, div_le_one m0]; exact m1)
    rw [← div_rn_finite M (a := float64One) trivial mg.1 m0.ne'] at r
    exact ⟨r.1, r.2.1⟩
  have eN : omegaN M (runCell M b) = float64Zero := by
    unfold omegaN
    rw [eO]
    exact mul_zero_fin M (a := float64Zero) trivial O1.1 (by rw [zv, zero_mul])
  -- the test of `c`
  have L := one15 M
  set l15 := M.add_rn float64One (lit M (1 / 10 ^ 15)) with hl15
  have l1 : 1 ≤ l15.val := le_trans (by linarith) L.1
  have fl : IsFloat64 l15.val := isFloat64_val L.2.1
  have c0 := tail_tests.PW.lit_exact M tail_tests.PW.half_float
  have ct : (cTest M (runCell M b)).IsFin ∧ 1 / 2 ≤ (cTest M (runCell M b)).val ∧
      (cTest M (runCell M b)).val ≤ l15.val := by
    have r := tail_tests.Ex.of_round M tail_tests.Ex.f12 fl (x := (lit M (1 / 2)).val * l15.val)
      (by rw [c0.2]; linarith) (by rw [c0.2]; linarith)
    rw [← mul_rn_finite M c0.1 L.2.1] at r
    exact r
  have cw : (M.mul_rn float64One l15).IsFin ∧ (M.mul_rn float64One l15).val = l15.val := by
    have r := tail_tests.Ex.of_round M fl fl (x := (float64One : Float64Val).val * l15.val)
      (by rw [val_float64One, one_mul]) (by rw [val_float64One, one_mul])
    rw [← mul_rn_finite M (a := float64One) trivial L.2.1] at r
    exact ⟨r.1, le_antisymm r.2.2 r.2.1⟩
  have cpos : float64Zero.lt (cTest M (runCell M b)) :=
    (tail_tests.PW.lt_fin (a := float64Zero) trivial ct.1).2 (by rw [zv]; linarith [ct.2.1])
  have cle : (cTest M (runCell M b)).le (M.mul_rn (runCell M b).cw l15) :=
    (tail_tests.PW.le_fin ct.1 cw.1).2 (ct.2.2.trans cw.2.ge)
  -- the held numbers
  set Sq := lit M ((2 : ℝ) ^ (10 : ℤ)) with hSq
  set A := M.mul_rn float64One (margin M) with hAd
  set L0v := lit M ((2 : ℝ) ^ (5 : ℤ)) with hL0v
  have hH : heldOf M (runCell M b) Sq float64One float64One float64Zero float64Zero float64Zero float64Zero
      float64Zero float64Zero float64Zero float64Zero float64Zero = zh L0v Sq A b := by
    unfold heldOf zh
    rw [eF, eA, eN]
    simp only [runCell, s1, eUp, eLo, eFl, mzz, zv, eq_self_iff_true, if_true, decide_true] <;> rfl
  obtain ⟨th, ae, tae, aae, taae, be, tbe, ze⟩ := terms (M := M) (L0v := L0v) (Sq := Sq) (A := A) b hL hS hA.1
  have mm : In M (.f (margin M)) (margin M).val (margin M).val := tail_tests.Ex.leaf mg.1 rfl
  have r0 : In M (.add (.mul (thetaE (zh L0v Sq A b)) (.f (margin M))) (zeroE (zh L0v Sq A b))) 0 0 :=
    zadd (zmul th mm) ze
  have r1 := row_ok ae ze oleaf le_rfl (by norm_num)
  have r2 := row_ok aae ze oleaf le_rfl (by norm_num)
  have r3 := row_ok be ze hS (by norm_num) le_rfl
  have q1 := quot_ok ae tae ze oleaf le_rfl (by norm_num)
  have q2 := quot_ok aae taae ze oleaf le_rfl (by norm_num)
  have q3 := quot_ok be tbe ze hS (by norm_num) le_rfl
  have le1 : ∀ e : FE, In M e 0 0 → (e.ev M).le float64One := fun e h =>
    (tail_tests.PW.le_fin h.2.1 (show float64One.IsFin from trivial)).2
      (h.2.2.2.trans (by rw [val_float64One]; exact zero_le_one))
  have big : ∀ x : ℝ, ∀ r : Float64Val, 1 / 2 ≤ r.val → Monitor.small x r = false := fun x r h =>
    tail_tests.Ex.big x (le_trans (le_trans (zpow_le_zpow_right₀ one_le_two
      (show (-1000 : ℤ) ≤ -1 by norm_num)) (by norm_num)) h)
  have d2 : In M (thd2E M (runCell M b) Sq) 0 0 := by
    change In M (.div (.mul (.f float64Zero) (.mul (.f (sOf M float64Zero)) (.f (sOf M float64Zero)))) (.f Sq)) 0 0
    rw [s1]
    exact zdiv (zmul zleaf s_one) hS (by norm_num)
  have Q : Quiet M (runCell M b) (zh L0v Sq A b) := by
    refine { r0 := r0.1, r1 := r1.1, r2 := r2.1, r3 := r3.1, q1 := q1.1, q2 := q2.1, q3 := q3.1,
             up := ?_, om1 := ?_, om2 := ?_, omN := ?_, sh1 := ?_, sh2 := ?_, c := ?_, d2 := d2.1 }
    · refine big _ _ ?_
      rw [eA, hA.2]; linarith
    · change Monitor.small _ (M.mul_rn float64One float64One) = false
      rw [oo]; exact big _ _ (by rw [val_float64One]; norm_num)
    · rw [eO]; exact big _ _ O1.2
    · exact tail_tests.Ex.zero_small (by
        change float64Zero.val * _ = 0
        rw [zv, zero_mul])
    · exact tail_tests.Ex.zero_small (by rw [eSh, zv, zero_mul])
    · exact tail_tests.Ex.zero_small (by rw [eSL, zv, zero_mul])
    · exact big _ _ ct.2.1
  have up := upper_fin M
  have lo : (weights.functions.real_lower M ((float64Zero, float64Zero) : _root_.MidRad .real)).IsFin := by
    rw [lower_zero]; trivial
  have sq : Sq ∈ Lib.rel (runCell M b).L0.IsFin (8 * u) ((runCell M b).L0.val ^ 2) := by
    refine Prog.mem_any.2 fun _ _ _ => ⟨l1024.1, ?_⟩
    change |Sq.val - L0v.val ^ 2| ≤ 8 * u * |L0v.val ^ 2|
    rw [l1024.2, l32.2, show (2 : ℝ) ^ (10 : ℤ) - 32 ^ 2 = 0 by norm_num, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hu0) (abs_nonneg _)
  have cube : float64One ∈ Lib.rel (sOf M (runCell M b).t_lo).IsFin (8 * u)
      ((sOf M (runCell M b).t_lo).val ^ 3) := by
    refine Prog.mem_any.2 fun _ _ _ => ⟨trivial, ?_⟩
    change |float64One.val - (sOf M float64Zero).val ^ 3| ≤ 8 * u * |(sOf M float64Zero).val ^ 3|
    rw [s1, val_float64One, one_pow, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hu0) (abs_nonneg _)
  have gz : float64Zero ∈ graded M (fun _ : Fin 1 => float64Zero) (fun _ => float64Zero) := graded_zero M trivial
  have go : float64Zero ∈ graded M (fun _ : Fin 1 => float64One) (fun _ => float64Zero) := graded_zero M trivial
  unfold tail_enclosures
  refine step Sq sq ?_
  refine step float64One cube ?_
  refine step float64One cube ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero gz ?_
  refine step float64Zero go ?_
  dsimp only
  rw [hH]
  refine Prog.exists_bind (Prog.exists_require ⟨cpos, cle⟩) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require Q) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require ⟨r0.2.1, r1.2.1, r2.2.1, r3.2.1⟩) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require ⟨le1 _ q1, le1 _ q2, le1 _ q3⟩) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require ⟨lo, up, d2.2.1, lo, up, trivial⟩) fun _ _ => ?_
  exact Prog.exists_pure _

/-- The added fields have a result for any number `L0^2`. -/
lemma fields_exist (M : ArithModel) (L0sq : Float64Val) :
    ∃ f, f ∈ tail_fields M (runCell M false) runExtra L0sq := by
  have l32 := L0_val M
  have hL : In M (.f (lit M ((2 : ℝ) ^ (5 : ℤ)))) 32 32 := tail_tests.Ex.leaf l32.1 l32.2
  have grad : ∀ (first : Bool), first = true → ∀ g s h inv Sq : Float64Val,
      ∃ r, r ∈ TailEnclosures.gradient M first g s h inv Sq := by
    intro first e g s h inv Sq
    unfold TailEnclosures.gradient
    exact Prog.exists_bind (Lib.exists_rel (by have := u_nonneg; linarith)) fun _ _ =>
      Prog.exists_bind (Prog.exists_require (by rw [e]; intro c; cases c)) fun _ _ => Prog.exists_pure _
  unfold tail_fields
  refine Prog.exists_bind (Prog.exists_require (by intro p hp; simp [runExtra] at hp)) fun _ _ => ?_
  dsimp only
  refine Prog.exists_bind (Prog.exists_require ?_) fun _ _ => ?_
  · change (areaE (sOf M float64Zero) float64Zero (lit M ((2 : ℝ) ^ (5 : ℤ)))).Kept M
    rw [sOf_zero]
    exact (zdiv (mulz s_one zleaf) hL (by norm_num)).1
  refine Prog.exists_bind (grad _ (decide_eq_true zv) _ _ _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (grad _ (decide_eq_true zv) _ _ _ _ _) fun _ _ => ?_
  exact Prog.exists_pure _

private lemma page_data (M : ArithModel) (b : Bool) : PageData M (runCell M b) := by
  have l32 := L0_val M
  have o : (float64One : Float64Val).val = 1 := val_float64One
  have zf : (float64Zero : Float64Val).IsFin := trivial
  have of : (float64One : Float64Val).IsFin := trivial
  have l4 := tail_tests.PW.lit_exact M tail_tests.PW.four_float
  have c0 := tail_tests.PW.lit_exact M tail_tests.PW.half_float
  have two2 : (M.mul_rn float64Two float64One).IsFin :=
    mul_fin M (a := float64Two) trivial of (by rw [val_float64Two, o]; norm_num)
  have four4 : (M.mul_rn (lit M 4) float64One).IsFin := mul_fin M l4.1 of (by rw [l4.2, o]; norm_num)
  have pos : float64One.IsFin ∧ 0 < float64One.val := ⟨of, by rw [o]; norm_num⟩
  have zz : float64Zero.IsFin ∧ 0 ≤ float64Zero.val := ⟨zf, zv.ge⟩
  have unit : float64Zero.IsFin ∧ 0 ≤ float64Zero.val ∧ float64Zero.val ≤ 1 := ⟨zf, zv.ge, by rw [zv]; norm_num⟩
  have f0 : Factor float64Zero := ⟨zf, Or.inl zv⟩
  have f1 : Factor float64One := ⟨of, Or.inr (Or.inl o)⟩
  have small : (float64Zero : Float64Val).val ≤ 2 ^ 128 := by rw [zv]; positivity
  refine { t_lo := unit, t_up := unit, L0 := ⟨l32.1, ?_, ?_⟩, c_mu := ⟨of, by change 0 ≤ float64One.val; rw [o]; norm_num,
             by change float64One.val ≤ 1; rw [o]⟩, th2 := pos, t0 := pos, t1 := pos, t2 := pos, t3 := pos,
           t4 := pos, eta := pos, th1 := pos, rho := pos, ell := pos, DD := pos, dell := two2, dth1 := four4,
           dth2 := four4, drho := four4, eps_rad := nonNegOrInf_zero, mu_rad := nonNegOrInf_zero,
           eps_on := ⟨zf, Or.inl zv⟩, mu_on := ⟨zf, Or.inl zv⟩, G := fun _ => zv.ge, G' := fun _ => zv.ge,
           lam := zz, omega_sup := zz, P := zz, g := zz, V := zz, XW := fun _ => zz, Xg := fun _ => zz,
           Xo := fun _ => zz, XG := fun _ => zz, harmonics := by norm_num, conj := fun _ => f1,
           fwd := fun _ => ⟨f0, by change float64Zero.val ≤ float64One.val; rw [zv, o]; norm_num⟩,
           bwd := fun _ => ⟨f0, by change float64Zero.val ≤ float64One.val; rw [zv, o]; norm_num⟩, N := zz,
           speeds := ⟨of, of, of, pos.2, le_rfl, le_rfl⟩, mF := ⟨of, o.ge⟩,
           cw := ⟨of, by change 0 ≤ float64One.val; rw [o]; norm_num, by change float64One.val ≤ 1; rw [o]⟩,
           stored32 := fun _ => ⟨small, small, small, small⟩ }
  · change 10 ≤ (lit M ((2 : ℝ) ^ (5 : ℤ))).val; rw [l32.2]; norm_num
  · change (lit M ((2 : ℝ) ^ (5 : ℤ))).val ≤ 100; rw [l32.2]; norm_num

end RunEx

/-- All assumptions of `tail_enclosures.Contract` hold together, and both runs have a result: the run of the class
`L+1` (`runCell M true`) and the run of a class below with all fields (`runCell M false`). -/
theorem tail_enclosures.premises_hold (M : ArithModel) :
    PageData M (RunEx.runCell M false) ∧ PageData M (RunEx.runCell M true) ∧
    ExtraData (RunEx.runCell M false) RunEx.runExtra ∧
    TopClass (RunEx.runCell M false) (RunEx.runCell M true) ∧
    (∃ oT, oT ∈ tail_enclosures M (RunEx.runCell M true)) ∧
    (1 - u) * (1 / 4) ≤ (RunEx.runCell M false).c0.val ∧
    ∃ (o : Out) (f : Fields), (o, f) ∈ tail_enclosures_all M (RunEx.runCell M false) RunEx.runExtra := by
  have z : (float64Zero : Float64Val).val = 0 := val_float64Zero
  refine ⟨RunEx.page_data M false, RunEx.page_data M true, ?_, ⟨rfl, rfl, fun _ => ?_⟩, RunEx.run_exists M true,
    ?_, ?_⟩
  · refine ⟨by change float64Zero.val < 1; rw [z]; norm_num, ⟨trivial, z.ge⟩, ⟨trivial, z.ge⟩⟩
  · change float64Zero.val ≤ 2 * float64Zero.val
    rw [z, mul_zero]
  · change (1 - u) * (1 / 4) ≤ (lit M (1 / 2)).val
    rw [(tail_tests.PW.lit_exact M tail_tests.PW.half_float).2]
    have := u_nonneg
    linarith
  · obtain ⟨o, ho⟩ := RunEx.run_exists M false
    obtain ⟨f, hf⟩ := RunEx.fields_exist M o.L0sq
    refine ⟨o, f, ?_⟩
    unfold tail_enclosures_all
    exact Prog.mem_bind.2 ⟨o, ho, Prog.mem_bind.2 ⟨f, hf, Prog.mem_pure.2 rfl⟩⟩

end weights.tail
