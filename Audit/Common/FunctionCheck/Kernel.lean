import Audit.Common.FunctionCheck.Pairs
import Audit.Common.Float

/-!
# The kernel of `functions_checked.py` as Lean definitions, and what is claimed of it

First part: the constants, `fc_E`, `fc_SC`, the small functions, and one definition `o_...` for each case of `fc_eval`.
They follow the C text of the kernel step by step. This translation is by reading; nothing in Lean compares it with the
C text. `Statements.md` lists what is not in the model.

Second part: the statements. `TheoremE`, `TheoremSC` and one `Row...` for each function are propositions; the files
`Exp.lean`, `SinCos.lean` and `Rows.lean` prove them. This file proves only a few facts that several of them use.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

/-! ### The constants of the script -/

/-- `K[0]`: `ln 2 = LN2_1 + LN2_2 + LN2_3 + rest`. -/
def LN2_1 : ℤ × ℤ := (3048493539143, -42)

/-- `K[1]`. -/
def LN2_2 : ℤ × ℤ := (1063452974651, -84)

/-- `K[2]`. -/
def LN2_3 : ℤ × ℤ := (1011567658708801, -136)

/-- `K[3]`: the double nearest to `1 / ln 2`. -/
def INV_LN2 : ℤ × ℤ := (3248660424278399, -51)

/-- `K[4]`: `π/2 = PIO2_1 + PIO2_2 + PIO2_3 + PIO2_4 + rest`. -/
def PIO2_1 : ℤ × ℤ := (1686629713, -30)

/-- `K[5]`. -/
def PIO2_2 : ℤ × ℤ := (2242054355, -65)

/-- `K[6]`. -/
def PIO2_3 : ℤ × ℤ := (160220439, -96)

/-- `K[7]`. -/
def PIO2_4 : ℤ × ℤ := (7744522442262977, -156)

/-- `K[8]`: the double nearest to `2 / π`. -/
def INV_PIO2 : ℤ × ℤ := (5734161139222659, -53)

/-- `K[9..48]`: `1/(i+1)!`, `i = 0..19`, as pairs. -/
def cExp : List ((ℤ × ℤ) × ℤ × ℤ) := [
  ((1, 0), (0, 0)),
  ((1, -1), (0, 0)),
  ((6004799503160661, -55), (6004799503160661, -109)),
  ((6004799503160661, -57), (6004799503160661, -111)),
  ((4803839602528529, -59), (4803839602528529, -115)),
  ((6405119470038039, -62), (-8807039271302303, -117)),
  ((3660068268593165, -64), (3660068268593165, -124)),
  ((3660068268593165, -67), (3660068268593165, -127)),
  ((1626697008263629, -69), (-7719463647003, -115)),
  ((1301357606610903, -72), (4043867093980365, -127)),
  ((1892883791434041, -76), (-7888094100582921, -132)),
  ((630961263811347, -78), (-2629364700194307, -134)),
  ((6212541674450185, -85), (4385335123003231, -138)),
  ((7100047627943069, -89), (4606333268458783, -144)),
  ((7573384136472607, -93), (5023004703516875, -149)),
  ((7573384136472607, -97), (5023004703516875, -153)),
  ((3563945475987109, -100), (1884976615749403, -153)),
  ((6335903068421527, -105), (8703738912606987, -159)),
  ((5335497320776023, -109), (1294416580376365, -162)),
  ((8536795713241637, -114), (8628053684927535, -172))]

/-- `K[49..74]`: `(-1)^j/(2j+1)!`, `j = 0..12`, as pairs. -/
def cSin : List ((ℤ × ℤ) × ℤ × ℤ) := [
  ((1, 0), (0, 0)),
  ((-6004799503160661, -55), (-6004799503160661, -109)),
  ((4803839602528529, -59), (4803839602528529, -115)),
  ((-3660068268593165, -64), (-3660068268593165, -124)),
  ((1626697008263629, -69), (-7719463647003, -115)),
  ((-1892883791434041, -76), (7888094100582921, -132)),
  ((6212541674450185, -85), (4385335123003231, -138)),
  ((-7573384136472607, -93), (-5023004703516875, -149)),
  ((3563945475987109, -100), (1884976615749403, -153)),
  ((-5335497320776023, -109), (-1294416580376365, -162)),
  ((3252112652663481, -117), (-8167425305232967, -172)),
  ((-3290675253287949, -126), (5420852129644623, -182)),
  ((5616085765611433, -136), (-6066945698055303, -191))]

/-- `K[75..102]`: `(-1)^j/(2j)!`, `j = 0..13`, as pairs. -/
def cCos : List ((ℤ × ℤ) × ℤ × ℤ) := [
  ((1, 0), (0, 0)),
  ((-1, -1), (0, 0)),
  ((6004799503160661, -57), (6004799503160661, -111)),
  ((-6405119470038039, -62), (8807039271302303, -117)),
  ((3660068268593165, -67), (3660068268593165, -127)),
  ((-1301357606610903, -72), (-4043867093980365, -127)),
  ((630961263811347, -78), (-2629364700194307, -134)),
  ((-7100047627943069, -89), (-4606333268458783, -144)),
  ((7573384136472607, -97), (5023004703516875, -153)),
  ((-6335903068421527, -105), (-8703738912606987, -159)),
  ((8536795713241637, -114), (8628053684927535, -172)),
  ((-4730345676601427, -122), (1894404567076039, -174)),
  ((1096891751095983, -129), (-1806950709881541, -185)),
  ((-3456052778837805, -140), (101639858898325, -189))]

/-! ### Small functions -/

/-- `a == b` of IEEE 754. -/
def feq (a b : Float64Val) : Prop := a.le b ∧ b.le a

variable (M : ArithModel)

/-- The double `m 2^e`. -/
noncomputable def dbl (q : ℤ × ℤ) : Float64Val := lit M ((q.1 : ℝ) * (2 : ℝ) ^ q.2)

/-- Coefficients as pairs of doubles. -/
noncomputable def coefs (l : List ((ℤ × ℤ) × ℤ × ℤ)) : List Pr := l.map fun q => ⟨dbl M q.1, dbl M q.2⟩

/-- `fc_pow2(n)`, used for `-1022 ≤ n ≤ 1023` only. -/
noncomputable def fc_pow2 (n : ℤ) : Float64Val := lit M ((2 : ℝ) ^ n)

/-- The nearest whole number, a tie to the even one. -/
noncomputable def rintZ (x : ℝ) : ℤ :=
  if Int.fract x < 1 / 2 then ⌊x⌋ else if 1 / 2 < Int.fract x then ⌊x⌋ + 1 else
    if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

/-- `rint`. -/
noncomputable def rint : Float64Val → Float64Val
  | .finite x _ => lit M (rintZ x)
  | x => x

/-- `(int)kd` of a `kd` that is a whole number (0 if it is not finite). -/
noncomputable def toInt (kd : Float64Val) : ℤ := ⌊kd.val⌋

/-! ### `fc_E` and `fc_SC` -/

/-- `fc_E`: the whole number `k` and the pair `M` with `e^x = 2^k (1 + M)`. -/
noncomputable def fc_E (x : Pr) : ℤ × Pr :=
  let kd := rint M (M.mul_rn x.h (dbl M INV_LN2))
  let r := fc_sum M x.h (M.mul_rn kd (dbl M LN2_1)).neg
  let r := padd M r ⟨(M.mul_rn kd (dbl M LN2_2)).neg, float64Zero⟩
  let r := padd M r (fc_sum M x.l (M.mul_rn kd (dbl M LN2_3)).neg)
  (toInt kd, pmul M r (horner M (coefs M cExp) r))

/-- The end of `fc_SC`: the series, and the exchange of sine and cosine by `n mod 4`. -/
noncomputable def fc_SC_series (n : ℤ) (r : Pr) : Pr × Pr :=
  let z := pmul M r r
  let s := pmul M r (horner M (coefs M cSin) z)
  let c := horner M (coefs M cCos) z
  let q := (n % 4 + 4) % 4
  if q = 0 then (s, c) else if q = 1 then (c, pneg s) else if q = 2 then (pneg s, pneg c) else (pneg c, s)

open Classical in
/-- `fc_SC`: the pairs `S`, `C` for `sin x` and `cos x`, or `none` if the test (T) stops. -/
noncomputable def fc_SC (x : Float64Val) : Option (Pr × Pr) :=
  if x.abs.lt (fc_pow2 M (-32)) then
    let q := M.mul_rn x x
    some (fc_sum M x (M.div_rn (M.mul_rn q x).neg (lit M 6)), fc_sum M float64One (M.div_rn q.neg float64Two))
  else
    let n := rint M (M.mul_rn x (dbl M INV_PIO2))
    if feq n float64Zero then some (fc_SC_series M (toInt n) (Pr.of x)) else
      let s1 := M.sub_rn x (M.mul_rn n (dbl M PIO2_1))
      let a := fc_sum M s1 (M.mul_rn n (dbl M PIO2_2)).neg
      let b := fc_sum M a.h (M.mul_rn n (dbl M PIO2_3)).neg
      let r := fc_sum M b.h (M.sub_rn (M.add_rn a.l b.l) (M.mul_rn n (dbl M PIO2_4)))
      if r.h.abs.lt (fc_pow2 M (-61)) then none else some (fc_SC_series M (toInt n) r)

/-! ### Scaling, sizes, quotients -/

open Classical in
/-- `fc_ex`: `2^e ≤ |v| < 2^(e+1)`; -1 for `v = 0`. The kernel takes `e` from the bits. -/
noncomputable def fc_ex (v : Float64Val) : ℤ := if v.val = 0 then -1 else Int.log 2 |v.val|

/-- `fc_ldexp`: `y 2^n` by one to three products. -/
noncomputable def fc_ldexp (y : Float64Val) (n : ℤ) : Float64Val :=
  if 1023 < n then
    let y := M.mul_rn y (fc_pow2 M 1023)
    let n := n - 1023
    if 1023 < n then
      let y := M.mul_rn y (fc_pow2 M 1023)
      let n := n - 1023
      M.mul_rn y (fc_pow2 M (if 1023 < n then 1023 else n))
    else M.mul_rn y (fc_pow2 M n)
  else if n < -1022 then
    let y := M.mul_rn y (fc_pow2 M (-969))
    let n := n + 969
    if n < -1022 then
      let y := M.mul_rn y (fc_pow2 M (-969))
      let n := n + 969
      M.mul_rn y (fc_pow2 M (if n < -1022 then -1022 else n))
    else M.mul_rn y (fc_pow2 M n)
  else M.mul_rn y (fc_pow2 M n)

/-- `pscale`. -/
noncomputable def pscale (a : Pr) (k : ℤ) : Pr := ⟨fc_ldexp M a.h k, fc_ldexp M a.l k⟩

/-- `size_of`: the modulus `√(a² + b²)` in doubles. -/
noncomputable def size_of (a b : Float64Val) : Float64Val := M.sqrt_rn (M.add_rn (M.mul_rn a a) (M.mul_rn b b))

open Classical in
/-- `fc_max`. -/
noncomputable def fc_max (a b : Float64Val) : Float64Val := if b.lt a then a else b

open Classical in
/-- `fc_forward`. -/
noncomputable def fc_forward (y : Float64Val) (R : Pr) : Float64Val :=
  let h2 := M.div_rn R.h float64Two
  let d := M.mul_rn float64Two R.h
  if (h2.le y ∧ y.le d) ∨ (d.le y ∧ y.le h2) then
    M.div_rn (M.sub_rn (M.sub_rn y R.h) R.l).abs R.h.abs
  else .posInf

open Classical in
/-- `delta_log`. -/
noncomputable def delta_log (x y : Float64Val) : Float64Val :=
  let E := fc_E M (Pr.of y)
  let xs := fc_ldexp M x (-E.1)
  if ¬ ((lit M (1 / 2)).le xs ∧ xs.le float64Two) then .posInf else
    M.div_rn (padd M E.2 (Pr.of (M.sub_rn float64One xs))).h xs

/-- `ref_cosh`: the whole number `k` and the pair `R` with `cosh x = 2^k R`. -/
noncomputable def ref_cosh (x : Float64Val) : ℤ × Pr :=
  let E1 := fc_E M (Pr.of x.abs)
  let E2 := fc_E M (Pr.of x.abs.neg)
  let P := padd M (Pr.of float64One) E1.2
  let P := if E1.1 ≤ 100 then padd M P (pscale M (padd M (Pr.of float64One) E2.2) (-2 * E1.1)) else P
  (E1.1, pscale M P (-1))

open Classical in
/-- `fc_angle`. -/
noncomputable def fc_angle (X Y : Pr) (size y : Float64Val) : Float64Val :=
  if ¬ y.abs.le (lit M (315 / 100)) then .posInf else
  match fc_SC M y with
  | none => .posInf
  | some (S, C) =>
    let D := M.div_rn (padd M (pmul M S X) (pneg (pmul M C Y))).h size
    if ¬ (float64Zero.lt (padd M (pmul M C X) (pmul M S Y)).h ∧ D.abs.le (fc_pow2 M (-30))) then .posInf
    else M.div_rn D.abs y.abs

/-- `cofactor`: `√((1-x)(1+x))`. -/
noncomputable def cofactor (x : Float64Val) : Pr :=
  proot M (pmul M (fc_sum M float64One x.neg) (fc_sum M float64One x))

/-- `times`: the two parts of `(z0 + i z1)(w0 + i w1)`. -/
noncomputable def times (z0 z1 w0 w1 : Float64Val) : Pr × Pr :=
  (padd M (fc_prod M z0 w0) (pneg (fc_prod M z1 w1)), padd M (fc_prod M z0 w1) (fc_prod M z1 w0))

/-- `fc_left`. -/
noncomputable def fc_left (a b : Pr) (w0 w1 : Float64Val) : Float64Val :=
  size_of M (padd M a (Pr.of w0.neg)).h (padd M b (Pr.of w1.neg)).h

/-! ### Verdicts -/

/-- The codes 0 to 4 of the kernel. -/
inductive Code
  | pass | notFinite | byLoss | fail | unsettled

/-- `struct Res` without `tiny`, which only counts entries for the report. -/
structure Res where
  v : Float64Val
  code : Code

open Classical in
/-- `judge`. -/
noncomputable def judge (v lim : Float64Val) : Res :=
  let v := if v = .nan then .posInf else v
  ⟨v, if v.le lim then .pass else .fail⟩

open Classical in
/-- `accept`. -/
noncomputable def accept (ok : Prop) : Res := if ok then ⟨lit M (-1), .notFinite⟩ else ⟨.posInf, .fail⟩

open Classical in
/-- `exact`. -/
noncomputable def exactly (ok : Prop) : Res := if ok then ⟨float64Zero, .pass⟩ else ⟨.posInf, .fail⟩

/-- `R_(fc_inf(), 3)`. -/
def failed : Res := ⟨.posInf, .fail⟩

/-- `unsettled()`. -/
def open_ : Res := ⟨.posInf, .unsettled⟩

/-- `above`. -/
def above (h : Float64Val) (k : ℤ) : Prop := 1022 ≤ k ∧ float64Two.le (fc_ldexp M h (k - 1023))

/-- `fc_loss`. -/
noncomputable def fc_loss (units : Float64Val) (e : ℤ) : Float64Val := fc_ldexp M units (-1074 - e)

open Classical in
/-- The part of `fc_within` for one part: `max(|p| - loss, 0)`. -/
noncomputable def beyond (p : Pr) (loss : Float64Val) : Float64Val :=
  let d := (padd M (if p.h.lt float64Zero then pneg p else p) (Pr.of loss.neg)).h
  if float64Zero.lt d then d else float64Zero

/-- `fc_within`. -/
def fc_within (a b : Pr) (w0 w1 loss room : Float64Val) : Prop :=
  let p := padd M a (Pr.of w0.neg)
  let q := padd M b (Pr.of w1.neg)
  (float64Zero.lt loss ∧ p.h.IsFin ∧ q.h.IsFin) ∧
    (¬ loss.IsFin ∨ (size_of M (beyond M p loss) (beyond M q loss)).le room)

open Classical in
/-- `over` (a word of Lean, so it has another name here): `y` against `2^k R`. -/
noncomputable def against (y : Float64Val) (k : ℤ) (R : Pr) (lim : Float64Val) : Res :=
  if ¬ y.IsFin then
    accept M (y.abs = .posInf ∧ (float64Zero.lt y ↔ float64Zero.lt R.h) ∧ above M R.h.abs k)
  else judge (fc_forward M (fc_ldexp M y (-k)) R) lim

/-! ### The cases of `fc_eval`

`x`, `a`, `b` are the arguments, `y` is the value of the card, `lim`, `limReal`, `limB0`, `loss` are the numbers
`R[4]`, `R[5]`, `R[6]`, `R[7]` of the call. -/

/-- `1 + M`. -/
noncomputable def onePlus (m : Pr) : Pr := padd M (Pr.of float64One) m

open Classical in
/-- `O_EXP`. -/
noncomputable def o_exp (x y lim : Float64Val) : Res :=
  if x = .nan then accept M (y = .nan) else
  if ¬ x.IsFin then accept M (if float64Zero.lt x then y = .posInf else feq y float64Zero) else
  if (lit M 746).lt x then accept M (y = .posInf) else
  if x.lt (lit M (-746)) then open_ else
  let E := fc_E M (Pr.of x)
  against M y E.1 (onePlus M E.2) lim

open Classical in
/-- `O_COSH`. -/
noncomputable def o_cosh (x y lim : Float64Val) : Res :=
  if x = .nan then accept M (y = .nan) else
  if ¬ x.abs.le (lit M 746) then accept M (y = .posInf) else
  against M y (ref_cosh M x).1 (ref_cosh M x).2 lim

open Classical in
/-- `O_SIN`. -/
noncomputable def o_sin (x y lim : Float64Val) : Res :=
  if ¬ x.IsFin then accept M (y = .nan) else
  if (lit M 1048576).lt x.abs then open_ else
  if feq x float64Zero then exactly (feq y float64Zero) else
  if ¬ y.IsFin then failed else
  match fc_SC M x with
  | none => open_
  | some (S, _) => judge (fc_forward M y S) lim

open Classical in
/-- `O_COS`. -/
noncomputable def o_cos (x y lim : Float64Val) : Res :=
  if ¬ x.IsFin then accept M (y = .nan) else
  if (lit M 1048576).lt x.abs then open_ else
  if ¬ y.IsFin then failed else
  match fc_SC M x with
  | none => open_
  | some (_, C) => judge (fc_forward M y C) lim

open Classical in
/-- `O_TAN`. -/
noncomputable def o_tan (x y lim : Float64Val) : Res :=
  if ¬ x.IsFin then accept M (y = .nan) else
  if (lit M 1048576).lt x.abs then open_ else
  if feq x float64Zero then exactly (feq y float64Zero) else
  if ¬ y.IsFin then failed else
  match fc_SC M x with
  | none => open_
  | some (S, C) => judge (M.div_rn (padd M (pmul M (Pr.of y) C) (pneg S)).h.abs S.h.abs) lim

open Classical in
/-- `O_ACOS`. -/
noncomputable def o_acos (x y lim : Float64Val) : Res :=
  if x = .nan ∨ float64One.lt x.abs then accept M (y = .nan) else
  if ¬ y.IsFin then failed else
  if feq x float64One ∨ y.le float64Zero then exactly (feq x float64One ∧ feq y float64Zero) else
  if y.lt (fc_pow2 M (-900)) then open_ else
  judge (fc_angle M (Pr.of x) (cofactor M x) float64One y) lim

open Classical in
/-- `O_ASIN`. -/
noncomputable def o_asin (x y lim : Float64Val) : Res :=
  if x = .nan ∨ float64One.lt x.abs then accept M (y = .nan) else
  if ¬ y.IsFin then failed else
  if feq x float64Zero ∨ feq y float64Zero then exactly (feq x float64Zero ∧ feq y float64Zero) else
  if y.abs.lt (fc_pow2 M (-900)) then open_ else
  judge (fc_angle M (cofactor M x) (Pr.of x) float64One y) lim

open Classical in
/-- `atan_at` (`O_ATAN2`, `O_ANGLE`). The model of the doubles has no sign of zero, so the three sign bits
that the kernel reads are arguments: `sX`, `sY`, `sy` of `X`, `Y`, `y`. Scaling keeps the sign bit, so `sY` is also that
of the scaled `Y`. -/
noncomputable def atan_at (X Y y lim : Float64Val) (sX sY sy : Bool) : Res :=
  if X = .nan ∨ Y = .nan then accept M (y = .nan) else
  if ¬ X.IsFin ∨ ¬ Y.IsFin then open_ else
  if ¬ y.IsFin then failed else
  if feq Y float64Zero ∧ feq X float64Zero then
    (if sX = false ∧ feq y float64Zero then ⟨float64Zero, .pass⟩ else open_) else
  if feq Y float64Zero ∧ float64Zero.lt X then exactly (feq y float64Zero) else
  if y.abs.lt (fc_pow2 M (-900)) then (if X.lt float64Zero then failed else open_) else
  let e := fc_ex (fc_max X.abs Y.abs)
  let a := fc_ldexp M X (-e)
  let b := fc_ldexp M Y (-e)
  if sy ≠ sY then failed else
  judge (fc_angle M (Pr.of a) (Pr.of b) (size_of M a b) y) lim

open Classical in
/-- `O_LOG`. -/
noncomputable def o_log (x y lim : Float64Val) : Res :=
  if x = .nan ∨ x.lt float64Zero then accept M (y = .nan) else
  if feq x float64Zero then accept M (¬ y.IsFin ∧ y.lt float64Zero) else
  if ¬ x.IsFin then accept M (y = .posInf) else
  if ¬ y.IsFin then failed else
  if feq y float64Zero ∨ feq x float64One then exactly (feq y float64Zero ∧ feq x float64One) else
  if ¬ y.abs.le (lit M 746) then failed else
  judge (M.div_rn (delta_log M x y).abs y.abs) lim

open Classical in
/-- `O_LOG1P`. -/
noncomputable def o_log1p (x y lim : Float64Val) : Res :=
  if x = .nan ∨ x.lt (lit M (-1)) then accept M (y = .nan) else
  if feq x (lit M (-1)) then accept M (¬ y.IsFin ∧ y.lt float64Zero) else
  if ¬ x.IsFin then accept M (y = .posInf) else
  if ¬ y.IsFin then failed else
  if x.abs.lt (fc_pow2 M (-64)) then
    (if feq x float64Zero then exactly (feq y float64Zero) else judge (M.div_rn (M.sub_rn y x).abs x.abs) lim) else
  if feq y float64Zero ∨ ¬ y.abs.le (lit M 746) then failed else
  let E := fc_E M (Pr.of y)
  let X := if E.1 = 0 then fc_sum M float64One x else pscale M (fc_sum M float64One x) (-E.1)
  let N := if E.1 = 0 then padd M E.2 (Pr.of x.neg) else padd M (onePlus M E.2) (pneg X)
  let d := M.div_rn N.h X.h
  judge (if d.abs.lt (lit M (1 / 4)) then M.div_rn d.abs y.abs else .posInf) lim

open Classical in
/-- `O_LOG2`: with `2^(e-1) <= x < 2^e` the value must lie in `[e - 1 - 2^-20, e + 2^-20]`; here `e = fc_ex x + 1`. -/
noncomputable def o_log2 (x y : Float64Val) : Res :=
  if x = .nan ∨ x.lt float64Zero then accept M (y = .nan) else
  if feq x float64Zero then accept M (¬ y.IsFin ∧ y.lt float64Zero) else
  if ¬ x.IsFin then accept M (y = .posInf) else
  exactly ((M.sub_rn (lit M (fc_ex x + 1 - 1 : ℤ)) (fc_pow2 M (-20))).le y ∧
    y.le (M.add_rn (lit M (fc_ex x + 1 : ℤ)) (fc_pow2 M (-20))))

open Classical in
/-- `modulus` (`O_HYPOT`, `O_MODULUS`). -/
noncomputable def o_modulus (p q y lim loss : Float64Val) : Res :=
  if p.abs = .posInf ∨ q.abs = .posInf then accept M (y = .posInf) else
  if p = .nan ∨ q = .nan then accept M (y = .nan) else
  if feq p float64Zero ∧ feq q float64Zero then exactly (feq y float64Zero) else
  let e := fc_ex (fc_max p.abs q.abs)
  let a := fc_ldexp M p (-e)
  let b := fc_ldexp M q (-e)
  let A := padd M (fc_prod M a a) (fc_prod M b b)
  if ¬ y.IsFin then accept M (y = .posInf ∧ above M (M.sqrt_rn A.h) e) else
  let h := fc_ldexp M y (-e)
  let G := padd M (fc_prod M h h) (pneg A)
  let r := judge (if (lit M (1 / 2)).le h ∧ h.le (lit M 4) then M.div_rn G.h.abs (M.mul_rn float64Two A.h) else .posInf) lim
  let rho := M.sqrt_rn A.h
  let off := M.div_rn G.h.abs (M.add_rn h rho)
  if r.code = .fail ∧ rho.lt (fc_ldexp M float64One (-1022 - e)) ∧ float64Zero.lt loss ∧ float64Zero.le y ∧
      off.le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10)))) then ⟨r.v, .byLoss⟩ else r

open Classical in
/-- `O_POW`. `y0` is the guess for the logarithm of `|x|`; the claims hold for every guess. -/
noncomputable def o_pow (x pw y y0 lim : Float64Val) : Res :=
  if feq pw float64Zero ∨ feq x float64One then exactly (feq y float64One) else
  if x = .nan ∨ pw = .nan then accept M (y = .nan) else
  if ¬ x.IsFin ∨ ¬ pw.IsFin then open_ else
  if feq x float64Zero then
    (if float64Zero.lt pw then exactly (feq y float64Zero) else accept M (¬ y.IsFin ∧ y ≠ .nan)) else
  if x.lt float64Zero ∧ ¬ (feq pw (rint M pw) ∧ pw.abs.lt (fc_pow2 M 53)) then open_ else
  let ax := if x.lt float64Zero then x.neg else x
  let sign := if x.lt float64Zero ∧
      ¬ feq (M.sub_rn pw (M.mul_rn float64Two (rint M (M.mul_rn pw (lit M (1 / 2)))))) float64Zero
    then lit M (-1) else float64One
  let d := delta_log M ax y0
  if ¬ feq ax float64One ∧ ¬ d.abs.le (M.mul_rn (fc_pow2 M (-45)) y0.abs) then open_ else
  let L := if feq ax float64One then ⟨float64Zero, float64Zero⟩ else
    fc_sum M y0 (M.sub_rn d (M.div_rn (M.mul_rn d d) float64Two)).neg
  let z := pmul M L (Pr.of pw)
  let s := M.mul_rn y sign
  if ¬ z.h.abs.le (lit M 745) then
    (if (lit M 745).lt z.h ∧ s = .posInf then accept M True else open_) else
  let E := fc_E M z
  against M s E.1 (onePlus M E.2) lim

/-! ### The complex cases -/

open Classical in
/-- `O_CEXP`. -/
noncomputable def o_cexp (a Y : ComplexF) (lim : Float64Val) : Res :=
  if ¬ a.IsFin then (if ¬ Y.IsFin then accept M True else open_) else
  if (lit M 1048576).lt a.2.abs ∨ a.1.lt (lit M (-746)) then open_ else
  if (lit M 746).lt a.1 then accept M (¬ Y.IsFin) else
  let E := fc_E M (Pr.of a.1)
  let Pm := onePlus M E.2
  match fc_SC M a.2 with
  | none => open_
  | some (S, C) =>
    let R0 := pmul M Pm C
    let R1 := pmul M Pm S
    if ¬ Y.IsFin then accept M (above M R0.h.abs E.1 ∨ above M R1.h.abs E.1) else
    judge (M.div_rn (fc_left M R0 R1 (fc_ldexp M Y.1 (-E.1)) (fc_ldexp M Y.2 (-E.1))) Pm.h) lim

open Classical in
/-- The pair `H` of `O_CSIN`, `O_CCOS`: `sinh b = 2^k H`. -/
noncomputable def ref_sinh (b : Float64Val) : Pr :=
  let k := (ref_cosh M b).1
  let H := if k ≤ 100 then pneg (pscale M (onePlus M (fc_E M (Pr.of b.abs.neg)).2) (-2 * k)) else ⟨float64Zero, float64Zero⟩
  let H := padd M (ref_cosh M b).2 H
  if ¬ float64Zero.le b then pneg H else H

open Classical in
/-- `O_CSIN` (`cosine = false`) and `O_CCOS` (`cosine = true`). `alt` is the flag `I[63]`: then the test is that of
`holds/covers.py:211`, `9u cosh b + 20u |value|`, and a value that is not finite is accepted without a comparison if the
imaginary part of the argument is above 700 in size (the script counts these entries apart). -/
noncomputable def o_csin (cosine : Bool) (a Y : ComplexF) (lim limB0 : Float64Val) (alt : Bool) : Res :=
  if ¬ a.IsFin then (if ¬ Y.IsFin then accept M True else open_) else
  if alt = true ∧ ¬ Y.IsFin ∧ (lit M 700).lt a.2.abs then accept M True else
  if (lit M 1048576).lt a.1.abs ∨ (lit M 746).lt a.2.abs then open_ else
  match fc_SC M a.1 with
  | none => open_
  | some (S, C) =>
    let k := (ref_cosh M a.2).1
    let Pc := (ref_cosh M a.2).2
    let H := ref_sinh M a.2
    let R0 := if cosine then pmul M C Pc else pmul M S Pc
    let R1 := if cosine then pneg (pmul M S H) else pmul M C H
    if ¬ Y.IsFin then accept M (above M R0.h.abs k ∨ above M R1.h.abs k) else
    if feq a.2 float64Zero ∧ ¬ feq Y.2 float64Zero then failed else
    let l := fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))
    let v := M.div_rn l Pc.h
    if alt then
      let val := size_of M R0.h R1.h
      let room := M.add_rn (M.mul_rn (M.mul_rn (lit M 9) (fc_pow2 M (-53))) Pc.h)
        (M.mul_rn (M.mul_rn (lit M 20) (fc_pow2 M (-53))) val)
      ⟨(judge v lim).v, if v.le (fc_pow2 M (-45)) ∧
        (M.div_rn l room).le (M.sub_rn float64One (fc_pow2 M (-10))) then .pass else .fail⟩
    else judge v (if feq a.2 float64Zero then limB0 else lim)

open Classical in
/-- `O_CSQRT`. `sa`, `sy` are the sign bits of the imaginary parts of `a` and `Y`. -/
noncomputable def o_csqrt (a Y : ComplexF) (lim : Float64Val) (sa sy : Bool) : Res :=
  if ¬ a.IsFin then (if ¬ Y.IsFin then accept M True else open_) else
  if feq a.1 float64Zero ∧ feq a.2 float64Zero then exactly (feq Y.1 float64Zero ∧ feq Y.2 float64Zero) else
  if ¬ Y.IsFin then failed else
  let e := fc_ex (fc_max a.1.abs a.2.abs)
  -- C divides towards 0; both quotients here have terms `≥ 0`
  let m := if 0 ≤ e then e / 2 else -((-e + 1) / 2)
  let z0 := fc_ldexp M (fc_ldexp M a.1 (-m)) (-m)
  let z1 := fc_ldexp M (fc_ldexp M a.2 (-m)) (-m)
  let y0 := fc_ldexp M Y.1 (-m)
  let y1 := fc_ldexp M Y.2 (-m)
  let root : Prop :=
    if float64Zero.lt a.1 then float64Zero.lt y0
    else if ¬ feq a.2 float64Zero then
      float64Zero.le y0 ∧ ¬ feq y1 float64Zero ∧ (float64Zero.lt y1 ↔ float64Zero.lt a.2)
    else float64Zero.le y0 ∧ sy = sa
  if ¬ root then failed else
  let pq := times M y0 y1 y0 y1
  judge (M.div_rn (fc_left M pq.1 pq.2 z0 z1) (M.mul_rn float64Two (size_of M z0 z1))) lim

open Classical in
/-- `O_CMUL`. `acx`, `bcx`: the factor is stored as a complex number. -/
noncomputable def o_cmul (acx bcx : Bool) (a b Y : ComplexF) (lim limReal loss : Float64Val) : Res :=
  if ¬ a.IsFin ∨ ¬ b.IsFin then accept M (¬ Y.IsFin) else
  let lim := if acx = false ∨ bcx = false then limReal else lim
  if (feq a.1 float64Zero ∧ feq a.2 float64Zero) ∨ (feq b.1 float64Zero ∧ feq b.2 float64Zero) then
    exactly (feq Y.1 float64Zero ∧ feq Y.2 float64Zero) else
  let e := fc_ex (fc_max a.1.abs a.2.abs)
  let f := fc_ex (fc_max b.1.abs b.2.abs)
  let z0 := fc_ldexp M a.1 (-e)
  let z1 := fc_ldexp M a.2 (-e)
  let w0 := fc_ldexp M b.1 (-f)
  let w1 := fc_ldexp M b.2 (-f)
  let pq := times M z0 z1 w0 w1
  if ¬ Y.IsFin then
    accept M ((¬ Y.1.IsFin ∧ above M pq.1.h.abs (e + f)) ∨ (¬ Y.2.IsFin ∧ above M pq.2.h.abs (e + f))) else
  let y0 := fc_ldexp M Y.1 (-(e + f))
  let y1 := fc_ldexp M Y.2 (-(e + f))
  let s := M.mul_rn (size_of M z0 z1) (size_of M w0 w1)
  let r := judge (M.div_rn (fc_left M pq.1 pq.2 y0 y1) s) lim
  if r.code = .fail ∧ fc_within M pq.1 pq.2 y0 y1 (fc_loss M loss (e + f)) (M.mul_rn lim s) then ⟨r.v, .byLoss⟩ else r

open Classical in
/-- `O_CDIV` and `O_CRECIP`. `recip`: the numerator is 1 and `b` is the argument. `bcx`: the divisor is stored as a
complex number. -/
noncomputable def o_cdiv (recip bcx : Bool) (a b Y : ComplexF) (lim limReal limB0 loss : Float64Val) : Res :=
  let z : ComplexF := if recip then (float64One, float64Zero) else a
  if ¬ z.IsFin ∨ ¬ b.IsFin then
    accept M (¬ Y.IsFin ∨ (z.IsFin ∧ feq Y.1 float64Zero ∧ feq Y.2 float64Zero ∧
      (b.1.abs = .posInf ∨ b.2.abs = .posInf))) else
  if feq b.1 float64Zero ∧ feq b.2 float64Zero then accept M (¬ Y.IsFin) else
  if feq z.1 float64Zero ∧ feq z.2 float64Zero then exactly (feq Y.1 float64Zero ∧ feq Y.2 float64Zero) else
  let e := fc_ex (fc_max z.1.abs z.2.abs)
  let f := fc_ex (fc_max b.1.abs b.2.abs)
  let z0 := fc_ldexp M z.1 (-e)
  let z1 := fc_ldexp M z.2 (-e)
  let w0 := fc_ldexp M b.1 (-f)
  let w1 := fc_ldexp M b.2 (-f)
  if ¬ Y.IsFin then
    let pq := times M z0 z1 w0 w1.neg
    let den := M.add_rn (M.mul_rn w0 w0) (M.mul_rn w1 w1)
    accept M (above M (M.div_rn pq.1.h.abs den) (e - f) ∨ above M (M.div_rn pq.2.h.abs den) (e - f)) else
  let flat : Prop := feq z.2 float64Zero ∧ feq b.2 float64Zero
  if flat ∧ ¬ feq Y.2 float64Zero then failed else
  let lim := if flat then limB0 else if recip = false ∧ bcx = false then limReal else lim
  let y0 := fc_ldexp M Y.1 (f - e)
  let y1 := fc_ldexp M Y.2 (f - e)
  let pq := times M y0 y1 w0 w1
  let sz := size_of M z0 z1
  let r := judge (M.div_rn (fc_left M pq.1 pq.2 z0 z1) sz) lim
  if r.code = .fail ∧ feq b.2 float64Zero ∧
      fc_within M pq.1 pq.2 z0 z1 (M.mul_rn (fc_loss M loss (e - f)) w0.abs) (M.mul_rn lim sz) then ⟨r.v, .byLoss⟩ else r

/-! ## The statements

Everything that the later files prove is one of the following propositions. -/

/-- **Theorem E.** For a pair `x` with `|x.h| ≤ 746` let `(k, m) = fc_E x`. Then all is finite, `1 + m` is
`e^x 2^-k` up to `2^-96`, and for `k = 0` the number `m` is `e^x - 1` with a relative error `2^-95` (and `2 η`).
The last two parts say how far `x` is from `k ln 2`, and that `k ≠ 0` only for `|x| ≥ 0.34`. -/
def TheoremE : Prop := ∀ x : Pr, x.Ok → |x.h.val| ≤ 746 →
  (fc_E M x).2.Ok ∧ |(fc_E M x).1| ≤ 1077 ∧
  |1 + (fc_E M x).2.val - Real.exp x.val * (2 : ℝ) ^ (-(fc_E M x).1)| ≤ (2 : ℝ) ^ (-96 : ℤ) ∧
  ((fc_E M x).1 = 0 →
    |(fc_E M x).2.val - (Real.exp x.val - 1)| ≤ (2 : ℝ) ^ (-95 : ℤ) * |Real.exp x.val - 1| + 2 * etaMin) ∧
  |x.val - (fc_E M x).1 * Real.log 2| ≤ 35 / 100 ∧
  ((fc_E M x).1 ≠ 0 → 34 / 100 ≤ |x.val|)

/-- **Theorem SC.** Let `|x| ≤ 2^20` and let the test (T) not stop `fc_SC`. Then the two pairs are finite and err by at
most `2^-100 |value| + 2^-130`, and by at most `2^-68 |value|`. The part `2^-130` is missing if `|x| ≤ 0.785` (then
the kernel subtracts no multiple of `π/2`; `π/4 = 0.78539...`). Neither value is 0, but for `sin 0`. The last part: for a very small `x` the
kernel returns `x` and `1`. -/
def TheoremSC : Prop := ∀ x : Float64Val, x.IsFin → |x.val| ≤ 2 ^ 20 → ∀ S C : Pr, fc_SC M x = some (S, C) →
  S.Ok ∧ C.Ok ∧
  |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.sin x.val| + (2 : ℝ) ^ (-130 : ℤ) ∧
  |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.cos x.val| + (2 : ℝ) ^ (-130 : ℤ) ∧
  |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-68 : ℤ) * |Real.sin x.val| ∧
  |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-68 : ℤ) * |Real.cos x.val| ∧
  (|x.val| ≤ 785 / 1000 → |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.sin x.val| ∧
    |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.cos x.val|) ∧
  (x.val ≠ 0 → Real.sin x.val ≠ 0) ∧ Real.cos x.val ≠ 0 ∧
  (|x.val| < (2 : ℝ) ^ (-900 : ℤ) → S = Pr.of x ∧ C = Pr.of float64One)

/-- A limit of the script: `limit(k)` lies between 0 and `2^-45`. -/
structure Lim (lim : Float64Val) : Prop where
  fin : lim.IsFin
  nonneg : 0 ≤ lim.val
  near : lim.val ≤ (2 : ℝ) ^ (-45 : ℤ)

/-- **Claim (V)** for one passed entry: `v` is a finite number in `[0, lim]`, and the distance `d` of the value of the
card to the true value is at most `v (1 + 2^-30) + 2^-64` times `T`. -/
def Claim (v lim : Float64Val) (d T : ℝ) : Prop :=
  v.IsFin ∧ 0 ≤ v.val ∧ v.val ≤ lim.val ∧
    d ≤ (v.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * T

/-- A true value (or a part of it) beyond the doubles, up to a relative `2^-40`. -/
def Huge (t : ℝ) : Prop := (2 : ℝ) ^ (1024 : ℤ) * (1 - (2 : ℝ) ^ (-40 : ℤ)) ≤ t

/-- A complex number has a part beyond the doubles; `T` is the size against which the kernel measures errors. -/
def HugePart (t : ℂ) (T : ℝ) : Prop :=
  Huge (|t.re| + (2 : ℝ) ^ (-64 : ℤ) * T) ∨ Huge (|t.im| + (2 : ℝ) ^ (-64 : ℤ) * T)

def RowExp : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_exp M x y lim).code = .pass → x.IsFin ∧ y.IsFin ∧
    Claim (o_exp M x y lim).v lim |y.val - Real.exp x.val| (Real.exp x.val)) ∧
  ((o_exp M x y lim).code = .notFinite → x.IsFin → y = .posInf ∧ Huge (Real.exp x.val))

def RowCosh : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_cosh M x y lim).code = .pass → x.IsFin ∧ y.IsFin ∧
    Claim (o_cosh M x y lim).v lim |y.val - Real.cosh x.val| (Real.cosh x.val)) ∧
  ((o_cosh M x y lim).code = .notFinite → x.IsFin → y = .posInf ∧ Huge (Real.cosh x.val))

def RowSin : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_sin M x y lim).code = .pass → x.IsFin ∧ y.IsFin ∧
    Claim (o_sin M x y lim).v lim |y.val - Real.sin x.val| |Real.sin x.val|) ∧
  ((o_sin M x y lim).code = .notFinite → ¬ x.IsFin)

def RowCos : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_cos M x y lim).code = .pass → x.IsFin ∧ y.IsFin ∧
    Claim (o_cos M x y lim).v lim |y.val - Real.cos x.val| |Real.cos x.val|) ∧
  ((o_cos M x y lim).code = .notFinite → ¬ x.IsFin)

def RowTan : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_tan M x y lim).code = .pass → x.IsFin ∧ y.IsFin ∧
    Claim (o_tan M x y lim).v lim |y.val - Real.tan x.val| |Real.tan x.val|) ∧
  ((o_tan M x y lim).code = .notFinite → ¬ x.IsFin)

def RowAcos : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_acos M x y lim).code = .pass → x.IsFin ∧ |x.val| ≤ 1 ∧ y.IsFin ∧
    Claim (o_acos M x y lim).v lim |y.val - Real.arccos x.val| (Real.arccos x.val)) ∧
  ((o_acos M x y lim).code = .notFinite → x.IsFin → 1 < |x.val| ∧ y = .nan)

def RowAsin : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_asin M x y lim).code = .pass → x.IsFin ∧ |x.val| ≤ 1 ∧ y.IsFin ∧
    Claim (o_asin M x y lim).v lim |y.val - Real.arcsin x.val| |Real.arcsin x.val|) ∧
  ((o_asin M x y lim).code = .notFinite → x.IsFin → 1 < |x.val| ∧ y = .nan)

/-- `s` can be the sign bit of the finite number `x`: only for 0 both are possible. -/
def SignBit (s : Bool) (x : Float64Val) : Prop := (x.val < 0 → s = true) ∧ (0 < x.val → s = false)

open Classical in
/-- The angle of the point `(X, Y)` in `[-π, π]`; for `Y = 0`, `X < 0` it is `-π` if `Y` is `-0`. -/
noncomputable def trueAngle (X Y : ℝ) (sY : Bool) : ℝ :=
  if Y = 0 ∧ X < 0 ∧ sY = true then -Real.pi else Complex.arg ⟨X, Y⟩

def RowAngle : Prop := ∀ (X Y y lim : Float64Val) (sX sY sy : Bool), Lim lim →
  SignBit sX X → SignBit sY Y → SignBit sy y →
  ((atan_at M X Y y lim sX sY sy).code = .pass → X.IsFin ∧ Y.IsFin ∧ y.IsFin ∧
    Claim (atan_at M X Y y lim sX sY sy).v lim |y.val - trueAngle X.val Y.val sY| |trueAngle X.val Y.val sY|) ∧
  ((atan_at M X Y y lim sX sY sy).code = .notFinite → ¬ (X.IsFin ∧ Y.IsFin))

def RowLog : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_log M x y lim).code = .pass → x.IsFin ∧ 0 < x.val ∧ y.IsFin ∧
    Claim (o_log M x y lim).v lim |y.val - Real.log x.val| |Real.log x.val|) ∧
  ((o_log M x y lim).code = .notFinite → x.IsFin → (x.val = 0 ∧ y = .negInf) ∨ (x.val < 0 ∧ y = .nan))

def RowLog1p : Prop := ∀ x y lim : Float64Val, Lim lim →
  ((o_log1p M x y lim).code = .pass → x.IsFin ∧ -1 < x.val ∧ y.IsFin ∧
    Claim (o_log1p M x y lim).v lim |y.val - Real.log (1 + x.val)| |Real.log (1 + x.val)|) ∧
  ((o_log1p M x y lim).code = .notFinite → x.IsFin → (x.val = -1 ∧ y = .negInf) ∨ (x.val < -1 ∧ y = .nan))

/-- The absolute error of a passed `log2` is at most `1 + 2^-20`. -/
def RowLog2 : Prop := ∀ x y : Float64Val,
  ((o_log2 M x y).code = .pass → x.IsFin ∧ 0 < x.val ∧ y.IsFin ∧
    |y.val - Real.logb 2 x.val| ≤ 1 + (2 : ℝ) ^ (-20 : ℤ)) ∧
  ((o_log2 M x y).code = .notFinite → x.IsFin → (x.val = 0 ∧ y = .negInf) ∨ (x.val < 0 ∧ y = .nan))

/-- `loss` is 0 or a number of units `2^-1074` from 1 to 16 (the script has 0, 3 and 16 for the modulus). -/
def RowModulus : Prop := ∀ p q y lim loss : Float64Val, Lim lim →
  (loss.IsFin ∧ (loss.val = 0 ∨ 1 ≤ loss.val ∧ loss.val ≤ 16)) →
  ((o_modulus M p q y lim loss).code = .pass → p.IsFin ∧ q.IsFin ∧ y.IsFin ∧
    Claim (o_modulus M p q y lim loss).v lim |y.val - Real.sqrt (p.val ^ 2 + q.val ^ 2)|
      (Real.sqrt (p.val ^ 2 + q.val ^ 2))) ∧
  ((o_modulus M p q y lim loss).code = .byLoss → p.IsFin ∧ q.IsFin ∧ y.IsFin ∧
    |y.val - Real.sqrt (p.val ^ 2 + q.val ^ 2)| ≤ loss.val * etaMin ∧
    Real.sqrt (p.val ^ 2 + q.val ^ 2) ≤ (2 : ℝ) ^ (-1022 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ))) ∧
  ((o_modulus M p q y lim loss).code = .notFinite → p.IsFin → q.IsFin →
    y = .posInf ∧ Huge (Real.sqrt (p.val ^ 2 + q.val ^ 2)))

/-- For `x < 0` a passed exponent is a whole number, and then `x ^ p` of Mathlib is the usual power. If `x` or `p` is not
finite, an entry passes only for `x^0 = 1` and `1^p = 1`; `val` of such a number is 0, so the claim is right there too. -/
def RowPow : Prop := ∀ x p y y0 lim : Float64Val, Lim lim →
  ((o_pow M x p y y0 lim).code = .pass → y.IsFin ∧
    (x.val < 0 → ∃ n : ℤ, p.val = n) ∧
    Claim (o_pow M x p y y0 lim).v lim |y.val - x.val ^ p.val| |x.val ^ p.val|) ∧
  ((o_pow M x p y y0 lim).code = .notFinite → x.IsFin → p.IsFin → y.abs = .posInf ∧
    ((x.val = 0 ∧ p.val < 0) ∨
      (Huge |x.val ^ p.val| ∧ (0 < x.val ^ p.val → y = .posInf) ∧ (x.val ^ p.val < 0 → y = .negInf))))

def RowCexp : Prop := ∀ (a Y : ComplexF) (lim : Float64Val), Lim lim →
  ((o_cexp M a Y lim).code = .pass → a.IsFin ∧ Y.IsFin ∧
    Claim (o_cexp M a Y lim).v lim ‖Y.val - Complex.exp a.val‖ ‖Complex.exp a.val‖) ∧
  ((o_cexp M a Y lim).code = .notFinite → a.IsFin → ¬ Y.IsFin ∧ HugePart (Complex.exp a.val) ‖Complex.exp a.val‖)

/-- Without `alt` the claim is against `cosh b`; with it, the inequality that `holds/covers.py` needs. A passed value is
finite. With `alt` a value that is not finite may be accepted for `|b| > 700` although the true value is a double: then
nothing is claimed of it. -/
def RowCsin : Prop := ∀ (cosine : Bool) (a Y : ComplexF) (lim limB0 : Float64Val) (alt : Bool), Lim lim → Lim limB0 →
  let t := if cosine then Complex.cos a.val else Complex.sin a.val
  let r := o_csin M cosine a Y lim limB0 alt
  (r.code = .pass → a.IsFin ∧ Y.IsFin ∧ (a.2.val = 0 → Y.2.val = 0) ∧
    (alt = false → Claim r.v (if a.2.val = 0 then limB0 else lim) ‖Y.val - t‖ (Real.cosh a.2.val)) ∧
    (alt = true → ‖Y.val - t‖ ≤ 9 * u * Real.cosh a.2.val + 20 * u * ‖t‖)) ∧
  (r.code = .notFinite → a.IsFin → ¬ Y.IsFin ∧
    (HugePart t (Real.cosh a.2.val) ∨ (alt = true ∧ 700 < |a.2.val|)))

open Classical in
/-- The principal root; on the negative axis the sign bit of the imaginary part names the side. -/
noncomputable def trueRoot (c : ℂ) (s : Bool) : ℂ :=
  if c.re < 0 ∧ c.im = 0 ∧ s = true then -(c ^ (1 / 2 : ℂ)) else c ^ (1 / 2 : ℂ)

def RowCsqrt : Prop := ∀ (a Y : ComplexF) (lim : Float64Val) (sa sy : Bool), Lim lim →
  SignBit sa a.2 → SignBit sy Y.2 →
  ((o_csqrt M a Y lim sa sy).code = .pass → a.IsFin ∧ Y.IsFin ∧
    Claim (o_csqrt M a Y lim sa sy).v lim ‖Y.val - trueRoot a.val sa‖ ‖trueRoot a.val sa‖) ∧
  ((o_csqrt M a Y lim sa sy).code = .notFinite → ¬ a.IsFin)

/-- The value `y` is `t` up to a loss of `loss` units `2^-1074` in each part and a rest of `lim T`. -/
def WithLoss (loss lim : ℝ) (y t : ℂ) (T : ℝ) : Prop := ∃ d : ℂ,
  |d.re| ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) ∧ |d.im| ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) ∧
  ‖y - t - d‖ ≤ (lim * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * T

/-- The losses that the script has for products and quotients: 0, 1/2 and 1. -/
def SmallLoss (loss : Float64Val) : Prop := loss.IsFin ∧ (loss.val = 0 ∨ loss.val = 1 / 2 ∨ loss.val = 1)

def RowCmul : Prop := ∀ (acx bcx : Bool) (a b Y : ComplexF) (lim limReal loss : Float64Val),
  Lim lim → Lim limReal → SmallLoss loss →
  let r := o_cmul M acx bcx a b Y lim limReal loss
  let used := if acx = false ∨ bcx = false then limReal else lim
  (r.code = .pass → a.IsFin ∧ b.IsFin ∧ Y.IsFin ∧
    Claim r.v used ‖Y.val - a.val * b.val‖ (‖a.val‖ * ‖b.val‖)) ∧
  (r.code = .byLoss → a.IsFin ∧ b.IsFin ∧ Y.IsFin ∧
    WithLoss loss.val used.val Y.val (a.val * b.val) (‖a.val‖ * ‖b.val‖)) ∧
  (r.code = .notFinite → a.IsFin → b.IsFin →
    (¬ Y.1.IsFin ∧ Huge (|(a.val * b.val).re| + (2 : ℝ) ^ (-64 : ℤ) * (‖a.val‖ * ‖b.val‖))) ∨
    (¬ Y.2.IsFin ∧ Huge (|(a.val * b.val).im| + (2 : ℝ) ^ (-64 : ℤ) * (‖a.val‖ * ‖b.val‖))))

def RowCdiv : Prop := ∀ (recip bcx : Bool) (a b Y : ComplexF) (lim limReal limB0 loss : Float64Val),
  Lim lim → Lim limReal → Lim limB0 → SmallLoss loss →
  let r := o_cdiv M recip bcx a b Y lim limReal limB0 loss
  let z : ComplexF := if recip then (float64One, float64Zero) else a
  let used := if z.2.val = 0 ∧ b.2.val = 0 then limB0 else if recip = false ∧ bcx = false then limReal else lim
  (r.code = .pass → z.IsFin ∧ b.IsFin ∧ b.val ≠ 0 ∧ Y.IsFin ∧ (z.2.val = 0 → b.2.val = 0 → Y.2.val = 0) ∧
    Claim r.v used ‖Y.val - z.val / b.val‖ ‖z.val / b.val‖) ∧
  (r.code = .byLoss → z.IsFin ∧ b.IsFin ∧ b.val ≠ 0 ∧ b.2.val = 0 ∧ Y.IsFin ∧ (z.2.val = 0 → Y.2.val = 0) ∧
    WithLoss loss.val used.val Y.val (z.val / b.val) ‖z.val / b.val‖) ∧
  (r.code = .notFinite → z.IsFin → b.IsFin → ¬ Y.IsFin ∧
    (b.val = 0 ∨ HugePart (z.val / b.val) ‖z.val / b.val‖))

/-! ## Facts for several of the later files -/

variable {M}

/-- **A passed entry keeps its need.** The script passes `lim = limit(k)`, which is `k u (1 - 2^-10)` with one rounding
(at most a factor `1 + u`), `k ≥ 1`. Then the error is at most `k u`. -/
theorem need_of_claim {v lim : Float64Val} {d T k : ℝ} (h : Claim v lim d T) (hT : 0 ≤ T) (hk : 1 ≤ k)
    (hl : lim.val ≤ k * u * (1 - (2 : ℝ) ^ (-10 : ℤ)) * (1 + u)) : d ≤ k * u * T := by
  obtain ⟨-, v0, vl, hd⟩ := h
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ hT)
  have e1 : (2 : ℝ) ^ (-64 : ℤ) = u / 2048 := by unfold u; norm_num
  have e2 : (1 - (2 : ℝ) ^ (-10 : ℤ)) * (1 + u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) ≤ 1 - 1 / 2048 := by unfold u; norm_num
  have ku : 0 ≤ k * u := mul_nonneg (by linarith) u_nonneg
  have a1 := mul_le_mul_of_nonneg_right (vl.trans hl) (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ))
  have a2 := mul_le_mul_of_nonneg_left e2 ku
  have a3 := mul_le_mul_of_nonneg_right hk u_nonneg
  have a4 : v.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) ≤ k * u * (1 - 1 / 2048) :=
    a1.trans (le_trans (le_of_eq (by ring)) a2)
  rw [e1]
  generalize v.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) = w at a4 ⊢
  clear a1 a2 e2 e1 hd hl vl v0
  linarith

/-- An exact double in the text. -/
lemma lit_exact {x : ℝ} (h : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  obtain ⟨a, b⟩ := Common.lit_val M h.2
  exact ⟨a, b.trans (rn_of_isFloat64 M h)⟩

/-- A small whole number in the text. -/
lemma lit_int {n : ℤ} (h : |n| ≤ 2 ^ 53 - 1) : (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n :=
  lit_exact (isFloat64_int h)

lemma fc_pow2_exact {n : ℤ} (lo : -1074 ≤ n) (hi : n ≤ 1023) :
    (fc_pow2 M n).IsFin ∧ (fc_pow2 M n).val = (2 : ℝ) ^ n := lit_exact (isFloat64_zpow lo hi)

/-- The constants of the script are doubles. -/
lemma dbl_exact {q : ℤ × ℤ} (h : |q.1| ≤ 2 ^ 53 - 1) (lo : -1074 ≤ q.2) (hi : q.2 ≤ 971) :
    (dbl M q).IsFin ∧ (dbl M q).val = (q.1 : ℝ) * (2 : ℝ) ^ q.2 := lit_exact (isFloat64_dyadic h lo hi)

lemma abs_sub_rintZ_le (x : ℝ) : |x - rintZ x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h2 := Int.floor_add_fract x
  unfold rintZ
  rw [abs_le]
  split_ifs with c1 c2 c3 <;> push_cast <;> constructor <;> linarith

/-- `rint` of a double below `2^52`: a whole number at a distance of at most 1/2, without rounding. -/
theorem rint_spec {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ 2 ^ 52) :
    (rint M x).IsFin ∧ (rint M x).val = toInt (rint M x) ∧ toInt (rint M x) = rintZ x.val ∧
      |x.val - toInt (rint M x)| ≤ 1 / 2 := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hx
  rw [val_finite] at h ⊢
  have near := abs_sub_rintZ_le v
  have size : |rintZ v| ≤ 2 ^ 53 - 1 := by
    have h1 : |(rintZ v : ℝ)| ≤ 2 ^ 52 + 1 := by
      have := abs_sub_abs_le_abs_sub (rintZ v : ℝ) v
      rw [abs_sub_comm] at this; linarith
    have h2 : |rintZ v| ≤ 2 ^ 52 + 1 := by exact_mod_cast h1
    exact h2.trans (by norm_num)
  obtain ⟨a, b⟩ := lit_int (M := M) size
  have c : toInt (rint M (.finite v hv)) = rintZ v := by
    change ⌊(lit M (rintZ v : ℝ)).val⌋ = _
    rw [b, Int.floor_intCast]
  rw [c]
  exact ⟨a, b, rfl, near⟩

lemma rintZ_neg (x : ℝ) : rintZ (-x) = -rintZ x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h2 := Int.floor_add_fract x
  have par : ∀ n : ℤ, Even (-n - 1) ↔ ¬ Even n := fun n => by
    rw [Int.even_sub, even_neg]; simp
  rcases eq_or_lt_of_le h0 with h | h
  · -- a whole number
    have e : x = (⌊x⌋ : ℝ) := by linarith
    rw [e, ← Int.cast_neg]
    have w : ∀ n : ℤ, rintZ (n : ℝ) = n := fun n => by unfold rintZ; simp
    rw [w, w]
  · have f : ⌊-x⌋ = -⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have g : Int.fract (-x) = 1 - Int.fract x := by
      have := Int.floor_add_fract (-x)
      rw [f] at this; push_cast at this; linarith
    unfold rintZ
    rw [f, g]
    by_cases c1 : Int.fract x < 1 / 2
    · rw [if_pos c1, if_neg (by linarith), if_pos (by linarith)]; ring
    · by_cases c2 : 1 / 2 < Int.fract x
      · rw [if_neg c1, if_pos c2, if_pos (by linarith)]; ring
      · rw [if_neg c1, if_neg c2, if_neg (by linarith), if_neg (by linarith)]
        by_cases c3 : Even ⌊x⌋
        · rw [if_pos c3, if_neg (by rw [par]; simpa using c3)]; ring
        · rw [if_neg c3, if_pos ((par _).2 c3)]; ring

/-- `fc_E` of `-x` has the opposite `k`. `ref_cosh` uses it: it scales both parts with the `k` of the first. -/
theorem fc_E_neg_fst {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ 746) :
    (fc_E M (Pr.of x.neg)).1 = -(fc_E M (Pr.of x)).1 := by
  obtain ⟨fc, vc⟩ := dbl_exact (M := M) (q := INV_LN2) (by norm_num [INV_LN2]) (by norm_num [INV_LN2])
    (by norm_num [INV_LN2])
  have c2 : |(dbl M INV_LN2).val| ≤ 2 := by rw [vc]; norm_num [INV_LN2, abs_of_pos]
  have key : ∀ y : Float64Val, y.IsFin → |y.val| ≤ 746 →
      (fc_E M (Pr.of y)).1 = rintZ (M.rn (y.val * (dbl M INV_LN2).val)) := by
    intro y hy hs
    have p : |y.val * (dbl M INV_LN2).val| ≤ 1492 := by
      rw [abs_mul]
      have := mul_le_mul hs c2 (abs_nonneg _) (by norm_num); linarith
    have fm : (M.mul_rn y (dbl M INV_LN2)).IsFin := mul_fin hy fc (by linarith [ten_pow_100_le_omegaMax])
    have vm := mul_rn_val M fm
    have r : |M.rn (y.val * (dbl M INV_LN2).val)| ≤ 1492 :=
      abs_rn_le_of_abs_le M (by simpa using isFloat64Unbounded_int (n := 1492) (by norm_num)) p
    have s := (rint_spec (M := M) fm (by rw [vm]; linarith)).2.2.1
    rw [vm] at s
    exact s
  rw [key x hx h, key x.neg (isFin_neg_iff.2 hx) (by rw [val_neg, abs_neg]; exact h), val_neg, neg_mul, rn_neg, rintZ_neg]

/-- A quotient that is at most a limit, with a numerator `≥ 0` (or `+∞`, or not a number) and a divisor `> 0`: all is
finite, and one rounding is left. This is how a finite `v` gives back finite numbers. -/
theorem quotient_of_le {n d lim : Float64Val} (hn : NonNegOrInf n) (hd : d.IsFin) (d0 : 0 < d.val) (hl : lim.IsFin)
    (h : (M.div_rn n d).le lim) :
    n.IsFin ∧ (M.div_rn n d).IsFin ∧ 0 ≤ (M.div_rn n d).val ∧ (M.div_rn n d).val ≤ lim.val ∧
      |(M.div_rn n d).val - n.val / d.val| ≤ u * (n.val / d.val) + etaMin / 2 := by
  obtain ⟨l, hl', rfl⟩ := exists_finite_of_isFin hl
  obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hd
  change 0 < w at d0
  have fn : n.IsFin := by
    rcases n with ⟨x, hx⟩ | _ | _ | _
    · trivial
    · rw [M.div_rn_posInf_fin_ne _ hw d0.ne', if_pos d0] at h; exact h.elim
    · exact absurd rfl hn.1
    · rw [M.div_rn_nan_left] at h; exact h.elim
  have n0 := hn.2 fn
  have q0 : 0 ≤ n.val / w := div_nonneg n0 d0.le
  have ff : (M.div_rn n (.finite w hw)).IsFin := by
    rw [div_rn_finite M fn hd (by exact d0.ne')] at h ⊢
    unfold roundRNVal at h ⊢
    split_ifs at h ⊢ with h1 h2
    · trivial
    · exact h.elim
    · have z : n.val / w = 0 := le_antisymm (not_lt.1 h2) q0
      exact absurd (by change |M.rn (n.val / w)| ≤ omegaMax; rw [z, rn_zero, abs_zero]; exact omegaMax_nonneg) h1
  have err := div_err (M := M) fn hd ff
  rw [abs_of_nonneg (show 0 ≤ n.val / (Float64Val.finite w hw).val from q0)] at err
  refine ⟨fn, ff, ?_, ?_, err⟩
  · rw [div_rn_val M fn hd ff]; exact rn_nonneg M q0
  · obtain ⟨x, hx, e⟩ := exists_finite_of_isFin ff
    rw [e] at h ⊢; exact h

lemma judge_pass {v lim : Float64Val} (hl : lim.IsFin) (h : (judge v lim).code = .pass) :
    v.le lim ∧ (judge v lim).v = v := by
  obtain ⟨l, hl', rfl⟩ := exists_finite_of_isFin hl
  by_cases c : v = .nan
  · subst c
    simp [judge, Float64Val.le] at h
  · refine ⟨?_, by simp [judge, c]⟩
    by_contra h1
    simp [judge, c, h1] at h

lemma feq_zero_iff {x : Float64Val} : feq x float64Zero ↔ x.IsFin ∧ x.val = 0 := by
  rcases x with ⟨v, hv⟩ | _ | _ | _ <;>
    simp [feq, Float64Val.le, float64Zero, Float64Val.IsFin, Float64Val.val, le_antisymm_iff]

end Common.FunctionCheck

#print axioms Common.FunctionCheck.need_of_claim
#print axioms Common.FunctionCheck.rint_spec
#print axioms Common.FunctionCheck.fc_E_neg_fst
#print axioms Common.FunctionCheck.quotient_of_le
