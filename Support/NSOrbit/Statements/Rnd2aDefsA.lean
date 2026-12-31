import NSOrbit.Statements.JoinSec5B
import NSOrbit.Statements.OutsideFactsV5

open scoped BigOperators Classical
namespace NSOrbit
namespace Rnd2aDefs

noncomputable def f64 (x : ℝ) : Float64Val := if h : IsFloat64 x then .finite x h else .nan

noncomputable def lit (M : ArithModel) (x : ℝ) : Float64Val := roundRNVal M.rn M.rn_mem x

lemma isFloat64_dyadic (m e : ℤ) (hm : |m| ≤ (2 : ℤ) ^ 53 - 1) (h1 : (-1074 : ℤ) ≤ e) (h2 : e ≤ 970) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := by
  refine ⟨⟨m, e, hm, h1, rfl⟩, ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have hm' : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
    have h4 : ((|m| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast (show |m| ≤ (2 : ℤ) ^ 53 by omega)
    rw [Int.cast_abs] at h4; exact h4.trans (by norm_num)
  have h6 : |(m : ℝ) * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_pos hpos, show (1023 : ℤ) = 53 + 970 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul hm' (zpow_le_zpow_right₀ (by norm_num) h2) hpos.le (by positivity)
  exact h6.trans ((abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1023)) ▸
    (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2)
lemma f64_dyadic (m e : ℤ) (hm : |m| ≤ (2 : ℤ) ^ 53 - 1) (h1 : (-1074 : ℤ) ≤ e) (h2 : e ≤ 970) :
    f64 ((m : ℝ) * (2 : ℝ) ^ e) = .finite ((m : ℝ) * (2 : ℝ) ^ e) (isFloat64_dyadic m e hm h1 h2) := dif_pos _

def fLt : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => x < y | .negInf, .finite _ _ | .negInf, .posInf | .finite _ _, .posInf => True | _, _ => False

def fLe : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => x ≤ y | .negInf, .finite _ _ | .negInf, .negInf | .negInf, .posInf | .finite _ _, .posInf | .posInf, .posInf => True | _, _ => False

def fEq : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => x = y | .posInf, .posInf | .negInf, .negInf => True | _, _ => False

noncomputable def rintZ (x : ℝ) : ℤ :=
  if Int.fract x < 1 / 2 then ⌊x⌋ else if 1 / 2 < Int.fract x then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

noncomputable def rintF : Float64Val → Float64Val | .finite x _ => f64 (rintZ x : ℝ) | v => v

noncomputable def double2ll : Float64Val → ℤ
  | .finite x _ => max (-(2 : ℤ) ^ 63) (min ((2 : ℤ) ^ 63 - 1) (rintZ x))
  | .posInf => (2 : ℤ) ^ 63 - 1 | _ => -(2 : ℤ) ^ 63

def u32 (z : ℤ) : ℕ := (z % (2 : ℤ) ^ 32).toNat

def u128 (z : ℤ) : ℤ := z % (2 : ℤ) ^ 128

def umulhi (x y : ℕ) : ℕ := x * y / 2 ^ 32

noncomputable def pow2i (e : ℤ) : Float64Val :=
  let b := (e + 1023) % 4096; let E := b % 2048
  if E = 0 then float64Zero else if E = 2047 then (if b < 2048 then .posInf else .negInf)
  else if b < 2048 then f64 ((2 : ℝ) ^ (E - 1023)) else (f64 ((2 : ℝ) ^ (E - 1023))).neg
lemma pow2i_eq (e : ℤ) (h1 : (-1022 : ℤ) ≤ e) (h2 : e ≤ 1023) :
    pow2i e = .finite ((2 : ℝ) ^ e) (RoundingBallsAux.isFloat64_zpow e (by omega) h2) := by
  have hb : (e + 1023) % 4096 = e + 1023 := by omega
  have hE : (e + 1023) % 2048 = e + 1023 := by omega
  simp only [pow2i, hb, hE, show e + 1023 ≠ 0 by omega, show e + 1023 ≠ 2047 by omega,
    show e + 1023 < 2048 by omega, if_true, if_false, show e + 1023 - 1023 = e by omega]; exact dif_pos _

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def nParts (cx : Bool) : ℕ := if cx then 2 else 1

def coprimeDescending (candidates : List ℕ) (count : ℕ) (avoid : List ℕ) : List ℕ :=
  candidates.foldl (fun kept n =>
    if kept.length = count then kept
    else if (avoid.all fun q => Nat.gcd n q == 1) && (kept.all fun q => Nat.gcd n q == 1) then kept ++ [n]
    else kept) []

def hasRootOfMinusOne (n : ℕ) : Bool := (List.range n).any fun x => (x * x + 1) % n == 0

def realModuli : List ℕ := coprimeDescending ((List.range 255).map fun i => 256 - i) 40 []

def splitModuli : List ℕ :=
  coprimeDescending (((List.range 127).map fun i => 255 - 2 * i).filter hasRootOfMinusOne) 22 []

def inertModuli : List ℕ := coprimeDescending ((List.range 255).map fun i => 256 - i) 18 splitModuli

def prefixProduct (moduli : List ℕ) (count : ℕ) : ℕ := (moduli.take count).prod

def tripleLt (s t : ℕ × ℕ × ℕ) : Bool :=
  decide (s.1 < t.1) || (s.1 == t.1 && (decide (s.2.1 < t.2.1) || (s.2.1 == t.2.1 && decide (s.2.2 < t.2.2))))

def chooseModuli (bits : ℕ) (cplx : Bool) : Option (List (ℕ × ℕ)) :=
  let need := 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20)
  if cplx = false then
    ((List.range (realModuli.length + 1)).find? fun count => decide (need ≤ prefixProduct realModuli count)).map
      fun count => (realModuli.take count).map fun p => (p, 0)
  else
    let admissible := ((List.range (splitModuli.length + 1)).flatMap fun a =>
      (List.range (inertModuli.length + 1)).map fun b => (2 * a + 3 * b, a, b)).filter
        fun t => decide (need ≤ prefixProduct splitModuli t.2.1 * prefixProduct inertModuli t.2.2)
    (admissible.foldl (fun (best : Option (ℕ × ℕ × ℕ)) t => match best with
        | none => some t
        | some s => if tripleLt t s then some t else some s) none).map
      fun t => ((splitModuli.take t.2.1).map fun p => (p, 1)) ++ ((inertModuli.take t.2.2).map fun p => (p, 2))

structure ModuliPlan where
  bits : ℕ
  cplx : Bool
  moduli : List (ℕ × ℕ)

def moduliPlan (bits : ℕ) (cplx : Bool) : Option ModuliPlan := (chooseModuli bits cplx).map fun l => ⟨bits, cplx, l⟩

def squareRootOfMinusOne (p : ℕ) : ℕ := ((List.range p).find? fun x => (x * x + 1) % p == 0).getD 0

def invMod (a p : ℕ) : ℕ := ((List.range p).find? fun x => a * x % p == 1 % p).getD 0

def lift (p : ℕ) : ℕ := ceilDiv (2 ^ 31 - 256) p * p

def digit38 (w l : ℕ) : ℕ := w / 2 ^ (38 * l) % 2 ^ 38
namespace ModuliPlan
variable (P : ModuliPlan)
def nMod : ℕ := P.moduli.length
def modulus (m : ℕ) : ℕ := (P.moduli.getD m (1, 0)).1
def kind (m : ℕ) : ℕ := (P.moduli.getD m (1, 0)).2

def product : ℕ := (P.moduli.map Prod.fst).prod

def nDigits : ℕ := max 2 (ceilDiv (Nat.size P.product) 38)

def nChan : ℕ := (P.moduli.map fun x => x.2 + 1).sum

def Tests : Prop :=
  (P.moduli.map Prod.fst).Pairwise Nat.Coprime ∧ (∀ x ∈ P.moduli, x.1 ≤ 256) ∧ P.nMod ≤ 48 ∧
  2 ^ (P.bits + 9) + 2 ^ (P.bits - 11) ≤ P.product ∧
  (P.moduli.map fun x => x.1 * (x.2 + 1)).sum < 2 ^ 15 ∧ P.nDigits ≤ 7

def KindsOK : Prop :=
  ∀ x ∈ P.moduli, 2 ≤ x.1 ∧
    (P.cplx = false → x.2 = 0) ∧ (P.cplx = true → x.2 = 1 ∨ x.2 = 2) ∧
    (x.2 = 1 → x.1 % 2 = 1 ∧ (squareRootOfMinusOne x.1 * squareRootOfMinusOne x.1 + 1) % x.1 = 0)

def rootJ (m : ℕ) : ℕ := if P.kind m = 1 then squareRootOfMinusOne (P.modulus m) else 0

def magic (m : ℕ) : ℕ := ceilDiv (2 ^ 32) (P.modulus m)

def byteW (m t : ℕ) : ℕ := ∑ y ∈ Finset.range 4, (256 ^ (4 * t + y) % P.modulus m) * 2 ^ (8 * y)

def byteWJ (m t : ℕ) : ℕ :=
  ∑ y ∈ Finset.range 4, (P.rootJ m * (256 ^ (4 * t + y) % P.modulus m) % P.modulus m) * 2 ^ (8 * y)

def offRe (W m : ℕ) : ℕ := ((-((2 : ℤ) ^ (32 * W - 1))) % (P.modulus m : ℤ)).toNat + P.modulus m / 2

def offPlus (W m : ℕ) : ℕ :=
  (if P.kind m = 1 then ((-(1 + (P.rootJ m : ℤ)) * (2 : ℤ) ^ (32 * W - 1)) % (P.modulus m : ℤ)).toNat
    else ((-2 * (2 : ℤ) ^ (32 * W - 1)) % (P.modulus m : ℤ)).toNat) + P.modulus m / 2

def offMinus (W m : ℕ) : ℕ :=
  ((((P.rootJ m : ℤ) - 1) * (2 : ℤ) ^ (32 * W - 1)) % (P.modulus m : ℤ)).toNat + P.modulus m / 2 +
    P.modulus m * ceilDiv (2 ^ 20) (P.modulus m)

def crtWeight (m : ℕ) (im : Bool) : ℕ :=
  let p := P.modulus m; let cofactor := P.product / p; let w := cofactor * invMod cofactor p % P.product
  if P.kind m = 1 then
    (if im then w * invMod (2 * P.rootJ m) p % P.product else w * invMod 2 p % P.product)
  else w

noncomputable def crtDigit (m : ℕ) (im : Bool) (l : ℕ) : Float64Val := f64 (digit38 (P.crtWeight m im) l : ℝ)

noncomputable def prodDigit (l : ℕ) : Float64Val := f64 (digit38 P.product l : ℝ)

noncomputable def quot (Lb : ArithLibsV5) (y : ℕ) : Float64Val :=
  if y + 1 ≤ P.nDigits then f64 (Lb.intDivFloat ((2 : ℤ) ^ (38 * (P.nDigits - 1 - y))) (P.product : ℤ))
  else float64Zero
end ModuliPlan

structure NearestInt where
  v : ℤ
  n : ℤ
  rest : Float64Val
  y : Float64Val

noncomputable def nearestInt128 (M : ArithModel) (x f : Float64Val) : NearestInt :=
  let q := M.mul_rn x f
  let y := rintF q
  let rest0 := M.sub_rn q y
  let rest := if fLt q.abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧ ¬ fEq x float64Zero then f64 ((2 : ℝ) ^ (-400 : ℤ)) else rest0
  let y1 := rintF (M.mul_rn y (f64 ((2 : ℝ) ^ (-63 : ℤ))))
  let y0 := M.fma_rn y1.neg (f64 ((2 : ℝ) ^ (63 : ℤ))) y
  ⟨u128 (double2ll y1 * (2 : ℤ) ^ 63 + double2ll y0), rintZ q.val, rest, y⟩

noncomputable def nearestNone : NearestInt := ⟨0, 0, float64Zero, float64Zero⟩

structure Row where
  cx : Bool
  inner : ℕ
  hi : ℕ → Float64Val
  lo : Option (ℕ → Float64Val)
  innerExp : Option (ℕ → ℤ)
  innerSign : ℤ

def Row.nVals (R : Row) : ℕ := R.inner * nParts R.cx

def Row.shift (R : Row) (a : ℕ) : ℤ :=
  match R.innerExp with | none => 0 | some p => R.innerSign * p (a / nParts R.cx)

noncomputable def Row.exact (R : Row) (a : ℕ) : ℝ :=
  (R.hi a).val + (match R.lo with | none => 0 | some l => (l a).val)

noncomputable def rowSize (M : ArithModel) (R : Row) (a : ℕ) : Float64Val :=
  let size0 := (R.hi a).abs
  let size1 := match R.lo with | none => size0 | some l => M.add_ru size0 (l a).abs
  match R.innerExp with | none => size1 | some _ => M.mul_ru size1 (pow2i (R.shift a))

noncomputable def rowSquareSum (M : ArithModel) (R : Row) (first step : ℕ) : Float64Val :=
  ((List.range R.nVals).filter fun a => a % step = first).foldl
    (fun sq a => M.fma_ru (rowSize M R a) (rowSize M R a) sq) float64Zero

def warpStep (M : ArithModel) (stride : ℕ) (s : ℕ → Float64Val) : ℕ → Float64Val :=
  fun k => M.add_ru (s k) (s (k ^^^ stride))

def warpSumRU (M : ArithModel) (s : ℕ → Float64Val) : ℕ → Float64Val :=
  warpStep M 1 (warpStep M 2 (warpStep M 4 (warpStep M 8 (warpStep M 16 s))))

noncomputable def blockSumRU (M : ArithModel) (s : ℕ → Float64Val) : Float64Val :=
  let perWarp : ℕ → Float64Val := fun w => warpSumRU M (fun lane => s (32 * w + lane)) 0
  warpSumRU M (fun k => if k < 8 then perWarp k else float64Zero) 0

noncomputable def rowNorm (M : ArithModel) (Lb : ArithLibsV5) (R : Row) : Float64Val :=
  if R.nVals ≤ 2048 then Lb.sqrt_ru (warpSumRU M (fun lane => rowSquareSum M R lane 32) 0)
  else Lb.sqrt_ru (blockSumRU M fun t => rowSquareSum M R t 256)

def NormModerate (M : ArithModel) (norm : Float64Val) : Prop := fLt norm (lit M ((10 : ℝ) ^ (105 : ℕ)))

def nWords (bits : ℕ) : ℕ := if 62 < bits then ceilDiv (bits + 2) 32 else 2

def Row.ex (R : Row) (s : ℤ) (a : ℕ) : ℤ := s + R.shift a

noncomputable def rowNearHi (M : ArithModel) (R : Row) (s : ℤ) (a : ℕ) : NearestInt :=
  nearestInt128 M (R.hi a) (pow2i (R.ex s a))

noncomputable def rowNearLo (M : ArithModel) (R : Row) (s : ℤ) (a : ℕ) : NearestInt :=
  match R.lo with | none => nearestNone | some l => nearestInt128 M (l a) (pow2i (R.ex s a))

noncomputable def rowRestEntry (M : ArithModel) (R : Row) (s : ℤ) (a : ℕ) : Float64Val :=
  M.add_ru (rowNearHi M R s a).rest.abs (rowNearLo M R s a).rest.abs

noncomputable def rowPartial (M : ArithModel) (R : Row) (s : ℤ) (blk : ℕ) : Float64Val :=
  warpSumRU M (fun lane =>
    (((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e => (List.range (nParts R.cx)).map fun c =>
        (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter fun a => a < R.nVals).foldl
      (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero) 0

def padded128 (inner : ℕ) : ℕ := ceilDiv inner 128 * 128

noncomputable def rowRho (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (s : ℤ) (norm : Float64Val) : Float64Val :=
  let S := (List.range (ceilDiv (padded128 R.inner) 512)).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
  if fLt float64Zero S ∨ fLt float64Zero norm then
    M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)
  else S

noncomputable def rowWordV (M : ArithModel) (R : Row) (s : ℤ) (conj : Bool) (a : ℕ) : ℤ :=
  if a < R.nVals then
    let v := u128 ((rowNearHi M R s a).v + (rowNearLo M R s a).v)
    if R.cx ∧ a % 2 = 1 ∧ conj then u128 (-v) else v
  else 0

def offsetWord (W : ℕ) (z : ℤ) (t : ℕ) : ℕ := (u128 (z + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32).toNat

structure RowInts where
  cx : Bool
  inner : ℕ
  bits : ℕ
  rowExp : ℤ
  norm : Float64Val
  restBefore : Float64Val
  rest : Float64Val
  intNorm : Float64Val
  n : ℕ → ℤ
  word : ℕ → ℕ → ℕ
  outHi : ℕ → Float64Val
  outLo : ℕ → Float64Val

noncomputable def rowExpOf (M : ArithModel) (bits : ℕ) (norm : Float64Val) (given : Option ℤ) : ℤ :=
  match given with | some s => s | none => JoinSec5B.storeRowExp M bits norm

noncomputable def toIntegers (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ) (given : Option ℤ)
    (quantise conj : Bool) : RowInts :=
  let norm := rowNorm M Lb R; let s := rowExpOf M bits norm given; let rho := rowRho M Lb R s norm
  let intNorm := M.add_ru (M.mul_ru norm (pow2i s)) rho; let rest := M.mul_ru rho (pow2i (-s))
  { cx := R.cx, inner := R.inner, bits := bits, rowExp := s
    norm := if quantise then M.mul_rn (M.add_rn norm rest) float64OneAddPow2Neg50 else norm
    restBefore := rest
    rest := if quantise then float64Zero else rest
    intNorm := intNorm
    n := fun a => (rowNearHi M R s a).n + (rowNearLo M R s a).n
    word := fun a t => offsetWord (nWords bits) (rowWordV M R s conj a) t
    outHi := fun a => if quantise then M.mul_rn (rowNearHi M R s a).y (pow2i (-R.ex s a)) else R.hi a
    outLo := fun a => match R.lo with
      | none => float64Zero
      | some l => if quantise then M.mul_rn (rowNearLo M R s a).y (pow2i (-R.ex s a)) else l a }

def ToIntegersNoReport (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ) (given : Option ℤ) : Prop :=
  let norm := rowNorm M Lb R; let s := rowExpOf M bits norm given
  24 ≤ bits ∧ bits ≤ 124 ∧
  (match R.innerExp with | none => True | some p => ∀ k < R.inner, |p k| ≤ 500) ∧
  NormModerate M norm ∧ s ≤ 480 ∧ -480 ≤ s ∧
  fLe (M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm)) (pow2i bits)

def byteOf (w y : ℕ) : ℕ := w / 2 ^ (8 * y) % 2 ^ 8

def dp4a (a b c : ℕ) : ℕ := (c + ∑ y ∈ Finset.range 4, byteOf a y * byteOf b y) % 2 ^ 32

def dotBytes (W : ℕ) (x w : ℕ → ℕ) (acc : ℕ) : ℕ := (List.range W).foldl (fun acc t => dp4a (x t) (w t) acc) acc

def centredMod (x p magic : ℕ) : ℕ := u32 ((x : ℤ) - (umulhi x magic : ℤ) * p - (p / 2 : ℕ))

def int8 (r : ℕ) : ℤ := if r % 256 < 128 then ((r % 256 : ℕ) : ℤ) else ((r % 256 : ℕ) : ℤ) - 256

def emitResidues (P : ModuliPlan) (W m : ℕ) (re im : ℕ → ℕ) : List ℤ :=
  let out : ℤ → ℤ := fun x => int8 (centredMod (u32 x) (P.modulus m) (P.magic m))
  if P.cplx = false then [int8 (centredMod (dotBytes W re (P.byteW m) (P.offRe W m)) (P.modulus m) (P.magic m))]
  else if P.kind m = 1 then
    let r : ℤ := dotBytes W re (P.byteW m) 0; let i : ℤ := dotBytes W im (P.byteWJ m) 0
    [out (r + i + P.offPlus W m), out (r - i + P.offMinus W m)]
  else
    let r : ℤ := dotBytes W re (P.byteW m) 0; let i : ℤ := dotBytes W im (P.byteW m) 0
    [out (r + P.offRe W m), out (i + P.offRe W m), out (r + i + P.offPlus W m)]

abbrev ResidueRow := ℕ → ℕ → List ℤ

def RowInts.residues (P : ModuliPlan) (A : RowInts) : ResidueRow := fun m k =>
  emitResidues P (nWords A.bits) m (A.word (k * nParts A.cx)) (A.word (k * nParts A.cx + 1))

def negInt8 (r : ℤ) : ℤ := if r = -128 then -128 else -r

def negateColumns (neg : List ℕ) (c0 inner : ℕ) (x : ResidueRow) : ResidueRow := fun m k =>
  if k < inner ∧ c0 + k ∈ neg then (x m k).map negInt8 else x m k

def residueLaunch (p : ℕ) (prev : Option ℕ) (terms : List (ℤ × ℤ)) : ℕ :=
  let s := (terms.map fun t => t.1 * t.2).sum
  let x := u32 (s + lift p)
  let r := u32 ((x : ℤ) - (umulhi x (2 ^ 32 / p) : ℤ) * p)
  let r := min r (u32 ((r : ℤ) - p))
  let r := match prev with | none => r | some c => min (u32 ((r : ℤ) + c)) (u32 ((r : ℤ) + c - p))
  r % 256

def residueSum (p : ℕ) (launches : List (List (ℤ × ℤ))) : ℕ :=
  (launches.foldl (fun (b : Option ℕ) t => some (residueLaunch p b t)) none).getD 0

def launchStep : ℕ := 131056 / 128 * 128

def modularLaunches (K : ℕ) (x y : ℕ → ℤ) : List (List (ℤ × ℤ)) :=
  (List.range (ceilDiv K launchStep)).map fun i =>
    (List.range (min launchStep (K - i * launchStep))).map fun k => (x (i * launchStep + k), y (i * launchStep + k))

def modularTile (P : ModuliPlan) (K : ℕ) (x y : ResidueRow) (m c : ℕ) : ℕ :=
  residueSum (P.modulus m) (modularLaunches K (fun k => (x m k).getD c 0) (fun k => (y m k).getD c 0))

noncomputable def u32ToDouble (M : ArithModel) (c : ℕ) : Float64Val :=
  M.sub_rn (f64 ((2 : ℝ) ^ (52 : ℕ) + (c : ℝ))) (f64 ((2 : ℝ) ^ (52 : ℕ)))

def channelFactor (P : ModuliPlan) (res : ℕ → ℕ → ℕ) (m : ℕ) (im : Bool) : ℕ :=
  let q := P.modulus m
  if P.cplx = false then res m 0
  else if P.kind m = 2 then
    (if im then res m 2 + 2 * q - res m 0 - res m 1 else res m 0 + q - res m 1)
  else (if im then res m 0 + q - res m 1 else res m 0 + res m 1)

noncomputable def accumulateDigits (M : ArithModel) (P : ModuliPlan) (res : ℕ → ℕ → ℕ) (im : Bool) (l : ℕ) : Float64Val :=
  (List.range P.nMod).foldl
    (fun S m => M.fma_rn (u32ToDouble M (channelFactor P res m im)) (P.crtDigit m im l) S) float64Zero

structure CrtOut where
  q : Float64Val
  a : ℕ → Float64Val
  h : Float64Val
  m : Float64Val
  r : Float64Val
  fail : Prop
  outHi : Float64Val
  outLo : Float64Val
  out3 : Float64Val

noncomputable def crtFinish (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (S : ℕ → Float64Val)
    (bound sc1 sc2 cHi cLo : Float64Val) : CrtOut :=
  let L := P.nDigits
  let below := if 2 < L then M.mul_rn (S (L - 3)) (P.quot Lb 2) else float64Zero
  let q := rintF (M.fma_rn (S (L - 1)) (P.quot Lb 0) (M.fma_rn (S (L - 2)) (P.quot Lb 1) below))
  let a0 : ℕ → Float64Val := fun l => M.fma_rn q.neg (P.prodDigit l) (S l)
  let a := (List.range (L - 1)).foldl (fun (a : ℕ → Float64Val) l =>
    let carry := rintF (M.mul_rn (a l) (f64 ((2 : ℝ) ^ (-38 : ℤ))))
    let a' := Function.update a l (M.fma_rn carry.neg (f64 ((2 : ℝ) ^ (38 : ℤ))) (a l))
    Function.update a' (l + 1) (M.add_rn (a' (l + 1)) carry)) a0
  let hmr := (List.range (L - 1)).reverse.foldl
    (fun (w : Float64Val × Float64Val × Float64Val) l =>
      JoinSec5B.pushTriple M (M.mul_rn (a l) (pow2i (38 * (l : ℤ)))) w.1 w.2.1 w.2.2)
    (M.mul_rn (a (L - 1)) (pow2i (38 * ((L - 1 : ℕ) : ℤ))), float64Zero, float64Zero)
  let scale : Float64Val → Float64Val := fun x => M.mul_rn (M.mul_rn x sc1) sc2
  let w1 := JoinSec5B.pushTriple M cHi (scale hmr.1) (scale hmr.2.1) (scale hmr.2.2)
  let w2 := JoinSec5B.pushTriple M cLo w1.1 w1.2.1 w1.2.2
  let mt := sumExact M w2.2.1 w2.2.2; let ht := sumExact M w2.1 mt.1
  let lt := sumExact M ht.2 mt.2; let o := sumExact M ht.1 lt.1
  ⟨q, a, hmr.1, hmr.2.1, hmr.2.2, ¬ fLt q.abs (f64 32768) ∨ ¬ fLe hmr.1.abs bound, o.1, o.2, lt.2⟩

abbrev PairEntry := ℕ → Float64Val × Float64Val

noncomputable def zeroEntry : PairEntry := fun _ => (float64Zero, float64Zero)

noncomputable def productOfIntegers (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (A B : RowInts)
    (xa xb : ResidueRow) (alpha : Float64Val) (C : PairEntry) (c : ℕ) : CrtOut :=
  crtFinish M Lb P (accumulateDigits M P (modularTile P (padded128 A.inner) xa xb) (decide (c = 1)))
    (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (M.mul_rn alpha (pow2i (-A.rowExp))) (pow2i (-B.rowExp)) (C c).1 (C c).2

def ProductRequire (P : ModuliPlan) (A B : RowInts) (alpha : Float64Val) : Prop :=
  A.bits + B.bits ≤ P.bits ∧ padded128 A.inner = padded128 B.inner ∧
  ∃ g : ℤ, -21 ≤ g ∧ g ≤ 19 ∧ (alpha = f64 ((2 : ℝ) ^ g) ∨ alpha = f64 (-(2 : ℝ) ^ g))

noncomputable def errorBound (M : ArithModel) (A B : RowInts) (alpha : Float64Val) :
    Float64Val × Float64Val × Float64Val × Float64Val :=
  let up := JoinSec5B.float64OneAddPow2Neg48; let na := M.mul_rn (M.add_rn A.norm A.rest) up
  (M.mul_rn (M.add_rn A.rest (M.mul_rn na JoinSec5B.float64Pow2Neg145)) (M.mul_rn alpha.abs up),
   M.mul_rn (M.add_rn B.norm B.rest) up, M.mul_rn na alpha.abs, B.rest)

abbrev Words := ℕ → ℕ → ℕ → Float64Val

def absStored (lower : Option ℤ) (ncol i j : ℕ) : Prop :=
  j < ncol ∧ (match lower with | none => True | some d => (j : ℤ) ≤ i + d)

noncomputable def absEntry (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (lower : Option ℤ) (ncol i j : ℕ) : Float64Val :=
  if absStored lower ncol i j then
    let a0 := (hi i j 0).abs; let a1 := if cx then M.add_ru a0 (hi i j 1).abs else a0
    match lo with
    | none => a1
    | some l => let a2 := M.add_ru a1 (l i j 0).abs; if cx then M.add_ru a2 (l i j 1).abs else a2
  else float64Zero

def absSkip (lower : Option ℤ) (bx blkY : ℕ) : Prop :=
  match lower with | none => False | some d => u32 ((blkY : ℤ) * 64 + 63 + d) < u32 ((bx : ℤ) * 256)

noncomputable def weightOr1 (w : Option (ℕ → Float64Val)) (i : ℕ) : Float64Val :=
  match w with | none => float64One | some f => f i

noncomputable def absPartRow (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (ncol : ℕ)
    (colW : Option (ℕ → Float64Val)) (lower : Option ℤ) (bx i : ℕ) : Float64Val :=
  if absSkip lower bx (i / 64) then float64Zero
  else (List.range 8).foldl (fun s w => M.add_ru s
    (warpSumRU M (fun lane =>
      let j := bx * 256 + 32 * w + lane
      M.mul_ru (absEntry M cx hi lo lower ncol i j) (if j < ncol then weightOr1 colW j else float64Zero)) 0)) float64Zero

noncomputable def absPartCol (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (nrow ncol : ℕ)
    (rowW : Option (ℕ → Float64Val)) (lower : Option ℤ) (blkY j : ℕ) : Float64Val :=
  if absSkip lower (j / 256) blkY then float64Zero
  else (List.range (min 64 (nrow - blkY * 64))).foldl (fun col t =>
    let i := blkY * 64 + t
    if (match lower with | none => False | some d => (j : ℤ) = i + d) then col
    else M.fma_ru (absEntry M cx hi lo lower ncol i j) (weightOr1 rowW i) col) float64Zero

noncomputable def absSumsRow (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (ncol : ℕ)
    (colW : Option (ℕ → Float64Val)) (lower : Option ℤ) (old : Float64Val) (i : ℕ) : Float64Val :=
  (List.range (ceilDiv ncol 256)).foldl (fun s bx => M.add_ru s (absPartRow M cx hi lo ncol colW lower bx i)) old

noncomputable def absSumsCol (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (nrow ncol : ℕ)
    (rowW : Option (ℕ → Float64Val)) (lower : Option ℤ) (old : Float64Val) (j : ℕ) : Float64Val :=
  (List.range (ceilDiv nrow 64)).foldl (fun s b => M.add_ru s (absPartCol M cx hi lo nrow ncol rowW lower b j)) old

noncomputable def absSumsSame (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (n : ℕ)
    (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (r : ℕ → Float64Val) (i : ℕ) : Float64Val :=
  absSumsCol M cx hi lo n n w lower (absSumsRow M cx hi lo n w lower (r i) i) i

noncomputable def diagAdd (M : ArithModel) (Lb : ArithLibsV5) (p : Float64Val × Float64Val)
    (v sgn : Float64Val) : Float64Val × Float64Val :=
  let x := M.mul_rn sgn v; let se := sumExact M p.1 x; sumExact M se.1 (Lb.add_rd p.2 se.2)

noncomputable def scalePow2 (M : ArithModel) (E : ℤ) (x : Float64Val) : Float64Val :=
  if E > 900 ∨ E < -900 then x else M.mul_rn x (pow2i E)

def ScaleLost (M : ArithModel) (strict : Bool) (E : ℤ) (x : Float64Val) : Prop :=
  let y := M.mul_rn x (pow2i E)
  ¬ fEq (M.mul_rn y (pow2i (-E))) x ∧ ((strict = true ∨ E < -400) ∨ fLt (lit M (1 / (10 : ℝ) ^ (290 : ℕ))) y.abs)

def ScaleNoReport (M : ArithModel) (strict high : Bool) (E : ℤ) (x : Float64Val) : Prop :=
  -900 ≤ E ∧ E ≤ 900 ∧ ¬ ScaleLost M strict E x ∧
  (high = true → fLt (M.mul_rn x (pow2i E)).abs (lit M ((10 : ℝ) ^ (300 : ℕ))))

def extendAdd (M : ArithModel) (h l x y : Float64Val) : Float64Val × Float64Val :=
  let se := sumExact M h x; let tr := sumExact M l y
  let e := M.add_rn se.2 tr.1; let se' := sumExact M se.1 e
  sumExact M se'.1 (M.add_rn se'.2 tr.2)

noncomputable def sumFactor : Float64Val := f64 (1 + (2 : ℝ) ^ (-30 : ℤ))

inductive PosExpr where | leaf (g : Float64Val) | add (s t : PosExpr) | mul (s t : PosExpr)
def PosExpr.exact : PosExpr → ℝ
  | .leaf g => g.val | .add s t => s.exact + t.exact | .mul s t => s.exact * t.exact
def PosExpr.eval (M : ArithModel) : PosExpr → Float64Val
  | .leaf g => g | .add s t => M.add_rn (s.eval M) (t.eval M) | .mul s t => M.mul_rn (s.eval M) (t.eval M)
def PosExpr.ops : PosExpr → ℕ
  | .leaf _ => 0 | .add s t => max s.ops t.ops + 1 | .mul s t => s.ops + t.ops + 1

def PosExpr.Regular (M : ArithModel) : PosExpr → Prop
  | .leaf g => g.IsFin ∧ 0 ≤ g.val
  | .add s t => s.Regular M ∧ t.Regular M ∧ (M.add_rn (s.eval M) (t.eval M)).IsFin ∧
      ((s.eval M).val + (t.eval M).val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn (s.eval M) (t.eval M)).val)
  | .mul s t => s.Regular M ∧ t.Regular M ∧ (M.mul_rn (s.eval M) (t.eval M)).IsFin ∧
      ((s.eval M).val * (t.eval M).val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn (s.eval M) (t.eval M)).val)

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := by
  have h := M.rn_nearest x x hx.1; simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x)
private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := ru_exact M hx; unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma lit_gt_one (M : ArithModel) {x : ℝ} (hlo : 2 ≤ x) (hhi : x ≤ (2 : ℝ) ^ (1000 : ℕ)) :
    fLt float64One (lit M x) := by
  have h2 : IsFloat64Unbounded (2 : ℝ) := by simpa using (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).1
  have hbig : IsFloat64 ((2 : ℝ) ^ (1000 : ℕ)) := by
    simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)
  have hgt : 1 < M.rn x := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x 2 h2
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hle : M.rn x ≤ (2 : ℝ) ^ (1000 : ℕ) := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x ((2 : ℝ) ^ (1000 : ℕ)) hbig.1
    rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hhi h)), abs_of_nonneg (sub_nonneg.mpr hhi)] at h1; linarith
  have hnn : 0 ≤ (2 : ℝ) ^ (1000 : ℕ) := pow_nonneg (by norm_num) 1000
  have hmax : |M.rn x| ≤ omegaMax := by
    rw [abs_of_pos (by linarith)]; exact hle.trans (by simpa [abs_of_nonneg hnn] using hbig.2)
  change fLt float64One (if h : |M.rn x| ≤ omegaMax then .finite (M.rn x) ⟨M.rn_mem x, h⟩ else _)
  rw [dif_pos hmax]; exact hgt
private lemma two_le_pow10 {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ≤ (10 : ℝ) ^ m :=
  calc (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ) := by norm_num
    _ ≤ (10 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
private lemma pow10_le_pow2_1000 {m : ℕ} (hm : m ≤ 300) : (10 : ℝ) ^ m ≤ (2 : ℝ) ^ (1000 : ℕ) :=
  calc (10 : ℝ) ^ m ≤ (10 : ℝ) ^ (300 : ℕ) := pow_le_pow_right₀ (by norm_num) hm
    _ = ((10 : ℝ) ^ (3 : ℕ)) ^ (100 : ℕ) := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    _ = (2 : ℝ) ^ (1000 : ℕ) := by rw [← pow_mul]
private def realMod25 : List ℕ :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149]
private lemma realPlan180_eq : moduliPlan 180 false = some ⟨180, false, realMod25.map fun p => (p, 0)⟩ := by
  have h : (chooseModuli 180 false == some (realMod25.map fun p => (p, 0))) = true := by decide +kernel
  simp [moduliPlan, beq_iff_eq.mp h]
private lemma realMod25_prod_bounds : 2 ^ 189 + 2 ^ 169 ≤ realMod25.prod ∧ realMod25.prod < (2 ^ 133) ^ 2 := by
  have hp : realMod25.prod = 256 * 255 * 253 * 251 * 247 * 241 * 239 * 233 * 229 * 227 * 223 * 217 * 211 * 199 * 197 * 193 * 191 * 181 * 179 * 173 * 167 * 163 * 157 * 151 * 149 := by
    simp [realMod25]
  rw [hp]; constructor <;> norm_num
private lemma realMod25_coprime : realMod25.Pairwise Nat.Coprime := by
  have hd : ∀ (a : ℕ) (l : List ℕ), (l.all fun b => Nat.gcd a b == 1) = true → ∀ b ∈ l, Nat.Coprime a b := by
    intro a l h b hb; simpa [Nat.Coprime] using (List.all_eq_true.mp h) b hb
  unfold realMod25
  iterate 25 (apply List.Pairwise.cons; · apply hd; decide +kernel)
  exact List.Pairwise.nil
private lemma realMod25_le : ∀ p ∈ realMod25, p ≤ 256 :=
  List.all_eq_true.mp (by rfl : (realMod25.all fun p => decide (p ≤ 256)) = true) |> fun h p hp => of_decide_eq_true (h p hp)
private lemma realMod25_ge : ∀ p ∈ realMod25, 2 ≤ p :=
  List.all_eq_true.mp (by rfl : (realMod25.all fun p => decide (2 ≤ p)) = true) |> fun h p hp => of_decide_eq_true (h p hp)
private lemma realMod25_sum : realMod25.sum < 2 ^ 15 := by norm_num [realMod25]
private lemma realMod25_dig : max 2 (ceilDiv (Nat.size realMod25.prod) 38) ≤ 7 := by
  have hlt : realMod25.prod < 2 ^ 266 := by rw [show (2 : ℕ) ^ 266 = (2 ^ 133) ^ 2 by rw [← pow_mul]]; exact realMod25_prod_bounds.2
  have hs : Nat.size realMod25.prod ≤ 266 := Nat.size_le.mpr hlt
  simp only [ceilDiv]; omega

example : ∃ P, moduliPlan 180 false = some P ∧ P.nMod = 25 ∧ P.Tests ∧ P.KindsOK := by
  let L := realMod25.map fun p => (p, 0)
  have hfst : L.map Prod.fst = realMod25 := by simp [L, List.map_map, Function.comp_def]
  have hprod : (⟨180, false, L⟩ : ModuliPlan).product = realMod25.prod := by simp [ModuliPlan.product, hfst]
  refine ⟨⟨180, false, L⟩, realPlan180_eq, by simp [ModuliPlan.nMod, L, realMod25], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [hfst] using realMod25_coprime
  · intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact realMod25_le p hp
  · simp [ModuliPlan.nMod, L, realMod25]
  · rw [hprod]; exact realMod25_prod_bounds.1
  · simpa [L, List.map_map, Function.comp_def] using realMod25_sum
  · simpa [ModuliPlan.nDigits, hprod] using realMod25_dig
  · intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨realMod25_ge p hp, fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩

example (M : ArithModel) : NormModerate M float64One :=
  lit_gt_one M (two_le_pow10 (by norm_num)) (pow10_le_pow2_1000 (by norm_num))

example : ∃ P A B, moduliPlan 180 false = some P ∧ A.bits = 90 ∧ B.bits = 90 ∧ ProductRequire P A B float64One :=
  ⟨⟨180, false, realMod25.map fun p => (p, 0)⟩,
   ⟨false, 1, 90, 0, float64Zero, float64Zero, float64Zero, float64Zero, 0, 0, fun _ => float64Zero, fun _ => float64Zero⟩,
   ⟨false, 1, 90, 0, float64Zero, float64Zero, float64Zero, float64Zero, 0, 0, fun _ => float64Zero, fun _ => float64Zero⟩,
   realPlan180_eq, rfl, rfl, by norm_num, rfl, 0, by norm_num, by norm_num,
   Or.inl (by simp [f64, float64One, RoundingBallsAux.isFloat64_one])⟩

example (M : ArithModel) : ScaleNoReport M false true 0 float64One := by
  have hp : pow2i 0 = float64One := by rw [pow2i_eq 0 (by norm_num) (by norm_num)]; simp [float64One]
  have hm : M.mul_rn float64One float64One = float64One := by
    rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M RoundingBallsAux.isFloat64_one
  refine ⟨by norm_num, by norm_num, fun ⟨hne, _⟩ => hne ?_, ?_⟩
  · rw [hp, show (-0 : ℤ) = 0 by norm_num, hp, hm, hm]; simp [fEq, float64One]
  · rw [hp, hm]; intro _; simpa [Float64Val.abs, float64One] using lit_gt_one M (two_le_pow10 (by norm_num)) (pow10_le_pow2_1000 le_rfl)

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    ToIntegersNoReport M Lb ⟨false, 1, fun _ => float64One, none, some (fun _ => 0), 1⟩ 24 (some 0) := by
  set R : Row := ⟨false, 1, fun _ => float64One, none, some (fun _ => 0), 1⟩
  have h1 := RoundingBallsAux.isFloat64_one; have h0 := RoundingBallsAux.isFloat64_zero
  have hz : M.add_ru float64Zero float64Zero = float64Zero := by
    rw [M.add_ru_eq]; simpa [ieeeAdd, float64Zero] using roundRU_exact M h0
  have hm1 : M.mul_ru float64One float64One = float64One := by
    rw [M.mul_ru_eq]; simpa [ieeeMul, float64One] using roundRU_exact M h1
  have ha10 : M.add_ru float64One float64Zero = float64One := by
    rw [M.add_ru_eq]; simpa [ieeeAdd, float64One, float64Zero] using roundRU_exact M h1
  have ha01 : M.add_ru float64Zero float64One = float64One := by
    rw [M.add_ru_eq]; simpa [ieeeAdd, float64One, float64Zero] using roundRU_exact M h1
  have hfma1 : M.fma_ru float64One float64One float64Zero = float64One := by
    rw [M.fma_ru_eq]; simpa [ieeeFma, float64One, float64Zero] using roundRU_exact M h1
  have hfma0 : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
    rw [M.fma_ru_eq]; simpa [ieeeFma, float64Zero] using roundRU_exact M h0
  have hsq1 : Lb.sqrt_ru float64One = float64One := by
    rw [hO.out1_card.1]; simpa [float64One] using roundRU_exact M h1
  have hsq0 : Lb.sqrt_ru float64Zero = float64Zero := by
    rw [hO.out1_card.1]; simpa [float64Zero] using roundRU_exact M h0
  have hp0 : pow2i 0 = float64One := by rw [pow2i_eq 0 (by norm_num) (by norm_num)]; simp [float64One]
  have habs1 : float64One.abs = float64One := by simp [Float64Val.abs, float64One]
  have habs0 : float64Zero.abs = float64Zero := by simp [Float64Val.abs, float64Zero]
  have hnorm : rowNorm M Lb R = float64One := by
    have hrss : ∀ lane, rowSquareSum M R lane 32 = if lane = 0 then float64One else float64Zero := by
      intro lane; rw [rowSquareSum, show R.nVals = 1 from rfl, List.range_one]
      by_cases hl : lane = 0
      · subst hl; simp only [List.filter_cons, List.filter_nil, Nat.zero_mod, decide_true,
          List.foldl_cons, List.foldl_nil, rowSize, R, Row.shift, one_mul, hp0, habs1, hm1, hfma1, if_true]
      · simp [hl, eq_false (Ne.symm hl)]
    rw [rowNorm, if_pos (show R.nVals ≤ 2048 by decide)]
    simp [warpSumRU, warpStep, hrss, hz, ha10, hsq1]
  have hrest0 : ∀ a, rowRestEntry M R 0 a = float64Zero := by
    intro a
    have hmul : M.mul_rn float64One float64One = float64One := by
      rw [M.mul_rn_eq]; simpa [ieeeMul, float64One] using roundRN_exact M h1
    have hsub : M.sub_rn float64One float64One = float64Zero := by
      rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
    have hrhi : (rowNearHi M R 0 a).rest = float64Zero := by
      have hr : rintF float64One = float64One := by
        have : rintZ 1 = 1 := by simp [rintZ, Int.fract]
        simp [rintF, float64One, this, f64, h1]
      have hnot : ¬ fLt float64One.abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) := by
        rw [habs1]; simp only [fLt, f64, float64One,
          dif_pos (RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num)), not_lt]
        exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      rw [rowNearHi, nearestInt128]; simp only [R, Row.ex, Row.shift, add_zero, one_mul, hp0, hmul, hr, hsub, hnot, false_and, if_false]
    simp only [rowRestEntry, hrhi, rowNearLo, R, nearestNone, habs0, hz]
  have hfold0 : ∀ xs : List ℕ, xs.foldl (fun sq _ => M.fma_ru float64Zero float64Zero sq) float64Zero = float64Zero := by
    intro xs; induction xs with | nil => rfl | cons _ t ih => simpa [hfma0] using ih
  have hrho : rowRho M Lb R 0 float64One = float64Zero := by
    have hpart : rowPartial M R 0 0 = float64Zero := by simp only [rowPartial, hrest0, hfold0, warpSumRU, warpStep, hz]
    have hS : (List.range (ceilDiv (padded128 R.inner) 512)).foldl (fun acc k => M.add_ru acc (rowPartial M R 0 k)) float64Zero = float64Zero := by
      simp only [show ceilDiv (padded128 R.inner) 512 = 1 by norm_num [R, padded128, ceilDiv],
        List.range_one, List.foldl_cons, List.foldl_nil, hpart, hz]
    rw [rowRho, show (List.range (ceilDiv (padded128 R.inner) 512)).foldl
      (fun acc k => M.add_ru acc (rowPartial M R 0 k)) float64Zero = float64Zero from hS]
    rw [if_pos (Or.inr (show fLt float64Zero float64One by simp [fLt, float64Zero, float64One])),
      if_neg (show ¬ fLt float64Zero float64Zero by simp [fLt, float64Zero]), hsq0, hz]
  refine ⟨by norm_num, by norm_num, fun _ _ => by simp, ?_, by change (0 : ℤ) ≤ 480; norm_num, by change (-480 : ℤ) ≤ 0; norm_num, ?_⟩
  · rw [hnorm]; exact lit_gt_one M (two_le_pow10 (by norm_num)) (pow10_le_pow2_1000 (by norm_num))
  · simp only [hnorm, rowExpOf, hrho, hp0, hm1, ha10]
    rw [show ((24 : ℕ) : ℤ) = 24 from rfl, pow2i_eq 24 (by norm_num) (by norm_num)]; simp only [fLe, float64One]; norm_num

example (M : ArithModel) : (PosExpr.add (PosExpr.leaf float64One) (PosExpr.leaf float64One)).Regular M := by
  have h2 : IsFloat64 (2 : ℝ) := by simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
  have hadd : M.add_rn float64One float64One = .finite 2 h2 := by
    rw [M.add_rn_eq]; simpa [ieeeAdd, float64One, show (1 : ℝ) + 1 = 2 by norm_num] using roundRN_exact M h2
  exact ⟨⟨trivial, zero_le_one⟩, ⟨trivial, zero_le_one⟩, by simp [PosExpr.eval, hadd, Float64Val.IsFin],
    Or.inr (by simp [PosExpr.eval, hadd, Float64Val.val]; simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 1))⟩
example : absStored (some 0) 2 1 1 ∧ ¬ absSkip (some 0) 0 0 := ⟨⟨by norm_num, by norm_num⟩, by simp [absSkip, u32]⟩
end Rnd2aDefs
end NSOrbit
