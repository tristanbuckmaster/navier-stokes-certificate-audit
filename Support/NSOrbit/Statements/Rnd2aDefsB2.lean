import NSOrbit.Statements.Rnd2aDefsC

open scoped BigOperators Classical
namespace NSOrbit.Rnd2aDefs

def StoredForm.NoReport (S : StoredForm) (e : ℕ → ℤ) : Prop :=
  ∀ r s, s ≤ r → r < S.m → -700 ≤ S.exponent e r s ∧ S.exponent e r s ≤ 600

def StoredForm.ExponentsUsed (cx : Bool) (S : StoredForm) (e : ℕ → ℤ) : Prop :=
  ∀ r s, s ≤ r → r < S.m → (∃ c < nParts cx, S.N r s c ≠ 0) → -700 ≤ S.exponent e r s ∧ S.exponent e r s ≤ 600

def LeafBlock.OK (M : ArithModel) (B : LeafBlock) (pe : ℕ → ℤ) (r s c : ℕ) : Prop :=
  let x0 := B.hi r s c
  let y0 := match B.lo with | none => float64Zero | some l => l r s c
  let xy := B.pair M pe r s c
  let tiny := lit M (1 / (10 : ℝ) ^ (280 : ℕ))
  (-600 : ℤ) ≤ B.exponent pe r s ∧ B.exponent pe r s ≤ 600 ∧ fLt xy.1.abs (lit M ((10 : ℝ) ^ (200 : ℕ))) ∧
  ¬ (¬ fEq x0 float64Zero ∧ fLt xy.1.abs tiny) ∧ ¬ (¬ fEq y0 float64Zero ∧ fLt xy.2.abs tiny) ∧
  fLe y0.abs (M.mul_ru x0.abs (f64 ((2 : ℝ) ^ (-53 : ℤ)))) ∧ ¬ (c = 1 ∧ r = s ∧ ¬ fEq x0 float64Zero)

def formsOf (parts : List FrontPart) : List StoredForm :=
  parts.filterMap fun p => match p with | .leaf _ => none | .form S => some S

noncomputable def assembleSize (M : ArithModel) (parts : List FrontPart) (i : ℕ) : Float64Val :=
  parts.foldl (fun s p => match p with
    | .leaf B => match (List.range B.m).find? fun r => B.place r = i with
      | none => s | some r => M.add_rn s (B.hi r r 0).abs
    | .form S => match (List.range S.m).find? fun r => S.place r = i with
      | none => s | some r => M.add_rn s
          (M.mul_rn (if fEq (S.diag r) float64Zero then S.rowmax r else (S.diag r).abs)
            (exactPow2 (2 * S.expo r)))) float64Zero

noncomputable def assembleExponent (M : ArithModel) (parts : List FrontPart)
    (col : ℕ → Prop) (colRaise : ℕ → ℤ) (i : ℕ) : ℤ :=
  let p0 := pow2Exponent (M.sqrt_rn (assembleSize M parts i))
  if col i then max (max p0 (-5)) (colRaise i) else p0

noncomputable def assembledShifted (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (n : ℕ)
    (parts : List FrontPart) (e : ℕ → ℤ) : PairMat :=
  if formsOf parts = [] then assembled M cx parts e
  else diagAddMat M Lb (fun i => i < n) (pendingSurplus M (formsOf parts) e) minusOne (assembled M cx parts e)

def PartsNoReport (M : ArithModel) (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ) : Prop :=
  ∀ p ∈ parts, match p with
    | .leaf B => ∀ r < B.m, ∀ s ≤ r, ∀ c < nParts cx, B.OK M e r s c
    | .form S => S.NoReport e

noncomputable def FrontPart.value (cx : Bool) (p : FrontPart) (r s : ℕ) : ℂ :=
  match p with
  | .leaf B =>
      ⟨(B.hi r s 0).val + (match B.lo with | none => 0 | some l => (l r s 0).val),
       if cx then (B.hi r s 1).val + (match B.lo with | none => 0 | some l => (l r s 1).val) else 0⟩
  | .form S => ⟨(S.N r s 0 : ℝ) / 2 ^ 92, if cx then (S.N r s 1 : ℝ) / 2 ^ 92 else 0⟩

def FrontPart.size : FrontPart → ℕ | .leaf B => B.m | .form S => S.m
def FrontPart.place : FrontPart → ℕ → ℕ | .leaf B => B.place | .form S => S.place
def FrontPart.expo : FrontPart → ℕ → ℤ | .leaf _ => fun _ => 0 | .form S => S.expo
def FrontPart.loss : FrontPart → ℕ → ℝ | .leaf _ => fun _ => 0 | .form S => fun r => (S.sur r).val

noncomputable def FrontPart.herm (cx : Bool) (p : FrontPart) (r s : ℕ) : ℂ :=
  if s ≤ r then p.value cx r s else (starRingEnd ℂ) (p.value cx s r)

noncomputable def assembledExact (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ) (i j : ℕ) : ℂ :=
  (parts.map fun p => ∑ r ∈ Finset.range p.size, ∑ s ∈ Finset.range p.size,
    if p.place r = i ∧ p.place s = j then
      p.herm cx r s * (((2 : ℝ) ^ (p.expo r - e i) * (2 : ℝ) ^ (p.expo s - e j) : ℝ) : ℂ) else 0).sum

noncomputable def pendingExact (parts : List FrontPart) (e : ℕ → ℤ) (i : ℕ) : ℝ :=
  (parts.map fun p => ∑ r ∈ Finset.range p.size,
    if p.place r = i then p.loss r * (4 : ℝ) ^ (p.expo r - e i) else 0).sum

structure DenseInput where
  cx : Bool
  n : ℕ
  k : ℕ
  parts : List FrontPart
  bits : ℕ
  delta : Float64Val
  block : ℕ
  marginPivot : ℤ
  marginRows : ℤ
  col : ℕ → Prop
  colRaise : ℕ → ℤ
  plan : ModuliPlan
  cand : PairMat
  negOf : ℕ → ℕ
  est : ℕ → Float64Val

namespace DenseInput
variable (M : ArithModel) (Lb : ArithLibsV5) (I : DenseInput)

noncomputable def pe : ℕ → ℤ := assembleExponent M I.parts I.col I.colRaise

noncomputable def amax (i : ℕ) : Float64Val := assembleMax M I.cx I.parts (I.pe M) 0 I.n i float64Zero

def nParts' : ℕ := I.parts.length

noncomputable def start : PairMat := assembledShifted M Lb I.cx I.n I.parts (I.pe M)

noncomputable def e1 (i : ℕ) : ℤ :=
  let x := pow2Exponent (M.mul_rn (M.sqrt_rn ((I.start M Lb).hi i i 0).abs) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ))))
  let y := if I.col i then max x 0 else x
  if i < I.k then y + I.marginPivot else max y 0

noncomputable def scaled1 : PairMat :=
  scaleMat M (fun i j => j ≤ i ∧ i < I.n) (fun i j => -I.e1 M Lb i + -I.e1 M Lb j) (I.start M Lb)

noncomputable def shifted : PairMat := diagAddMat M Lb (fun i => i < I.k) (fun _ => I.delta) minusOne (I.scaled1 M Lb)

noncomputable def e2 (i : ℕ) : ℤ := if i < I.k then 0 else max (pow2Exponent (I.est i) + I.marginRows) 0

noncomputable def expo (i : ℕ) : ℤ := I.e1 M Lb i + I.e2 i

noncomputable def V0 : PairMat :=
  scaleMat M (fun i j => j ≤ i ∧ I.k ≤ i ∧ i < I.n) (fun i j => if j < I.k then -I.e2 i else -I.e2 i + -I.e2 j) (I.shifted M Lb)

def neg : List ℕ := (blocksOf I.block I.k 0 I.k).flatMap fun b => rowRange (b.2 - I.negOf b.1) b.2

noncomputable def sign (c : ℕ) : ℝ := if c ∈ I.neg then -1 else 1

def elim : Elim := ⟨I.cx, I.bits, I.plan, I.block, cutFC, I.neg, I.cand, false⟩

noncomputable def F : PairMat := I.elim.factorWords M Lb 0 I.k

noncomputable def residual : Words :=
  I.elim.residualWord M Lb (fun i j => I.elim.beforeEntry M Lb (I.V0 M Lb) 0 I.k i j) 0 I.k

noncomputable def r : ℕ → Float64Val :=
  (cutRange I.k I.n 32768).foldl (fun r ac =>
    (blocksOf I.block I.k 0 I.k).foldl (fun r b => addPanelSame M I.cx (I.residual M Lb) 16384 (rowRange ac.1 ac.2) b.1 b.2 r) r)
    (sumsFirst M I.cx (I.residual M Lb) I.block 16384 0 I.k zeroVec)

noncomputable def r0 : ℕ → Float64Val :=
  let S := I.shifted M Lb; let V := I.V0 M Lb
  let m1 : ℕ → Float64Val := fun i =>
    if i < I.k then absSumsSame M I.cx S.hi (some S.lo) I.k none (some 0) zeroVec i else float64Zero
  if I.n = I.k then m1
  else
    let W : Words := fun i j c => V.hi (I.k + i) j c; let L : Words := fun i j c => V.lo (I.k + i) j c
    let m2 : ℕ → Float64Val := fun x =>
      if x < I.k then absSumsCol M I.cx W (some L) (I.n - I.k) I.k none none (m1 x) x
      else absSumsRow M I.cx W (some L) I.k none none (m1 x) (x - I.k)
    fun x => if x < I.k then m2 x
      else absSumsSame M I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
        (some fun i j c => V.lo (I.k + i) (I.k + j) c) (I.n - I.k) none (some 0) (fun i => m2 (I.k + i)) (x - I.k)

noncomputable def q (i : ℕ) : Float64Val :=
  ((blocksOf I.block I.k 0 I.k).filter fun b => b.1 ≤ i).foldl
    (fun q b => let x := (I.elim.candInts M Lb i b.1 b.2).intNorm; M.add_rn q (M.mul_rn x x)) float64Zero

noncomputable def piecesRR : List (ℕ × ℕ) :=
  cutRange 0 I.k (max I.block (min I.k (intQuot M (6 * 10 ^ 9) (I.plan.nChan * (I.n - I.k)) / 128 * 128)))

noncomputable def rounds : ℕ :=
  let r1 := roundsOf cutFC I.block I.k 0 I.k
  if I.n = I.k then r1 else max r1 (I.piecesRR M).length

noncomputable def C : PairMat :=
  ⟨fun i j c => (I.elim.afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M) c).1,
   fun i j c => (I.elim.afterPieces M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M) c).2⟩

noncomputable def eta : Float64Val := M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (I.rounds M : ℝ))

noncomputable def uVec (i : ℕ) : Float64Val := exactPow2 (-I.expo M Lb i)

noncomputable def sur (site : ℕ) (i : ℕ) : Float64Val :=
  let u := I.uVec M Lb; let a := I.amax M
  let s0 := M.add_rn (M.mul_rn (I.r M Lb i) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))))
    (M.mul_rn (I.eta M) (M.add_rn (I.r0 M Lb i) (lit M (((I.rounds M + 1) * I.n : ℕ) : ℝ))))
  let c := M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (I.nParts' : ℝ))
  let t := M.mul_rn (M.mul_rn (M.mul_rn c (u i))
    (M.add_rn (M.mul_rn (a i) (cardSum Lb site I.n u)) (cardSum Lb (site + 1) I.n fun j => M.mul_rn (a j) (u j)))) sumFactor
  M.mul_rn (M.add_rn (M.add_rn s0 t) (f64 ((2 : ℝ) ^ (-900 : ℤ)))) sumFactor

def Require (denseLimit : ℕ) : Prop :=
  1 ≤ I.k ∧ I.k ≤ I.n ∧ I.k ≤ 65536 ∧ I.n ≤ denseLimit ∧ denseLimit ≤ (if I.cx then 30000 else 42000) ∧
  0 < I.block ∧ moduliPlan (2 * I.bits) I.cx = some I.plan ∧ I.plan.Tests ∧ PartsOK I.cx I.n I.parts

def NoReport : Prop :=
  PartsNoReport M I.cx I.parts (I.pe M) ∧
  ScaleMatNoReport M I.cx (fun i j => j ≤ i ∧ i < I.n) (fun i j => -I.e1 M Lb i + -I.e1 M Lb j) (I.start M Lb) ∧
  ScaleMatNoReport M I.cx (fun i j => j ≤ i ∧ I.k ≤ i ∧ i < I.n)
    (fun i j => if j < I.k then -I.e2 i else -I.e2 i + -I.e2 j) (I.shifted M Lb) ∧
  (∀ i j, j < I.k → j ≤ i → i < I.n → I.elim.EntryNoReport M Lb (I.V0 M Lb) 0 I.k i j) ∧
  (∀ i j, I.k ≤ j → j ≤ i → i < I.n → I.elim.PiecesNoReport M Lb (I.F M Lb) i j ((I.V0 M Lb).entry i j) (I.piecesRR M)) ∧
  (∀ i < I.n, fLe (M.mul_rn (I.q M Lb i) sumFactor) (f64 ((4 : ℝ) ^ I.bits)))

def Accepted (site : ℕ) : Prop :=
  (∀ i < I.k, fLt (I.sur M Lb site i) I.delta) ∧ ∀ i < I.n, (I.sur M Lb site i).IsFin

noncomputable def result (site : ℕ) : PairMat := diagAddMat M Lb (fun i => I.k ≤ i ∧ i < I.n) (I.sur M Lb site) minusOne (I.C M Lb)

def nNeg : ℕ := I.neg.length

noncomputable def surKept (site : ℕ) (i : ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (I.nParts' : ℝ)))
    (M.add_rn (M.mul_rn (I.amax M i) (lit M (I.n : ℝ))) (cardSum Lb site I.n (I.amax M)))) sumFactor
end DenseInput

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self, abs_zero] using M.rn_nearest x x hx.1))
private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x)
private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := ru_exact M hx; unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma lit_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : lit M x = .finite x hx := roundRN_exact M hx
private lemma lit_bounds (M : ArithModel) (x : ℝ) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ (y : ℝ) (hy : IsFloat64 y), lit M x = .finite y hy ∧ a ≤ y ∧ y ≤ b := by
  have hlo : a ≤ M.rn x := by
    by_contra hlt; push Not at hlt; have h1 := M.rn_nearest x a ha.1
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hhi : M.rn x ≤ b := by
    by_contra hlt; push Not at hlt; have h1 := M.rn_nearest x b hb.1
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
  have habs : |M.rn x| ≤ omegaMax := abs_le.mpr ⟨by linarith [(abs_le.mp ha.2).1], by linarith [(abs_le.mp hb.2).2]⟩
  exact ⟨M.rn x, ⟨M.rn_mem x, habs⟩, by simp only [lit, roundRNVal, dif_pos habs], hlo, hhi⟩
private lemma isFloat64_neg {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) :=
  ⟨let ⟨m, e, hm, he, eq⟩ := hx.1; ⟨-m, e, by simpa using hm, he, by simp [eq]⟩, by simpa using hx.2⟩
private lemma isFloat64_one_add_zpow (k : ℤ) (hk1 : -52 ≤ k) (hk2 : k ≤ -1) : IsFloat64 (1 + (2 : ℝ) ^ k) := by
  refine ⟨⟨(2 : ℤ) ^ (-k).toNat + 1, k, ?_, by omega, ?_⟩, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; have : (2 : ℤ) ^ (-k).toNat ≤ (2 : ℤ) ^ (52 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega); omega
  · push_cast; rw [add_mul, one_mul, show ((2 : ℝ) ^ (-k).toNat) = (2 : ℝ) ^ (-k) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)], ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  · rw [abs_of_pos (by positivity)]
    have h2 : (2 : ℝ) ≤ omegaMax := by
      have := (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).2; rwa [zpow_one, abs_of_pos (by norm_num)] at this
    linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ 0)]
private lemma pow10_le_pow2_1000 {m : ℕ} (hm : m ≤ 300) : (10 : ℝ) ^ m ≤ (2 : ℝ) ^ (1000 : ℕ) :=
  calc (10 : ℝ) ^ m ≤ (10 : ℝ) ^ (300 : ℕ) := pow_le_pow_right₀ (by norm_num) hm
    _ = ((10 : ℝ) ^ (3 : ℕ)) ^ (100 : ℕ) := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    _ = (2 : ℝ) ^ (1000 : ℕ) := by rw [← pow_mul]
private lemma mul_rn_z (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.mul_rn float64Zero x = float64Zero ∧ M.mul_rn x float64Zero = float64Zero := by
  cases x with | finite _ _ => constructor <;> rw [M.mul_rn_eq] <;> simpa [ieeeMul, float64Zero] using roundRN_exact M RoundingBallsAux.isFloat64_zero | _ => exact False.elim hx
private lemma mul_rn_one (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.mul_rn x float64One = x ∧ M.mul_rn float64One x = x := by
  cases x with | finite _ hv => constructor <;> rw [M.mul_rn_eq] <;> simpa [ieeeMul, float64One] using roundRN_exact M hv | _ => exact False.elim hx
private lemma add_rn_z (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.add_rn float64Zero x = x ∧ M.add_rn x float64Zero = x := by
  cases x with | finite _ hv => constructor <;> rw [M.add_rn_eq] <;> simpa [ieeeAdd, float64Zero] using roundRN_exact M hv | _ => exact False.elim hx
private lemma add_ru_z (M : ArithModel) (x : Float64Val) (hx : x.IsFin) : M.add_ru float64Zero x = x ∧ M.add_ru x float64Zero = x := by
  cases x with | finite _ hv => constructor <;> rw [M.add_ru_eq] <;> simpa [ieeeAdd, float64Zero] using roundRU_exact M hv | _ => exact False.elim hx
private lemma mul_rn_pow2_fin (M : ArithModel) {a b : ℤ} (ha : IsFloat64 ((2 : ℝ) ^ a)) (hb : IsFloat64 ((2 : ℝ) ^ b))
    (hab : IsFloat64 ((2 : ℝ) ^ (a + b))) :
    M.mul_rn (.finite ((2 : ℝ) ^ a) ha) (.finite ((2 : ℝ) ^ b) hb) = .finite ((2 : ℝ) ^ (a + b)) hab := by
  rw [M.mul_rn_eq]; dsimp only [ieeeMul]; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; exact roundRN_exact M hab
private lemma rn_op_le (M : ArithModel) {x b : ℝ} (hb : IsFloat64 b) (h0x : 0 ≤ x) (hxb : x ≤ b) :
    ∃ z hz, roundRNVal M.rn M.rn_mem x = .finite z hz ∧ 0 ≤ z ∧ z ≤ b := by
  have hlo : 0 ≤ M.rn x := by
    by_contra hlt; push Not at hlt; have h1 := M.rn_nearest x 0 RoundingBallsAux.isFloat64_zero.1
    rw [abs_of_neg (by linarith), zero_sub, abs_neg, abs_of_nonneg h0x] at h1; linarith
  have hhi : M.rn x ≤ b := by
    by_contra hlt; push Not at hlt; have h1 := M.rn_nearest x b hb.1
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
  have habs : |M.rn x| ≤ omegaMax := abs_le.mpr
    ⟨by linarith [(abs_le.mp RoundingBallsAux.isFloat64_zero.2).1], by linarith [(abs_le.mp hb.2).2]⟩
  exact ⟨M.rn x, ⟨M.rn_mem x, habs⟩, by simp [roundRNVal, habs], hlo, hhi⟩
private lemma int_log_two_eq {x : ℝ} {k : ℤ} (hlo : (2 : ℝ) ^ k ≤ x) (hhi : x < (2 : ℝ) ^ (k + 1)) : Int.log 2 x = k := by
  have hx : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) k) hlo
  have h1 : k ≤ Int.log 2 x := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).mp hlo
  have h2 : Int.log 2 x < k + 1 := by
    by_contra hge; push Not at hge
    have hle : ((2 : ℕ) : ℝ) ^ (k + 1) ≤ x := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).mpr hge
    push_cast at hle; linarith
  omega
private lemma isSumTree_singleton (M : ArithModel) (x : Fin 1 → Float64Val) (r : Float64Val)
    (h : OutsideFactsV3.IsSumTreeResult M x r) : r = x 0 := by
  obtain ⟨t, hperm, rfl⟩ := h
  have hlen : t.leafVals.length = 1 := by simpa using hperm.length_eq
  cases t with
  | leaf a => simpa [OutsideFactsV2.SumTree.leafVals, OutsideFactsV2.SumTree.evalRN] using hperm
  | add t₁ t₂ =>
      have hpos : ∀ s : OutsideFactsV2.SumTree, 1 ≤ s.leafVals.length := fun s => by
        induction s with | leaf _ => simp [OutsideFactsV2.SumTree.leafVals] | add _ _ i₁ i₂ => simp [OutsideFactsV2.SumTree.leafVals]; omega
      simp only [OutsideFactsV2.SumTree.leafVals, List.length_append] at hlen; have := hpos t₁; have := hpos t₂; omega
private def leaf1 : LeafBlock := ⟨1, fun _ => 0, fun _ _ c => if c = 0 then float64One else float64Zero, none⟩
private lemma f64_eq {x : ℝ} (hx : IsFloat64 x) : f64 x = .finite x hx := by unfold f64; rw [dif_pos hx]
private lemma leaf1_ok (M : ArithModel) : ∀ r < leaf1.m, ∀ s ≤ r, ∀ c < nParts false, leaf1.OK M (fun _ => 1) r s c := by
  intro r hr s hs c hc; dsimp [leaf1] at hr; rcases (show r = 0 ∧ s = 0 by omega) with ⟨rfl, rfl⟩
  have : c = 0 := by simpa [nParts] using hc
  subst c
  have hm2 := RoundingBallsAux.isFloat64_zpow (-2) (by norm_num) (by norm_num)
  have hxy1 : (leaf1.pair M (fun _ => 1) 0 0 0).1 = .finite ((2 : ℝ) ^ (-2 : ℤ)) hm2 := by
    simp only [LeafBlock.pair, LeafBlock.exponent, leaf1, show (-1 : ℤ) + -1 = -2 by norm_num,
      show ¬ ((-2 : ℤ) < -600 ∨ (-2 : ℤ) > 600) by norm_num, if_false,
      pow2i_eq (-2) (by norm_num) (by norm_num)]
    exact (mul_rn_one M (.finite _ hm2) trivial).2
  obtain ⟨y200, _, heq200, hlo200, _⟩ := lit_bounds M ((10 : ℝ) ^ (200 : ℕ)) RoundingBallsAux.isFloat64_one
    (by simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num))
    (show (1 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ) by norm_num) (pow10_le_pow2_1000 (by norm_num))
  obtain ⟨yt, _, heqt, _, hhi_t⟩ := lit_bounds M (1 / (10 : ℝ) ^ (280 : ℕ)) RoundingBallsAux.isFloat64_zero
    (RoundingBallsAux.isFloat64_zpow (-10) (by norm_num) (by norm_num)) (by positivity)
    (by rw [one_div, show (2 : ℝ) ^ (-10 : ℤ) = (1024 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have h53 := RoundingBallsAux.isFloat64_zpow (-53) (by norm_num) (by norm_num)
  refine ⟨by norm_num [LeafBlock.exponent, leaf1], by norm_num [LeafBlock.exponent, leaf1], ?_, ?_, ?_, ?_, by simp⟩
  · rw [hxy1, heq200]; change |(2 : ℝ) ^ (-2 : ℤ)| < y200; norm_num; linarith
  · rintro ⟨_, hlt⟩; rw [hxy1, heqt] at hlt; change |(2 : ℝ) ^ (-2 : ℤ)| < yt at hlt; norm_num at hlt hhi_t; linarith
  · rintro ⟨h0, _⟩; exact h0 (by simp [fEq, leaf1, float64Zero])
  · change fLe float64Zero.abs (M.mul_ru float64One.abs (f64 ((2 : ℝ) ^ (-53 : ℤ))))
    rw [show float64Zero.abs = float64Zero by simp [Float64Val.abs, float64Zero],
      show float64One.abs = float64One by simp [Float64Val.abs, float64One], f64_eq h53, M.mul_ru_eq]
    dsimp only [ieeeMul, float64One]; rw [one_mul, roundRU_exact M h53]
    change (0 : ℝ) ≤ (2 : ℝ) ^ (-53 : ℤ); positivity

example (M : ArithModel) :
    let S : StoredForm := ⟨1, fun _ => 0, fun _ _ c => if c = 0 then 1 else 0, fun _ => 92,
      fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero⟩
    S.NoReport (fun _ => 0) ∧ S.ExponentsUsed false (fun _ => 0) ∧ leaf1.OK M (fun _ => 1) 0 0 0 ∧
    PartsOK false 1 [.leaf leaf1, .form S] ∧ PartsNoReport M false [.leaf leaf1, .form S] (fun _ => 1) := by
  intro S
  have hS : ∀ r s, s ≤ r → r < S.m → -700 ≤ S.exponent (fun _ => 0) r s ∧ S.exponent (fun _ => 0) r s ≤ 600 := fun r s _ hr => by
    dsimp [S] at hr
    rcases (show r = 0 ∧ s = 0 by omega) with ⟨rfl, rfl⟩
    norm_num [StoredForm.exponent, S]
  refine ⟨hS, fun r s hs hr _ => hS r s hs hr, leaf1_ok M 0 (by decide) 0 le_rfl 0 (by decide), ?_, ?_⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨fun r hr => by dsimp [leaf1] at hr ⊢; omega, fun r hr s hs _ => by dsimp [leaf1] at hr hs; omega⟩
    · rcases List.mem_singleton.mp hp' with rfl
      exact ⟨fun r hr => by dsimp [S] at hr ⊢; omega, fun r hr s hs => by dsimp [S] at hr; omega,
        fun r hr _ _ c _ => by dsimp [S] at hr ⊢; split_ifs <;> norm_num,
        fun _ _ => rfl, fun _ _ => ⟨0, RoundingBallsAux.isFloat64_zero, rfl, le_rfl⟩⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact leaf1_ok M
    · rcases List.mem_singleton.mp hp' with rfl
      exact fun r s _ hr => by dsimp [S] at hr; rcases (show r = 0 ∧ s = 0 by omega) with ⟨rfl, rfl⟩; norm_num [StoredForm.exponent, S]
private def mod8B2 : List ℕ := [256, 255, 253, 251, 247, 241, 239, 233]
private lemma mod8B2_tests : (⟨48, false, mod8B2.map fun p => (p, 0)⟩ : ModuliPlan).Tests := by
  have hcop : mod8B2.Pairwise Nat.Coprime := (by decide +kernel : mod8B2.Pairwise (fun a b => Nat.gcd a b == 1)).imp fun hab => by simpa [Nat.Coprime] using hab
  have hfst : (mod8B2.map fun p => (p, 0)).map Prod.fst = mod8B2 := by simp [List.map_map, Function.comp_def]
  have hprod : (⟨48, false, mod8B2.map fun p => (p, 0)⟩ : ModuliPlan).product = mod8B2.prod := by simp [ModuliPlan.product, hfst]
  refine ⟨by simpa [hfst] using hcop, fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact of_decide_eq_true ((List.all_eq_true.mp (by rfl : (mod8B2.all fun p => decide (p ≤ 256)) = true)) p hp),
    by simp [ModuliPlan.nMod, mod8B2], by rw [hprod]; norm_num [mod8B2], by norm_num [mod8B2],
    by have hs : Nat.size mod8B2.prod ≤ 64 := Nat.size_le.mpr (by norm_num [mod8B2]); simp only [ModuliPlan.nDigits, hprod, ceilDiv]; omega⟩

example :
    let P8 : ModuliPlan := ⟨48, false, mod8B2.map fun p => (p, 0)⟩
    let Z : PairMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    (⟨false, 1, 1, [.leaf leaf1], 24, float64One, 256, -1, 0, fun _ => False, fun _ => 0, P8, Z, fun _ => 0, fun _ => float64Zero⟩ :
      DenseInput).Require 42000 :=
  ⟨le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
   by simp [moduliPlan, beq_iff_eq.mp (by decide +kernel : (chooseModuli 48 false == some (mod8B2.map fun p => (p, 0))) = true)],
   mod8B2_tests, fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨fun _ hr => by dsimp [leaf1] at hr ⊢; omega, fun _ hr _ hs _ => by dsimp [leaf1] at hr hs; omega⟩⟩

example (M : ArithModel) :
    let body (s : FrontState Unit) (a : Attempt) : Except FaultKind ℕ × (ℕ × ℕ) :=
      if fLe a.shift float64One then (.error .surplus, s.words) else (.ok 42, (0, 0))
    ∃ a', attempts M float64One body 2 ⟨(), (4, 16)⟩ ⟨float64One, 1⟩ = some (⟨(), (0, 0)⟩, a', 42) ∧
      a'.shift = f64 100 ∧ a'.margin = 1 := by
  have h100 : IsFloat64 (100 : ℝ) := ⟨⟨100, 0, by norm_num, by norm_num, by norm_num⟩, by rw [abs_of_pos (by norm_num)]; have := (RoundingBallsAux.isFloat64_zpow 7 (by norm_num) (by norm_num)).2; norm_num at this; linarith⟩
  have h1000 : IsFloat64 (1000 : ℝ) := ⟨⟨1000, 0, by norm_num, by norm_num, by norm_num⟩, by rw [abs_of_pos (by norm_num)]; have := (RoundingBallsAux.isFloat64_zpow 10 (by norm_num) (by norm_num)).2; norm_num at this; linarith⟩
  refine ⟨⟨f64 100, 1⟩, ?_, rfl, rfl⟩
  simp only [attempts, nextAttempt, show fLe float64One float64One by simp [fLe, float64One], if_true, lit_exact M h1000,
    (mul_rn_one M (.finite 1000 h1000) trivial).1, show fLt float64One (.finite 1000 h1000) by simp [fLt, float64One],
    and_self, f64_eq h100, (mul_rn_one M (.finite 100 h100) trivial).2,
    show (1 : ℤ) - 3 + 3 = 1 by norm_num, show ¬ fLe (.finite 100 h100) float64One by simp [fLe, float64One], if_false]

example (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (site : ℕ) :
    let P : ModuliPlan := ⟨48, false, []⟩
    let Z : PairMat := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    let DI : DenseInput := ⟨false, 1, 1, [.leaf leaf1], 24, float64One, 256, -1, 0, fun _ => False, fun _ => 0, P, Z, fun _ => 0, fun _ => float64Zero⟩
    DI.NoReport M Lb ∧ DI.Accepted M Lb site := by
  intro P Z DI
  have h0 := RoundingBallsAux.isFloat64_zero; have h1 := RoundingBallsAux.isFloat64_one
  have h2 := RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num); have h4 := RoundingBallsAux.isFloat64_zpow 2 (by norm_num) (by norm_num)
  have hm1 := RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num); have hm2 := RoundingBallsAux.isFloat64_zpow (-2) (by norm_num) (by norm_num)
  have h24 : IsFloat64 ((2 : ℝ) ^ (24 : ℕ)) := by simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 24 (by norm_num) (by norm_num)
  have hm24 := RoundingBallsAux.isFloat64_zpow (-24) (by norm_num) (by norm_num); have h30 := isFloat64_one_add_zpow (-30) (by norm_num) (by norm_num)
  have h51 := isFloat64_one_add_zpow (-51) (by norm_num) (by norm_num); have h104 := RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num)
  have h103 := RoundingBallsAux.isFloat64_zpow (-103) (by norm_num) (by norm_num); have h102 := RoundingBallsAux.isFloat64_zpow (-102) (by norm_num) (by norm_num)
  have h101 := RoundingBallsAux.isFloat64_zpow (-101) (by norm_num) (by norm_num); have h100 := RoundingBallsAux.isFloat64_zpow (-100) (by norm_num) (by norm_num)
  have h900 := RoundingBallsAux.isFloat64_zpow (-900) (by norm_num) (by norm_num)
  have hpow0 : pow2i 0 = float64One := (by rw [pow2i_eq 0 (by norm_num) (by norm_num)]; simp [float64One]); have hpow24_fin : (pow2i 24).IsFin := (by rw [pow2i_eq 24 (by norm_num) (by norm_num)]; trivial); have hpowm24_fin : (pow2i (-24)).IsFin := by rw [pow2i_eq (-24) (by norm_num) (by norm_num)]; trivial
  have hz_a := (add_rn_z M float64Zero trivial).1; have hz_au := (add_ru_z M float64Zero trivial).1; have hz_s : M.sub_rn float64Zero float64Zero = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M h0
  have hz_f : M.fma_rn float64Zero float64Zero float64Zero = float64Zero := by rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero] using roundRN_exact M h0
  have hz_fu : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by rw [M.fma_ru_eq]; simpa [ieeeFma, float64Zero] using roundRU_exact M h0
  have hz_mu : ∀ x, x.IsFin → M.mul_ru float64Zero x = float64Zero := fun x hx => by cases x with | finite _ _ => rw [M.mul_ru_eq]; simpa [ieeeMul, float64Zero] using roundRU_exact M h0 | _ => exact False.elim hx
  have hz_squ : Lb.sqrt_ru float64Zero = float64Zero := by rw [hO.out1_card.1]; simpa [float64Zero] using roundRU_exact M h0
  have hz_f_fin : ∀ x : Float64Val, x.IsFin → M.fma_rn float64Zero x float64Zero = float64Zero := fun x hx => by cases x with | finite _ _ => rw [M.fma_rn_eq]; simpa [ieeeFma, float64Zero] using roundRN_exact M h0 | _ => exact False.elim hx
  have habs0 : float64Zero.abs = float64Zero := (by simp [Float64Val.abs, float64Zero]); have habs1 : float64One.abs = float64One := (by simp [Float64Val.abs, float64One]); have hneg0 : float64Zero.neg = float64Zero := by simp [Float64Val.neg, float64Zero]
  have ha_rd0 : Lb.add_rd float64Zero float64Zero = float64Zero := by rw [hO.out1_card.2.1, OutsideFactsV2.addRD, hneg0, hz_au, hneg0]
  have hpe0 : DI.pe M 0 = 1 := by
    have hsq1 : M.sqrt_rn float64One = float64One := by rw [M.sqrt_rn_eq]; simpa [float64One] using roundRN_exact M h1
    have hsz : assembleSize M [.leaf leaf1] 0 = float64One := by
      simp only [assembleSize, List.foldl_cons, List.foldl_nil, show (List.range leaf1.m).find? (fun r => leaf1.place r = 0) = some 0 by simp [leaf1]]
      change M.add_rn float64Zero float64One.abs = float64One; rw [habs1, (add_rn_z M float64One trivial).1]
    dsimp only [DenseInput.pe, assembleExponent, DI]; rw [hsz, hsq1, if_neg (by simp)]
    simp only [pow2Exponent, float64One, show (2 : ℝ) ^ (-150 : ℤ) < 1 by norm_num, if_true,
      int_log_two_eq (show (2 : ℝ) ^ (0 : ℤ) ≤ 1 by norm_num) (by norm_num)]; norm_num
  let qf : Float64Val := .finite ((2 : ℝ) ^ (-2 : ℤ)) hm2
  have hpair : ∀ c, leaf1.pair M (DI.pe M) 0 0 c = (if c = 0 then qf else float64Zero, float64Zero) := fun c => by
    simp only [LeafBlock.pair, LeafBlock.exponent, leaf1, hpe0, show (-1 : ℤ) + -1 = -2 by norm_num,
      show ¬ ((-2 : ℤ) < -600 ∨ (-2 : ℤ) > 600) by norm_num, if_false, pow2i_eq (-2) (by norm_num) (by norm_num),
      show ¬ (c = 1 ∧ (0 : ℕ) < 0) by simp]
    change (M.mul_rn (if c = 0 then float64One else float64Zero) qf, M.mul_rn float64Zero qf) = _
    by_cases hc : c = 0 <;> simp [hc]
    · exact ⟨(mul_rn_one M qf trivial).2, (mul_rn_z M qf trivial).1⟩
    · exact (mul_rn_z M qf trivial).1
  have hqtr : assembleEntry M false [.leaf leaf1] (DI.pe M) 0 0 = (fun c => (if c = 0 then qf else float64Zero, float64Zero), [qf]) := by
    have hse_z : sumExact M float64Zero float64Zero = (float64Zero, float64Zero) := by unfold sumExact; dsimp only; simp only [hz_a, hz_s]
    have hsr : M.sub_rn qf qf = float64Zero := by rw [M.sub_rn_eq]; simpa [qf, ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M h0
    have hsr0 : M.sub_rn qf float64Zero = qf := by rw [M.sub_rn_eq]; simpa [qf, ieeeAdd, Float64Val.neg, float64Zero] using roundRN_exact M hm2
    have hse_r : sumExact M float64Zero qf = (qf, float64Zero) := by unfold sumExact; dsimp only; simp only [(add_rn_z M qf trivial).1, hsr0, hsr, hz_s, hz_a]
    have hse_l : sumExact M qf float64Zero = (qf, float64Zero) := by unfold sumExact; dsimp only; simp only [(add_rn_z M qf trivial).2, hsr, hsr0, hz_s, hz_a]
    have hext : ∀ c, extendAdd M float64Zero float64Zero (leaf1.pair M (DI.pe M) 0 0 c).1 (leaf1.pair M (DI.pe M) 0 0 c).2 = (if c = 0 then qf else float64Zero, float64Zero) := fun c => by
      rw [hpair c]; by_cases hc : c = 0 <;> simp [hc, extendAdd, hse_r, hse_z, hse_l, hz_a]
    have htm : FrontPart.terms M (.leaf leaf1) (DI.pe M) 0 0 = [leaf1.pair M (DI.pe M) 0 0] := by simp [FrontPart.terms, leaf1, List.range_one]
    simp only [assembleEntry, List.flatMap_singleton, htm, List.foldl_cons, List.foldl_nil, addTerm, zeroEntry, show nParts false = 1 from rfl, List.range_one, hpair 0, if_true, habs0,
      show qf.abs = qf by simp [qf, Float64Val.abs],
      (add_ru_z M qf trivial).1, List.nil_append]
    exact congrArg₂ Prod.mk (funext hext) rfl
  have hamax0 : DI.amax M 0 = qf := by
    rw [DenseInput.amax, assembleMax, show DI.cx = false from rfl, show DI.parts = [.leaf leaf1] from rfl, show DI.n = 1 from rfl, show ((List.range (0 + 1)).filter fun j => 0 ≤ j ∧ j < 1) = [0] by simp]
    simp only [List.flatMap_singleton, hqtr, List.foldl_cons, List.foldl_nil, raiseMax]; exact if_pos (by change (0 : ℝ) < (2 : ℝ) ^ (-2 : ℤ); norm_num)
  have hst : ∀ i j c, (DI.start M Lb).hi i j c = (if i = 0 ∧ j = 0 ∧ c = 0 then qf else float64Zero) ∧ (DI.start M Lb).lo i j c = float64Zero := fun i j c => by
    simp only [DenseInput.start, assembledShifted, show formsOf DI.parts = [] from rfl, if_true, assembled]
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp only [show DI.cx = false from rfl, show DI.parts = [.leaf leaf1] from rfl, hqtr]; by_cases hc : c = 0 <;> simp [hc]
    · have hfl : (((List.range leaf1.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter fun rs => max (leaf1.place rs.1) (leaf1.place rs.2) = i ∧ min (leaf1.place rs.1) (leaf1.place rs.2) = j) = [] := by rw [List.filter_eq_nil_iff]; intro a ha; simp only [leaf1, List.range_one, Nat.zero_add, List.flatMap_singleton, List.map_singleton, List.mem_singleton] at ha; subst ha; simp [leaf1, show ¬ (0 = i ∧ 0 = j) from fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩]
      simp only [show DI.cx = false from rfl, show DI.parts = [.leaf leaf1] from rfl, assembleEntry, List.flatMap_singleton, FrontPart.terms, hfl, List.map_nil, List.foldl_nil, zeroEntry, show ¬ (i = 0 ∧ j = 0 ∧ c = 0) from fun hh => h ⟨hh.1, hh.2.1⟩, if_false, and_self]
  have he1_0 : DI.e1 M Lb 0 = -1 := by
    have hsq : M.sqrt_rn qf = .finite ((2 : ℝ) ^ (-1 : ℤ)) hm1 := by rw [M.sqrt_rn_eq]; dsimp only [qf]; rw [show Real.sqrt ((2 : ℝ) ^ (-2 : ℤ)) = (2 : ℝ) ^ (-1 : ℤ) by rw [show (2 : ℝ) ^ (-2 : ℤ) = ((2 : ℝ) ^ (-1 : ℤ)) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], if_pos (by norm_num)]; exact roundRN_exact M hm1
    have h9 := isFloat64_one_add_zpow (-9) (by norm_num) (by norm_num)
    have hp : IsFloat64 ((2 : ℝ) ^ (-1 : ℤ) * (1 + (2 : ℝ) ^ (-9 : ℤ))) := ⟨⟨(2 : ℤ) ^ 9 + 1, -10, by norm_num, by norm_num, by norm_num⟩, by rw [abs_of_pos (by norm_num)]; have := h2.2; rw [abs_of_pos (by norm_num)] at this; norm_num at this ⊢; linarith⟩
    simp only [DenseInput.e1, (hst 0 0 0).1, and_self, if_true, show qf.abs = qf by simp [qf, Float64Val.abs], hsq, f64_eq h9, show M.mul_rn (.finite _ hm1) (.finite _ h9) = .finite _ hp by rw [M.mul_rn_eq]; exact roundRN_exact M hp, pow2Exponent, show (2 : ℝ) ^ (-150 : ℤ) < (2 : ℝ) ^ (-1 : ℤ) * (1 + (2 : ℝ) ^ (-9 : ℤ)) by norm_num, int_log_two_eq (show (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ (-1 : ℤ) * (1 + (2 : ℝ) ^ (-9 : ℤ)) by norm_num) (by norm_num), show DI.col 0 = False from rfl, if_false, show (0 : ℕ) < DI.k by decide, show DI.marginPivot = -1 from rfl]; norm_num
  have hsc1 : DI.scaled1 M Lb = ⟨fun i j c => if i = 0 ∧ j = 0 ∧ c = 0 then float64One else float64Zero, fun _ _ _ => float64Zero⟩ := by
    have hp2 : pow2i 2 = .finite _ h4 := pow2i_eq 2 (by norm_num) (by norm_num)
    have hsp : scalePow2 M 2 qf = float64One := by dsimp only [scalePow2, qf]; rw [if_neg (by norm_num), hp2, mul_rn_pow2_fin M hm2 h4 (by norm_num; exact h1)]; simp [float64One]
    have hsp0 : scalePow2 M 2 float64Zero = float64Zero := by simp only [scalePow2, show ¬ ((2 : ℤ) > 900 ∨ (2 : ℤ) < -900) by norm_num, if_false, hp2]; exact (mul_rn_z M (.finite _ h4) trivial).1
    refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> dsimp only [DenseInput.scaled1, scaleMat]
    · by_cases h : j ≤ i ∧ i < 1
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        rw [if_pos (show (0 : ℕ) ≤ 0 ∧ 0 < DI.n by decide), he1_0, show -(-1 : ℤ) + -(-1 : ℤ) = 2 by norm_num, (hst 0 0 c).1]; by_cases hc : c = 0 <;> simp [hc, hsp, hsp0]
      · rw [if_neg (show ¬ (j ≤ i ∧ i < DI.n) from h), (hst i j c).1]; split_ifs with h0' <;> [exact absurd ⟨by omega, by omega⟩ h; rfl]
    · by_cases h : j ≤ i ∧ i < 1
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        rw [if_pos (show (0 : ℕ) ≤ 0 ∧ 0 < DI.n by decide), he1_0, show -(-1 : ℤ) + -(-1 : ℤ) = 2 by norm_num, (hst 0 0 c).2, hsp0]
      · rw [if_neg (show ¬ (j ≤ i ∧ i < DI.n) from h), (hst i j c).2]
  have hsh : DI.shifted M Lb = Z := by
    have hda : diagAdd M Lb (float64One, float64Zero) float64One minusOne = (float64Zero, float64Zero) := by
      have hmo := (mul_rn_one M minusOne (by simp [minusOne, Float64Val.neg, float64One, Float64Val.IsFin])).1
      have hs1 : M.add_rn float64One minusOne = float64Zero := by rw [M.add_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
      have hs2 : M.sub_rn float64Zero minusOne = float64One := by rw [M.sub_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h1
      have hs2' : M.sub_rn float64Zero float64One = minusOne := by rw [M.sub_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M (isFloat64_neg h1)
      have hs3 : M.sub_rn float64One float64One = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
      have hs4 : M.sub_rn minusOne minusOne = float64Zero := by rw [M.sub_rn_eq]; simpa [ieeeAdd, minusOne, Float64Val.neg, float64One, float64Zero] using roundRN_exact M h0
      simp [diagAdd, hmo, sumExact, hs1, hs2, hs2', hs3, hs4, hz_s, ha_rd0, hz_a]
    refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> by_cases h : i = j ∧ c = 0 ∧ i < 1
    · obtain ⟨rfl, rfl, hi⟩ := h; rcases (show i = 0 by omega) with rfl; simp [DenseInput.shifted, diagAddMat, hsc1, DI, Z, hda]
    · dsimp only [DenseInput.shifted, diagAddMat]; rw [hsc1, if_neg (show ¬ (i = j ∧ c = 0 ∧ i < DI.k) from h)]
      change (if i = 0 ∧ j = 0 ∧ c = 0 then float64One else float64Zero) = float64Zero; split_ifs with h0' <;> [exact absurd ⟨by omega, h0'.2.2, by omega⟩ h; rfl]
    · obtain ⟨rfl, rfl, hi⟩ := h; rcases (show i = 0 by omega) with rfl; simp [DenseInput.shifted, diagAddMat, hsc1, DI, Z, hda]
    · dsimp only [DenseInput.shifted, diagAddMat]; rw [hsc1, if_neg (show ¬ (i = j ∧ c = 0 ∧ i < DI.k) from h)]
  have hV0 : DI.V0 M Lb = Z := by rw [DenseInput.V0, hsh]; refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> simp [scaleMat, show ¬ (j ≤ i ∧ DI.k ≤ i ∧ i < DI.n) by dsimp [DI]; omega, Z]
  have hffu : ∀ xs : List ℕ, xs.foldl (fun sq _ => M.fma_ru float64Zero float64Zero sq) float64Zero = float64Zero := fun xs => by induction xs with | nil => rfl | cons _ _ ih => simpa [hz_fu] using ih
  have hfau : ∀ xs : List ℕ, xs.foldl (fun acc _ => M.add_ru acc float64Zero) float64Zero = float64Zero := fun xs => by induction xs with | nil => rfl | cons _ _ ih => simpa [hz_au] using ih
  have hw0 : ∀ s, (∀ l, s l = float64Zero) → ∀ l, warpSumRU M s l = float64Zero := by
    have hst0 : ∀ k s, (∀ l, s l = float64Zero) → ∀ l, warpStep M k s l = float64Zero := fun _ _ hs _ => by simp only [warpStep, hs, hz_au]
    exact fun _ hs l => hst0 _ _ (hst0 _ _ (hst0 _ _ (hst0 _ _ (hst0 _ _ hs)))) l
  have hrn : rowNorm M Lb (pieceRow false Z 0 0 1) = float64Zero := by
    have hrss : ∀ l, rowSquareSum M (pieceRow false Z 0 0 1) l 32 = float64Zero := fun l => by
      rw [rowSquareSum, show (pieceRow false Z 0 0 1).nVals = 1 from rfl, List.range_one]
      by_cases hl : l = 0 <;> [exact (by subst hl; simp [rowSize, pieceRow, Z, Row.shift, hpow0, habs0, hz_mu float64Zero trivial, hz_au, hz_fu]); simp [hl, show ¬ (0 % 32 = l) by omega]]
    rw [rowNorm, if_pos (by decide)]; simp only [hw0 _ hrss, hz_squ]
  have hnear24 : nearestInt128 M float64Zero (pow2i 24) = nearestNone := by
    have hrf : rintF float64Zero = float64Zero := by simp [rintF, rintZ, float64Zero, f64, h0]
    have h63f : (f64 ((2 : ℝ) ^ (63 : ℤ))).IsFin := by rw [f64, dif_pos (RoundingBallsAux.isFloat64_zpow 63 (by norm_num) (by norm_num))]; trivial
    have hm63f : (f64 ((2 : ℝ) ^ (-63 : ℤ))).IsFin := by rw [f64, dif_pos (RoundingBallsAux.isFloat64_zpow (-63) (by norm_num) (by norm_num))]; trivial
    rw [nearestInt128, (mul_rn_z M _ hpow24_fin).1, hrf, hz_s, if_neg (fun ⟨_, h⟩ => h (by simp [fEq, float64Zero]))]
    exact congrArg₂ (fun a b => NearestInt.mk a b float64Zero float64Zero)
      (by show u128 (double2ll (rintF (M.mul_rn float64Zero _)) * _ + double2ll (M.fma_rn (rintF (M.mul_rn float64Zero _)).neg _ float64Zero)) = 0; rw [(mul_rn_z M _ hm63f).1, hrf, hneg0, hz_f_fin _ h63f]; simp [double2ll, float64Zero, rintZ, u128])
      (by show rintZ (0 : ℝ) = 0; simp [rintZ, Int.fract])
  have hrrho : rowRho M Lb (pieceRow false Z 0 0 1) 24 float64Zero = float64Zero := by
    have hre : ∀ a, rowRestEntry M (pieceRow false Z 0 0 1) 24 a = float64Zero := fun _ => by simp only [rowRestEntry, rowNearHi, rowNearLo, pieceRow, Z, Row.ex, Row.shift, add_zero, one_mul, hnear24, nearestNone, habs0, hz_au]
    rw [rowRho, show (List.range (ceilDiv (padded128 (pieceRow false Z 0 0 1).inner) 512)).foldl (fun acc k => M.add_ru acc (rowPartial M (pieceRow false Z 0 0 1) 24 k)) float64Zero = float64Zero by
      simp only [show ∀ k, rowPartial M (pieceRow false Z 0 0 1) 24 k = float64Zero from fun _ => hw0 _ (fun _ => by simp only [hre]; exact hffu _) _]; exact hfau _]; simp [fLt, float64Zero, hz_squ, hz_au]
  have hto : ToIntegersNoReport M Lb (pieceRow false Z 0 0 1) 24 (some 24) := by
    obtain ⟨y105, _, heq105, hlo105, _⟩ := lit_bounds M ((10 : ℝ) ^ (105 : ℕ)) h1 (by simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)) (show (1 : ℝ) ≤ (10 : ℝ) ^ (105 : ℕ) by norm_num) (pow10_le_pow2_1000 (by norm_num))
    refine ⟨by norm_num, by norm_num, trivial, by simp only [NormModerate, hrn, heq105, fLt, float64Zero]; linarith, by change (24 : ℤ) ≤ 480; norm_num, by change (-480 : ℤ) ≤ 24; norm_num, ?_⟩
    change fLe (M.add_ru (M.mul_ru (rowNorm M Lb (pieceRow false Z 0 0 1)) (pow2i 24)) (rowRho M Lb (pieceRow false Z 0 0 1) 24 (rowNorm M Lb (pieceRow false Z 0 0 1)))) (pow2i 24)
    rw [hrn, hrrho, hz_mu _ hpow24_fin, hz_au, pow2i_eq 24 (by norm_num) (by norm_num)]; simp [fLe, float64Zero]
  have hF0 : DI.elim.factorWords M Lb 0 1 = Z := by
    refine congrArg₂ PairMat.mk ?_ ?_ <;> funext i j c <;> (simp only [Elim.factorWords, Elim.blockOf, piecesOf, Elim.candInts, DenseInput.elim, DI, toIntegers, rowExpOf, Nat.cast_ofNat,
      rowNearHi, rowNearLo, pieceRow, Z, Row.ex, Row.shift, add_zero, one_mul, hnear24, nearestNone, (mul_rn_z M _ hpowm24_fin).1, Nat.sub_zero, show (1 : ℕ) ≤ 256 by norm_num, if_true, List.getLast?_singleton, Option.getD_some]; split_ifs <;> rfl)
  have hQ0 : ∀ q : Bool, (toIntegers M Lb (pieceRow false Z 0 0 1) 24 (some 24) q false).intNorm = float64Zero := fun _ => by simp [toIntegers, rowExpOf, hrn, hrrho, hz_mu _ hpow24_fin, hz_au]
  have hcrt0 : ∀ (A B : RowInts), A.intNorm = float64Zero → B.intNorm = float64Zero → A.rowExp = 24 → B.rowExp = 24 →
      let o := productOfIntegers M Lb P A B (A.residues P) (negateColumns [] 0 B.inner (B.residues P)) minusOne (Z.entry 0 0) 0
      ¬ o.fail ∧ o.outHi = float64Zero := fun A B hA hB hAe hBe => by
    have hnd : P.nDigits = 2 := by simp [ModuliPlan.nDigits, P, ModuliPlan.product, ceilDiv]
    have h38f := RoundingBallsAux.isFloat64_zpow 38 (by norm_num) (by norm_num); have hm38f := RoundingBallsAux.isFloat64_zpow (-38) (by norm_num) (by norm_num)
    have hqt0 : P.quot Lb 0 = f64 ((2 : ℝ) ^ (38 : ℤ)) := by simp only [ModuliPlan.quot, hnd, show (0 : ℕ) + 1 ≤ 2 by norm_num, if_true, P, ModuliPlan.product, List.map_nil, List.prod_nil, show 38 * (2 - 1 - 0) = 38 by norm_num]; rw [hO.out5_processor.2.1 _ _ (by norm_num)]; simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_one, Int.cast_one, div_one]; rw [show ((2 : ℝ) ^ (38 : ℕ)) = (2 : ℝ) ^ (38 : ℤ) by norm_cast, rn_exact M h38f]
    have hqt1 : P.quot Lb 1 = float64One := by simp only [ModuliPlan.quot, hnd, show (1 : ℕ) + 1 ≤ 2 by norm_num, if_true, P, ModuliPlan.product, List.map_nil, List.prod_nil, show 38 * (2 - 1 - 1) = 0 by norm_num, pow_zero]; rw [hO.out5_processor.2.1 _ _ (by norm_num)]; simp only [Nat.cast_one, Int.cast_one, div_one, rn_exact M h1, f64_eq h1, float64One]
    have hpush0 : JoinSec5B.pushTriple M float64Zero float64Zero float64Zero float64Zero = (float64Zero, float64Zero, float64Zero) := by simp [JoinSec5B.pushTriple, sumExact, hz_a, hz_s]
    have hsc1 : (M.mul_rn minusOne (pow2i (-24))).IsFin := by rw [pow2i_eq (-24) (by norm_num) (by norm_num), minusOne, M.mul_rn_eq]; simp only [Float64Val.neg, float64One, ieeeMul, neg_one_mul]; rw [roundRN_exact M (isFloat64_neg hm24)]; trivial
    have h32768 : IsFloat64 (32768 : ℝ) := by rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℤ) by norm_num]; exact RoundingBallsAux.isFloat64_zpow 15 (by norm_num) (by norm_num)
    simp only [productOfIntegers, crtFinish, show decide ((0 : ℕ) = 1) = false from rfl,
      show ∀ l, accumulateDigits M P (modularTile P (padded128 A.inner) (A.residues P) (negateColumns [] 0 B.inner (B.residues P))) false l = float64Zero from fun _ => by simp [accumulateDigits, P, ModuliPlan.nMod],
      hnd, show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, lt_self_iff_false, if_false, hqt0, hqt1, hz_f_fin float64One trivial, hz_f_fin (f64 ((2 : ℝ) ^ (38 : ℤ))) (by rw [f64_eq h38f]; trivial),
      show rintF float64Zero = float64Zero by simp [rintF, rintZ, float64Zero, f64, h0], hneg0,
      show ∀ l, M.fma_rn float64Zero (P.prodDigit l) float64Zero = float64Zero from fun l => by
        by_cases hl : l = 0
        · subst hl; rw [show P.prodDigit 0 = float64One by simp [ModuliPlan.prodDigit, P, ModuliPlan.product, digit38, f64, h1, float64One], hz_f_fin float64One trivial]
        · simp only [ModuliPlan.prodDigit, P, ModuliPlan.product, List.map_nil, List.prod_nil, digit38, Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : 38 * l ≠ 0) (by norm_num : 1 < 2)), Nat.zero_mod, Nat.cast_zero, f64, dif_pos h0]; exact hz_f,
      List.range_one, List.foldl_cons, List.foldl_nil, List.reverse_singleton, (mul_rn_z M (f64 ((2 : ℝ) ^ (-38 : ℤ))) (by rw [f64_eq hm38f]; trivial)).1,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 0 + 1), Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) + 1 ≠ 0),
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, hz_a, hA, hB, hAe, hBe, hz_mu float64Zero trivial, hz_mu (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))) (by rw [f64_eq (isFloat64_one_add_zpow (-40) (by norm_num) (by norm_num))]; trivial), not_or, not_not, Z, PairMat.entry]
    rw [hpow0, (mul_rn_z M float64One trivial).1, (mul_rn_z M (pow2i 38) (by rw [pow2i_eq 38 (by norm_num) (by norm_num)]; trivial)).1, hpush0, (mul_rn_z M (M.mul_rn minusOne (pow2i (-24))) hsc1).1, (mul_rn_z M (pow2i (-24)) hpowm24_fin).1, hpush0, habs0]
    exact ⟨⟨by simp only [fLt, float64Zero, f64, dif_pos h32768]; norm_num, by simp [fLe, float64Zero]⟩, by simp [hpush0, sumExact, hz_a, hz_s]⟩
  have hneg0' : DI.neg = [] := by simp [DenseInput.neg, blocksOf, rowRange, DI]
  have hres0 : DI.residual M Lb 0 0 0 = float64Zero := by
    rw [DenseInput.residual, Elim.residualWord, Elim.residualEntry, hF0]; simpa [Elim.beforeEntry, Elim.afterPieces, Elim.blockOf, piecesOf, Elim.candInts, Elim.rightResidues, Elim.readInts, DenseInput.elim, hneg0', hV0, DI, Z] using (hcrt0 _ _ (hQ0 true) (hQ0 false) rfl rfl).2
  have hsur : fLt (DI.sur M Lb site 0) float64One ∧ (DI.sur M Lb site 0).IsFin := by
    have hpr0 : ∀ (hi : Words) (lo : Option Words), hi 0 0 0 = float64Zero → (match lo with | none => True | some L => L 0 0 0 = float64Zero) → ∀ bx, absPartRow M false hi lo 1 none (some 0) bx 0 = float64Zero := fun hi lo hhi hlo bx => by
      unfold absPartRow; split_ifs
      · rfl
      simp only [show ∀ w, warpSumRU M (fun lane => M.mul_ru (absEntry M false hi lo (some 0) 1 0 (bx * 256 + 32 * w + lane)) (if bx * 256 + 32 * w + lane < 1 then weightOr1 none (bx * 256 + 32 * w + lane) else float64Zero)) 0 = float64Zero from fun w => hw0 _ (fun lane => by
        by_cases hj : bx * 256 + 32 * w + lane = 0
        · obtain ⟨rfl, rfl, rfl⟩ : bx = 0 ∧ w = 0 ∧ lane = 0 := by omega
          cases lo <;> simp [absEntry, absStored, weightOr1, hhi, habs0, hz_au, hz_mu float64One trivial, hlo]
        · simp [absEntry, absStored, show ¬ (bx * 256 + 32 * w + lane < 1) by omega, hz_mu float64Zero trivial]) 0]; exact hfau _
    have hpc0 : ∀ (hi : Words) (lo : Option Words) b, absPartCol M false hi lo 1 1 none (some 0) b 0 = float64Zero := fun _ _ b => by
      unfold absPartCol; split_ifs <;> [rfl; cases b with | zero => simp [List.range_one] | succ b' => simp [show min 64 (1 - (b' + 1) * 64) = 0 by omega]]
    have hr_eq : DI.r M Lb 0 = float64Zero := by
      simp only [DenseInput.r, cutRange, show DI.k = 1 from rfl, show DI.n = 1 from rfl, Nat.sub_self, show ceilDiv 0 32768 = 0 by decide, List.range_zero, List.map_nil, List.foldl_nil, sumsFirst, blocksOf, show DI.cx = false from rfl, show DI.block = 256 from rfl, Nat.sub_zero, show (1 : ℕ) ≤ 256 by norm_num, if_true, List.foldl_cons, addPanelSame, show rowRange 0 1 = [0] from rfl, show rowRange 1 1 = [] from rfl, show List.toChunks 16384 ([] : List ℕ) = [] by simp [List.toChunks], addSquare, addColSums, addRowSums, show placeOf [0] 0 = some 0 from rfl, List.length_singleton, show (0 : ℕ) ≤ 0 ∧ (0 : ℕ) < 1 by norm_num, and_self, absSumsCol, absSumsRow, show ceilDiv 1 64 = 1 by decide, show ceilDiv 1 256 = 1 by decide, List.range_one, hpc0, zeroVec, hz_au]
      rw [hpr0 _ none (by simpa using hres0) trivial, hz_au, hz_au]
    have hr0_eq : DI.r0 M Lb 0 = float64Zero := by
      rw [DenseInput.r0]; dsimp only; rw [if_pos (rfl : DI.n = DI.k), if_pos (by decide : 0 < DI.k), hsh]
      simp only [show DI.cx = false from rfl, show DI.k = 1 from rfl, absSumsSame, absSumsCol, absSumsRow, show ceilDiv 1 64 = 1 by decide, show ceilDiv 1 256 = 1 by decide, List.range_one, List.foldl_cons, List.foldl_nil, hpc0, hpr0 Z.hi (some Z.lo) rfl rfl, zeroVec, hz_au]
    have hrounds : DI.rounds M = 1 := by simp [DenseInput.rounds, roundsOf, DI]
    have hu0 : DI.uVec M Lb 0 = .finite ((2 : ℝ) ^ (1 : ℤ)) h2 := by
      simp only [DenseInput.uVec, DenseInput.expo, DenseInput.e2, show (0 : ℕ) < DI.k by decide, if_true, he1_0, add_zero, neg_neg, exactPow2, show ¬ (1023 < (1 : ℤ)) by norm_num, if_false, show (-1074 : ℤ) ≤ 1 by norm_num, f64, dif_pos h2]
    have hm2_2 : M.mul_rn qf (.finite ((2 : ℝ) ^ (1 : ℤ)) h2) = .finite ((2 : ℝ) ^ (-1 : ℤ)) hm1 := by rw [mul_rn_pow2_fin M hm2 h2 (by rw [show (-2 : ℤ) + 1 = -1 by norm_num]; exact hm1)]; congr 1
    have h104_2 : M.mul_rn (.finite ((2 : ℝ) ^ (-104 : ℤ)) h104) (.finite ((2 : ℝ) ^ (1 : ℤ)) h2) = .finite ((2 : ℝ) ^ (-103 : ℤ)) h103 := by rw [mul_rn_pow2_fin M h104 h2 (by rw [show (-104 : ℤ) + 1 = -103 by norm_num]; exact h103)]; congr 1
    have hcs1 : cardSum Lb site 1 (DI.uVec M Lb) = .finite ((2 : ℝ) ^ (1 : ℤ)) h2 := by rw [cardSum, dif_pos Nat.zero_lt_one, isSumTree_singleton M (fun i : Fin 1 => DI.uVec M Lb i) _ (hO.out6_torch_numpy.2.2.2.1 site 1 Nat.zero_lt_one _)]; exact hu0
    have hcs2 : cardSum Lb (site + 1) 1 (fun j => M.mul_rn (DI.amax M j) (DI.uVec M Lb j)) = .finite ((2 : ℝ) ^ (-1 : ℤ)) hm1 := by rw [cardSum, dif_pos Nat.zero_lt_one, isSumTree_singleton M (fun i : Fin 1 => M.mul_rn (DI.amax M i) (DI.uVec M Lb i)) _ (hO.out6_torch_numpy.2.2.2.1 (site + 1) 1 Nat.zero_lt_one _)]; dsimp only [Fin.val_zero]; rw [hamax0, hu0]; exact hm2_2
    have h103s : M.add_rn (M.mul_rn (DI.r M Lb 0) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))) (M.mul_rn (DI.eta M) (M.add_rn (DI.r0 M Lb 0) (lit M (((DI.rounds M + 1) * DI.n : ℕ) : ℝ)))) = .finite ((2 : ℝ) ^ (-103 : ℤ)) h103 := by
      have h2l : lit M (2 : ℝ) = .finite ((2 : ℝ) ^ (1 : ℤ)) h2 := by rw [lit_exact M (by simpa using h2)]; congr 1; norm_num
      simp only [DenseInput.eta, hr_eq, hr0_eq, hrounds, show DI.n = 1 from rfl, Nat.cast_one, show ((1 + 1) * 1 : ℕ) = 2 from rfl, Nat.cast_ofNat, show lit M (1 : ℝ) = float64One from lit_exact M h1, h2l, f64_eq h104, f64_eq h51, (mul_rn_one M (.finite _ h104) trivial).1, (mul_rn_z M (.finite _ h51) trivial).1, (add_rn_z M (.finite _ h2) trivial).1, h104_2, (add_rn_z M (.finite _ h103) trivial).1]
    have ht_eq : M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (DI.nParts' : ℝ))) (DI.uVec M Lb 0)) (M.add_rn (M.mul_rn (DI.amax M 0) (cardSum Lb site 1 (DI.uVec M Lb))) (cardSum Lb (site + 1) 1 (fun j => M.mul_rn (DI.amax M j) (DI.uVec M Lb j))))) sumFactor = M.mul_rn (.finite ((2 : ℝ) ^ (-103 : ℤ)) h103) (.finite (1 + (2 : ℝ) ^ (-30 : ℤ)) h30) := by
      simp only [show DI.nParts' = 1 from rfl, Nat.cast_one, show lit M (1 : ℝ) = float64One from lit_exact M h1, f64_eq h104, (mul_rn_one M (.finite _ h104) trivial).1, hu0, h104_2, hamax0, hcs1, hcs2, hm2_2, show M.add_rn (.finite _ hm1) (.finite _ hm1) = float64One by rw [M.add_rn_eq]; dsimp only [ieeeAdd]; rw [show (2 : ℝ) ^ (-1 : ℤ) + (2 : ℝ) ^ (-1 : ℤ) = 1 by norm_num]; exact roundRN_exact M h1, (mul_rn_one M (.finite _ h103) trivial).1, sumFactor, f64_eq h30]
    obtain ⟨zt, hzt, heqt, hz0t, hlet⟩ := rn_op_le M h102 (by norm_num) (by norm_num : (2 : ℝ) ^ (-103 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)) ≤ (2 : ℝ) ^ (-102 : ℤ))
    obtain ⟨zs, hzs, heqs, hz0s, hles⟩ := rn_op_le M h101 (by positivity) (by norm_num at hlet ⊢; linarith : (2 : ℝ) ^ (-103 : ℤ) + zt ≤ (2 : ℝ) ^ (-101 : ℤ))
    obtain ⟨zf, hzf, heqf, hz0f, hlef⟩ := rn_op_le M h100 (by positivity) (by linarith [hles, zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -101), show (2 : ℝ) ^ (-100 : ℤ) = (2 : ℝ) ^ (-101 : ℤ) + (2 : ℝ) ^ (-101 : ℤ) by norm_num] : zs + (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ))
    obtain ⟨zr, hzr, heqr, _, hler⟩ := rn_op_le M hm1 (by positivity) (by norm_num at hlef ⊢; linarith : zf * (1 + (2 : ℝ) ^ (-30 : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ))
    have ht' : M.mul_rn (.finite ((2 : ℝ) ^ (-103 : ℤ)) h103) (.finite (1 + (2 : ℝ) ^ (-30 : ℤ)) h30) = .finite zt hzt := (by rw [M.mul_rn_eq]; exact heqt); have hs' : M.add_rn (.finite ((2 : ℝ) ^ (-103 : ℤ)) h103) (.finite zt hzt) = .finite zs hzs := by rw [M.add_rn_eq]; exact heqs
    have hf' : M.add_rn (.finite zs hzs) (f64 ((2 : ℝ) ^ (-900 : ℤ))) = .finite zf hzf := (by rw [f64_eq h900, M.add_rn_eq]; exact heqf); have hr' : M.mul_rn (.finite zf hzf) sumFactor = .finite zr hzr := by rw [show sumFactor = .finite _ h30 from f64_eq h30, M.mul_rn_eq]; exact heqr
    rw [show DI.sur M Lb site 0 = .finite zr hzr by unfold DenseInput.sur; dsimp only; rw [show DI.n = 1 from rfl, h103s, ht_eq, ht', hs', hf', hr']]
    exact ⟨by change zr < 1; norm_num at hler; linarith, trivial⟩
  have hsc_e1 : ScaleMatNoReport M false (fun i j => j ≤ i ∧ i < DI.n) (fun i j => -DI.e1 M Lb i + -DI.e1 M Lb j) (DI.start M Lb) := by
    intro i j ⟨_, hi⟩ c hc; dsimp only [nParts] at hc; simp at hc; subst c; rcases (show i = 0 ∧ j = 0 by dsimp [DI] at hi; omega) with ⟨rfl, rfl⟩
    dsimp only; rw [he1_0, show -(-1 : ℤ) + -(-1 : ℤ) = 2 by norm_num, (hst 0 0 0).1, if_pos ⟨rfl, rfl, rfl⟩, (hst 0 0 0).2]
    have hp2 : pow2i 2 = .finite _ h4 := pow2i_eq 2 (by norm_num) (by norm_num); have hpm2 : pow2i (-2) = .finite _ hm2 := pow2i_eq (-2) (by norm_num) (by norm_num)
    obtain ⟨y300, _, heq300, hlo300, _⟩ := lit_bounds M ((10 : ℝ) ^ (300 : ℕ)) (show IsFloat64 (2 : ℝ) by simpa using h2) (show IsFloat64 ((2 : ℝ) ^ (1000 : ℕ)) by simpa [zpow_natCast] using RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)) (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) (pow10_le_pow2_1000 le_rfl)
    refine ⟨⟨by norm_num, by norm_num, fun ⟨hne, _⟩ => by rw [hp2, hpm2] at hne; dsimp only [qf] at hne; rw [mul_rn_pow2_fin M hm2 h4 (by rw [show (-2 : ℤ) + 2 = 0 by norm_num, zpow_zero]; exact h1), show M.mul_rn (.finite ((2 : ℝ) ^ ((-2 : ℤ) + 2)) _) (.finite ((2 : ℝ) ^ (-2 : ℤ)) hm2) = .finite ((2 : ℝ) ^ (-2 : ℤ)) hm2 by rw [M.mul_rn_eq]; dsimp only [ieeeMul]; rw [show (2 : ℝ) ^ ((-2 : ℤ) + 2) * (2 : ℝ) ^ (-2 : ℤ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num]; exact roundRN_exact M hm2] at hne; exact hne (by simp [fEq]), fun _ => by rw [hp2]; dsimp only [qf]; rw [mul_rn_pow2_fin M hm2 h4 (by rw [show (-2 : ℤ) + 2 = 0 by norm_num, zpow_zero]; exact h1), heq300]; change |(2 : ℝ) ^ ((-2 : ℤ) + 2)| < y300; norm_num; linarith⟩, ⟨by norm_num, by norm_num, fun ⟨hne, _⟩ => by rw [hp2, hpm2, (mul_rn_z M (.finite _ h4) trivial).1, (mul_rn_z M (.finite _ hm2) trivial).1] at hne; exact hne (by simp [fEq, float64Zero]), fun h => by simp at h⟩⟩
  refine ⟨⟨fun p hp => by rcases List.mem_singleton.mp hp with rfl; intro r hr s hs c hc; have := leaf1_ok M r hr s hs c hc; rwa [← hpe0] at this, hsc_e1, fun _ _ ⟨_, h1', h2'⟩ => by dsimp [DI] at h1' h2'; omega,
    fun i j hj _ hi => by
      dsimp only [DI] at hj hi; obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨by simp [Elim.PiecesNoReport, piecesOf, DenseInput.elim, DI], by simpa [DenseInput.elim, Elim.blockOf, piecesOf, DI, Z] using hto, by rw [hF0]; simpa [DenseInput.elim, Elim.blockOf, piecesOf, DI, Z] using hto,
        by rw [Elim.readInts, hF0]; simp only [toIntegers, rowExpOf, DenseInput.elim, Elim.blockOf, piecesOf, show DI.cx = false from rfl, show DI.bits = 24 from rfl, show DI.block = 256 from rfl, show DI.k = 1 from rfl, Nat.sub_zero, show (1 : ℕ) ≤ 256 by norm_num, if_true, List.getLast?_singleton, Option.getD_some, Nat.cast_ofNat, hrn, hrrho, hz_mu _ hpowm24_fin]; simp [fEq, float64Zero],
        fun c hc => by rcases (show c = 0 by simp [nParts, DenseInput.elim, DI] at hc; omega) with rfl; rw [Elim.residualEntry, hF0]; simpa [DenseInput.elim, Elim.blockOf, piecesOf, Elim.candInts, Elim.rightResidues, Elim.readInts, Elim.beforeEntry, Elim.afterPieces, hneg0', hV0, DI, Z] using (hcrt0 _ _ (hQ0 true) (hQ0 false) rfl rfl).1⟩,
    fun _ _ h1' _ h3' => by dsimp [DI] at h1' h3'; omega,
    fun i hi => by
      obtain rfl : i = 0 := by dsimp [DI] at hi; omega
      have h424 : IsFloat64 ((4 : ℝ) ^ (24 : ℕ)) := by rw [show (4 : ℝ) ^ (24 : ℕ) = (2 : ℝ) ^ (48 : ℤ) by norm_num]; exact RoundingBallsAux.isFloat64_zpow 48 (by norm_num) (by norm_num)
      simp only [DenseInput.q, blocksOf, Elim.candInts, DenseInput.elim, DI, Nat.sub_zero, show (1 : ℕ) ≤ 256 by norm_num, if_true, Option.getD_some, List.filter_cons, List.filter_nil, show (0 : ℕ) ≤ 0 by omega, decide_true, List.foldl_cons, List.foldl_nil, Nat.cast_ofNat, hQ0 true, (mul_rn_z M float64Zero trivial).1, hz_a, (mul_rn_z M sumFactor (by rw [sumFactor, f64_eq h30]; trivial)).1, f64_eq h424]; change (0 : ℝ) ≤ (4 : ℝ) ^ (24 : ℕ); positivity⟩,
    ⟨fun i hi => by rcases (show i = 0 by dsimp [DI] at hi; omega) with rfl; exact hsur.1, fun i hi => by rcases (show i = 0 by dsimp [DI] at hi; omega) with rfl; exact hsur.2⟩⟩

end NSOrbit.Rnd2aDefs
