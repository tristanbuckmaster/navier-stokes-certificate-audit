import NSOrbit.Statements.RoundingBalls

open scoped BigOperators Classical

namespace NSOrbit

namespace RoundingProductsAux

lemma isFloat64_pow2_neg106 : IsFloat64 ((2 : ℝ) ^ (-106 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-106) (by norm_num) (by norm_num)

lemma isFloat64_pow2_neg100 : IsFloat64 ((2 : ℝ) ^ (-100 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-100) (by norm_num) (by norm_num)

lemma isFloat64_pow2_pos100 : IsFloat64 ((2 : ℝ) ^ (100 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow 100 (by norm_num) (by norm_num)

lemma isFloat64_pow2_neg300 : IsFloat64 ((2 : ℝ) ^ (-300 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-300) (by norm_num) (by norm_num)

lemma le_omegaMax_of_le_pow53 {x : ℝ} (hx : x ≤ (2 : ℝ) ^ (53 : ℤ)) : x ≤ omegaMax := by
  unfold omegaMax
  have h0 : (2 : ℝ) ^ (53 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (53 : ℤ) ≤ 971)
  have hp1 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (972 : ℤ) ≤ 1024)
  have hp3 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
    calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (972 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hfinal : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by
    exact le_sub_iff_add_le.mpr (by rw [hp3]; exact hp1)
  exact le_trans hx (le_trans h0 hfinal)

lemma isFloat64_one_add_pow2_neg39 : IsFloat64 (1 + (2 : ℝ) ^ (-39 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 39 + 1, -39, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_one_add_pow2_neg50 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 50 + 1, -50, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_one_sub_pow2_neg50 : IsFloat64 (1 - (2 : ℝ) ^ (-50 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 50 - 1, -50, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by norm_num)]
  exact le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_one_add_pow2_neg51 : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 51 + 1, -51, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_three_halves : IsFloat64 ((3 : ℝ) / 2) := by
  refine ⟨⟨3, -1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by norm_num)]
  exact le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_of_nat_lt_2_53 (k : ℕ) (hk : k < 2 ^ 53) : IsFloat64 (k : ℝ) := by
  refine ⟨⟨(k : ℤ), 0, ?_, by norm_num, by simp⟩, ?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg k)]
    omega
  · rw [abs_of_nonneg (Nat.cast_nonneg k)]
    refine le_omegaMax_of_le_pow53 ?_
    have h1 : (k : ℝ) ≤ ((2 ^ 53 : ℕ) : ℝ) := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ ((2 ^ 53 : ℕ) : ℝ) := h1
      _ = (2 : ℝ) ^ (53 : ℤ) := by norm_num

lemma onePassXnNat_lt (n : ℕ) (hn : n ≤ 4095) :
    9 + 4 * n + n * (n + 1) / 2 < 2 ^ 53 := by
  have hm : n * (n + 1) ≤ 4095 * 4096 := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
  have hd : n * (n + 1) / 2 ≤ 4095 * 4096 / 2 := Nat.div_le_div_right hm
  omega

lemma gridFactorNat_lt (ca cb : Bool) (n : ℕ) (hn : n < 2 ^ 20) :
    n * (if ca && cb then 2 else 1) * (if ca || cb then 72 else 36) + 1 < 2 ^ 53 := by
  cases ca <;> cases cb <;> simp <;> omega

lemma isFloat64_pow2_neg100_mul_up :
    IsFloat64 ((2 : ℝ) ^ (-100 : ℤ) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
  refine ⟨⟨(2 : ℤ) ^ 50 + 1, -150, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_gridSigma (unc : ℤ) (hunc : 173 ≤ unc ∧ unc ≤ 2040) :
    IsFloat64 ((2 : ℝ) ^ (unc - 1023)) :=
  RoundingBallsAux.isFloat64_zpow (unc - 1023) (by omega) (by omega)

end RoundingProductsAux

noncomputable def float64Pow2Neg106 : Float64Val :=
  .finite ((2 : ℝ) ^ (-106 : ℤ)) RoundingProductsAux.isFloat64_pow2_neg106

noncomputable def float64Pow2Neg100 : Float64Val :=
  .finite ((2 : ℝ) ^ (-100 : ℤ)) RoundingProductsAux.isFloat64_pow2_neg100

noncomputable def float64Pow2Pos100 : Float64Val :=
  .finite ((2 : ℝ) ^ (100 : ℤ)) RoundingProductsAux.isFloat64_pow2_pos100

noncomputable def float64Pow2Neg300 : Float64Val :=
  .finite ((2 : ℝ) ^ (-300 : ℤ)) RoundingProductsAux.isFloat64_pow2_neg300

noncomputable def float64OneAddPow2Neg39 : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-39 : ℤ)) RoundingProductsAux.isFloat64_one_add_pow2_neg39

noncomputable def float64OneAddPow2Neg50 : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-50 : ℤ)) RoundingProductsAux.isFloat64_one_add_pow2_neg50

noncomputable def float64OneSubPow2Neg50 : Float64Val :=
  .finite (1 - (2 : ℝ) ^ (-50 : ℤ)) RoundingProductsAux.isFloat64_one_sub_pow2_neg50

noncomputable def float64OneAddPow2Neg51 : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-51 : ℤ)) RoundingProductsAux.isFloat64_one_add_pow2_neg51

noncomputable def float64ThreeHalves : Float64Val :=
  .finite ((3 : ℝ) / 2) RoundingProductsAux.isFloat64_three_halves

noncomputable def float64Pow2Neg100MulUp : Float64Val :=
  .finite ((2 : ℝ) ^ (-100 : ℤ) * (1 + (2 : ℝ) ^ (-50 : ℤ)))
    RoundingProductsAux.isFloat64_pow2_neg100_mul_up

noncomputable def fmaxNaN (a b : Float64Val) : Float64Val :=
  match a, b with
  | .nan, _ | _, .nan => .nan
  | .posInf, _ | _, .posInf => .posInf
  | .negInf, y => y
  | x, .negInf => x
  | .finite x hx, .finite y hy => if x ≤ y then .finite y hy else .finite x hx

noncomputable def fmaxZero (a : Float64Val) : Float64Val :=
  fmaxNaN a float64Zero

noncomputable def floorPositive (a : Float64Val) : Float64Val :=
  match a with
  | .finite x _ =>
      if 0 < x ∧ x < (2 : ℝ) ^ (-300 : ℤ) then float64Pow2Neg300 else a
  | _ => a

noncomputable def float64ExpField (m : ℝ) : ℤ :=
  if m < (2 : ℝ) ^ (-1022 : ℤ) then 0
  else Int.log 2 m + 1023

noncomputable def gridExpUncapped (m : ℝ) : ℤ :=
  max (float64ExpField m + 2) 173

def onePassXnNat (n : ℕ) : ℕ :=
  9 + 4 * n + n * (n + 1) / 2

noncomputable def onePassConst (M : ArithModel) (n : ℕ) (hn : n ≤ 4095) (kap : Float64Val) :
    Float64Val :=
  let xn : Float64Val :=
    .finite (onePassXnNat n : ℝ)
      (RoundingProductsAux.isFloat64_of_nat_lt_2_53 (onePassXnNat n)
        (RoundingProductsAux.onePassXnNat_lt n hn))
  M.mul_rn (M.add_rn (M.mul_rn xn float64Pow2Neg106) kap) float64OneAddPow2Neg39

def WeakValidPart (hc lc : Float64Val) : Prop :=
  match hc with
  | .finite h _ => ∃ l hl, lc = .finite l hl ∧ |l| ≤ 2 * u * |h|
  | _ => True

def WeakValidReal (a : RealBall) (x : ℝ) : Prop :=
  match a.rad with
  | .finite r _ =>
      0 ≤ r ∧ WeakValidPart a.hi a.lo ∧
      match a.hi, a.lo with
      | .finite h _, .finite l _ => |x - (h + l)| ≤ r
      | _, _ => True
  | _ => True

def WeakValidComplex (a : ComplexBall) (x : ℂ) : Prop :=
  match a.rad with
  | .finite r _ =>
      0 ≤ r ∧ WeakValidPart a.hi a.lo ∧ WeakValidPart a.ihi a.ilo ∧
      partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im ≤ r ^ 2
  | _ => True

def PartNormU (hc lc : Float64Val) : Prop :=
  ∀ hv hh, hc = .finite hv hh → ∃ lv hl, lc = .finite lv hl ∧ |lv| ≤ u * |hv|

noncomputable def magAs (M : ArithModel) (cx : Bool) (a : ComplexBall) : Float64Val :=
  if cx then magComplex M a else magReal ⟨a.hi, a.lo, a.rad⟩

def maybeConjBall (ca conjA : Bool) (a : ComplexBall) : ComplexBall :=
  if ca && conjA then ballConjComplex a else a

def maybeConjC (ca conjA : Bool) (x : ℂ) : ℂ :=
  if ca && conjA then starRingEnd ℂ x else x

def pairFmaUnnorm (M : ArithModel) (gh gl ah al bh bl : Float64Val) :
    Float64Val × Float64Val :=
  let (p, e) := pairProd M ah al bh bl
  let (gh', t) := sumExact M gh p
  let gl' := M.add_rn gl (M.add_rn t e)
  (gh', gl')

def pairFmaStepFin (M : ArithModel) (gh gl ah al bh bl : Float64Val) : Prop :=
  let (p, e) := pairProd M ah al bh bl
  let (gh', t) := sumExact M gh p
  let z := M.add_rn t e
  let gl' := M.add_rn gl z
  gh.IsFin ∧ gl.IsFin ∧ ah.IsFin ∧ al.IsFin ∧ bh.IsFin ∧ bl.IsFin ∧
  p.IsFin ∧ e.IsFin ∧ gh'.IsFin ∧ t.IsFin ∧ z.IsFin ∧ gl'.IsFin

def onePassLoop (M : ArithModel) :
    ∀ n : ℕ, (Fin n → Float64Val) → (Fin n → Float64Val) →
      (Fin n → Float64Val) → (Fin n → Float64Val) → Float64Val × Float64Val
  | 0, _, _, _, _ => (float64Zero, float64Zero)
  | k + 1, ah, al, bh, bl =>
      let (gh, gl) := onePassLoop M k (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc)
        (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc)
      pairFmaUnnorm M gh gl (ah (Fin.last k)) (al (Fin.last k))
        (bh (Fin.last k)) (bl (Fin.last k))

def onePassAllFin (M : ArithModel) :
    ∀ n : ℕ, (Fin n → Float64Val) → (Fin n → Float64Val) →
      (Fin n → Float64Val) → (Fin n → Float64Val) → Prop
  | 0, _, _, _, _ => True
  | k + 1, ah, al, bh, bl =>
      let (gh, gl) := onePassLoop M k (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc)
        (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc)
      onePassAllFin M k (ah ∘ Fin.castSucc) (al ∘ Fin.castSucc)
        (bh ∘ Fin.castSucc) (bl ∘ Fin.castSucc) ∧
      pairFmaStepFin M gh gl (ah (Fin.last k)) (al (Fin.last k))
        (bh (Fin.last k)) (bl (Fin.last k))

structure DirectAcc where
  reH : Float64Val
  reL : Float64Val
  imH : Float64Val
  imL : Float64Val
  mags : Float64Val
  rads : Float64Val

noncomputable def isZeroF (x : Float64Val) : Bool :=
  match x with
  | .finite v _ => decide (v = 0)
  | _ => false

noncomputable def directStep (M : ArithModel) (ca cb conjA : Bool)
    (acc : DirectAcc) (aRaw b : ComplexBall) : DirectAcc :=
  let a := maybeConjBall ca conjA aRaw
  let mt := magAs M ca a
  let mc := magAs M cb b
  let cBound := M.add_ru (midBound M mc) b.rad
  if isZeroF mt && isZeroF a.rad then acc
  else
    let (reH1, reL1) := pairFmaUnnorm M acc.reH acc.reL a.hi a.lo b.hi b.lo
    let (imH1, imL1) :=
      if cb then pairFmaUnnorm M acc.imH acc.imL a.hi a.lo b.ihi b.ilo
      else (acc.imH, acc.imL)
    let (imH2, imL2) :=
      if ca then pairFmaUnnorm M imH1 imL1 a.ihi a.ilo b.hi b.lo
      else (imH1, imL1)
    let (reH2, reL2) :=
      if ca && cb then pairFmaUnnorm M reH1 reL1 a.ihi.neg a.ilo.neg b.ihi b.ilo
      else (reH1, reL1)
    let mags' := M.fma_ru mt mc acc.mags
    let rads' := M.fma_ru (midBound M mt) b.rad (M.fma_ru a.rad cBound acc.rads)
    ⟨reH2, reL2, imH2, imL2, mags', rads'⟩

noncomputable def directEntry (M : ArithModel) (ca cb conjA : Bool)
    (K : ℕ) (hK : K ≤ 2047) (a b : Fin K → ComplexBall) : ComplexBall :=
  let init : DirectAcc :=
    ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩
  let st := (List.finRange K).foldl (fun acc k => directStep M ca cb conjA acc (a k) (b k)) init
  let n : ℕ := if ca && cb then 2 * K else K
  let hn : n ≤ 4095 := by cases ca <;> cases cb <;> dsimp [n] <;> omega
  let cRel := onePassConst M n hn float64Zero
  let r :=
    if isZeroF st.mags && isZeroF st.rads then float64Zero
    else M.fma_ru st.mags cRel (M.add_ru st.rads float64Pow2Neg1000)
  let (hi, lo) := sumExact M st.reH st.reL
  let (ihi, ilo) :=
    if ca || cb then sumExact M st.imH st.imL else (float64Zero, float64Zero)
  ⟨hi, lo, ihi, ilo, r⟩

structure BandAcc where
  reH : Float64Val
  reL : Float64Val
  imH : Float64Val
  imL : Float64Val
  mags : Float64Val
  rads : Float64Val
  size : Float64Val

noncomputable def bandStep (M : ArithModel) (cx : Bool)
    (acc : BandAcc) (th tl : Float64Val) (c : ComplexBall) : BandAcc :=
  let mc := magAs M cx c
  let size' := M.add_ru acc.size (M.add_ru mc c.rad)
  let (reH', reL') := pairFmaUnnorm M acc.reH acc.reL th tl c.hi c.lo
  let (imH', imL') :=
    if cx then pairFmaUnnorm M acc.imH acc.imL th tl c.ihi c.ilo
    else (acc.imH, acc.imL)
  let mags' := M.fma_ru th.abs mc acc.mags
  let rads' := M.fma_ru th.abs c.rad acc.rads
  ⟨reH', reL', imH', imL', mags', rads', size'⟩

noncomputable def bandEntry (M : ArithModel) (cx : Bool)
    (n : ℕ) (hn : n ≤ 4095) (th tl : Fin n → Float64Val) (c : Fin n → ComplexBall)
    (kap : Float64Val) (cEta : Float64Val) : ComplexBall :=
  let init : BandAcc :=
    ⟨float64Zero, float64Zero, float64Zero, float64Zero,
     float64Zero, float64Zero, float64Zero⟩
  let st := (List.finRange n).foldl (fun acc k => bandStep M cx acc (th k) (tl k) (c k)) init
  let cRel := onePassConst M n hn kap
  let cRad := float64OneAddPow2Neg51
  let r :=
    M.fma_ru st.mags cRel
      (M.fma_ru st.rads cRad (M.fma_ru st.size cEta float64Pow2Neg1000))
  let (hi, lo) := sumExact M st.reH st.reL
  let (ihi, ilo) :=
    if cx then sumExact M st.imH st.imL else (float64Zero, float64Zero)
  ⟨hi, lo, ihi, ilo, r⟩

def gridFma (M : ArithModel) (s g ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let t := M.fma_rn ah bh s
  let d := M.sub_rn t s
  let g' := M.add_rn g (M.fma_rn al bh (M.fma_rn ah bl (M.fma_rn ah bh d.neg)))
  (t, g')

noncomputable def twoPassRun (M : ArithModel) (shift : Float64Val)
    (groups : List (List (Float64Val × Float64Val × Float64Val × Float64Val))) :
    Float64Val × Float64Val :=
  let (s, g) := groups.foldl
    (fun sg grp =>
      let (s1, g1) := grp.foldl
        (fun sg0 q => gridFma M sg0.1 sg0.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg
      sumExactOrdered M s1 g1)
    (shift, float64Zero)
  sumExact M (M.sub_rn s shift) g

noncomputable def gridErrorFactor (M : ArithModel) (ca cb : Bool) (n : ℕ) (hn : n < 2 ^ 20) :
    Float64Val :=
  let num : ℕ := n * (if ca && cb then 2 else 1) * (if ca || cb then 72 else 36) + 1
  M.mul_ru
    (.finite (num : ℝ)
      (RoundingProductsAux.isFloat64_of_nat_lt_2_53 num
        (RoundingProductsAux.gridFactorNat_lt ca cb n hn)))
    float64Pow2Neg106

noncomputable def entryRadius (M : ArithModel) (m r cN : Float64Val) : Float64Val :=
  if isZeroF m && isZeroF r then float64Zero
  else match m with
  | .finite mv _ =>
      let unc := gridExpUncapped mv
      if h : unc ≤ 2040 then
        let sg : Float64Val :=
          .finite ((2 : ℝ) ^ (unc - 1023))
            (RoundingProductsAux.isFloat64_gridSigma unc ⟨le_max_right _ _, h⟩)
        let mTerm := if mv = 0 then float64Zero else sg
        M.add_ru (M.fma_ru mTerm cN r) float64Pow2Neg1000
      else .posInf
  | _ => .posInf

noncomputable def tileSizePass (M : ArithModel) (ca cb conjA : Bool)
    (K : ℕ) (kBegin kEnd : ℕ) (a b : Fin K → ComplexBall) : Float64Val × Float64Val :=
  ((List.finRange K).filter fun k => kBegin ≤ k.val ∧ k.val < kEnd).foldl
    (fun mr k =>
      let a' := maybeConjBall ca conjA (a k)
      let ma := magAs M ca a'
      let mb := magAs M cb (b k)
      let aBound := midBound M ma
      let bBound := M.add_ru (midBound M mb) (b k).rad
      let m' := M.fma_ru ma mb mr.1
      let r' := M.fma_ru aBound (b k).rad (M.fma_ru a'.rad bBound mr.2)
      (m', r'))
    (float64Zero, float64Zero)

noncomputable def tileProductPart (M : ArithModel) (ca cb conjA : Bool)
    (K : ℕ) (kBegin kEnd : ℕ) (hn : kEnd - kBegin < 2 ^ 20)
    (a b : Fin K → ComplexBall) : ComplexBall :=
  let (mVal, rVal) := tileSizePass M ca cb conjA K kBegin kEnd a b
  let cN := gridErrorFactor M ca cb (kEnd - kBegin) hn
  let rad := entryRadius M mVal rVal cN
  let shift :=
    match mVal with
    | .finite mv _ =>
        let unc := gridExpUncapped mv
        if h : unc ≤ 2040 then
          M.mul_rn float64ThreeHalves
            (.finite ((2 : ℝ) ^ (unc - 1023))
              (RoundingProductsAux.isFloat64_gridSigma unc ⟨le_max_right _ _, h⟩))
        else .posInf
    | _ => .posInf
  let renorm : ℕ := if ca && cb then 4 else 8
  let ks := (List.finRange K).filter fun k => kBegin ≤ k.val ∧ k.val < kEnd
  let groups : List (List (Fin K)) := ks.toChunks renorm
  let initSG : Float64Val × Float64Val := (shift, float64Zero)
  let runPair := fun (sg0 sg1 : Float64Val × Float64Val) (k : Fin K) =>
    let a' := maybeConjBall ca conjA (a k)
    let bk := b k
    let bZero :=
      if cb then isZeroF bk.hi && isZeroF bk.ihi else isZeroF bk.hi
    let aZero :=
      if ca then isZeroF a'.hi && isZeroF a'.ihi else isZeroF a'.hi
    if bZero || aZero then (sg0, sg1)
    else
      let sg0' := gridFma M sg0.1 sg0.2 a'.hi a'.lo bk.hi bk.lo
      let sg1' := if cb then gridFma M sg1.1 sg1.2 a'.hi a'.lo bk.ihi bk.ilo else sg1
      let sg1'' := if ca then gridFma M sg1'.1 sg1'.2 a'.ihi a'.ilo bk.hi bk.lo else sg1'
      let sg0'' :=
        if ca && cb then gridFma M sg0'.1 sg0'.2 a'.ihi.neg a'.ilo.neg bk.ihi bk.ilo else sg0'
      (sg0'', sg1'')
  let (sgRe, sgIm) := groups.foldl
    (fun acc grp =>
      let (sg0, sg1) := grp.foldl (fun p k => runPair p.1 p.2 k) acc
      let sg0' := sumExactOrdered M sg0.1 sg0.2
      let sg1' := if ca || cb then sumExactOrdered M sg1.1 sg1.2 else sg1
      (sg0', sg1'))
    (initSG, initSG)
  let (hi, lo) := sumExact M (M.sub_rn sgRe.1 shift) sgRe.2
  let (ihi, ilo) :=
    if ca || cb then sumExact M (M.sub_rn sgIm.1 shift) sgIm.2
    else (float64Zero, float64Zero)
  ⟨hi, lo, ihi, ilo, rad⟩

noncomputable def tileProductSplit (M : ArithModel) (ca cb conjA : Bool)
    (K : ℕ) (hK : K < 2 ^ 20) (a b : Fin K → ComplexBall) : ComplexBall :=
  let share := ((K + 31) / 32) * 8
  let part := fun (w : ℕ) =>
    let k0 := min K (w * share)
    let k1 := min K (k0 + share)
    tileProductPart M ca cb conjA K k0 k1 (by omega) a b
  let addIfNz := fun (acc y : ComplexBall) =>
    if isZeroF (magAs M (ca || cb) y) && isZeroF y.rad then acc
    else
      if ca || cb then ballAddCC M acc y
      else
        let z := ballAddRR M ⟨acc.hi, acc.lo, acc.rad⟩ ⟨y.hi, y.lo, y.rad⟩
        ⟨z.hi, z.lo, float64Zero, float64Zero, z.rad⟩
  [1, 2, 3].foldl (fun acc w => addIfNz acc (part w)) (part 0)

noncomputable def ballModulus (M : ArithModel) (cplx : Bool) (hi ihi : Float64Val) : Float64Val :=
  M.mul_rn (if cplx then M.add_rn hi.abs ihi.abs else hi.abs) float64OneAddPow2Neg50

noncomputable def ballProductEntry (M : ArithModel) (cplx : Bool)
    (h l ihi ilo row1 col1 row2 col2 ra rb sqrt2Up : Float64Val) : ComplexBall :=
  let f := M.mul_rn (if cplx then sqrt2Up else float64One) float64OneAddPow2Neg50
  let r1 := M.mul_rn (M.add_rn row1 ra) f
  let r2 := M.mul_rn (M.add_rn row2 ra) f
  let c2 := M.mul_rn (M.add_rn col2 rb) float64OneAddPow2Neg50
  if cplx then
    ballWidenComplex M ⟨h, l, ihi, ilo, float64Zero⟩
      ⟨r1, float64Zero, float64Zero⟩ ⟨col1, float64Zero, float64Zero⟩
      ⟨r2, float64Zero, float64Zero⟩ ⟨c2, float64Zero, float64Zero⟩
  else
    let z := ballWidenReal M ⟨h, l, float64Zero⟩
      ⟨r1, float64Zero, float64Zero⟩ ⟨col1, float64Zero, float64Zero⟩
      ⟨r2, float64Zero, float64Zero⟩ ⟨c2, float64Zero, float64Zero⟩
    ⟨z.hi, z.lo, float64Zero, float64Zero, z.rad⟩

noncomputable def ballProductSharpEntry (M : ArithModel) (cplx : Bool)
    (h l ihi ilo : Float64Val)
    (eRow1 eCol1 eRow2 eCol2 : Float64Val)
    (r0 fRow1 fCol1 fRow2 fCol2 sqrt2Up : Float64Val) : ComplexBall :=
  let f := M.mul_rn (if cplx then sqrt2Up else float64One) float64OneAddPow2Neg50
  let rInit := M.mul_rn r0.abs float64Pow2Neg100MulUp
  let fr1 := M.mul_rn fRow1 float64Pow2Neg100
  let fr2 := M.mul_rn fRow2 float64Pow2Neg100
  let er1 := M.mul_rn eRow1 f
  let er2 := M.mul_rn eRow2 f
  if cplx then
    let x := ballWidenComplex M ⟨h, l, ihi, ilo, rInit⟩
      ⟨fr1, float64Zero, float64Zero⟩ ⟨fCol1, float64Zero, float64Zero⟩
      ⟨fr2, float64Zero, float64Zero⟩ ⟨fCol2, float64Zero, float64Zero⟩
    ballWidenComplex M x
      ⟨er1, float64Zero, float64Zero⟩ ⟨eCol1, float64Zero, float64Zero⟩
      ⟨er2, float64Zero, float64Zero⟩ ⟨eCol2, float64Zero, float64Zero⟩
  else
    let x := ballWidenReal M ⟨h, l, rInit⟩
      ⟨fr1, float64Zero, float64Zero⟩ ⟨fCol1, float64Zero, float64Zero⟩
      ⟨fr2, float64Zero, float64Zero⟩ ⟨fCol2, float64Zero, float64Zero⟩
    let z := ballWidenReal M x
      ⟨er1, float64Zero, float64Zero⟩ ⟨eCol1, float64Zero, float64Zero⟩
      ⟨er2, float64Zero, float64Zero⟩ ⟨eCol2, float64Zero, float64Zero⟩
    ⟨z.hi, z.lo, float64Zero, float64Zero, z.rad⟩

def RND_20 : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (ah al bh bl : Fin n → Float64Val) (hv : ℝ) (hhv : IsFloat64 hv),
    1 ≤ n → n ≤ 4095 →
    (∀ k ahv hah alv hal, ah k = .finite ahv hah → al k = .finite alv hal →
      |alv| ≤ 2 * u * |ahv|) →
    (∀ k bhv hbh blv hbl, bh k = .finite bhv hbh → bl k = .finite blv hbl →
      |blv| ≤ 2 * u * |bhv|) →
    let g := onePassLoop M n ah al bh bl
    let out := sumExact M g.1 g.2
    out.1 = .finite hv hhv →
    onePassAllFin M n ah al bh bl ∧
    ∃ (lv : ℝ) (hlv : IsFloat64 lv),
      out.2 = .finite lv hlv ∧
      |lv| ≤ u * |hv| ∧
      (let Q : Fin n → ℝ := fun k => |(ah k).val * (bh k).val|
       let Qh : Fin n → ℝ := fun k => Q k + (2 : ℝ) ^ (-1015 : ℤ)
       let s : Fin n → ℝ := fun k =>
         sizeExcess (ah k).val (al k).val + sizeExcess (bh k).val (bl k).val
       let S : ℝ := ∑ k, Qh k
       |hv + lv - ∑ k, ((ah k).val + (al k).val) * ((bh k).val + (bl k).val)| ≤
         u ^ 2 * (1 + u) ^ (n + 2) * ((onePassXnNat n : ℝ) * S + ((n : ℝ) + 5) * ∑ k, s k * Qh k) +
           2 * (n : ℝ) * etaMin)

def RND_21 : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (_hn1 : 1 ≤ n) (hn2 : n ≤ 4095) (kap : ℝ) (hkap : IsFloat64 kap),
    0 ≤ kap → kap < (2 : ℝ) ^ (-60 : ℤ) →
    ∃ (cmv : ℝ) (hcmv : IsFloat64 cmv),
      onePassConst M n hn2 (.finite kap hkap) = .finite cmv hcmv ∧
      (1 + (2 : ℝ) ^ (-40 : ℤ)) *
        ((1 + u) ^ (n + 2) * (onePassXnNat n : ℝ) * u ^ 2 + (1 + 2 * u) * kap) ≤ cmv

def RND_22 : Prop :=
  ∀ (M : ArithModel) (ca cb conjA : Bool) (K : ℕ) (hK : K ≤ 2047)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ),
    (∀ k, if ca then ValidComplexBall (a k) (x k)
          else ValidRealBall ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cb then ValidComplexBall (b k) (y k)
          else ValidRealBall ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
    let out := directEntry M ca cb conjA K hK a b
    let Z : ℂ := ∑ k, maybeConjC ca conjA (x k) * y k
    (if ca || cb then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

def RND_23 : Prop :=
  ∀ (M : ArithModel) (cx : Bool) (n : ℕ) (hn : n ≤ 4095)
    (T : Fin n → ℝ) (th tl : Fin n → Float64Val)
    (c : Fin n → ComplexBall) (xc : Fin n → ℂ)
    (kap : ℝ) (hkap : IsFloat64 kap) (eta0 : ℝ) (cEta : Float64Val),
    0 ≤ kap → kap < (2 : ℝ) ^ (-60 : ℤ) → 0 ≤ eta0 →
    (∀ k, ∃ thv hth tlv htl,
      th k = .finite thv hth ∧ tl k = .finite tlv htl ∧
      |tlv| ≤ u * |thv| ∧ |T k - thv - tlv| ≤ kap * |thv| + eta0) →
    (∀ ev hev, cEta = .finite ev hev → (1 + 2 * u) * eta0 ≤ ev) →
    (∀ k, if cx then ValidComplexBall (c k) (xc k)
          else ValidRealBall ⟨(c k).hi, (c k).lo, (c k).rad⟩ (xc k).re ∧ (xc k).im = 0 ∧
            (c k).ihi = float64Zero ∧ (c k).ilo = float64Zero) →
    let out := bandEntry M cx n hn th tl c (.finite kap hkap) cEta
    let Z : ℂ := ∑ k, (T k : ℂ) * xc k
    (if cx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

def RND_24 : Prop :=
  ∀ (M : ArithModel) (m : ℕ) (hm : 1 ≤ m)
    (T : Fin m → ℝ) (hi lo rad : Fin m → Float64Val),
    (∀ i, (hi i).IsFin ∧ (lo i).IsFin ∧ rad i ≠ .negInf) →
    (∀ i rv hrv, rad i = .finite rv hrv →
      |T i - (hi i).val - (lo i).val| + 2 * etaMin ≤ rv) →
    let kap : ℝ := (2 : ℝ) ^ (-104 : ℤ)
    let y : Fin m → Float64Val :=
      fun i => M.mul_rn (M.mul_rn float64Pow2Neg104 (hi i).abs) float64OneSubPow2Neg50
    let exc : Fin m → Float64Val := fun i => fmaxZero (M.sub_rn (rad i) (y i))
    let z : Float64Val :=
      (List.finRange m).foldl (fun acc i => fmaxNaN acc (exc i)) (exc ⟨0, hm⟩)
    let eta1 := M.mul_rn z float64OneAddPow2Neg50
    let cEta := M.mul_rn eta1 float64OneAddPow2Neg50
    let eta0 : ℝ :=
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun i => max (|T i - (hi i).val - (lo i).val| - kap * |(hi i).val|) 0)
    (∀ i, |T i - (hi i).val - (lo i).val| ≤ kap * |(hi i).val| + eta0) ∧
    (∀ ev hev, cEta = .finite ev hev → (1 + 2 * u) * eta0 ≤ ev)

def RND_25 : Prop :=
  ∀ (M : ArithModel) (n f : ℕ) (Mval : ℝ) (_hMval : IsFloat64 Mval)
    (groups : List (List (Float64Val × Float64Val × Float64Val × Float64Val))),
    n < 2 ^ 20 → (f = 1 ∨ f = 2) → 0 ≤ Mval →
    let unc := gridExpUncapped Mval
    ∀ (hunc : unc ≤ 2040),
    let calls := groups.flatten
    calls.length = n * f →
    (∀ grp ∈ groups, 1 ≤ grp.length ∧ grp.length ≤ 8) →
    (∀ q ∈ calls, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv|) →
    (calls.map (fun q => |q.1.val * q.2.2.1.val|)).sum ≤ Mval →
    let sg : ℝ := (2 : ℝ) ^ (unc - 1023)
    let shift := M.mul_rn float64ThreeHalves
      (.finite sg (RoundingProductsAux.isFloat64_gridSigma unc ⟨le_max_right _ _, hunc⟩))
    let (h, l) := twoPassRun M shift groups
    let exactSum : ℝ :=
      (calls.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum
    ∃ (hv : ℝ) (hhv : IsFloat64 hv) (lv : ℝ) (hlv : IsFloat64 lv),
      h = .finite hv hhv ∧ l = .finite lv hlv ∧
      |lv| ≤ u * |hv| ∧
      |hv + lv - exactSum| ≤ 32 * (calls.length : ℝ) * u ^ 2 * sg + 2 * (calls.length : ℝ) * etaMin ∧
      (Mval = 0 → hv = 0 ∧ lv = 0)

def RND_26 : Prop :=
  ∀ (M : ArithModel) (ca cb conjA : Bool) (K kBegin kEnd : ℕ) (hn : kEnd - kBegin < 2 ^ 20)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ),
    (∀ k, if ca then WeakValidComplex (a k) (x k)
          else WeakValidReal ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cb then WeakValidComplex (b k) (y k)
          else WeakValidReal ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
    let out := tileProductPart M ca cb conjA K kBegin kEnd hn a b
    let Z : ℂ := ∑ k ∈ Finset.univ.filter (fun k : Fin K => kBegin ≤ k.val ∧ k.val < kEnd),
      maybeConjC ca conjA (x k) * y k
    out.rad.IsFin →
    (if ca || cb then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

def RND_27 : Prop :=
  ∀ (M : ArithModel) (ca cb conjA : Bool) (K : ℕ) (hK : K < 2 ^ 20)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ),
    (∀ k, if ca then WeakValidComplex (a k) (x k)
          else WeakValidReal ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cb then WeakValidComplex (b k) (y k)
          else WeakValidReal ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
    let Z : ℂ := ∑ k, maybeConjC ca conjA (x k) * y k
    let staged := tileProductPart M ca cb conjA K 0 K (by omega) a b
    let split := tileProductSplit M ca cb conjA K hK a b
    (if ca || cb then
       ValidComplexBall staged Z ∧ PartNormU staged.hi staged.lo ∧ PartNormU staged.ihi staged.ilo
     else ValidRealBall ⟨staged.hi, staged.lo, staged.rad⟩ Z.re ∧ PartNormU staged.hi staged.lo) ∧
    (if ca || cb then
       ValidComplexBall split Z ∧ PartNormU split.hi split.lo ∧ PartNormU split.ihi split.ilo
     else ValidRealBall ⟨split.hi, split.lo, split.rad⟩ Z.re ∧ PartNormU split.hi split.lo)

def RND_29 : Prop :=
  ∀ (M : ArithModel) (cplx : Bool) (K : ℕ)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ)
    (h l ihi ilo row1 col1 row2 col2 ra rb sqrt2Up : Float64Val)
    (sq2 : ℝ) (hsq2 : IsFloat64 sq2),
    sqrt2Up = .finite sq2 hsq2 → Real.sqrt 2 ≤ sq2 →
    (∀ k, if cplx then ValidComplexBall (a k) (x k)
          else ValidRealBall ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cplx then ValidComplexBall (b k) (y k)
          else ValidRealBall ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
    (∀ v hv, row1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, col1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, row2 = .finite v hv → 0 ≤ v) →
    (∀ v hv, col2 = .finite v hv → 0 ≤ v) →
    (∀ v hv, ra = .finite v hv →
      0 ≤ v ∧ (∀ k, (a k).rad.IsFin) ∧ Real.sqrt (∑ k, (a k).rad.val ^ 2) ≤ v) →
    (∀ v hv, rb = .finite v hv →
      0 ≤ v ∧ (∀ k, (b k).rad.IsFin) ∧ Real.sqrt (∑ k, (b k).rad.val ^ 2) ≤ v) →
    PartNormU h l → (cplx = true → PartNormU ihi ilo) →
    (∀ h' hh' l' hl' ih' hih' il' hil' r1 hr1 c1 hc1 r2 hr2 c2 hc2,
      h = .finite h' hh' → l = .finite l' hl' →
      (if cplx then ihi = .finite ih' hih' ∧ ilo = .finite il' hil' else ih' = 0 ∧ il' = 0) →
      row1 = .finite r1 hr1 → col1 = .finite c1 hc1 →
      row2 = .finite r2 hr2 → col2 = .finite c2 hc2 →
      (∀ k, (a k).hi.IsFin ∧ (a k).lo.IsFin ∧ (b k).hi.IsFin ∧ (b k).lo.IsFin ∧
        (cplx = true → (a k).ihi.IsFin ∧ (a k).ilo.IsFin ∧ (b k).ihi.IsFin ∧ (b k).ilo.IsFin)) ∧
      let ah : Fin K → ℂ := fun k => ⟨(a k).hi.val + (a k).lo.val, (a k).ihi.val + (a k).ilo.val⟩
      let bh : Fin K → ℂ := fun k => ⟨(b k).hi.val + (b k).lo.val, (b k).ihi.val + (b k).ilo.val⟩
      let ma : ℝ := if cplx then complexMagExact h' ih' else |h'|
      Real.sqrt (∑ k, ‖bh k‖ ^ 2) ≤ c1 ∧
      Real.sqrt (∑ k, ‖ah k‖ ^ 2) ≤ r2 ∧
      ‖(⟨h' + l', ih' + il'⟩ : ℂ) - ∑ k, ah k * bh k‖ ≤
        r1 * c1 + r2 * c2 + (2 : ℝ) ^ (-105 : ℤ) * ma) →
    let out := ballProductEntry M cplx h l ihi ilo row1 col1 row2 col2 ra rb sqrt2Up
    let Z : ℂ := ∑ k, x k * y k
    (if cplx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

def RND_30 : Prop :=
  ∀ (M : ArithModel) (ca cb : Bool) (K : ℕ)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ)
    (h l ihi ilo eRow1 eCol1 eRow2 eCol2 : Float64Val)
    (r0 r0Lo fRow1 fCol1 fRow2 fCol2 sqrt2Up : Float64Val)
    (sq2 : ℝ) (hsq2 : IsFloat64 sq2),
    sqrt2Up = .finite sq2 hsq2 → Real.sqrt 2 ≤ sq2 →
    (∀ k, if ca then ValidComplexBall (a k) (x k)
          else ValidRealBall ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cb then ValidComplexBall (b k) (y k)
          else ValidRealBall ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
    let cplx := ca || cb
    let aPlus : Fin K ⊕ Fin K → Float64Val :=
      Sum.elim
        (fun k => floorPositive (ballModulus M ca (a k).hi (a k).ihi))
        (fun k => floorPositive (M.mul_rn (a k).rad float64Pow2Pos100))
    let bPlus : Fin K ⊕ Fin K → Float64Val :=
      Sum.elim
        (fun k => floorPositive (M.mul_rn (b k).rad float64Pow2Pos100))
        (fun k => floorPositive
          (M.mul_rn (M.add_rn (ballModulus M cb (b k).hi (b k).ihi) (b k).rad)
            float64OneAddPow2Neg50))
    (∀ v hv, eRow1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, eCol1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, eRow2 = .finite v hv → 0 ≤ v) →
    (∀ v hv, eCol2 = .finite v hv → 0 ≤ v) →
    (∀ v hv, fRow1 = .finite v hv → 0 ≤ v ∧ (v = 0 ∨ (2 : ℝ) ^ (-445 : ℤ) ≤ v)) →
    (∀ v hv, fCol1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, fRow2 = .finite v hv → 0 ≤ v ∧ (v = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ v)) →
    (∀ v hv, fCol2 = .finite v hv → 0 ≤ v) →
    PartNormU h l → (cplx = true → PartNormU ihi ilo) → PartNormU r0 r0Lo →
    (∀ h' hh' l' hl' ih' hih' il' hil' er1 her1 ec1 hec1 er2 her2 ec2 hec2,
      h = .finite h' hh' → l = .finite l' hl' →
      (if cplx then ihi = .finite ih' hih' ∧ ilo = .finite il' hil' else ih' = 0 ∧ il' = 0) →
      eRow1 = .finite er1 her1 → eCol1 = .finite ec1 hec1 →
      eRow2 = .finite er2 her2 → eCol2 = .finite ec2 hec2 →
      (∀ k, (a k).hi.IsFin ∧ (a k).lo.IsFin ∧ (b k).hi.IsFin ∧ (b k).lo.IsFin ∧
        (ca = true → (a k).ihi.IsFin ∧ (a k).ilo.IsFin) ∧
        (cb = true → (b k).ihi.IsFin ∧ (b k).ilo.IsFin)) ∧
      let ah : Fin K → ℂ := fun k => ⟨(a k).hi.val + (a k).lo.val, (a k).ihi.val + (a k).ilo.val⟩
      let bh : Fin K → ℂ := fun k => ⟨(b k).hi.val + (b k).lo.val, (b k).ihi.val + (b k).ilo.val⟩
      let ma : ℝ := if cplx then complexMagExact h' ih' else |h'|
      ‖(⟨h' + l', ih' + il'⟩ : ℂ) - ∑ k, ah k * bh k‖ ≤
        er1 * ec1 + er2 * ec2 + (2 : ℝ) ^ (-105 : ℤ) * ma) →
    (∀ r0v hr0v r0lv hr0lv fr1 hfr1 fc1 hfc1 fr2 hfr2 fc2 hfc2,
      r0 = .finite r0v hr0v → r0Lo = .finite r0lv hr0lv →
      fRow1 = .finite fr1 hfr1 → fCol1 = .finite fc1 hfc1 →
      fRow2 = .finite fr2 hfr2 → fCol2 = .finite fc2 hfc2 →
      (∀ k, (a k).rad.IsFin ∧ (b k).rad.IsFin) ∧
      (∀ m, (aPlus m).IsFin ∧ (bPlus m).IsFin) ∧
      (r0v = 0 ∨ (2 : ℝ) ^ (-678 : ℤ) ≤ |r0v|) ∧
      |r0v + r0lv - ∑ m, (aPlus m).val * (bPlus m).val| ≤
        fr1 * fc1 + fr2 * fc2 + (2 : ℝ) ^ (-105 : ℤ) * |r0v|) →
    let out := ballProductSharpEntry M cplx h l ihi ilo eRow1 eCol1 eRow2 eCol2
      r0 fRow1 fCol1 fRow2 fCol2 sqrt2Up
    let Z : ℂ := ∑ k, x k * y k
    (if cplx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

end NSOrbit
