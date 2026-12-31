import NSOrbit.Statements.Rnd2bDefsA

open scoped BigOperators Classical ComplexOrder Matrix
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit

namespace Rnd2bA

noncomputable def exactPieceLoss (ps : List Piece) (a : ℕ) : ℝ :=
  (ps.map fun p =>
    (match p.lossTop with
      | some v => if p.top ≤ a ∧ a < p.bottom then (v (a - p.top)).val else 0
      | none => 0) +
    (match p.lossLeft with
      | some v => if p.left ≤ a ∧ a < p.right then (v (a - p.left)).val else 0
      | none => 0)).sum

def inPiece (p : Piece) (a b : ℕ) : Prop :=
  p.top ≤ a ∧ a < p.bottom ∧ p.left ≤ b ∧ b < p.right

noncomputable def frontResidual (k : ℕ) (M₁ F : ℕ → ℕ → ℂ) (e : ℕ → ℤ)
    (δ : ℕ → ℝ) (s : ℕ → ℝ) (C : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  (((2 : ℝ) ^ (-(e i + e j)) : ℝ) : ℂ) * M₁ i j -
    (if i = j ∧ i < k then (δ i : ℂ) else 0) -
    (∑ c ∈ Finset.range k, F i c * (s c : ℂ) * starRingEnd ℂ (F j c)) -
    (if k ≤ i ∧ k ≤ j then C (i - k) (j - k) else 0)

noncomputable def negCount (k : ℕ) (s : ℕ → ℝ) : ℕ :=
  ((Finset.range k).filter fun c => s c = -1).card

def FrontLowerBound (n k m : ℕ) (M : ℕ → ℕ → ℂ) (S : StoredFormData) : Prop :=
  ∃ (f : ℕ → ℕ → ℂ) (g : ℕ → ℝ),
    (∀ i < k, 0 < g i) ∧
    ∀ x : ℕ → ℂ,
      (∑ i ∈ Finset.range k, g i * ‖x i‖ ^ 2) +
          (if k < n then formVal (n - k) (storedFormMatrix S) (fun i => x (k + i)) else 0) ≤
        formVal n M x +
          (∑ c ∈ Finset.range m, ‖∑ i ∈ Finset.range n, starRingEnd ℂ (f c i) * x i‖ ^ 2)

noncomputable def rowEntry (R : Row) (a : ℕ) : ℂ :=
  if R.cx then ⟨R.exact (2 * a), R.exact (2 * a + 1)⟩ else ((R.exact a : ℝ) : ℂ)

def rowIntEntry (cx conj : Bool) (n : ℕ → ℤ) (k : ℕ) : ℤ × ℤ :=
  if cx then (n (2 * k), if conj then -n (2 * k + 1) else n (2 * k + 1)) else (n k, 0)

def dotIntPart (K : ℕ) (N N' : ℕ → ℤ × ℤ) (im : Bool) : ℤ :=
  if im then ∑ k ∈ Finset.range K, ((N k).1 * (N' k).2 + (N k).2 * (N' k).1)
  else ∑ k ∈ Finset.range K, ((N k).1 * (N' k).1 - (N k).2 * (N' k).2)

noncomputable def approxFactorErrMat {m : ℕ} (H L : Matrix (Fin m) (Fin m) ℂ) (i j : ℕ) : ℂ :=
  if hi : i < m then
    if hj : j < m then (L * H * Lᴴ - 1) ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else 0

end Rnd2bA

def RND_130 : Prop :=
  ∀ (M : ArithModel) (terms : List (Float64Val × ℤ)) (eFront : ℤ),
    PendingHyp M terms eFront →
    let p := pendingSurplus M terms eFront
    (1 + (2 : ℝ) ^ (-31 : ℤ)) * exactPending terms eFront ≤ p.val ∧ 0 ≤ p.val

def RND_131 : Prop :=
  ∀ (M : ArithModel) (t : ℤ) (h l : Float64Val),
    (-900 : ℤ) ≤ t → t ≤ 900 →
    PackPairNoReport M (pow2i t) 94 false h l →
    let f := pow2i t
    let N := packPairN M f h l
    let v := packPairV M f h l
    |N| < (2 : ℤ) ^ 95 ∧
      wordsToInt (toWords v) = N ∧
      |(h.val + l.val) * (2 : ℝ) ^ t - (N : ℝ)| ≤ 1

def RND_132 : Prop :=
  ∀ (M : ArithModel) (w : Word3) (e : ℤ),
    (-700 : ℤ) ≤ e → e ≤ 600 →
    let N := wordsToInt w
    let p := unpackReadPair M e w
    p.1.IsFin ∧ p.2.IsFin ∧
      p.1.val + p.2.val = (N : ℝ) * (2 : ℝ) ^ e ∧
      |p.2.val| ≤ u * |p.1.val|

def RND_133 : Prop :=
  ∀ (S : StoredFormData) (newIds newEdges : List ℕ) (pi : ℕ → ℕ) (sg : ℕ → ℤ) (cj : Bool),
    RelabelValid S newIds pi sg →
    (∀ i < S.n, ∀ j ≤ i, ∀ c < nParts S.cx, |wordsToInt (S.word i j c)| < (2 : ℤ) ^ 95) →
    let S' := relabelForm S newIds newEdges pi sg cj
    S'.ids = newIds ∧ S'.edges = newEdges ∧
      (∀ i, S'.expo i = S.expo (pi i)) ∧
      (∀ i, S'.sur i = S.sur (pi i)) ∧
      (∀ r < S.n, ∀ col < S.n,
        S'.intEntry r col =
          ((sg r * sg col : ℤ) : ℂ) *
            (if cj then starRingEnd ℂ (S.intEntry (pi r) (pi col))
             else S.intEntry (pi r) (pi col))) ∧
      (∀ x y : ℕ → ℂ,
        (∀ i < S.n,
          y (pi i) = ((sg i : ℤ) : ℂ) * (if cj then starRingEnd ℂ (x i) else x i)) →
        formVal S'.n (storedFormMatrix S') x = formVal S.n (storedFormMatrix S) y)

def RND_134 : Prop :=
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (cx : Bool) (ids edges : List ℕ)
    (A : PairMat) (eIn : Option (ℕ → ℤ)) (surIn : Option (ℕ → Float64Val))
    (clean : Bool) (col : Option (ℕ → Bool)) (colMin : ℤ) (sigma : ℕ → ℝ) (x : ℕ → ℂ),
    PackFormNoReport M Lb site cx ids edges A eIn surIn clean col colMin →
    (cx = true → DiagImagZero A ids.length) →
    (∀ i < ids.length, 0 ≤ sigma i) →
    (match surIn with
      | none => ∀ i < ids.length, sigma i = 0
      | some s => ∀ i < ids.length, sigma i ≤ (s i).val) →
    let S := (packForm M Lb site cx ids edges A eIn surIn clean col colMin).1
    let e0 : ℕ → ℤ := match eIn with | some ei => ei | none => fun _ => 0
    let H' : ℕ → ℕ → ℂ := fun i j =>
      (((2 : ℝ) ^ (e0 i + e0 j) : ℝ) : ℂ) *
        (A.herm cx i j - if i = j then (sigma i : ℂ) else 0)
    formVal ids.length (storedFormMatrix S) x ≤ formVal ids.length H' x) ∧
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (cx : Bool) (n G : ℕ)
    (ps : List Piece) (e : ℕ → ℤ) (pos order : ℕ → ℕ) (H : PairMat) (S : StoredFormData)
    (sigma : ℕ → ℝ) (x : ℕ → ℂ),
    OutsideFactsV5 M Lb →
    FormFromPiecesNoReport M Lb site cx n G ps e pos order →
    (∀ i < n, order i < n ∧ pos (order i) = i) →
    (∀ a < n, pos a < n ∧ order (pos a) = a) →
    (cx = true → DiagImagZero H n) →
    (∀ a < n, ∀ b ≤ a, ∀ c < nParts cx,
      (∀ p ∈ ps, Rnd2bA.inPiece p a b →
        H.hi a b c = p.hi (a - p.top) (b - p.left) c ∧
        H.lo a b c =
          (match p.lo with | none => float64Zero | some lo => lo (a - p.top) (b - p.left) c)) ∧
      ((∀ p ∈ ps, ¬ Rnd2bA.inPiece p a b) →
        H.hi a b c = float64Zero ∧ H.lo a b c = float64Zero)) →
    S.cx = cx → S.n = n →
    (∀ i < n, S.expo i = e (order i)) →
    (∀ i < n, S.sur i = formFromPiecesSur M Lb site cx n G ps e order i) →
    (∀ r < n, ∀ col ≤ r, ∀ c < nParts cx,
      let a := max (order r) (order col)
      let b := min (order r) (order col)
      (∀ p ∈ ps, Rnd2bA.inPiece p a b →
        S.word r col c =
          packPieceWord M (e a) (e b) (pos a) (pos b) c
            (p.hi (a - p.top) (b - p.left) c)
            (match p.lo with | none => float64Zero | some lo => lo (a - p.top) (b - p.left) c)) ∧
      ((∀ p ∈ ps, ¬ Rnd2bA.inPiece p a b) → S.word r col c = zeroWords)) →
    (∀ a < n, 0 ≤ sigma a ∧ sigma a ≤ Rnd2bA.exactPieceLoss ps a) →
    (∀ a < n, e a ≤ 537 ∨ Rnd2bA.exactPieceLoss ps a = 0) →
    formVal n (storedFormMatrix S) x ≤
      formVal n (fun a b => H.herm cx a b - if a = b then (sigma a : ℂ) else 0)
        (fun a => x (pos a))) ∧
  (∀ (M : ArithModel) (cx : Bool) (n k : ℕ) (H : PairMat) (e : ℕ → ℤ)
    (sur : ℕ → Float64Val) (S : StoredFormData) (x : ℕ → ℂ),
    k ≤ n →
    (cx = true → DiagImagZero H (n - k)) →
    PackRowsNoReport M cx (n - k) gridBits rangeBits false H →
    (∀ i < n - k,
      (sur (k + i)).IsFin ∧ 0 ≤ (sur (k + i)).val ∧
        (packedComplementSurplus M cx n k sur i).IsFin) →
    S.cx = cx → S.n = n - k →
    (∀ i < n - k, S.expo i = e (k + i)) →
    (∀ i < n - k, S.sur i = packedComplementSurplus M cx n k sur i) →
    (∀ i < n - k, ∀ j ≤ i, ∀ c < nParts cx,
      S.word i j c = packRowsWord M gridBits H i j c) →
    let H' : ℕ → ℕ → ℂ := fun i j =>
      (((2 : ℝ) ^ (e (k + i) + e (k + j)) : ℝ) : ℂ) *
        (H.herm cx i j - if i = j then ((sur (k + i)).val : ℂ) else 0)
    formVal (n - k) (storedFormMatrix S) x ≤ formVal (n - k) H' x)

def RND_135 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (site : ℕ) (S T : StoredFormData)
    (fac m G : ℕ) (rows : ℕ → Option (ℕ × ℤ)) (liveIdx : ℕ → ℕ)
    (ps : List Piece) (e : ℕ → ℤ) (pos order : ℕ → ℕ) (u : ℕ → ℝ),
    OutsideFactsV5 M Lb →
    RealFormNoReport M S fac rows →
    (∀ i < S.n, (S.sur i).IsFin ∧ 0 ≤ (S.sur i).val) →
    (∀ r < m, liveIdx r < S.n * nParts S.cx ∧ (rows (liveIdx r)).isSome = true) →
    (∀ r1 r2, r1 < r2 → r2 < m → liveIdx r1 < liveIdx r2) →
    (∀ r < S.n * nParts S.cx, (rows r).isSome = true → ∃ t < m, liveIdx t = r) →
    FormFromPiecesNoReport M Lb site false m G ps e pos order →
    (∀ i < m, order i < m ∧ pos (order i) = i) →
    (∀ a < m, pos a < m ∧ order (pos a) = a) →
    (∀ a < m, ∀ b ≤ a, ∃ p ∈ ps, Rnd2bA.inPiece p a b) →
    (∀ p ∈ ps,
      (∀ i < p.bottom - p.top, ∀ j < p.right - p.left, (p.top = p.left → j ≤ i) →
        let qr := realFormEntry M S fac rows (liveIdx (p.top + i)) (liveIdx (p.left + j))
        p.hi i j 0 = qr.1 ∧
          p.lo = some (fun i' j' _ =>
            (realFormEntry M S fac rows (liveIdx (p.top + i')) (liveIdx (p.left + j'))).2)) ∧
      p.lossTop =
        (if p.top = p.left then some (fun i => realFormLoss M S fac (liveIdx (p.top + i)))
         else none) ∧
      p.lossLeft = none) →
    T.cx = false → T.n = m →
    (∀ i < m, T.expo i = e (order i)) →
    (∀ i < m, T.sur i = formFromPiecesSur M Lb site false m G ps e order i) →
    (∀ r < m, ∀ col ≤ r,
      let a := max (order r) (order col)
      let b := min (order r) (order col)
      ∀ p ∈ ps, Rnd2bA.inPiece p a b →
        T.word r col 0 =
          packPieceWord M (e a) (e b) (pos a) (pos b) 0
            (p.hi (a - p.top) (b - p.left) 0)
            (match p.lo with | none => float64Zero | some lo => lo (a - p.top) (b - p.left) 0)) →
    formVal m (storedFormMatrix T) (fun i => ((u (liveIdx (order i)) : ℝ) : ℂ)) ≤
      (fac : ℝ) * formVal S.n (storedFormMatrix S) (realFormZ S.cx rows u)

def RND_136 : Prop :=
  (∀ (M : ArithModel) (h l x y : Float64Val),
    fEq h float64Zero → fEq l float64Zero → fEq x float64Zero → fEq y float64Zero →
    fEq (extendAdd M h l x y).1 float64Zero ∧ fEq (extendAdd M h l x y).2 float64Zero) ∧
  (∀ (M : ArithModel) (S : StoredFormData) (n : ℕ) (e : ℤ) (h l : Float64Val) (i : ℕ),
    StoredDiagImagZero S → i < S.n → i < n →
    fEq h float64Zero → fEq l float64Zero →
    fEq (unpackAddPair M e (S.word i i 1) h l).1 float64Zero ∧
      fEq (unpackAddPair M e (S.word i i 1) h l).2 float64Zero) ∧
  (∀ (M : ArithModel) (n : ℕ) (stored : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℤ) (A : PairMat),
    DiagImagZero A n → DiagImagZero (scaleMat M stored E A) n) ∧
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (n : ℕ) (on : ℕ → Prop)
    (v : ℕ → Float64Val) (sgn : Float64Val) (A : PairMat),
    DiagImagZero A n → DiagImagZero (diagAddMat M Lb on v sgn A) n) ∧
  (∀ (M : ArithModel) (n : ℕ) (s : ℤ) (A : PairMat),
    (-1022 : ℤ) ≤ s → s ≤ 1023 → DiagImagZero A n →
    ∀ i < n, packRowsWord M s A i i 1 = zeroWords) ∧
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (Ra : Row) (bits c0 : ℕ)
    (s : ℤ) (qA : Bool) (neg : List ℕ) (C : PairEntry),
    OutsideFactsV5 M Lb → P.Tests → P.KindsOK → P.cplx = true →
    Ra.cx = true → Ra.innerExp = none → Ra.innerSign = 1 →
    ToIntegersNoReport M Lb Ra bits (some s) →
    fEq (C 1).1 float64Zero → fEq (C 1).2 float64Zero →
    let Rb : Row := { Ra with innerSign := -1 }
    let A := toIntegers M Lb Ra bits (some s) qA false
    let B := toIntegers M Lb Rb bits (some s) false true
    let xb := negateColumns neg c0 Ra.inner (B.residues P)
    let alpha := f64 (-1)
    ProductRequire P A B alpha →
    let out := productOfIntegers M Lb P A B (A.residues P) xb alpha C 1
    ¬ out.fail →
    fEq out.outHi float64Zero ∧ fEq out.outLo float64Zero)

def RND_137 : Prop :=
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (site site1 site2 : ℕ) (cx : Bool)
    (n k rounds nAdd : ℕ)
    (leaves : List (PairMat × (ℕ → ℕ) × ℕ)) (forms : List (StoredFormData × (ℕ → ℕ)))
    (idsOut edgesOut : List ℕ) (clean : Bool) (col : Option (ℕ → Bool)) (colMin : ℤ)
    (M₁ F : ℕ → ℕ → ℂ) (C : PairMat) (e : ℕ → ℤ) (s : ℕ → ℝ)
    (delta : Float64Val) (r r0 : ℕ → Float64Val)
    (asm : Option ((ℕ → Float64Val) × (ℕ → ℤ) × ℕ)),
    OutsideFactsV5 M Lb →
    0 < k → k ≤ n → leaves.length + forms.length ≤ 2 ^ 20 →
    idsOut.length = n - k →
    (∀ i < n, ∀ j < n, M₁ j i = starRingEnd ℂ (M₁ i j)) →
    (∀ x : ℕ → ℂ, formVal n M₁ x ≤ formVal n (frontMatrix cx n leaves forms) x) →
    (cx = true → DiagImagZero C (n - k)) →
    (∀ i < n - k, (C.hi i i 0).IsFin ∧ (C.lo i i 0).IsFin) →
    (∀ c < k, s c = 1 ∨ s c = -1) →
    let sur := denseSurplus M Lb site1 site2 n rounds nAdd r r0 asm
    let Hout := diagAddMat M Lb (fun i => i < n - k) (fun i => sur (k + i)) minusOne C
    let S := (packForm M Lb site cx idsOut edgesOut Hout (some fun i => e (k + i)) none clean col colMin).1
    delta.IsFin → SurplusAccept n k delta sur →
    (∀ i < n, 0 ≤ (sur i).val) →
    (∀ i < n - k, (Hout.hi i i 0).IsFin ∧ (Hout.lo i i 0).IsFin) →
    PackFormNoReport M Lb site cx idsOut edgesOut Hout (some fun i => e (k + i)) none clean col colMin →
    (∀ i < n,
      (∑ j ∈ Finset.range n,
        ‖Rnd2bA.frontResidual k M₁ F e (fun _ => delta.val) s (C.herm cx) i j‖) ≤ (sur i).val) →
    Rnd2bA.FrontLowerBound n k (Rnd2bA.negCount k s) (frontMatrix cx n leaves forms) S) ∧
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (site siteS : ℕ) (cx : Bool) (n N : ℕ)
    (leaves : List (PairMat × (ℕ → ℕ) × ℕ)) (forms : List (StoredFormData × (ℕ → ℕ)))
    (idsOut edgesOut : List ℕ) (clean : Bool) (col : Option (ℕ → Bool)) (colMin : ℤ)
    (C : PairMat) (e : ℕ → ℤ) (amax : ℕ → Float64Val) (need : ℕ → ℝ),
    OutsideFactsV5 M Lb →
    leaves.length + forms.length ≤ 2 ^ 20 →
    idsOut.length = n →
    (∀ i < n, ∀ j < n,
      frontMatrix cx n leaves forms j i = starRingEnd ℂ (frontMatrix cx n leaves forms i j)) →
    (cx = true → DiagImagZero C n) →
    let sur := kZeroSurplus M Lb siteS n N amax
    let S := (packForm M Lb site cx idsOut edgesOut C (some e) (some sur) clean col colMin).1
    PackFormNoReport M Lb site cx idsOut edgesOut C (some e) (some sur) clean col colMin →
    (∀ i < n, 0 ≤ need i ∧ need i ≤ (sur i).val + (2 : ℝ) ^ (-1073 : ℤ)) →
    (∀ i < n,
      (∑ j ∈ Finset.range n,
        ‖(((2 : ℝ) ^ (-(e i + e j)) : ℝ) : ℂ) * frontMatrix cx n leaves forms i j - C.herm cx i j‖) ≤
        need i) →
    Rnd2bA.FrontLowerBound n 0 0 (frontMatrix cx n leaves forms) S) ∧
  (∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (n k rounds nForms : ℕ)
    (leaves : List (PairMat × (ℕ → ℕ) × ℕ)) (forms : List (StoredFormData × (ℕ → ℕ)))
    (formTerms : ℕ → List (Float64Val × ℤ))
    (M₁ F : ℕ → ℕ → ℂ) (C : PairMat) (S : StoredFormData) (e : ℕ → ℤ) (s : ℕ → ℝ)
    (delta : Float64Val) (rAll : ℕ → Float64Val),
    OutsideFactsV5 M Lb →
    0 < k → k ≤ n → leaves.length + forms.length ≤ 2 ^ 20 →
    (∀ i < n, ∀ j < n, M₁ j i = starRingEnd ℂ (M₁ i j)) →
    (∀ x : ℕ → ℂ, formVal n M₁ x ≤ formVal n (frontMatrix cx n leaves forms) x) →
    (cx = true → DiagImagZero C (n - k)) →
    PackRowsNoReport M cx (n - k) gridBits rangeBits false C →
    (∀ c < k, s c = 1 ∨ s c = -1) →
    (∀ i < n, (rAll i).IsFin ∧ 0 ≤ (rAll i).val) →
    let sur := packedSurplus M cx n rounds nForms rAll
    delta.IsFin → SurplusAccept n k delta sur →
    (∀ i < k,
      PendingHyp M (formTerms i) (e i) ∧
        (M.add_rn (pendingSurplus M (formTerms i) (e i)) delta).IsFin) →
    (∀ i < n - k, (packedComplementSurplus M cx n k sur i).IsFin) →
    S.cx = cx → S.n = n - k →
    (∀ i < n - k, S.expo i = e (k + i)) →
    (∀ i < n - k, S.sur i = packedComplementSurplus M cx n k sur i) →
    (∀ i < n - k, ∀ j ≤ i, ∀ c < nParts cx, S.word i j c = packRowsWord M gridBits C i j c) →
    let δeff : ℕ → ℝ := fun i =>
      M.rn ((pendingSurplus M (formTerms i) (e i)).val + delta.val) -
        exactPending (formTerms i) (e i)
    (∀ i < n,
      (∑ j ∈ Finset.range n,
        ‖Rnd2bA.frontResidual k M₁ F e δeff s (C.herm cx) i j‖) ≤ (sur i).val) →
    Rnd2bA.FrontLowerBound n k (Rnd2bA.negCount k s) (frontMatrix cx n leaves forms) S)

def RND_138 : Prop :=
  ∀ (ids sub : List ℕ),
    ids.Pairwise (· < ·) →
    (∀ ps, searchSortedPos ids sub = some ps →
      ps.length = sub.length ∧
      (∀ i < sub.length,
        ps.getD i 0 < ids.length ∧ ids.getD (ps.getD i 0) 0 = sub.getD i 0) ∧
      (sub.Pairwise (· < ·) → ps.Pairwise (· < ·))) ∧
    (searchSortedPos ids sub = none ↔ ∃ v ∈ sub, v ∉ ids)

def RND_140 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (n nAdd : ℕ)
    (B : BallMat) (weights : Option (ℕ × (ℕ → Float64Val))) (X : ℕ → ℕ → ℂ) (x : ℕ → ℂ),
    OutsideFactsV5 M Lb →
    n + 256 < 2 ^ 32 →
    B.Contains cx n X →
    (∀ i < n, ∀ j < n, X j i = starRingEnd ℂ (X i j)) →
    FormBelowBallNoReport M Lb cx n nAdd B weights →
    let res := formBelowBall M Lb cx n nAdd B weights
    (∀ i < n, (res.1.hi i i 0).IsFin ∧ (res.1.lo i i 0).IsFin) →
    formVal n (res.1.herm cx) x ≤ formVal n X x

def RND_141 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (sites : Fin 4 → ℕ)
    (cx : Bool) (n m bits nAdd : ℕ) (plan : ModuliPlan)
    (rowA : ℕ → Row) (E : Option PairMat) (x : ℕ → ℂ),
    OutsideFactsV5 M Lb →
    plan.Tests → plan.KindsOK → plan.cplx = cx →
    (∀ i < n, (rowA i).innerSign = 1 ∨ (rowA i).innerSign = -1) →
    GramLowerBoundNoReport M Lb sites cx n m bits nAdd plan rowA E →
    (∀ em, E = some em → cx = true → DiagImagZero em n) →
    let left := fun i => toIntegers M Lb (rowA i) bits none false cx
    let right := fun i => if cx then toIntegers M Lb (rowA i) bits none false false else left i
    let C := match E with | none => fun _ _ => zeroEntry | some em => em.entry
    (∀ i < n, ∀ j ≤ i,
      ProductRequire plan (left i) (right j) float64One ∧
      ∀ c < nParts cx,
        let Nc := Rnd2bA.dotIntPart m (Rnd2bA.rowIntEntry cx cx (left i).n)
                    (Rnd2bA.rowIntEntry cx false (right j).n) (decide (c = 1))
        |(Nc : ℝ)| * (2 : ℝ) ^ (-(left i).rowExp) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
          |(Nc : ℝ)| * (2 : ℝ) ^ (-((left i).rowExp + (right j).rowExp)) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
          (C i j c).1.IsFin ∧ (C i j c).2.IsFin ∧
          |(C i j c).1.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
          |(C i j c).2.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
          |(C i j c).2.val| ≤ |(C i j c).1.val|) →
    let res := gramLowerBound M Lb sites cx n bits nAdd plan rowA E
    (∀ i < n, (res.1.hi i i 0).IsFin ∧ (res.1.lo i i 0).IsFin) →
    let Emat : ℕ → ℕ → ℂ := match E with | none => fun _ _ => 0 | some em => em.herm cx
    formVal n (res.1.herm cx) x ≤
      formVal n Emat x +
        (∑ a ∈ Finset.range m, ‖∑ j ∈ Finset.range n, Rnd2bA.rowEntry (rowA j) a * x j‖ ^ 2)

def RND_142 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ) (cx : Bool) (n nCols : ℕ)
    (B : BallMat) (X : ℕ → ℕ → ℂ) (x : ℕ → ℂ),
    OutsideFactsV5 M Lb →
    B.Contains cx n X →
    (∀ i < n, ∀ j < n, X j i = starRingEnd ℂ (X i j)) →
    BatchFromBallNoReport M Lb siteR siteC cx n nCols B →
    let res := batchFromBall M Lb siteR siteC cx n nCols B
    (∀ i < n, (res.1.hi i i 0).IsFin ∧ (res.1.lo i i 0).IsFin ∧ (res.2.2.1 i).IsFin) →
    formVal n (res.1.herm cx) x ≤ formVal n X x

def RND_143 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ) (cx : Bool) (m : ℕ)
    (E : BallMat) (bound : Float64Val) (H L : Matrix (Fin m) (Fin m) ℂ),
    OutsideFactsV5 M Lb →
    FactorEpsPass M Lb siteR siteC cx m E bound →
    E.Contains cx m (Rnd2bA.approxFactorErrMat H L) →
    E.LowOK cx m →
    H.IsHermitian →
    let epsF := factorEps M Lb siteR siteC cx m E
    let eps := epsF.val
    epsF.IsFin ∧ 0 ≤ eps ∧ eps < bound.val ∧ bound.val ≤ 1 ∧
      (∀ x : Fin m → ℂ,
        Real.sqrt (∑ i : Fin m, ‖((L * H * Lᴴ - 1).mulVec x) i‖ ^ 2) ≤
          eps * Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2)) ∧
      IsUnit L ∧
      H.PosDef ∧
      (∀ x : Fin m → ℂ,
        (∑ i : Fin m, ‖(L.mulVec x) i‖ ^ 2) / (1 + eps) ≤ (star x ⬝ᵥ (H⁻¹).mulVec x).re ∧
          (star x ⬝ᵥ (H⁻¹).mulVec x).re ≤ (∑ i : Fin m, ‖(L.mulVec x) i‖ ^ 2) / (1 - eps))

end NSOrbit
