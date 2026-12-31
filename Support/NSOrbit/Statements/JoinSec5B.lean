import NSOrbit.Statements.RoundingProducts
import NSOrbit.Statements.RoundingSec2V2

open scoped BigOperators Classical

namespace NSOrbit

namespace JoinSec5B

lemma isFloat64_pow2_neg145 : IsFloat64 ((2 : ℝ) ^ (-145 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-145) (by norm_num) (by norm_num)

lemma isFloat64_one_add_pow2_neg48 : IsFloat64 (1 + (2 : ℝ) ^ (-48 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 48 + 1, -48, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact RoundingProductsAux.le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_one_add_pow2_neg10 : IsFloat64 (1 + (2 : ℝ) ^ (-10 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 10 + 1, -10, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact RoundingProductsAux.le_omegaMax_of_le_pow53 (by norm_num)

lemma isFloat64_of_int_lt_2_53 (z : ℤ) (hz : |z| < (2 : ℤ) ^ 53) : IsFloat64 (z : ℝ) := by
  refine ⟨⟨z, 0, by omega, by norm_num, by simp⟩, ?_⟩
  refine RoundingProductsAux.le_omegaMax_of_le_pow53 ?_
  have h1 : |(z : ℝ)| ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
    exact_mod_cast hz.le
  calc |(z : ℝ)| ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := h1
    _ = (2 : ℝ) ^ (53 : ℤ) := by norm_num

noncomputable def float64Pow2Neg145 : Float64Val :=
  .finite ((2 : ℝ) ^ (-145 : ℤ)) isFloat64_pow2_neg145

noncomputable def float64OneAddPow2Neg48 : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-48 : ℤ)) isFloat64_one_add_pow2_neg48

noncomputable def float64OneAddPow2Neg10 : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-10 : ℤ)) isFloat64_one_add_pow2_neg10

noncomputable def pow2iF (e : ℤ) : Float64Val :=
  if h : (-1074 : ℤ) ≤ e ∧ e ≤ 1023 then
    .finite ((2 : ℝ) ^ e) (RoundingBallsAux.isFloat64_zpow e h.1 h.2)
  else .nan

noncomputable def intToFloat64 (z : ℤ) : Float64Val :=
  if h : |z| < (2 : ℤ) ^ 53 then .finite (z : ℝ) (isFloat64_of_int_lt_2_53 z h)
  else .nan

noncomputable def storeRowExp (M : ArithModel) (bits : ℤ) (norm : Float64Val) : ℤ :=
  let cMod := M.rn ((10 : ℝ) ^ (105 : ℕ))
  match norm with
  | .finite nrm _ =>
      if 0 < nrm ∧ nrm < cMod then
        match M.mul_ru norm float64OneAddPow2Neg10 with
        | .finite w _ => bits - max (-340) (float64ExpField w - 1022)
        | _ => bits
      else bits
  | _ => bits

noncomputable def errorBoundRow (M : ArithModel) (norm rest : Float64Val) :
    Float64Val × Float64Val :=
  let na := M.mul_rn (M.add_rn norm rest) float64OneAddPow2Neg48
  let row1 := M.mul_rn (M.add_rn rest (M.mul_rn na float64Pow2Neg145)) float64OneAddPow2Neg48
  let row2 := M.mul_rn na float64One
  (row1, row2)

def pushTriple (M : ArithModel) (x h m r : Float64Val) :
    Float64Val × Float64Val × Float64Val :=
  let (h', e) := sumExact M h x
  let (m', e2) := sumExact M m e
  let r' := M.add_rn r e2
  (h', m', r')

noncomputable def crtFinishZeroC (M : ArithModel) (L : ℕ) (digits : Fin L → ℤ) (s t : ℤ) :
    Float64Val × Float64Val × Float64Val :=
  let h0 : Float64Val :=
    if hL : 0 < L then
      M.mul_rn (intToFloat64 (digits ⟨L - 1, by omega⟩)) (pow2iF (38 * ((L - 1 : ℕ) : ℤ)))
    else float64Zero
  let (h1, m1, r1) := (List.range (L - 1)).reverse.foldl
    (fun (hmr : Float64Val × Float64Val × Float64Val) l =>
      if hl : l < L then
        pushTriple M (M.mul_rn (intToFloat64 (digits ⟨l, hl⟩)) (pow2iF (38 * (l : ℤ))))
          hmr.1 hmr.2.1 hmr.2.2
      else hmr)
    (h0, float64Zero, float64Zero)
  let sc1 := pow2iF (-s)
  let sc2 := pow2iF (-t)
  let h2 := M.mul_rn (M.mul_rn h1 sc1) sc2
  let m2 := M.mul_rn (M.mul_rn m1 sc1) sc2
  let r2 := M.mul_rn (M.mul_rn r1 sc1) sc2
  let (h3, m3, r3) := pushTriple M float64Zero h2 m2 r2
  let (h4, m4, r4) := pushTriple M float64Zero h3 m3 r3
  let (m5, t1) := sumExact M m4 r4
  let (h5, t2) := sumExact M h4 m5
  let (lo, out3) := sumExact M t2 t1
  let (outHi, outLo) := sumExact M h5 lo
  (outHi, outLo, out3)

def flatOffset (M N z i j : ℕ) : ℕ :=
  (z * M + i) * N + j

abbrev StagedSlot (count M N : ℕ) :=
  Fin count × Fin ((M + 15) / 16) × Fin ((N + 63) / 64) × Fin 128 × Fin 4 × Fin 2

def stagedWarp {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  p.2.2.2.1.val / 32

def stagedLane {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  p.2.2.2.1.val % 32

def stagedRow0 {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  (p.2.1.val * 4 + stagedWarp p) * 4

def stagedRow {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  stagedRow0 p + p.2.2.2.2.1.val

def stagedCol {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  p.2.2.1.val * 64 + stagedLane p + 32 * p.2.2.2.2.2.val

def stagedReadRow {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  min (stagedRow p) (M - 1)

def stagedReadCol {count M N : ℕ} (p : StagedSlot count M N) : ℕ :=
  min (stagedCol p) (N - 1)

abbrev SplitSlot (count M N : ℕ) :=
  Fin count × Fin ((M + 1) / 2) × Fin ((N + 31) / 32) × Fin 128 × Fin 2

def splitWarp {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  p.2.2.2.1.val / 32

def splitLane {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  p.2.2.2.1.val % 32

def splitRow0 {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  p.2.1.val * 2

def splitRow {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  splitRow0 p + p.2.2.2.2.val

def splitCol {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  p.2.2.1.val * 32 + splitLane p

def splitReadRow {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  min (splitRow p) (M - 1)

def splitReadCol {count M N : ℕ} (p : SplitSlot count M N) : ℕ :=
  min (splitCol p) (N - 1)

def splitShare (K : ℕ) : ℕ :=
  ((K + 31) / 32) * 8

def splitKBegin (K : ℕ) (w : Fin 4) : ℕ :=
  min K (w.val * splitShare K)

def splitKEnd (K : ℕ) (w : Fin 4) : ℕ :=
  min K (splitKBegin K w + splitShare K)

abbrev DirectSlot (count M N : ℕ) :=
  Fin count × Fin ((N + 127) / 128) × Fin ((M + 3) / 4) × Fin 128 × Fin 4

def directRow {count M N : ℕ} (p : DirectSlot count M N) : ℕ :=
  p.2.2.1.val * 4 + p.2.2.2.2.val

def directCol {count M N : ℕ} (p : DirectSlot count M N) : ℕ :=
  p.2.1.val * 128 + p.2.2.2.1.val

end JoinSec5B

def JOIN_RND_30_FLOORS : Prop :=
  ∀ (M : ArithModel) (ca cb : Bool) (K : ℕ)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ)
    (normA restA normB restB : Float64Val)
    (na hna ra hra nb hnb rb hrb)
    (L : ℕ) (digits : Fin L → ℤ) (N : ℤ),
    (∀ k, if ca then ValidComplexBall (a k) (x k)
          else ValidRealBall ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cb then ValidComplexBall (b k) (y k)
          else ValidRealBall ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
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
    (∀ m, (aPlus m).IsFin ∧ (bPlus m).IsFin) →
    normA = .finite na hna → restA = .finite ra hra →
    normB = .finite nb hnb → restB = .finite rb hrb →
    0 ≤ na → na < M.rn ((10 : ℝ) ^ (105 : ℕ)) → 0 ≤ ra →
    0 ≤ nb → nb < M.rn ((10 : ℝ) ^ (105 : ℕ)) → 0 ≤ rb →
    ∑ m, (aPlus m).val ^ 2 ≤ na ^ 2 →
    ((∀ m, (aPlus m).val = 0) → na = 0 ∧ ra = 0) →
    ∑ m, (bPlus m).val ^ 2 ≤ nb ^ 2 →
    ((∀ m, (bPlus m).val = 0) → nb = 0 ∧ rb = 0) →
    2 ≤ L → L ≤ 7 → |N| ≤ (2 : ℤ) ^ 80 →
    (∀ l : Fin L, l.val + 1 < L → |digits l| ≤ (2 : ℤ) ^ 37) →
    ∑ l : Fin L, digits l * (2 : ℤ) ^ (38 * l.val) = N →
    let s := JoinSec5B.storeRowExp M 40 normA
    let t := JoinSec5B.storeRowExp M 40 normB
    let (fRow1, fRow2) := JoinSec5B.errorBoundRow M normA restA
    let (r0, _, _) := JoinSec5B.crtFinishZeroC M L digits s t
    (-309 : ℤ) ≤ s ∧ s ≤ 339 ∧ (-309 : ℤ) ≤ t ∧ t ≤ 339 ∧
    (∃ v hv, r0 = .finite v hv ∧
      (v = 0 ∨ (2 : ℝ) ^ (-678 : ℤ) ≤ |v|) ∧
      ∃ w hw, M.mul_rn r0.abs float64Pow2Neg100MulUp = .finite w hw ∧
        (2 : ℝ) ^ (-100 : ℤ) * (1 + u + (2 : ℝ) ^ (-105 : ℤ)) * |v| ≤ w) ∧
    (∀ v hv, fRow1 = .finite v hv →
      0 ≤ v ∧ (v = 0 ∨ (2 : ℝ) ^ (-445 : ℤ) ≤ v) ∧
      ∃ w hw, M.mul_rn fRow1 float64Pow2Neg100 = .finite w hw ∧
        w = v * (2 : ℝ) ^ (-100 : ℤ)) ∧
    (∀ v hv, fRow2 = .finite v hv →
      0 ≤ v ∧ (v = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ v) ∧
      ∃ w hw, M.mul_rn fRow2 float64Pow2Neg100 = .finite w hw ∧
        w = v * (2 : ℝ) ^ (-100 : ℤ))

def JOIN_RND_GRID_BIJ : Prop :=
  ∀ (count M N K : ℕ),
    Function.Injective
      (fun x : Fin count × Fin M × Fin N => JoinSec5B.flatOffset M N x.1.val x.2.1.val x.2.2.val) ∧
    (Function.Bijective
      (fun p : { p : JoinSec5B.StagedSlot count M N //
          JoinSec5B.stagedRow p < M ∧ JoinSec5B.stagedCol p < N } =>
        (p.1.1, (⟨JoinSec5B.stagedRow p.1, p.2.1⟩ : Fin M),
          (⟨JoinSec5B.stagedCol p.1, p.2.2⟩ : Fin N))) ∧
     ∀ p : JoinSec5B.StagedSlot count M N,
       JoinSec5B.stagedRow p < M ∧ JoinSec5B.stagedCol p < N →
       JoinSec5B.stagedRow0 p < M ∧
       JoinSec5B.stagedReadRow p = JoinSec5B.stagedRow p ∧
       JoinSec5B.stagedReadCol p = JoinSec5B.stagedCol p) ∧
    (Function.Bijective
      (fun p : { p : JoinSec5B.SplitSlot count M N //
          JoinSec5B.splitWarp p = 0 ∧ JoinSec5B.splitRow p < M ∧ JoinSec5B.splitCol p < N } =>
        (p.1.1, (⟨JoinSec5B.splitRow p.1, p.2.2.1⟩ : Fin M),
          (⟨JoinSec5B.splitCol p.1, p.2.2.2⟩ : Fin N))) ∧
     ∀ (p : JoinSec5B.SplitSlot count M N) (w' : Fin 4),
       JoinSec5B.splitRow p < M ∧ JoinSec5B.splitCol p < N →
       let q : JoinSec5B.SplitSlot count M N :=
         (p.1, p.2.1, p.2.2.1,
          ⟨w'.val * 32 + JoinSec5B.splitLane p,
            by have := w'.isLt; dsimp only [JoinSec5B.splitLane]; omega⟩,
          p.2.2.2.2)
       JoinSec5B.splitWarp q = w'.val ∧
       JoinSec5B.splitLane q = JoinSec5B.splitLane p ∧
       JoinSec5B.splitRow0 q = JoinSec5B.splitRow0 p ∧
       JoinSec5B.splitRow0 q < M ∧
       JoinSec5B.splitRow q = JoinSec5B.splitRow p ∧
       JoinSec5B.splitCol q = JoinSec5B.splitCol p ∧
       JoinSec5B.splitReadRow q = JoinSec5B.splitRow p ∧
       JoinSec5B.splitReadCol q = JoinSec5B.splitCol p) ∧
    ((∀ w : Fin 4, JoinSec5B.splitKBegin K w ≤ JoinSec5B.splitKEnd K w ∧
        JoinSec5B.splitKEnd K w ≤ K) ∧
     JoinSec5B.splitKBegin K 0 = 0 ∧
     JoinSec5B.splitKEnd K 3 = K ∧
     (∀ w : Fin 3, JoinSec5B.splitKEnd K w.castSucc = JoinSec5B.splitKBegin K w.succ) ∧
     (∀ k : Fin K, ∃! w : Fin 4,
       JoinSec5B.splitKBegin K w ≤ k.val ∧ k.val < JoinSec5B.splitKEnd K w)) ∧
    Function.Bijective
      (fun p : { p : JoinSec5B.DirectSlot count M N //
          JoinSec5B.directRow p < M ∧ JoinSec5B.directCol p < N } =>
        (p.1.1, (⟨JoinSec5B.directRow p.1, p.2.1⟩ : Fin M),
          (⟨JoinSec5B.directCol p.1, p.2.2⟩ : Fin N)))

end NSOrbit
