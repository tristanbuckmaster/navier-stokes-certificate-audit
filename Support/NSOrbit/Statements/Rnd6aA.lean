import NSOrbit.Statements.Rnd6aDefsA

open scoped BigOperators Classical Matrix
open NSOrbit.Rnd3a NSOrbit.Rnd6a

namespace NSOrbit

namespace Rnd6aA

def NormalOrZero (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|

def IsCmulPart (M : ArithModel) (a c b d p' : Float64Val) : Prop :=
  p' = M.add_rn (M.mul_rn a c) (M.mul_rn b d) ∨
  p' = M.fma_rn a c (M.mul_rn b d) ∨
  p' = M.fma_rn b d (M.mul_rn a c)

noncomputable def subnormalErr (M : ArithModel) : DotTree → ℝ
  | .prod a b =>
      let x := a.val * b.val
      if 0 < |x| ∧ |x| < (2 : ℝ) ^ (-1022 : ℤ) then (2 : ℝ) ^ (-1075 : ℤ) else 0
  | .add t1 t2 => (1 + u) * (subnormalErr M t1 + subnormalErr M t2)
  | .fma a b t =>
      let x := a.val * b.val + (t.evalRN M).val
      (1 + u) * subnormalErr M t +
        (if a.val * b.val ≠ 0 ∧ 0 < |x| ∧ |x| < (2 : ℝ) ^ (-1022 : ℤ)
         then (2 : ℝ) ^ (-1075 : ℤ) else 0)

inductive DominatedBy : DotTree → DotTree → Prop
  | prod {a b ma mb : Float64Val} :
      ma.IsFin → mb.IsFin → 0 ≤ ma.val → 0 ≤ mb.val →
      |a.val| ≤ ma.val → |b.val| ≤ mb.val →
      (ma.val = 0 → a.val = 0) → (mb.val = 0 → b.val = 0) →
      DominatedBy (.prod a b) (.prod ma mb)
  | add {t1 t2 m1 m2 : DotTree} :
      DominatedBy t1 m1 → DominatedBy t2 m2 →
      DominatedBy (.add t1 t2) (.add m1 m2)
  | fma {a b ma mb : Float64Val} {t m : DotTree} :
      ma.IsFin → mb.IsFin → 0 ≤ ma.val → 0 ≤ mb.val →
      |a.val| ≤ ma.val → |b.val| ≤ mb.val →
      (ma.val = 0 → a.val = 0) → (mb.val = 0 → b.val = 0) →
      DominatedBy t m →
      DominatedBy (.fma a b t) (.fma ma mb m)

noncomputable def compOps {m : ℕ} (T : Fin m → Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) :
    Polynomial ℝ →ₗ[ℝ] Polynomial ℝ :=
  (List.ofFn T).foldr (· ∘ₗ ·) LinearMap.id

noncomputable def prodCutoff {N m : ℕ} (L : ℝ → ℝ) (a b : ℝ) (bs : Fin N → Polynomial ℝ)
    (T : Fin m → Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (List.ofFn fun s : Fin m => cutoffMatrix L a b N bs (T s)).foldr (· * ·) 1

end Rnd6aA

def RND_500 : Prop :=
  ∀ (M : ArithModel) (t : DotTree),
    (t.leaves : ℝ) * u ≤ 1 / 2 →
    t.AllFin M →
    DotTreeNoSmallProd t →
    |(t.evalRN M).val - t.evalExact| ≤ ((1 + u) ^ t.leaves - 1) * t.evalAbs

def RND_501 : Prop :=
  (∀ (op : CardMonOp) (a b out : Float64Val) (k X : ℝ),
    0 ≤ k → k ≤ 8 → a.IsFin → b.IsFin → out.IsFin →
    CardElemNoEvent op a b out →
    CardElemH3 k X out.val →
    (X = 0 ↔ ¬ cardExactNonzero op a b) →
    (X = 0 ∧ out.val = 0) ∨ ((2 : ℝ) ^ (-1001 : ℤ) < |X| ∧ |out.val - X| ≤ k * u * |X|)) ∧
  (∀ (c s : ℝ) (ch sh : Float64Val) (k : ℝ),
    0 ≤ k → k ≤ 8 → ch.IsFin → sh.IsFin →
    c ^ 2 + s ^ 2 = 1 →
    CardElemH3 k c ch.val → CardElemH3 k s sh.val →
    |ch.val - c| ≤ k * u + (2 : ℝ) ^ (-999 : ℤ) ∧
      |sh.val - s| ≤ k * u + (2 : ℝ) ^ (-999 : ℤ)) ∧
  (∀ (M : ArithModel) (c : ℝ),
    IsFloat64 c → CheckScalarFactor c false →
    (M.div_rn float64One (toFloat M c)).IsFin →
    (2 : ℝ) ^ (-500 : ℤ) ≤ |1 / c| ∧ |1 / c| ≤ (2 : ℝ) ^ (500 : ℤ) ∧
      |(M.div_rn float64One (toFloat M c)).val - 1 / c| ≤ u * |1 / c|) ∧
  (∀ (M : ArithModel) (a b c d p' q' mOut : Float64Val),
    a.IsFin → b.IsFin → c.IsFin → d.IsFin → p'.IsFin → q'.IsFin → mOut.IsFin →
    Rnd6aA.IsCmulPart M a c b.neg d p' →
    Rnd6aA.IsCmulPart M a d b c q' →
    ¬ (mOut.IsFin ∧ |mOut.val| < tiny1000 ∧ (a.val ≠ 0 ∨ b.val ≠ 0) ∧ (c.val ≠ 0 ∨ d.val ≠ 0)) →
    CardElemH3 4 ‖(⟨p'.val, q'.val⟩ : ℂ)‖ mOut.val →
    let z : ℂ := ⟨a.val, b.val⟩
    let w : ℂ := ⟨c.val, d.val⟩
    let X : ℂ := z * w
    let X' : ℂ := ⟨p'.val, q'.val⟩
    (X = 0 ∧ X' = 0) ∨ ‖X' - X‖ ≤ 3 * u * ‖X‖) ∧
  (∀ (M : ArithModel) (a b : Float64Val),
    a.IsFin → b.IsFin →
    (|a.val + b.val| < (2 : ℝ) ^ (-1022 : ℤ) → (M.add_rn a b).val = a.val + b.val) ∧
    (|a.val - b.val| < (2 : ℝ) ^ (-1022 : ℤ) → (M.sub_rn a b).val = a.val - b.val))

def RND_502 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (xs ys : List Float64Val) (t : DotTree),
    MatmulMonNoEvent M L site (smallestNonzero xs) (smallestNonzero ys) →
    (∀ v : ℝ, (2 : ℝ) ^ (-1074 : ℤ) ≤ v → v ≤ (2 : ℝ) ^ (1024 : ℤ) →
      |L.log2Card site v - Real.logb 2 v| ≤ 1) →
    (t.leaves : ℝ) * u ≤ 1 / 2 →
    t.AllFin M →
    (∀ p ∈ OutsideFactsV2.leafPairs t, p.1 ∈ xs ∧ p.2 ∈ ys) →
    (∀ p ∈ OutsideFactsV2.leafPairs t,
      p.1.val * p.2.val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |p.1.val * p.2.val|) ∧
      |(t.evalRN M).val - t.evalExact| ≤ ((1 + u) ^ t.leaves - 1) * t.evalAbs

def RND_503 : Prop :=
  (∀ (op : HostOp) (a b r : Float64Val),
    r.IsFin → HostOpNoEvent op a b r →
    a.val = 0 ∨ (op = .mul ∧ b.val = 0) ∨ (op ≠ .mul ∧ (¬ a.IsFin ∨ ¬ b.IsFin)) ∨
      tiny1000 ≤ |r.val|) ∧
  (∀ (rule : ℕ) (isHypot : Bool) (a b r : Float64Val),
    r.IsFin → (rule = 0 ∨ rule = 1 ∨ rule = 2) → MathNoEvent rule isHypot a b r →
    (r.val = 0 →
      rule = 0 ∨ (rule = 2 ∧ ¬ a.IsFin) ∨
        (rule = 1 ∧ if isHypot then a.val = 0 ∧ b.val = 0 else a.val = 0 ∨ ¬ a.IsFin ∨ ¬ b.IsFin)) ∧
    (r.val ≠ 0 → tiny1000 ≤ |r.val|))

def RND_504 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (x : Float64Val) (n : ℕ),
    OutsideFactsV5 M L → 2 ≤ n → n ≤ 2 ^ 10 →
    NeedNoEvent ((2 : ℝ) ^ (-400 : ℤ)) ((List.range n).map (legendreValues M L x)) →
    (∀ k < n, (legendreValues M L x k).IsFin) →
    ∀ k, 2 ≤ k → k < n →
      let p1 := legendreValues M L x (k - 1)
      let p2 := legendreValues M L x (k - 2)
      let c1 := toFloat M ((2 * k - 1 : ℕ) : ℝ)
      let c2 := toFloat M ((k - 1 : ℕ) : ℝ)
      let t1a := M.mul_rn c1 x
      let t1 := M.mul_rn t1a p1
      let t2 := M.mul_rn c2 p2
      let diff := M.sub_rn t1 t2
      Rnd6aA.NormalOrZero (c1.val * x.val) ∧
        Rnd6aA.NormalOrZero (t1a.val * p1.val) ∧
        Rnd6aA.NormalOrZero (c2.val * p2.val) ∧
        Rnd6aA.NormalOrZero (t1.val - t2.val) ∧
        Rnd6aA.NormalOrZero (diff.val / (k : ℝ)) ∧
        Rnd6aA.NormalOrZero (diff.val * (M.div_rn float64One (toFloat M (k : ℝ))).val)

def RND_505 : Prop :=
  (∀ (M : ArithModel) (y : Float64Val),
    let f := toFloat M (1 / 10 ^ 140)
    (2 : ℝ) ^ (-466 : ℤ) < f.val ∧ (2 : ℝ) ^ (-467 : ℤ) < f.val * (1 - u) ∧
    (y.IsFin → 0 ≤ y.val → (M.add_rn y f).IsFin →
      y.val * (1 - u) + (2 : ℝ) ^ (-467 : ℤ) < (M.add_rn y f).val ∧
      (2 : ℝ) ^ (-466 : ℤ) ≤ (M.add_rn y f).val)) ∧
  (∀ (m1 r1 r2 : Float64Val),
    m1.IsFin → r1.IsFin → r2.IsFin →
    0 ≤ m1.val → (2 : ℝ) ^ (-466 : ℤ) ≤ r1.val → (2 : ℝ) ^ (-466 : ℤ) ≤ r2.val →
    DiscSmallNoEvent m1 →
    Rnd6aA.NormalOrZero (m1.val * r2.val) ∧ Rnd6aA.NormalOrZero (r1.val * r2.val)) ∧
  (∀ (o r : Float64Val),
    r.IsFin → (2 : ℝ) ^ (-466 : ℤ) ≤ r.val →
    DiscSmallNoEvent o.abs →
    Rnd6aA.NormalOrZero (r.val * |o.val|)) ∧
  ((2 : ℝ) ^ (-1074 : ℤ) + (2 : ℝ) ^ (-1000 : ℤ) < (2 : ℝ) ^ (-999 : ℤ) ∧
    (2 : ℝ) ^ (-999 : ℤ) < (2 : ℝ) ^ (-467 : ℤ)) ∧
  (∀ (M : ArithModel) (m r : Float64Val),
    m.IsFin → r.IsFin → 0 < m.val → (2 : ℝ) ^ (-466 : ℤ) ≤ r.val →
    DiscSmallNoEvent m →
    let size := M.mul_rn m (M.sub_rn float64One (toFloat M (2 / 10 ^ 15)))
    DiscLargeNoEvent size → size.IsFin →
    (M.mul_rn r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))).val < size.val →
    (2 : ℝ) ^ (-301 : ℤ) ≤ size.val ∧
      r.val / 10 ^ 10 ≤ size.val - r.val ∧
      (2 : ℝ) ^ (-500 : ℤ) ≤ size.val - r.val ∧
      (2 : ℝ) ^ (-802 : ℤ) ≤ size.val * (size.val - r.val) ∧
      size.val * (size.val - r.val) ≤ (2 : ℝ) ^ (401 : ℤ) ∧
      (2 : ℝ) ^ (-868 : ℤ) ≤ r.val / (size.val * (size.val - r.val))) ∧
  (∀ (m r : Float64Val),
    m.IsFin → r.IsFin → 0 < m.val → (2 : ℝ) ^ (-466 : ℤ) ≤ r.val →
    DiscSmallNoEvent m → DiscLargeNoEvent m →
    (2 : ℝ) ^ (-667 : ℤ) ≤ r.val / m.val) ∧
  (2 : ℝ) ^ (-1074 : ℤ) < (8900 * u * (34 * u)) / 2

def RND_506 : Prop :=
  (∀ (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (z : CF) (floor : Float64Val),
    OutsideFactsV5 M L →
    z.1.IsFin → z.2.IsFin → floor.IsFin → 0 ≤ floor.val →
    Rnd6aA.NormalOrZero ‖(⟨z.1.val, z.2.val⟩ : ℂ)‖ → ‖(⟨z.1.val, z.2.val⟩ : ℂ)‖ ≤ omegaMax →
    IsFloat64 (L.hypot site z.1.val z.2.val) →
    (raisedModuliC M L site z floor).IsFin →
    let g := raisedModuliC M L site z floor
    g.IsFin ∧
      (g.val = 0 ↔ z.1.val = 0 ∧ z.2.val = 0) ∧
      (g.val ≠ 0 → floor.val ≤ g.val) ∧
      (1 - 4 * u) * ‖(⟨z.1.val, z.2.val⟩ : ℂ)‖ ≤ g.val) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (s0 s1 s2 s3 : ℕ)
    (ht G hx a1 da a2 a3 db : List Float64Val) (t m : DotTree),
    Majorant4NoEvent M L s0 s1 s2 s3 ht G hx a1 da a2 a3 db →
    (∀ s ∈ [s0, s1, s2, s3], ∀ v : ℝ,
      (2 : ℝ) ^ (-1074 : ℤ) ≤ v → v ≤ (2 : ℝ) ^ (1024 : ℤ) →
      |L.log2Card s v - Real.logb 2 v| ≤ 1) →
    (t.leaves : ℝ) * u ≤ 1 / 100 →
    Rnd6aA.DominatedBy t m → t.AllFin M → m.AllFin M →
    (∀ s, (s = s0 ∧ ∀ p ∈ OutsideFactsV2.leafPairs m, p.1 ∈ ht ∧ p.2 ∈ G) ∨
      (s = s1 ∧ ∀ p ∈ OutsideFactsV2.leafPairs m, p.1 ∈ a1 ∧ p.2 ∈ hx) ∨
      (s = s2 ∧ ∀ p ∈ OutsideFactsV2.leafPairs m, p.1 ∈ da ∧ p.2 ∈ a2) ∨
      (s = s3 ∧ ∀ p ∈ OutsideFactsV2.leafPairs m, p.1 ∈ a3 ∧ p.2 ∈ db) →
      Rnd6aA.subnormalErr M t ≤ (2 : ℝ) ^ (-71 : ℤ) * m.evalExact)) ∧
  (∀ (K : ℕ) (e1 e2 e3 e4 Bstar : ℝ),
    (K : ℝ) * u ≤ 1 / 100 → 0 ≤ Bstar →
    let r : ℝ := (1 + u) ^ K
    e1 = r * ((2 : ℝ) ^ (-71 : ℤ) * Bstar) →
    e2 = r * (e1 + (2 : ℝ) ^ (-71 : ℤ) * Bstar) →
    e3 = r * (e2 + (2 : ℝ) ^ (-71 : ℤ) * Bstar) →
    e4 = r * (e3 + (2 : ℝ) ^ (-71 : ℤ) * Bstar) →
    e4 ≤ (2 : ℝ) ^ (-68 : ℤ) * Bstar ∧ (2 : ℝ) ^ (-68 : ℤ) * Bstar ≤ u * Bstar)

def RND_507 : Prop :=
  ∀ {P nX nT nH nY : ℕ} (S : HoldElimSpec P nX nT nH) (p : Fin P)
    (A : Matrix (Fin nX) (Fin nX) ℂ) (C0 : Matrix (Fin nT) (Fin nX) ℂ)
    (E0 : Matrix (Fin nY) (Fin nT) ℂ) (B : Matrix (Fin nY) (Fin nX) ℂ)
    (E1 : Matrix (Fin nT) (Fin nY) ℂ) (N : Matrix (Fin nY) (Fin nY) ℂ)
    (K : Matrix (Fin nT) (Fin nT) ℂ)
    (Bhi Blo : Matrix (Fin (nX + nH)) (Fin (nX + nH)) ℂ)
    (Brad : Matrix (Fin (nX + nH)) (Fin (nX + nH)) ℝ),
    p ∉ S.holdModes →
    let Gfull : Matrix (Fin nY) (Fin (nX + nH)) ℂ := fun y j =>
      match j with
      | _ => if hj : j.val < nX then B y ⟨j.val, hj⟩ else 0
    let C0full : Matrix (Fin nT) (Fin (nX + nH)) ℂ := fun t j =>
      if hj : j.val < nX then C0 t ⟨j.val, hj⟩ else 0
    let Afull : Matrix (Fin (nX + nH)) (Fin (nX + nH)) ℂ := fun i j =>
      if hi : i.val < nX then if hj : j.val < nX then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
    let U : Matrix (Fin nT) (Fin (nX + nH)) ℂ := fun t j =>
      C0full t j - (E0ᴴ * N * Gfull) t j + (E1 * N * Gfull) t j +
        (if hj : nX ≤ j.val then S.Y p t ⟨j.val - nX, by omega⟩ else 0)
    let Gcomb : Matrix (Fin nX) (Fin nH) ℂ := S.G p
    let Xp : Matrix (Fin (nX + nH)) (Fin (nX + nH)) ℂ :=
      fun i j =>
        (Afull - Gfullᴴ * N * Gfull + Uᴴ * K * U) i j +
        (if hi : i.val < nX then if hj : nX ≤ j.val then Gcomb ⟨i.val, hi⟩ ⟨j.val - nX, by omega⟩ else 0 else 0) +
        (if hi : nX ≤ i.val then if hj : j.val < nX then starRingEnd ℂ (Gcomb ⟨j.val, hj⟩ ⟨i.val - nX, by omega⟩) else 0 else 0)
    (∀ i j, ‖Xp i j - Bhi i j - Blo i j‖ ≤ Brad i j) →
    (∀ i j, nX ≤ i.val ∨ nX ≤ j.val → Xp i j = 0) ∧
      (∀ (x : Fin nX → ℂ) (h1 h2 : Fin nH → ℂ),
        let v (h : Fin nH → ℂ) : Fin (nX + nH) → ℂ := fun i =>
          if hi : i.val < nX then x ⟨i.val, hi⟩ else h ⟨i.val - nX, by omega⟩
        star (v h1) ⬝ᵥ Xp.mulVec (v h1) = star (v h2) ⬝ᵥ Xp.mulVec (v h2)) ∧
      (∀ i j : Fin nX,
        ‖Xp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ -
          Bhi ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ -
          Blo ⟨i.val, by omega⟩ ⟨j.val, by omega⟩‖ ≤
          Brad ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)

def RND_510 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (n : ℕ) (Mheld : Fin n → Fin n → Float64Val),
    OutsideFactsV5 M L →
    IsCosMatrixHeld M L n Mheld →
    (∀ k i : Fin n, ∃ ball : ℝ × ℝ,
      0 ≤ ball.2 ∧ ball.2 ≤ (2 : ℝ) ^ (-288 : ℤ) ∧
      |cosMatrixExact n k.val i.val - ball.1| ≤ ball.2 ∧
      IsFloat64 (L.arbFloat ball.1) ∧
      Mheld k i = toFloat M (L.arbFloat ball.1)) →
    (∀ k i : Fin n,
      (Mheld k i).IsFin ∧
      (cosMatrixExact n k.val i.val = 0 →
        |(Mheld k i).val| ≤ (2 : ℝ) ^ (-280 : ℤ)) ∧
      (cosMatrixExact n k.val i.val ≠ 0 →
        |(Mheld k i).val - cosMatrixExact n k.val i.val| ≤
          (21 / 10 : ℝ) * u * |cosMatrixExact n k.val i.val|)) ∧
    (∀ largest : ℝ, 0 ≤ largest →
      (100 : ℝ) * (2 : ℝ) ^ (-280 : ℤ) * 2 * 2 * largest ≤ (2 : ℝ) ^ (-270 : ℤ) * largest ∧
      (2 : ℝ) ^ (-270 : ℤ) * largest ≤ (1 / 10 : ℝ) * u * largest)

def RND_511 : Prop :=
  (∀ (t0 t1 x0 x1 L0 rc : ℝ) (pt ps pd pq : ℤ),
    0 ≤ t0 → t0 < t1 → t1 ≤ 1 →
    (1 / 10 ^ 3 : ℝ) ≤ t1 → t0 ≤ 1 - 1 / 10 ^ 5 →
    0 ≤ x0 → x0 < x1 → x1 ≤ 1 → x0 ≤ 1 - 4 / 10 ^ 4 →
    10 ≤ L0 → 10 ≤ rc →
    CellPolyPowerBounds pt ps pd pq →
    ∃ t x : ℝ,
      t ∈ Set.Icc t0 t1 ∧ 0 < t ∧ t < 1 ∧
      x ∈ Set.Icc x0 x1 ∧ 0 ≤ x ∧ x < 1 ∧
      let d := L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2
      50 ≤ d ∧
      t ^ pt * (1 - t) ^ ps * d ^ (-pd) * (1 - x ^ 2) ^ pq ≤ (2 : ℝ) ^ (36 : ℤ)) ∧
  (∀ (pf' R' emax' de' : ℝ),
    0 < pf' → pf' ≤ (2 : ℝ) ^ (36 : ℤ) * (1 + 8 * u) →
    (2 : ℝ) ^ (-1000 : ℤ) ≤ R' →
    R' / pf' * (1 - u) - (2 : ℝ) ^ (-1075 : ℤ) ≤ emax' →
    4 * emax' * (1 - 2 * u) - (2 : ℝ) ^ (-1074 : ℤ) ≤ de' →
    deFloor511 ≤ de') ∧
  (∀ (emax' largest de' e' : ℝ),
    0 ≤ emax' → 0 ≤ largest → deFloor511 ≤ de' →
    4 * emax' + (9007 / 10 : ℝ) * u * largest - (2 : ℝ) ^ (-1073 : ℤ) ≤ de' →
    de' * (1 + 9008 * u) * (1 - u) ^ 4 - (2 : ℝ) ^ (-1073 : ℤ) ≤ e' →
    2 * ((17 / 10 : ℝ) * emax' + (2 : ℝ) ^ (-1071 : ℤ)) +
        (2161 / 10 : ℝ) * u * largest + (2 : ℝ) ^ (-1066 : ℤ) ≤ (86 / 100 : ℝ) * de' ∧
      (86 / 100 : ℝ) * de' ≤ (86 / 100 : ℝ) * e') ∧
  (∀ de' : ℝ, deFloor511 ≤ de' → 0 < de')

def RND_512 : Prop :=
  ∀ (knots : List Float64Val) (mid : Float64Val) (d : ℕ),
    knots.length = 2 * d + 2 →
    SpanInRange knots mid d →
    spanOf knots mid = d

def RND_520 : Prop :=
  ∀ (L : ℝ → ℝ) (a b : ℝ) (N m : ℕ) (bs : Fin N → Polynomial ℝ)
    (T : Fin m → Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) (d : Fin m → ℕ) (j : Fin N),
    IsOrthonormalPolyBasis L a b N bs →
    ((∀ r ∈ Set.Icc a b, L r = 1) ∨ (a = 0 ∧ ∀ r ∈ Set.Icc a b, L r = r)) →
    0 < m →
    (∀ (s : Fin m) (k : ℕ) (f : Polynomial ℝ), f.natDegree ≤ k → (T s f).natDegree ≤ k + d s) →
    j.val + (∑ s ∈ Finset.univ.filter (fun s : Fin m => 0 < s.val), d s) ≤ N - 1 →
    ∀ i : Fin N,
      Rnd6aA.prodCutoff L a b bs T i j = weightedInner L a b (Rnd6aA.compOps T (bs j)) (bs i)

end NSOrbit
