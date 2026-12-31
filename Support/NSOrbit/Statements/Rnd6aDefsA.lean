import NSOrbit.Statements.Rnd3aDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit
namespace Rnd6a
noncomputable section

def tiny1000 : ℝ := (2 : ℝ) ^ (-1000 : ℤ)

def DotTreeNoSmallProd : DotTree → Prop
  | .prod a b => a.IsFin ∧ b.IsFin ∧ (a.val * b.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * b.val|)
  | .add t1 t2 => DotTreeNoSmallProd t1 ∧ DotTreeNoSmallProd t2
  | .fma a b t => a.IsFin ∧ b.IsFin ∧ (a.val * b.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * b.val|) ∧
      DotTreeNoSmallProd t

inductive CardMonOp where
  | mul | div | pow | reciprocal | exp | hypot | sin | asin | asinh | log1p | cabs

def cardExactNonzero (op : CardMonOp) (a b : Float64Val) : Prop :=
  match op with
  | .exp | .reciprocal => a.IsFin
  | .mul => a.val ≠ 0 ∧ b.val ≠ 0
  | .div => a.val ≠ 0 ∧ b.IsFin
  | .pow => a.val ≠ 0 ∧ a.IsFin ∧ b.IsFin
  | .hypot => a.val ≠ 0 ∨ b.val ≠ 0
  | _ => a.val ≠ 0

def CardElemNoEvent (op : CardMonOp) (a b out : Float64Val) : Prop :=
  ¬ (out.IsFin ∧ |out.val| < tiny1000 ∧ cardExactNonzero op a b)

def CardSafeNoEvent (out : Float64Val) : Prop :=
  ¬ (out.IsFin ∧ 0 < |out.val| ∧ |out.val| < tiny1000)

def CheckScalarFactor (x : ℝ) (zeroAllowed : Bool) : Prop :=
  ((2 : ℝ) ^ (-500 : ℤ) ≤ |x| ∧ |x| ≤ (2 : ℝ) ^ (500 : ℤ)) ∨ (zeroAllowed = true ∧ x = 0)

def CardElemH3 (k : ℝ) (X X' : ℝ) : Prop :=
  (X = 0 → X' = 0) ∧
  ((2 : ℝ) ^ (-1022 : ℤ) ≤ |X| → |X' - X| ≤ k * u * |X|) ∧
  (0 < |X| → |X| < (2 : ℝ) ^ (-1022 : ℤ) → |X'| < tiny1000)

def smallestNonzero (xs : List Float64Val) : Float64Val :=
  xs.foldl (fun acc x =>
    match x with
    | .finite v _ => if 0 < |v| ∧ flt x.abs acc then x.abs else acc
    | _ => acc) .posInf

def MatmulMonNoEvent (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (s0 s1 : Float64Val) : Prop :=
  let l (s : Float64Val) : Float64Val :=
    match s with
    | .finite v _ => toFloat M (L.log2Card site v)
    | .posInf => .posInf
    | _ => .nan
  fle (toFloat M (-1000)) (M.add_rn (l s0) (l s1))

inductive HostOp where | mul | div | pow

def HostOpNoEvent (op : HostOp) (a b r : Float64Val) : Prop :=
  ¬ (r.IsFin ∧ |r.val| < tiny1000 ∧ a.val ≠ 0 ∧
      match op with
      | .mul => b.val ≠ 0
      | .div | .pow => a.IsFin ∧ b.IsFin)

def MathNoEvent (rule : ℕ) (isHypot : Bool) (a b r : Float64Val) : Prop :=
  ¬ (r.IsFin ∧ |r.val| < tiny1000 ∧
      (r.val ≠ 0 ∨ (rule = 2 ∧ a.IsFin) ∨
        (rule = 1 ∧ (if isHypot then a.val ≠ 0 ∨ b.val ≠ 0 else a.val ≠ 0 ∧ a.IsFin ∧ b.IsFin))))

def legendreValues (M : ArithModel) (L : ArithLibsV5) (x : Float64Val) : ℕ → Float64Val
  | 0 => float64One
  | 1 => x
  | k + 2 =>
    let m := k + 2
    L.divCardScalar (M.sub_rn
      (M.mul_rn (M.mul_rn (toFloat M ((2 * m - 1 : ℕ) : ℝ)) x) (legendreValues M L x (k + 1)))
      (M.mul_rn (toFloat M ((m - 1 : ℕ) : ℝ)) (legendreValues M L x k))) (toFloat M (m : ℝ))

def NeedNoEvent (lo : ℝ) (xs : List Float64Val) : Prop :=
  ∀ x ∈ xs, x.IsFin → x.val ≠ 0 → lo ≤ |x.val|

def DiscSmallNoEvent (a : Float64Val) : Prop :=
  ¬ (a.IsFin ∧ 0 < a.val ∧ a.val < (2 : ℝ) ^ (-300 : ℤ))
def DiscLargeNoEvent (a : Float64Val) : Prop :=
  ¬ (a.IsFin ∧ (2 : ℝ) ^ (200 : ℤ) < a.val)
def DiscScalarNoEvent (o : Float64Val) : Prop :=
  o.val = 0 ∨ ¬ o.IsFin ∨ ((2 : ℝ) ^ (-300 : ℤ) ≤ o.val ∧ o.val ≤ (2 : ℝ) ^ (200 : ℤ))

def raisedModuliC (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (z : CF) (floor : Float64Val) :
    Float64Val :=
  if truthy z.1 ∨ truthy z.2 then
    match z.1, z.2 with
    | .finite x _, .finite y _ => clampMin (toFloat M (L.hypot site x y)) floor
    | .nan, _ | _, .nan => .nan
    | _, _ => .posInf
  else float64Zero

def Majorant4NoEvent (M : ArithModel) (L : ArithLibsV5) (s0 s1 s2 s3 : ℕ)
    (ht G hx a1 da a2 a3 db : List Float64Val) : Prop :=
  MatmulMonNoEvent M L s0 (smallestNonzero ht) (smallestNonzero G) ∧
  MatmulMonNoEvent M L s1 (smallestNonzero a1) (smallestNonzero hx) ∧
  MatmulMonNoEvent M L s2 (smallestNonzero da) (smallestNonzero a2) ∧
  MatmulMonNoEvent M L s3 (smallestNonzero a3) (smallestNonzero db)

structure HoldElimSpec (P nX nT nH : ℕ) where
  holdModes : Finset (Fin P)
  G : Fin P → Matrix (Fin nX) (Fin nH) ℂ
  Y : Fin P → Matrix (Fin nT) (Fin nH) ℂ
  hGZero : ∀ p, p ∉ holdModes → G p = 0
  hYZero : ∀ p, p ∉ holdModes → Y p = 0

def cosMatrixExact (n k i : ℕ) : ℝ :=
  (if k = 0 then (1 : ℝ) / n else 2 / n) *
    Real.cos (Real.pi * (k : ℝ) * (2 * (i : ℝ) + 1) / (2 * (n : ℝ))) * (-1 : ℝ) ^ k

def IsCosMatrixHeld (M : ArithModel) (L : ArithLibsV5) (n : ℕ)
    (Mheld : Fin n → Fin n → Float64Val) : Prop :=
  11 ≤ n ∧ n ≤ 100 ∧
  ∀ k i : Fin n, ∃ ball : ℝ × ℝ,
    0 ≤ ball.2 ∧ ball.2 ≤ (2 : ℝ) ^ (-288 : ℤ) ∧
    |cosMatrixExact n k.val i.val - ball.1| ≤ ball.2 ∧
    Mheld k i = toFloat M (L.arbFloat ball.1)

def SubnormalOpOk (x x' : ℝ) : Prop :=
  (x = 0 → x' = 0) ∧ |x' - x| ≤ u * |x| + (2 : ℝ) ^ (-1075 : ℤ)

def CellPolyPowerBounds (pt ps pd pq : ℤ) : Prop :=
  (-2 : ℤ) ≤ pt ∧ (-1 : ℤ) ≤ ps ∧ (0 : ℤ) ≤ pd ∧ (-1 : ℤ) ≤ pq

def deFloor511 : ℝ := (2 : ℝ) ^ (-1035 : ℤ)

def spanOf (knots : List Float64Val) (mid : Float64Val) : ℕ :=
  (knots.filter fun k => decide (fle k mid)).length - 1

def SpanInRange (knots : List Float64Val) (mid : Float64Val) (d : ℕ) : Prop :=
  let s := spanOf knots mid
  d ≤ s ∧ s + d + 2 ≤ knots.length

def weightedInner (L : ℝ → ℝ) (a b : ℝ) (f g : Polynomial ℝ) : ℝ :=
  ∫ r in a..b, L r * f.eval r * g.eval r

def IsOrthonormalPolyBasis (L : ℝ → ℝ) (a b : ℝ) (N : ℕ) (bs : Fin N → Polynomial ℝ) : Prop :=
  a < b ∧ 0 < N ∧
  (∀ r ∈ Set.Icc a b, L r = 1 ∨ (a = 0 ∧ L r = r)) ∧
  (∀ j : Fin N, (bs j).natDegree = j.val) ∧
  (∀ i j : Fin N, weightedInner L a b (bs i) (bs j) = if i = j then 1 else 0)

def cutoffMatrix (L : ℝ → ℝ) (a b : ℝ) (N : ℕ) (bs : Fin N → Polynomial ℝ)
    (T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => weightedInner L a b (T (bs j)) (bs i)

def tripleTableRec {N : ℕ} (Xm : Matrix (Fin N) (Fin N) ℝ) : ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | 1 => Xm
  | n + 2 =>
    ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
      (((2 * (n + 2) - 1 : ℕ) : ℝ) • (Xm * tripleTableRec Xm (n + 1)) -
       ((n + 1 : ℕ) : ℝ) • tripleTableRec Xm n)

def tripleTableExact {N : ℕ} (Xm W : Matrix (Fin N) (Fin N) ℝ) (h : ℝ)
    (row col : Fin N) (n : ℕ) : ℝ :=
  Real.sqrt ((2 * (n : ℝ) + 1) / h) * (W * tripleTableRec Xm n) row col

structure GeomCutOffSpec where
  q : ℕ
  Q : ℕ
  N : ℕ
  hq : 2 ≤ q
  hQ : q + 2 ≤ Q
  hN : N = Q + 4

structure InnerElimSpec (P nY nZ nT : ℕ) where
  H : Fin P → Matrix (Fin nY) (Fin nY) ℂ
  G : Fin P → Matrix (Fin nY) (Fin (nZ + nT)) ℂ
  L : Fin P → Matrix (Fin nY) (Fin nY) ℂ
  eps : Fin P → ℝ
  ii : Fin P → List (Fin (nZ + nT))
  tIdx : Fin P → List (Fin nT)
  hHerm : ∀ p, (H p).IsHermitian
  hEps : ∀ p, 0 ≤ eps p ∧ eps p < 1 / 10 ^ 6
  hOrder : nY ≤ 2 ^ 21
  hSorted : ∀ p, (ii p).Pairwise (· < ·)
  hGZero : ∀ p j, j ∉ ii p → ∀ y, G p y j = 0
  hTDisj : ∀ p1 p2, p1 ≠ p2 → ∀ t, t ∈ tIdx p1 → t ∉ tIdx p2
  hTNoDup : ∀ p, (tIdx p).Nodup

def stripStart (s : ℕ) : ℕ := 4096 * (s / 4096)

def elimNp {P nY nZ nT : ℕ} (S : InnerElimSpec P nY nZ nT) (p : Fin P) :
    Matrix (Fin nY) (Fin nY) ℂ :=
  ((1 : ℝ) / (1 - S.eps p)) • ((S.L p).conjTranspose * S.L p)

structure CellGridBox where
  H : Float64Val
  lev : ℕ
  lMax : ℕ
  i : ℕ
  j : ℕ
  r1 : Float64Val
  r2 : Float64Val
  z1 : Float64Val
  z2 : Float64Val
  hHFin : H.IsFin
  hHRange : (2 : ℝ) ^ (-100 : ℤ) ≤ H.val ∧ H.val ≤ (2 : ℝ) ^ (100 : ℤ)
  hLev : lev ≤ lMax ∧ lMax ≤ 900
  hIdx : i < 2 ^ lev ∧ j < 2 ^ lev
  hBox : let h := H.val / (2 : ℝ) ^ lev
    r1.IsFin ∧ r2.IsFin ∧ z1.IsFin ∧ z2.IsFin ∧
    r1.val = (i : ℝ) * h ∧ r2.val = ((i : ℝ) + 1) * h ∧
    z1.val = (j : ℝ) * h ∧ z2.val = ((j : ℝ) + 1) * h

example : DotTreeNoSmallProd (.add (.prod float64One float64Two) (.prod float64Zero float64One)) := by
  refine ⟨⟨trivial, trivial, Or.inr ?_⟩, ⟨trivial, trivial, Or.inl ?_⟩⟩
  · simp only [float64One, float64Two, Float64Val.val, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 1)).trans (by norm_num)
  · simp [float64Zero, Float64Val.val]

example : CardElemNoEvent .mul float64One float64Two float64Two ∧
    CheckScalarFactor 2 false ∧ CardElemH3 4 1 1 ∧
    NeedNoEvent ((2 : ℝ) ^ (-400 : ℤ)) [float64Zero, float64One] ∧
    DiscScalarNoEvent float64One := by
  refine ⟨?_, Or.inl ⟨?_, ?_⟩, ⟨fun h => by norm_num at h, fun _ => by norm_num [u], fun _ h => ?_⟩,
    ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · rintro ⟨_, hlt, _⟩
    have h1 : tiny1000 ≤ 1 := by
      unfold tiny1000
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ 0)
    simp only [float64Two, Float64Val.val, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt; linarith
  · exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-500 : ℤ) ≤ 0)).trans (by norm_num)
  · exact (by norm_num : |(2 : ℝ)| ≤ (2 : ℝ) ^ (1 : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 500))
  · rw [abs_one] at h
    have hlt1 : (2 : ℝ) ^ (-1022 : ℤ) < 1 := by
      simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (-1022 : ℤ) < 0)
    linarith
  · intro x hx _ hne; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · simp [float64Zero, Float64Val.val] at hne
    · simpa [float64One, Float64Val.val] using
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-400 : ℤ) ≤ 0)
  · exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-300 : ℤ) ≤ 0)).trans (by norm_num [float64One, Float64Val.val])
  · exact (by norm_num [float64One, Float64Val.val] : float64One.val ≤ (2 : ℝ) ^ (0 : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 200))

example : HoldElimSpec 2 1 1 1 :=
  ⟨{0}, fun p => if p = 0 then 1 else 0, fun p => if p = 0 then 1 else 0,
    fun p hp => by simp [show p ≠ 0 by intro h; subst h; exact hp (by simp)],
    fun p hp => by simp [show p ≠ 0 by intro h; subst h; exact hp (by simp)]⟩

example : SpanInRange [float64Zero, float64One] (.finite (1 / 2) isFloat64_half) 0 := by
  have h0 : decide (fle float64Zero (.finite (1 / 2) isFloat64_half)) = true :=
    decide_eq_true (Or.inl (by simp [flt, float64Zero]))
  have h1 : decide (fle float64One (.finite (1 / 2) isFloat64_half)) = false :=
    decide_eq_false (by simp [fle, flt, float64One]; norm_num)
  dsimp only [SpanInRange, spanOf]
  rw [List.filter_cons, List.filter_cons, List.filter_nil, h0, h1]
  simp

example : GeomCutOffSpec × InnerElimSpec 1 1 1 1 × CellGridBox := by
  refine ⟨⟨2, 4, 8, by norm_num, by norm_num, by norm_num⟩,
    ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => [], fun _ => [0],
      fun _ => Matrix.isHermitian_one, fun _ => ⟨le_rfl, by norm_num⟩, by norm_num,
      fun _ => List.Pairwise.nil, fun _ _ _ _ => rfl,
      fun p1 p2 h => absurd (Subsingleton.elim p1 p2) h, fun _ => List.nodup_singleton _⟩,
    ⟨float64One, 0, 1, 0, 0, float64Zero, float64One, float64Zero, float64One, trivial,
      ⟨?_, ?_⟩, by norm_num, by norm_num, ?_⟩⟩
  · simpa [float64One, Float64Val.val] using
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-100 : ℤ) ≤ 0)
  · simpa [float64One, Float64Val.val] using
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 100)
  · simp [float64Zero, float64One, Float64Val.val, Float64Val.IsFin]

end
end Rnd6a
end NSOrbit
