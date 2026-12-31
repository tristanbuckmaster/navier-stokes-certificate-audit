import Audit.weights.TailJoin
import Audit.weights.TailPointwise

/-!
# `weights/tail.py`: `tail_tests` as a whole (lines 341-458)

Page: `tail.md`, section `tail_tests`. `tail_tests M D` is the function on its data `D`: the loops over the two classes,
the mesh cells and the certificate cells, the test of the numbers `e`, the pointwise test with its five shares, the
table test, the second table, the counts of failures, the verdicts and the three constants. The lists come from
`certificate_cells`. `tail_tests.contract` is conclusions 1 to 4 of the page, for labels `(n, l)` and points.

Not here (page, "In Lean"): the bounds of the potentials (`Fields`), `Q ≤ Q_up` on a mesh cell (`Point.q`), conclusion
5 (the decimal texts), the axis, the tests of the inputs at lines 349-356. The class test at 377-380 is replaced by a
proof: `|n| ≥ L+1-v'` is shown here for every label of the class.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail
namespace tail_tests

/-! ### The data -/

/-- What `tail_tests` reads. `L` is the one level, `m` the symmetry, `tk`, `xk` the knots of the mesh, `box` the
certificate cells, `Up`, `Um` the four rows of a class on the two sides, `fn` the six numbers of the class functions for
the two levels, `tab v v' K` the row of `all_cells(v, v')` for `K`, `low` the second table: its last block and its rows. -/
structure Args where
  (L m nt nx nk : ℕ)
  (tk xk : ℕ → Float64Val)
  (c w0 L0 L0sq H cex Omega1 kappa : Float64Val)
  (Up Um : ℕ → Fin nt × Fin nx → Fin 4 → Float64Val)
  (fn : ℕ → ℕ → Fin nt × Fin nx → Fin 6 → Float64Val)
  (box : Fin nk → certificate_cells.Cell)
  (Q_up : Fin nx → Float64Val)
  (lam_sup Pn P0 g : Fin nt × Fin nx → Float64Val)
  (tab : ℕ → ℕ → Fin nk → Row)
  (low : Option (ℕ × (ℕ → Fin nk → Row)))
  (C : CGlobal)
  (ccell : Fin nt × Fin nx → CCell)

namespace Args

variable (M : ArithModel) (D : Args)

/-- The mesh cells. -/
abbrev Z : Type := Fin D.nt × Fin D.nx

/-- `enc.level(v)`: 0 up to `L`, then 1. -/
def level (v : ℕ) : ℕ := if D.L < v then 1 else 0

/-- What `coefficient_bounds(v, v')` reads at a mesh cell. -/
noncomputable def inp (v v' : ℕ) (z : D.Z) : Inp :=
  let f := D.fn (D.level v) (D.level v') z
  ⟨D.Up v z 0, D.Up v z 1, D.Up v z 2, D.Up v z 3, D.Um v' z 0, D.Um v' z 1, D.Um v' z 2, D.Um v' z 3,
    f 0, f 1, f 2, f 3, f 4, f 5, D.L0sq, D.tk z.1, D.tk (z.1 + 1), D.L0.val⟩

/-- The result of `certificate_cells` at a mesh cell. -/
noncomputable def cc (z : D.Z) : certificate_cells.Out :=
  certificate_cells M D.L0 (D.tk z.1) (D.tk (z.1 + 1)) (D.xk z.2) (D.xk (z.2 + 1)) (decide ((z.1 : ℕ) + 1 = D.nt))
    (sOf M (D.tk (z.1 + 1))) (sOf M (D.tk z.1)) D.H D.cex (List.ofFn D.box)

/-- The list of `K`: the mesh cells that meet it. -/
noncomputable def list (K : Fin D.nk) : List D.Z :=
  (Finset.univ.filter fun z => D.box K ∈ (D.cc M z).met).toList

/-- `k_min`, line 376. -/
def kMin (v v' : ℕ) : ℕ := if D.L < v ∧ D.L < v' then 0 else ((v : ℤ) - v').natAbs

/-- What the pointwise test reads besides. -/
noncomputable def pin (v v' : ℕ) (z : D.Z) : PIn :=
  ⟨D.Q_up z.2, D.lam_sup z, D.Pn z, D.P0 z, D.g z, D.H, D.L0, (D.cc M z).charges 0, (D.cc M z).charges 1,
    (D.cc M z).charges 2, (D.cc M z).ell_hi, (D.cc M z).ell_lo, D.Omega1, D.kappa, D.m * D.kMin v v', v⟩

/-- The coefficients of line 369. -/
noncomputable def co (v v' : ℕ) (z : D.Z) : Coeffs := coeffs M D.c D.w0 (D.inp v v' z)

end Args

/-! ### The function -/

/-- Line 392: `SHARES`, and only 0 if `k < 2`. -/
noncomputable def shares (M : ArithModel) (k : ℕ) : List Float64Val :=
  if k < 2 then [float64Zero]
  else [float64Zero, lit M (1 / 8), lit M (1 / 4), lit M (1 / 2), lit M (3 / 4)]

/-- `np.minimum`: "not a number" is handed on. -/
noncomputable def npMinimum (a b : Float64Val) : Float64Val :=
  if a = .nan ∨ b = .nan then .nan else if b.lt a then b else a

/-- Lines 391-402: the largest number over the shares. -/
noncomputable def best (M : ArithModel) (c w0 : Float64Val) (I : Inp) (P : PIn) : Float64Val :=
  (shares M P.k).foldl (fun b q => weights.functions.npMaximum b (cand M (exprs M c w0 I P q))) .negInf

/-- Line 404 on a tested mesh cell. -/
noncomputable def outcome (M : ArithModel) (c w0 : Float64Val) (I : Inp) (P : PIn) : Float64Val :=
  npMinimum (best M c w0 I P) (if float64Zero.le (coeffs M c w0 I).margin then lit M 9 else lit M (-1))

/-- Line 371: Python's `min` of 9 and the smallest number of an array, over all pairs of classes. The numbers are finite
(line 370), so the result is exact. -/
def smallest {ι : Type} (nine : Float64Val) (x : ι → Float64Val) : Prog Float64Val :=
  Prog.any fun m => (∀ i, m.val ≤ (x i).val) ∧ (m = nine ∨ ∃ i, m = x i)

/-- `_finite(gap)` for one cell. -/
def FinGaps (g : Gaps) : Prop := g.g0.IsFin ∧ g.g1.IsFin ∧ g.g2.IsFin ∧ g.g3.IsFin ∧ g.g4.IsFin

/-- `(gap < 0).any(0)` for one cell. -/
def Negative (g : Gaps) : Prop :=
  g.g0.lt float64Zero ∨ g.g1.lt float64Zero ∨ g.g2.lt float64Zero ∨ g.g3.lt float64Zero ∨ g.g4.lt float64Zero

/-- The number of the indices with `p`. -/
noncomputable def count {ι : Type} [Fintype ι] (p : ι → Prop) : ℕ := (Finset.univ.filter p).card

/-- The part of `summary` that the page speaks of. -/
structure Summary where
  thetahat_margin : Float64Val
  (pointwise_failures table_failures low_table_failures : ℕ)
  /-- `sup_epsilon`, `sup_grad_epsilon`, `kappa_bound` -/
  constants : Float64Val × Float64Val × Float64Val

/-- Line 445. -/
def Summary.pointwise_passed (o : Summary) : Prop := float64Zero.le o.thetahat_margin ∧ o.pointwise_failures = 0

/-- Line 444. -/
def Summary.passed (o : Summary) : Prop := float64Zero.le o.thetahat_margin ∧ o.pointwise_failures = 0 ∧
  o.table_failures = 0 ∧ o.low_table_failures = 0

/-- One table (lines 410-435): the gaps of all pairs of classes `v` with `look v` and of all cells; they must be
finite; then the number of the failures among the cells with `on v K`. -/
noncomputable def tableTest (M : ArithModel) (D : Args) (look : ℕ → Prop) (on : ℕ → Fin D.nk → Prop)
    (row : ℕ → ℕ → Fin D.nk → Row) : Prog ℕ := do
  let gap ← Prog.each fun p : Fin (D.L + 2) × Fin (D.L + 2) × Fin D.nk =>
    against M (D.list M p.2.2) (D.co M p.1 p.2.1) (row p.1 p.2.1 p.2.2)
  Prog.require (∀ p, look p.1 → FinGaps (gap p))
  pure (count fun p => look p.1 ∧ on p.1 p.2.2 ∧ Negative (gap p))

/-- Line 409: some cell has its zone above the level of `v`. -/
def active (D : Args) (v : ℕ) (K : Fin D.nk) : Prop := (D.level v : ℝ) < (D.box K).zone.val

/-- Lines 372-373: the mesh cell is under the pointwise test for `v`. -/
def tested (M : ArithModel) (D : Args) (v : ℕ) (z : D.Z) : Prop :=
  1 ≤ D.level v ∧ (D.cc M z).zone_min.val ≤ D.level v

/-- Lines 426-435: the second table, if there is one, for the classes up to its last block, with its row
`min(v', 46)`; every cell counts. -/
noncomputable def lowTest (M : ArithModel) (D : Args) : Prog ℕ :=
  match D.low with
  | none => pure 0
  | some p => tableTest M D (fun v => (∃ K, active D v K) ∧ v ≤ p.1) (fun _ _ => True) (fun _ v' => p.2 (min v' 46))

end tail_tests

open tail_tests in
/-- `tail_tests` (lines 341-458). -/
noncomputable def tail_tests (M : ArithModel) (D : Args) : Prog Summary := do
  Prog.require (∀ p : Fin (D.L + 2) × Fin (D.L + 2) × D.Z, (D.co M p.1 p.2.1 p.2.2).margin.IsFin)
  let e ← smallest (lit M 9) fun p : Fin (D.L + 2) × Fin (D.L + 2) × D.Z => (D.co M p.1 p.2.1 p.2.2).margin
  Prog.require (∀ p : Fin (D.L + 2) × Fin (D.L + 2) × D.Z, tested M D p.1 p.2.2 →
    (best M D.c D.w0 (D.inp p.1 p.2.1 p.2.2) (D.pin M p.1 p.2.1 p.2.2)).IsFin)
  let table ← tableTest M D (fun v => ∃ K, active D v K) (active D) D.tab
  let low ← lowTest M D
  let r ← constants M D.C D.ccell
  pure ⟨e, count fun p : Fin (D.L + 2) × Fin (D.L + 2) × D.Z => tested M D p.1 p.2.2 ∧
    (outcome M D.c D.w0 (D.inp p.1 p.2.1 p.2.2) (D.pin M p.1 p.2.1 p.2.2)).lt float64Zero, table, low, r⟩

namespace tail_tests

/-! ### What is assumed -/

/-- The mesh and the certificate cells: tests of `_check_potentials` and `certificate_cells`, and the range monitor. -/
structure MeshOk (M : ArithModel) (D : Args) : Prop where
  nt0 : 0 < D.nt
  nx0 : 0 < D.nx
  tfin : ∀ i ≤ D.nt, (D.tk i).IsFin
  xfin : ∀ j ≤ D.nx, (D.xk j).IsFin
  t0 : (D.tk 0).val = 0
  tn : (D.tk D.nt).val = 1
  x0 : (D.xk 0).val = 0
  xn : (D.xk D.nx).val = 1
  tinc : ∀ i < D.nt, (D.tk i).val < (D.tk (i + 1)).val
  xinc : ∀ j < D.nx, (D.xk j).val < (D.xk (j + 1)).val
  xfar : ∀ j ≤ D.nx, (D.xk j).val < 1 → 1 / 10 ^ 4 ≤ 1 - (D.xk j).val
  L0 : D.L0.IsFin ∧ 0 < D.L0.val
  H : D.H.IsFin ∧ 0 < D.H.val
  cex : D.cex.IsFin ∧ 0 < D.cex.val
  box_fin : ∀ K, (D.box K).r1.IsFin ∧ (D.box K).r2.IsFin ∧ (D.box K).z1.IsFin ∧ (D.box K).z2.IsFin ∧
    (D.box K).ell.IsFin ∧ ∀ q, ((D.box K).ch q).IsFin
  box_pos : ∀ K, 0 ≤ (D.box K).r1.val ∧ 0 ≤ (D.box K).z1.val ∧ 0 < (D.box K).ell.val ∧
    ∀ q, 0 ≤ ((D.box K).ch q).val
  box_le : ∀ K, (D.box K).r2.val ≤ D.H.val ∧ (D.box K).z2.val ≤ D.H.val
  zone : ∀ K, (D.box K).zone = float64One
  corners : ∀ z : D.Z, certificate_cells.CornersKept M D.L0 (D.tk z.1) (D.tk (z.1 + 1)) (D.xk z.2) (D.xk (z.2 + 1))
    (decide ((z.1 : ℕ) + 1 = D.nt))
  extremes : ∀ z : D.Z, certificate_cells.ExtremesKept M D.L0 D.H (sOf M (D.tk (z.1 + 1))) (sOf M (D.tk z.1))
    (D.cc M z).met
  inside_met : ∀ z : D.Z, (D.cc M z).outside = false → (D.cc M z).met ≠ []
  ell_fin : ∀ z : D.Z, (D.cc M z).ell_hi.IsFin ∧ (D.cc M z).ell_lo.IsFin
  ch_fin : ∀ (z : D.Z) q, ((D.cc M z).charges q).IsFin

/-- The numbers of the classes and of the potentials, the data limit of the third row, and the range monitor of the
pointwise test. -/
structure NumbersOk (M : ArithModel) (D : Args) : Prop where
  c : Good D.c
  w0 : Good D.w0
  ok : ∀ v ≤ D.L + 1, ∀ v' ≤ D.L + 1, ∀ z, Ok M D.c D.w0 (D.inp v v' z)
  kappa : D.kappa.IsFin ∧ Real.sqrt (7 / 2) ≤ D.kappa.val
  Omega1 : Good D.Omega1
  Q_up : ∀ j, Good (D.Q_up j)
  pot : ∀ z, Good (D.lam_sup z) ∧ Good (D.Pn z) ∧ Good (D.P0 z) ∧ Good (D.g z)
  limit : ∀ v v' K, (D.tab v v' K).T2.val ≤ 80000
  limit_low : ∀ p ∈ D.low, ∀ v' K, (p.2 v' K).T2.val ≤ 80000
  quiet : ∀ v' ≤ D.L + 1, ∀ z, ∀ q ∈ shares M (D.pin M (D.L + 1) v' z).k,
    let e := exprs M D.c D.w0 (D.inp (D.L + 1) v' z) (D.pin M (D.L + 1) v' z) q
    e.A_pt.Kept M ∧ e.A_share.Kept M ∧ e.B_share.Kept M ∧ e.low.Kept M ∧ e.cross.Kept M ∧ e.quot.Kept M ∧
      (e.A_share.ev M).IsFin ∧ (e.B_share.ev M).IsFin ∧ (e.cross.ev M).IsFin ∧ (e.quot.ev M).IsFin

/-- The point with distance `R` to the origin and cosine `x` lies in the box of `K`. -/
def InBox (K : certificate_cells.Cell) (R x : ℝ) : Prop :=
  K.r1.val ≤ R * Real.sqrt (1 - x ^ 2) ∧ R * Real.sqrt (1 - x ^ 2) ≤ K.r2.val ∧ K.z1.val ≤ R * x ∧ R * x ≤ K.z2.val

/-- The point lies in the mesh cell `z`. -/
def InMesh (D : Args) (z : D.Z) (R x : ℝ) : Prop :=
  InCell D.L0.val (D.tk z.1).val (D.tk (z.1 + 1)).val (D.xk z.2).val (D.xk (z.2 + 1)).val
    ((D.tk (z.1 + 1)).val = 1) R x

/-! ### Small facts of the loops -/

private lemma count_zero {ι : Type} [Fintype ι] {p : ι → Prop} (h : count p = 0) (i : ι) : ¬ p i := by
  intro hp
  have := Finset.card_eq_zero.1 h
  have m : i ∈ Finset.univ.filter p := Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩
  rw [this] at m
  exact absurd m (Finset.notMem_empty i)

private lemma not_lt_zero {x : Float64Val} (f : x.IsFin) (h : ¬ x.lt float64Zero) : 0 ≤ x.val := by
  cases x with
  | finite y hy =>
    by_contra c
    rw [not_le] at c
    exact h c
  | posInf => exact f.elim
  | negInf => exact f.elim
  | nan => exact f.elim

private lemma le_zero_fin {x : Float64Val} (f : x.IsFin) (h : float64Zero.le x) : 0 ≤ x.val := by
  cases x with
  | finite y hy => exact h
  | posInf => exact f.elim
  | negInf => exact f.elim
  | nan => exact f.elim

private lemma fold_cases (f : Float64Val → Float64Val) (l : List Float64Val) (a : Float64Val) :
    l.foldl (fun b q => weights.functions.npMaximum b (f q)) a = .nan ∨
      l.foldl (fun b q => weights.functions.npMaximum b (f q)) a = a ∨
      ∃ q ∈ l, l.foldl (fun b q => weights.functions.npMaximum b (f q)) a = f q := by
  induction l generalizing a with
  | nil => exact Or.inr (Or.inl rfl)
  | cons q l ih =>
    rw [List.foldl_cons]
    rcases ih (weights.functions.npMaximum a (f q)) with h | h | ⟨r, hr, h⟩
    · exact Or.inl h
    · rw [h]
      unfold weights.functions.npMaximum
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨q, List.mem_cons_self, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩)

private lemma share_val (M : ArithModel) {k : ℕ} {q : Float64Val} (h : q ∈ shares M k) :
    q.IsFin ∧ q.val ∈ ({0, 1 / 8, 1 / 4, 1 / 2, 3 / 4} : Set ℝ) ∧ (k < 2 → q.val = 0) := by
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, val_float64Zero⟩
  have dy : ∀ (a : ℤ) (e : ℤ), |a| ≤ 3 → -10 ≤ e → e ≤ 0 → IsFloat64 ((a : ℝ) * 2 ^ e) := by
    intro a e ha he he0
    refine ⟨⟨a, e, le_trans ha (by norm_num), by omega, rfl⟩, ?_⟩
    rw [abs_mul, abs_of_pos (zpow_pos two_pos e : (0 : ℝ) < 2 ^ e)]
    have h1 : |(a : ℝ)| ≤ 3 := by exact_mod_cast ha
    have h2 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two he0
    refine le_trans (mul_le_mul h1 h2 (zpow_nonneg zero_le_two _) (by norm_num)) ?_
    exact le_trans (by norm_num) ten_pow_100_le_omegaMax
  have l8 := PW.lit_exact M (x := 1 / 8) (by have := dy 1 (-3) (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
  have l4 := PW.lit_exact M (x := 1 / 4) (by have := dy 1 (-2) (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
  have l2 := PW.lit_exact M PW.half_float
  have l3 := PW.lit_exact M (x := 3 / 4) (by have := dy 3 (-2) (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
  unfold shares at h
  split_ifs at h with hk
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨z.1, by rw [z.2]; simp, fun _ => z.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨z.1, by rw [z.2]; simp, fun _ => z.2⟩
    · exact ⟨l8.1, by rw [l8.2]; simp, fun f => absurd f hk⟩
    · exact ⟨l4.1, by rw [l4.2]; simp, fun f => absurd f hk⟩
    · exact ⟨l2.1, by rw [l2.2]; simp, fun f => absurd f hk⟩
    · exact ⟨l3.1, by rw [l3.2]; simp, fun f => absurd f hk⟩

/-- An outcome that is not below 0 comes from a share that passes, and from `e ≥ 0`. -/
private lemma passed_of_outcome (M : ArithModel) {c w0 : Float64Val} {I : Inp} {P : PIn}
    (e0 : 0 ≤ (coeffs M c w0 I).margin.val) (ef : (coeffs M c w0 I).margin.IsFin)
    (bf : (best M c w0 I P).IsFin) (h : ¬ (outcome M c w0 I P).lt float64Zero)
    (quiet : ∀ q ∈ shares M P.k, let e := exprs M c w0 I P q
      e.A_pt.Kept M ∧ e.A_share.Kept M ∧ e.B_share.Kept M ∧ e.low.Kept M ∧ e.cross.Kept M ∧ e.quot.Kept M ∧
        (e.A_share.ev M).IsFin ∧ (e.B_share.ev M).IsFin ∧ (e.cross.ev M).IsFin ∧ (e.quot.ev M).IsFin) :
    PointPassed M c w0 I P := by
  have le0 : float64Zero.le (coeffs M c w0 I).margin := by
    revert ef e0
    cases (coeffs M c w0 I).margin with
    | finite y hy => intro a _; exact a
    | posInf => intro _ f; exact f.elim
    | negInf => intro _ f; exact f.elim
    | nan => intro _ f; exact f.elim
  have n9 := PW.lit_exact M PW.nine_float
  have nn : best M c w0 I P ≠ .nan := fun e => by rw [e] at bf; exact bf
  have n9n : lit M 9 ≠ .nan := fun e => by have := n9.1; rw [e] at this; exact this
  have b0 : 0 ≤ (best M c w0 I P).val := by
    refine not_lt_zero bf fun lt => h ?_
    unfold outcome npMinimum
    rw [if_pos le0, if_neg (by tauto)]
    split_ifs with g
    · exfalso
      obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin bf
      obtain ⟨n, hn, en⟩ := exists_finite_of_isFin n9.1
      have v := n9.2
      rw [eb] at lt g
      rw [en] at g v
      have g' : n < b := g
      have lt' : b < 0 := lt
      have v' : n = 9 := v
      linarith
    · exact lt
  rcases fold_cases (fun q => cand M (exprs M c w0 I P q)) (shares M P.k) .negInf with e | e | ⟨q, hq, e⟩
  · exact absurd e nn
  · have : (best M c w0 I P) = .negInf := e
    rw [this] at bf
    exact bf.elim
  · have e' : best M c w0 I P = cand M (exprs M c w0 I P q) := e
    obtain ⟨k1, k2, k3, k4, k5, k6, f1, f2, f3, f4⟩ := quiet q hq
    obtain ⟨s1, s2, s3⟩ := share_val M hq
    exact ⟨e0, q, s1, s2, s3, k1, k2, k3, k4, k5, k6, f1, f2, f3, e' ▸ bf, e' ▸ b0, f4⟩

private lemma count_of_within {X v : ℝ} (h : Within 1 X v) (X0 : 0 ≤ X) : HasCount 1 X v := by
  obtain ⟨a, b⟩ := h
  have q0 : (0 : ℝ) < (1 - u) ^ 1 := q_pos 1
  rcases X0.eq_or_lt with e | e
  · subst e
    refine ⟨1, q_le_one 1, (one_le_inv₀ q0).2 (q_le_one 1), ?_⟩
    rw [mul_zero] at a
    rw [zero_mul]
    nlinarith
  · refine ⟨v / X, ?_, ?_, by field_simp⟩
    · rwa [le_div_iff₀ e]
    · rw [div_le_iff₀ e, inv_mul_eq_div, le_div_iff₀ q0]
      exact b

/-! ### The mesh cells -/

section Mesh

variable {M : ArithModel} {D : Args}

private lemma mono_knots {a : ℕ → ℝ} {n : ℕ} (inc : ∀ i < n, a i < a (i + 1)) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    a i ≤ a j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (inc j (by omega)).le

private lemma t_facts (h : MeshOk M D) (z : D.Z) : 0 ≤ (D.tk z.1).val ∧ (D.tk z.1).val < 1 ∧
    0 ≤ (D.tk (z.1 + 1)).val ∧ (D.tk (z.1 + 1)).val ≤ 1 ∧ ((z.1 : ℕ) + 1 = D.nt ↔ (D.tk (z.1 + 1)).val = 1) := by
  have i := z.1.2
  have a := mono_knots (a := fun i => (D.tk i).val) h.tinc (Nat.zero_le z.1) i.le
  have b := mono_knots (a := fun i => (D.tk i).val) h.tinc (show (z.1 : ℕ) + 1 ≤ D.nt from i) le_rfl
  have c := h.tinc z.1 i
  simp only [h.t0, h.tn] at a b
  refine ⟨a, by linarith, by linarith, b, fun e => by rw [e]; exact h.tn, fun e => ?_⟩
  by_contra ne
  have i2 : (z.1 : ℕ) + 1 < D.nt := by omega
  have c2 := h.tinc _ i2
  have b2 := mono_knots (a := fun i => (D.tk i).val) h.tinc (show (z.1 : ℕ) + 1 + 1 ≤ D.nt from i2) le_rfl
  simp only [h.tn] at b2
  linarith

private lemma x_facts (h : MeshOk M D) (z : D.Z) : 0 ≤ (D.xk z.2).val ∧ (D.xk (z.2 + 1)).val ≤ 1 := by
  have i := z.2.2
  have a := mono_knots (a := fun i => (D.xk i).val) h.xinc (Nat.zero_le z.2) i.le
  have b := mono_knots (a := fun i => (D.xk i).val) h.xinc (show (z.2 : ℕ) + 1 ≤ D.nx from i) le_rfl
  simp only [h.x0, h.xn] at a b
  exact ⟨a, b⟩

/-- `certificate_cells.contract` at every mesh cell. -/
private lemma cells_contract (h : MeshOk M D) (z : D.Z) :
    (∀ R x : ℝ, InMesh D z R x →
      ((D.H.val ≤ R * Real.sqrt (1 - x ^ 2) ∨ D.H.val ≤ R * x) → (D.cc M z).outside = true) ∧
      ∀ K, InBox (D.box K) R x → D.box K ∈ (D.cc M z).met ∧
        (D.cc M z).ell_lo.val ≤ (D.box K).ell.val * (D.L0.val / (R + D.L0.val)) ∧
        (D.box K).ell.val * (D.L0.val / (R + D.L0.val)) ≤ (D.cc M z).ell_hi.val) ∧
    (∀ K ∈ (D.cc M z).met, ∀ q, (1 + 90000 * u) * (K.ch q).val ≤ ((D.cc M z).charges q).val) ∧
    ((D.cc M z).outside = true → (D.cc M z).ell_lo.val ≤ D.cex.val ∧ D.cex.val ≤ (D.cc M z).ell_hi.val) ∧
    0 < (D.cc M z).ell_lo.val ∧ 0 < (D.cc M z).ell_hi.val ∧ (D.cc M z).zone_min = float64One ∧
    ∀ q, 0 ≤ ((D.cc M z).charges q).val := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := t_facts h z
  obtain ⟨x1, x2⟩ := x_facts h z
  have i := z.1.2
  have j := z.2.2
  have fi := h.tfin z.1 i.le
  have fi' := h.tfin (z.1 + 1) i
  have mem : ∀ K ∈ List.ofFn D.box, ∃ k, D.box k = K := fun K hK => (List.mem_ofFn' D.box K).1 hK
  have s1 := sOf_facts M fi t1 t2.le
  have s2 := sOf_facts M fi' t3 t4
  have C := certificate_cells.contract M (L0 := D.L0) (bi := D.tk z.1) (bnext := D.tk (z.1 + 1)) (xj := D.xk z.2)
    (xnext := D.xk (z.2 + 1)) (sLo := sOf M (D.tk (z.1 + 1))) (sUp := sOf M (D.tk z.1)) (H := D.H) (cex := D.cex)
    (top := decide ((z.1 : ℕ) + 1 = D.nt)) (cells := List.ofFn D.box) h.L0.1 fi fi' (h.xfin _ j.le) (h.xfin _ j) h.H.1
    h.L0.2 (fun K hK => by obtain ⟨k, rfl⟩ := mem K hK; exact h.box_fin k)
    (fun K hK => by obtain ⟨k, rfl⟩ := mem K hK; exact (h.box_pos k).2.2.1)
    (fun K hK => by obtain ⟨k, rfl⟩ := mem K hK; exact (h.box_pos k).2.2.2)
    (fun K hK => by obtain ⟨k, rfl⟩ := mem K hK; exact h.box_le k) h.H.2
    (fun K hK => by obtain ⟨k, rfl⟩ := mem K hK; exact h.zone k) t1 (h.tinc _ i) t4
    (by rw [decide_eq_true_iff]; exact t5) x1 (h.xinc _ j) x2
    (fun _ => h.xfar _ j.le (lt_of_lt_of_le (h.xinc _ j) x2)) (h.xfar _ j) s2.1 s1.1
    (count_of_within s2.2.1 (by linarith)) (count_of_within s1.2.1 (by linarith)) h.cex.1 h.cex.2 (h.corners z)
    (h.extremes z) (h.inside_met z) (h.ell_fin z).1 (h.ell_fin z).2
  obtain ⟨c1, -, c3, c4, c5, c6, c7, c8⟩ := C
  refine ⟨fun R x p => ?_, c3, c5, c6, c7, c8, fun q => ?_⟩
  · have a := c1 R x p.1 (fun e => p.2.1 fun f => by
      rw [decide_eq_false_iff_not] at e
      exact e (t5.2 f)) p.2.2.1 p.2.2.2
    exact ⟨a.2.1, fun K b => a.2.2 _ ((List.mem_ofFn' D.box _).2 ⟨K, rfl⟩) b.1 b.2.1 b.2.2.1 b.2.2.2⟩
  · by_cases e : (D.cc M z).met = []
    · exact ((c4 e).2.2.2 q).ge
    · obtain ⟨K, hK⟩ := List.exists_mem_of_ne_nil _ e
      have hK' : K ∈ List.ofFn D.box := (List.mem_filter.1 hK).1
      obtain ⟨k, rfl⟩ := mem K hK'
      refine le_trans (mul_nonneg ?_ ((h.box_pos k).2.2.2 q)) (c3 _ hK q)
      have := u_nonneg
      linarith

/-- Every point lies in a mesh cell. -/
private lemma cover (h : MeshOk M D) {R x : ℝ} (R0 : 0 ≤ R) (x0 : 0 ≤ x) (x1 : x ≤ 1) : ∃ z : D.Z, InMesh D z R x := by
  obtain ⟨i, hi, j, hj, c⟩ := mesh_cover (fun i => (D.tk i).val) (fun j => (D.xk j).val) D.nt D.nx h.nt0 h.nx0 h.t0 h.tn
    (fun i hi => (t_facts h (⟨i, hi⟩, ⟨0, h.nx0⟩)).2.1) h.x0 h.xn h.L0.2 R0 x0 x1
  exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), c⟩

end Mesh

/-! ### One table -/

private lemma table_points {M : ArithModel} {D : Args} (hm : MeshOk M D) (hn : NumbersOk M D) {look : ℕ → Prop}
    {on : ℕ → Fin D.nk → Prop} {row : ℕ → ℕ → Fin D.nk → Row} {n : ℕ} (run : n ∈ tableTest M D look on row)
    (n0 : n = 0) (e0 : ∀ v ≤ D.L + 1, ∀ v' ≤ D.L + 1, ∀ z, 0 ≤ (D.co M v v' z).margin.val)
    {v v' : ℕ} (hv : v ≤ D.L + 1) (hv' : v' ≤ D.L + 1) (K : Fin D.nk) (lk : look v) (ho : on v K)
    (limit : (row v v' K).T2.val ≤ 80000) {R x : ℝ} (b : InBox (D.box K) R x) {z : D.Z} (hz : InMesh D z R x) :
    TableBounds D.c D.w0 (D.inp v v' z) (row v v' K) := by
  unfold tableTest at run
  obtain ⟨gap, hgap, run⟩ := Prog.mem_bind.1 run
  obtain ⟨_, fin, run⟩ := Prog.mem_bind.1 run
  have en := Prog.mem_pure.1 run
  rw [n0] at en
  set p : Fin (D.L + 2) × Fin (D.L + 2) × Fin D.nk := (⟨v, by omega⟩, ⟨v', by omega⟩, K) with hp
  have ng := count_zero en.symm p
  have fg : FinGaps (gap p) := (Prog.mem_require.1 fin) p lk
  have hg : gap p ∈ against M (D.list M K) (D.co M v v') (row v v' K) := hgap p
  have good : Passed (gap p) := by
    have nn : ¬ Negative (gap p) := fun f => ng ⟨lk, ho, f⟩
    unfold Negative at nn
    simp only [not_or] at nn
    exact ⟨⟨fg.1, not_lt_zero fg.1 nn.1⟩, ⟨fg.2.1, not_lt_zero fg.2.1 nn.2.1⟩,
      ⟨fg.2.2.1, not_lt_zero fg.2.2.1 nn.2.2.1⟩, ⟨fg.2.2.2.1, not_lt_zero fg.2.2.2.1 nn.2.2.2.1⟩,
      ⟨fg.2.2.2.2, not_lt_zero fg.2.2.2.2 nn.2.2.2.2⟩⟩
  refine table.contract M D.c D.w0 hn.c hn.w0 (D.list M K) (D.inp v v') (row v v' K)
    (fun z _ => hn.ok v hv v' hv' z) (fun z _ => e0 v hv v' hv' z) limit (gap p) hg good z ?_
  exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ z, (((cells_contract hm z).1 R x hz).2 K b).1⟩)

/-! ### The contract -/

/-- Conclusion 4 of the page: the three constants, at every mesh cell and every `s` of it (`constants.contract`). -/
def ConstBounds (M : ArithModel) (C : CGlobal) {Z : Type} (cells : Z → CCell)
    (r : Float64Val × Float64Val × Float64Val) : Prop :=
  ∀ (z : Z) (s : ℝ), 0 ≤ s → s ≤ 1 - (cells z).t_lo.val →
    (∀ ε : Bool → ℝ,
      (∀ j, 0 ≤ ε j ∧ ε j ≤ (weights.functions.real_upper M ((cells z).eps j)).val * ((cells z).sup j).val) →
      s * ε true + s * ε false ≤ r.1.val) ∧
    (∀ gε : Bool → ℝ,
      (∀ j, 0 ≤ gε j ∧ gε j ≤ s ^ 2 * (((cells z).G j).val * ((cells z).sup j).val) / C.L0.val) →
      gε true + gε false ≤ r.2.1.val) ∧
    (∀ Ω : ℝ, C.Omega1.val ≤ Ω → ∀ μ : Bool → ℝ,
      (∀ j, 0 ≤ μ j ∧ μ j ≤ (weights.functions.real_upper M ((cells z).mu j)).val * ((cells z).msup j).val) →
      (s ^ 2 * μ true + s ^ 2 * μ false) / (C.two.val * Ω) ≤ r.2.2.val)

/-- What `constants.contract` assumes: finite numbers `≥ 0`, and the range monitor, also for the products that raise
the three maxima. -/
structure ConstOk (M : ArithModel) (D : Args) (r : Float64Val × Float64Val × Float64Val) : Prop where
  cells : ∀ z, CellOk M D.C (D.ccell z)
  L0 : D.C.L0.IsFin ∧ 0 < D.C.L0.val
  two : D.C.two.IsFin ∧ 0 < D.C.two.val
  Omega1 : D.C.Omega1.IsFin ∧ 0 < D.C.Omega1.val
  den : (M.mul_rn D.C.two D.C.Omega1).IsFin
  fin : r.1.IsFin ∧ r.2.1.IsFin ∧ r.2.2.IsFin
  kept : ∀ a : Float64Val, (r.1 = M.mul_rn a (NSOrbit.Rnd5a.margin M) ∨ r.2.1 = M.mul_rn a (NSOrbit.Rnd5a.margin M) ∨
    r.2.2 = M.mul_rn a (NSOrbit.Rnd5a.margin M)) → (FE.mul (.f a) (.f (NSOrbit.Rnd5a.margin M))).Kept M

/-- **Conclusion 3 of the page**: `e ≥ 0` for all classes; for every class `v'` of `|l - n|` and every mesh cell `z`
one `σ ≥ 0` for all labels `(n, l)` with `|l| ≥ L+1` of this class, all points of `z` off the axis, all certificate cells
there, and the points with `r ≥ H` or `z ≥ H`. `m |n|` is the azimuthal number of the label. -/
def Pointwise (M : ArithModel) (D : Args) : Prop :=
  (∀ v ≤ D.L + 1, ∀ v' ≤ D.L + 1, ∀ z, ∀ th S Thp Thm : ℝ, RelE (D.inp v v' z) th S Thp Thm →
    0 ≤ 1 - Thp - Thm - th) ∧
  ∀ v' ≤ D.L + 1, ∀ z : D.Z, ∃ σ : ℝ, 0 ≤ σ ∧ ∀ n l : ℤ, D.L + 1 ≤ l.natAbs →
    min (l - n).natAbs (D.L + 1) = v' → ∀ R x : ℝ,
    Point (D.inp (D.L + 1) v' z) (D.pin M (D.L + 1) v' z) (D.xk z.2).val (D.xk (z.2 + 1)).val R x →
    ∀ lam gp g0, Fields (D.inp (D.L + 1) v' z) (D.pin M (D.L + 1) v' z) (R / (R + D.L0.val)) lam gp g0 →
    (∀ K, InBox (D.box K) R x → Ineq D.c D.w0 (D.inp (D.L + 1) v' z) σ (R / (R + D.L0.val)) (Real.sqrt (1 - x ^ 2))
      lam gp g0 (D.box K).ell.val ((D.box K).ch 1).val ((D.box K).ch 2).val ((D.box K).ch 0).val (D.m * n.natAbs)) ∧
    ((D.H.val ≤ R * Real.sqrt (1 - x ^ 2) ∨ D.H.val ≤ R * x) →
      Ineq D.c D.w0 (D.inp (D.L + 1) v' z) σ (R / (R + D.L0.val)) (Real.sqrt (1 - x ^ 2)) lam gp g0
        (D.cex.val / (D.L0.val / (R + D.L0.val))) 0 0 0 (D.m * n.natAbs))

/-- **Conclusion 1**: for `|l| ≤ L` and every `n`, at every point of every certificate cell `K`: some mesh cell holds
the point, and with the numbers of each such mesh cell the five inequalities hold for the row of `(|l|, |l - n|)`; the
row of `|l - n| > L+1` is that of `L+1` (`all_cells`). -/
def Table (D : Args) : Prop :=
  ∀ n l : ℤ, l.natAbs ≤ D.L → ∀ (K : Fin D.nk) (R x : ℝ), 0 ≤ R → 0 ≤ x → x ≤ 1 → InBox (D.box K) R x →
    (∃ z, InMesh D z R x) ∧ ∀ z, InMesh D z R x →
      TableBounds D.c D.w0 (D.inp l.natAbs (min (l - n).natAbs (D.L + 1)) z)
        (D.tab l.natAbs (min (l - n).natAbs (D.L + 1)) K)

/-- **Conclusion 2**: the same for the second table with the row `min(|l - n|, 46)`, for `|l|` up to its last block, if
`|l - n| ≤ L+1` or `L ≥ 45`. -/
def LowTable (D : Args) : Prop :=
  ∀ p ∈ D.low, ∀ n l : ℤ, l.natAbs ≤ D.L → l.natAbs ≤ p.1 → ((l - n).natAbs ≤ D.L + 1 ∨ 45 ≤ D.L) →
    ∀ (K : Fin D.nk) (R x : ℝ), InBox (D.box K) R x → ∀ z, InMesh D z R x →
      TableBounds D.c D.w0 (D.inp l.natAbs (min (l - n).natAbs (D.L + 1)) z) (p.2 (min (l - n).natAbs 46) K)

/-- **`tail_tests`** (page, conclusions 1 to 4). If `pointwise["passed"]` is true, conclusion 3 holds. If
`summary["passed"]` is true, conclusions 1, 2 and 3 hold. The constants are bounds in any case. -/
theorem contract (M : ArithModel) (D : Args) (hm : MeshOk M D) (hn : NumbersOk M D) {out : Summary}
    (run : out ∈ tail_tests M D) :
    (out.pointwise_passed → Pointwise M D) ∧
    (out.passed → Pointwise M D ∧ Table D ∧ LowTable D) ∧
    (ConstOk M D out.constants → ConstBounds M D.C D.ccell out.constants) := by
  unfold tail_tests at run
  obtain ⟨_, efin, run⟩ := Prog.mem_bind.1 run
  obtain ⟨e, he, run⟩ := Prog.mem_bind.1 run
  obtain ⟨_, bfin, run⟩ := Prog.mem_bind.1 run
  obtain ⟨table, htable, run⟩ := Prog.mem_bind.1 run
  obtain ⟨low, hlow, run⟩ := Prog.mem_bind.1 run
  obtain ⟨r, hr, run⟩ := Prog.mem_bind.1 run
  have eo := Prog.mem_pure.1 run
  subst eo
  have efin := Prog.mem_require.1 efin
  have bfin := Prog.mem_require.1 bfin
  obtain ⟨least, value⟩ := Prog.mem_any.1 he
  have ef : e.IsFin := by
    rcases value with rfl | ⟨i, rfl⟩
    · exact (PW.lit_exact M PW.nine_float).1
    · exact efin i
  have margins : float64Zero.le e → ∀ v ≤ D.L + 1, ∀ v' ≤ D.L + 1, ∀ z, 0 ≤ (D.co M v v' z).margin.val :=
    fun h v hv v' hv' z => (le_zero_fin ef h).trans (least (⟨v, by omega⟩, ⟨v', by omega⟩, z))
  have point : (⟨e, count fun p : Fin (D.L + 2) × Fin (D.L + 2) × D.Z => tested M D p.1 p.2.2 ∧
      (outcome M D.c D.w0 (D.inp p.1 p.2.1 p.2.2) (D.pin M p.1 p.2.1 p.2.2)).lt float64Zero, table, low, r⟩ :
      Summary).pointwise_passed → Pointwise M D := by
    rintro ⟨h1, h2⟩
    have mg := margins h1
    refine ⟨fun v hv v' hv' z th S Thp Thm rel => ?_, fun v' hv' z => ?_⟩
    · have O := hn.ok v hv v' hv' z
      have C := CertificateCells.coefficient_bounds.contract M (L0 := (D.inp v v' z).L0) O.ht O.htu O.hL O.hq O.hU
        O.hM O.hfun hn.c hn.w0 O.rows0 O.quiet
      exact (mg v hv v' hv' z).trans (C.2.1 O.fmargin (mg v hv v' hv' z) th S Thp Thm rel.1 rel.2.1 rel.2.2.1
        rel.2.2.2.1 rel.2.2.2.2)
    · obtain ⟨c1, c3, c5, c6, c7, c8, c9⟩ := cells_contract hm z
      obtain ⟨t1, t2, t3, t4, t5⟩ := t_facts hm z
      set p : Fin (D.L + 2) × Fin (D.L + 2) × D.Z := (⟨D.L + 1, by omega⟩, ⟨v', by omega⟩, z) with hp
      have lv : D.level (D.L + 1) = 1 := if_pos (Nat.lt_succ_self _)
      have ht : tested M D (D.L + 1) z := by
        refine ⟨lv.ge, ?_⟩
        rw [c8, lv, val_float64One, Nat.cast_one]
      have O := hn.ok (D.L + 1) le_rfl v' hv' z
      have passes : PointPassed M D.c D.w0 (D.inp (D.L + 1) v' z) (D.pin M (D.L + 1) v' z) :=
        passed_of_outcome M (mg _ le_rfl v' hv' z) O.fmargin (bfin p ht) (fun f => count_zero h2 p ⟨ht, f⟩)
          (hn.quiet v' hv' z)
      obtain ⟨q1, q2, q3, q4⟩ := hn.pot z
      have data : PData (D.inp (D.L + 1) v' z) (D.pin M (D.L + 1) v' z) :=
        { kappa := hn.kappa, Q_up := hn.Q_up z.2, lam := q1, Pn := q2, P0 := q3, g := q4, H := ⟨hm.H.1, hm.H.2.le⟩,
          Lf := ⟨hm.L0.1, rfl⟩, ch := ⟨⟨hm.ch_fin z 0, c9 0⟩, ⟨hm.ch_fin z 1, c9 1⟩, ⟨hm.ch_fin z 2, c9 2⟩⟩,
          ell := ⟨⟨(hm.ell_fin z).1, c7.le⟩, (hm.ell_fin z).2, c6⟩, Omega1 := hn.Omega1,
          mesh := ⟨(hm.tinc _ z.1.2).le, t2⟩ }
      obtain ⟨σ, σ0, bound⟩ := pointwise.contract M D.c D.w0 hn.c hn.w0 _ _ O data passes
      refine ⟨σ, σ0, fun n l hl hv R x pt lam gp g0 f => ?_⟩
      have hk : (D.pin M (D.L + 1) v' z).k ≤ D.m * n.natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        unfold Args.kMin
        split_ifs with c
        · exact Nat.zero_le _
        · omega
      have pm : InMesh D z R x := pt.cell
      refine ⟨fun K hK => ?_, fun out => ?_⟩
      · exact pointwise_at_points_at D.c D.w0 _ _ bound hm.L0.2 t1 t2 t3 t4 _ _ (List.ofFn D.box) (D.cc M z)
          (fun K hK q => by obtain ⟨k, rfl⟩ := (List.mem_ofFn' D.box K).1 hK; exact (hm.box_pos k).2.2.2 q)
          (fun K hK => by
            obtain ⟨k, rfl⟩ := (List.mem_ofFn' D.box K).1 hK
            exact ⟨(hm.box_pos k).1, (hm.box_pos k).2.1, (hm.box_le k).1, (hm.box_le k).2⟩) hm.H.2
          (fun R x p K hK b1 b2 b3 b4 => by
            obtain ⟨k, rfl⟩ := (List.mem_ofFn' D.box K).1 hK
            exact (c1 R x p.cell).2 k ⟨b1, b2, b3, b4⟩) c3
          (fun K hK => by obtain ⟨k, rfl⟩ := (List.mem_ofFn' D.box K).1 hK; exact (hm.box_pos k).2.2.1)
          rfl rfl rfl rfl rfl R x pt (D.box K) ((List.mem_ofFn' D.box _).2 ⟨K, rfl⟩) hK.1 hK.2.1 hK.2.2.1 hK.2.2.2 _ hk
          lam gp g0 f
      · have o := c5 ((c1 R x pm).1 out)
        exact pointwise_outside_at D.c D.w0 _ _ bound hm.L0.2 t1 t2 t3 t4 _ _ D.cex.val hm.cex.2 o.1 o.2
          ⟨c9 0, c9 1, c9 2⟩ R x pt _ hk lam gp g0 f
  have look : ∀ {v : ℕ} (K : Fin D.nk), v ≤ D.L → active D v K := by
    intro v K hv
    unfold active
    rw [hm.zone, val_float64One, show D.level v = 0 from if_neg (by omega)]
    norm_num
  refine ⟨point, fun ⟨h1, h2, h3, h4⟩ => ⟨point ⟨h1, h2⟩, ?_, ?_⟩, fun ok z s s0 s1 => ?_⟩
  · intro n l hl K R x R0 x0 x1 b
    exact ⟨cover hm R0 x0 x1, fun z hz => table_points hm hn htable h3 (margins h1) (by omega) (min_le_right _ _) K
      ⟨K, look K hl⟩ (look K hl) (hn.limit _ _ _) b hz⟩
  · intro p hp n l hl htop hd K R x b z hz
    have lim := hn.limit_low p hp
    rw [Option.mem_def] at hp
    unfold lowTest at hlow
    rw [hp] at hlow
    have e : min (l - n).natAbs 46 = min (min (l - n).natAbs (D.L + 1)) 46 := by omega
    rw [e]
    exact table_points hm hn (row := fun _ v' => p.2 (min v' 46)) hlow h4 (margins h1) (by omega) (min_le_right _ _) K
      ⟨⟨K, look K hl⟩, htop⟩ trivial (lim _ _) b hz
  · have C := constants.contract M D.C D.ccell ok.cells ok.L0 ok.two ok.Omega1 ok.den r hr z s s0 s1
    exact ⟨C.1 ok.fin.1 fun a ha => ok.kept a (Or.inl ha), C.2.1 ok.fin.2.1 fun a ha => ok.kept a (Or.inr (Or.inl ha)),
      C.2.2 ok.fin.2.2 fun a ha => ok.kept a (Or.inr (Or.inr ha))⟩

end tail_tests

end weights.tail

#print axioms weights.tail.tail_tests.contract
