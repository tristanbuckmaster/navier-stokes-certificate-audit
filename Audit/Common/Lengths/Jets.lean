import Audit.Common.Lengths.Rules
import Audit.Common.Lengths.BasisTables
import Audit.Common.Lengths.Nodes

/-!
# The jets of one scalar

Page: `Common/Lengths.md`, sections 3 and 4. A jet is formed from the coefficients by `band_apply` in `x` and then in
`t` (`orbit/defect_program.py:388, 391`), on tables made by `CellGrid.table`. Its size is not assumed: it comes from the
coefficients and from `basis_tables`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common Polynomial Set Finset
open orbit.cell_grid bounds.arb_tables arith.kernels.balls orbit.tables Common.Lengths.Basis

namespace Common.Lengths

variable (M : ArithModel)

/-! ### The tables -/

/-- A table in `x` as the program makes it: the narrow balls of the exact numbers of a basis on a cell, then
`CellGrid.table`, whose `eta` is finite. -/
def XTable {nf N : ℕ} (B : BandTable 4 nf N) : Prop :=
  ∃ (l r : ℝ) (φ : ℕ → ℝ[X]) (e0 e1 : ℕ) (x : Fin N → ℝ) (q : Fin 4 × Fin nf × Fin N → RealBall),
    SpaceFunctions ((r - l) / 2) nf φ ∧ 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧ 2 / 10 ^ 4 ≤ (r - l) / 2 ∧ e0 ≤ 2 ∧ e1 ≤ 2 ∧
    (∀ i, x i ∈ Icc l r) ∧ StoredTable M (xTable l r φ e0 e1 x) q ∧
    B ∈ CellGrid.table M (fun o j i => (q (o, j, i)).hi) (fun o j i => (q (o, j, i)).lo)
      (fun o j i => (q (o, j, i)).rad) ∧ B.eta.IsFin

/-- A table in `t` on the cell `[a, b]` of the grid, with the power `(1-t)^e1`. -/
def TTable (a b : ℝ) (e1 : ℕ) {nf N : ℕ} (t : Fin N → ℝ) (B : BandTable 7 nf N) : Prop :=
  ∃ (l r : ℝ) (φ : ℕ → ℝ[X]) (e0 : ℕ) (q : Fin 7 × Fin nf × Fin N → RealBall),
    SpaceFunctions ((r - l) / 2) nf φ ∧ 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧
    min (r * (1 - l)) (1 / 4) ≤ 200 * ((r - l) / 2) ∧ l ≤ a ∧ b ≤ r ∧ e0 ≤ 4 ∧
    StoredTable M (tTable l r φ e0 e1 t) q ∧
    B ∈ CellGrid.table M (fun o j i => (q (o, j, i)).hi) (fun o j i => (q (o, j, i)).lo)
      (fun o j i => (q (o, j, i)).rad) ∧ B.eta.IsFin

/-! ### The words of a table -/

private lemma small_of_test {h l : Float64Val} (hf : h.IsFin) (lf : l.IsFin) (test : NormalisedTest M h l) :
    |l.val| ≤ 2 * u * |h.val| := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 := by unfold u; norm_num
  obtain ⟨hv, hhv, he⟩ := exists_finite_of_isFin hf
  have t0 : 0 ≤ u * |hv| := mul_nonneg u0 (abs_nonneg _)
  have tl : u * |hv| ≤ omegaMax := le_trans (mul_le_of_le_one_left (abs_nonneg _) u1) hhv.2
  have a1 := lit_val M (x := u * |hv|) (by rwa [abs_of_nonneg t0])
  have rle : M.rn (u * |hv|) ≤ 2 * (u * |hv|) := by
    have := M.rn_nearest (u * |hv|) 0 isFloat64Unbounded_zero
    rw [zero_sub, abs_neg, abs_of_nonneg t0] at this
    linarith [(abs_le.1 this).2]
  have s : M.mul_rn float64Pow2Neg53 h.abs = lit M (u * |hv|) := by
    rw [he]; exact bounds.arb_tables.mul_rn_fin M _ _
  unfold NormalisedTest at test
  rw [s] at test
  obtain ⟨a, ha, ae⟩ := exists_finite_of_isFin a1.1
  have aval : a = M.rn (u * |hv|) := by have := a1.2; rw [ae] at this; exact this
  obtain ⟨lv, hlv, le⟩ := exists_finite_of_isFin lf
  rw [ae, le] at test
  change |lv| ≤ a at test
  rw [le, he]
  change |lv| ≤ 2 * u * |hv|
  linarith

/-- With a finite `eta` every stored word is finite and the low words are small. -/
private lemma table_words {α ι : Type} [Fintype ι] (T : α → ℝ) (q : α → RealBall) (st : StoredTable M T q)
    (pick : ι → α) {eta : Float64Val}
    (out : eta ∈ band_eta M (fun j => (q (pick j)).hi) (fun j => (q (pick j)).rad)) (fin : eta.IsFin) :
    0 ≤ eta.val ∧ ∀ j, (q (pick j)).hi.IsFin ∧ (q (pick j)).lo.IsFin ∧
      |(q (pick j)).lo.val| ≤ 2 * u * |(q (pick j)).hi.val| := by
  have con : ∀ e, NonNegOrInf (q e).rad ∧ ((q e).rad.IsFin → (q e).hi.IsFin ∧ (q e).lo.IsFin) := by
    intro e
    obtain ⟨⟨v, -, hq⟩, -, -⟩ := st e
    have c := orbit.tables.arb_to_ball.contract M v (q e) hq
    exact ⟨c.1.1, c.1.2.2⟩
  have b := eta_bounds M (fun j => (q (pick j)).hi) (fun j => (q (pick j)).rad) (fun j => (con _).1)
    (fun j f => ((con _).2 f).1) (∑ j, |(q (pick j)).rad.val|)
    (fun j _ => le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun j => |(q (pick j)).rad.val|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
    out fin
  refine ⟨b.2.1, fun j => ?_⟩
  have w := (con (pick j)).2 (b.1 j)
  exact ⟨w.1, w.2, small_of_test M w.1 w.2 (st (pick j)).2.1⟩

/-! ### One `band_apply` -/

/-- The entries of a row of a table as a sequence. -/
def pick {n : ℕ} (f : Fin n → Float64Val) (k : ℕ) : Float64Val := if h : k < n then f ⟨k, h⟩ else float64Zero

/-- As `pick`, for coefficients. -/
def pickC {n : ℕ} (f : Fin n → BallOf .complex) (k : ℕ) : ComplexBall := if h : k < n then f ⟨k, h⟩ else zeroC

/-- One output of `band_apply`: the order `o` of the table `B`, the node `i`, the coefficients `c`. -/
noncomputable def band1 {m nf N : ℕ} (B : BandTable m nf N) (o : Fin m) (i : Fin N) (c : Fin nf → BallOf .complex) :
    BallOf .complex :=
  let a := arith.balls.band_apply M nf B.kappa B.eta
  bandBall M nf (pick fun k => B.hi o k i) (pick fun k => B.lo o k i) (pickC c) a.1 a.2.1 a.2.2

private lemma small_band (n : ℕ) (th tl : ℕ → Float64Val) (c : ℕ → ComplexBall) (a b e : Float64Val)
    (h1 : (bandBall M n th tl c a b e).lo.IsFin) (h2 : (bandBall M n th tl c a b e).ilo.IsFin) :
    SmallWords (bandBall M n th tl c a b e) := by
  have key : ∀ (re im : Float64Val × Float64Val) (r : Float64Val), (finish M re im r).lo.IsFin →
      (finish M re im r).ilo.IsFin → SmallWords (finish M re im r) := by
    intro re im r f1 f2
    rw [finish_eq] at f1 f2 ⊢
    have u0 := u_nonneg
    have s : ∀ x y : Float64Val, (arith.kernels.exact_arith.sum_exact M x y).2.IsFin →
        |(arith.kernels.exact_arith.sum_exact M x y).2.val| ≤
          2 * u * |(arith.kernels.exact_arith.sum_exact M x y).1.val| := by
      intro x y f
      have h := (arith.kernels.exact_arith.sum_exact.contract M (a := x) (b := y)
        (s := (arith.kernels.exact_arith.sum_exact M x y).1)
        (e := (arith.kernels.exact_arith.sum_exact M x y).2) rfl).2.2.1 f
      refine h.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    exact ⟨s _ _ f1, s _ _ f2⟩
  exact key _ _ _ h1 h2

private lemma band1_size {m nf N : ℕ} (B : BandTable m nf N) (o : Fin m) (i : Fin N)
    (c : Fin nf → BallOf .complex) (nf0 : 0 < nf) (nf49 : nf ≤ 49) (kap : B.kappa = table_kappa M)
    (eta0 : 0 ≤ B.eta.val) (etaf : B.eta.IsFin)
    (words : ∀ k, (B.hi o k i).IsFin ∧ (B.lo o k i).IsFin ∧ |(B.lo o k i).val| ≤ 2 * u * |(B.hi o k i).val|)
    {Bc Sb : ℝ} (hc : ∀ k, BoundC (c k) Bc ∧ SmallWords (c k)) (Bc0 : 0 ≤ Bc) (BcT : Bc ≤ 10 ^ 50)
    (sum : ∑ k, (|(B.hi o k i).val| + |(B.lo o k i).val| + B.eta.val) ≤ Sb) (SbT : Sb ≤ 10 ^ 50) :
    BoundC (band1 M B o i c) (1001 / 1000 * Bc * Sb + 1 / 10 ^ 140) ∧ SmallWords (band1 M B o i c) := by
  have u0 := u_nonneg
  have p4 := P400_ge
  set T : ℕ → ℝ := fun k => |(pick (fun k => B.hi o k i) k).val| + |(pick (fun k => B.lo o k i) k).val| with hT
  have term : ∀ k : Fin nf, T k.val + B.eta.val ≤ Sb := by
    intro k
    have e : T k.val + B.eta.val = |(B.hi o k i).val| + |(B.lo o k i).val| + B.eta.val := by
      simp only [hT, pick, k.isLt, dif_pos, Fin.eta]
    rw [e]
    refine le_trans ?_ sum
    exact Finset.single_le_sum (f := fun k => |(B.hi o k i).val| + |(B.lo o k i).val| + B.eta.val)
      (fun _ _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) eta0) (Finset.mem_univ k)
  have T0 : ∀ k, 0 ≤ T k := fun k => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have Sb0 : 0 ≤ Sb := le_trans (add_nonneg (T0 0) eta0) (term ⟨0, nf0⟩)
  have SbP : Sb ≤ P400 := le_trans SbT (le_trans (by norm_num) p4)
  have kapv : Up B.kappa (2 ^ (-60 : ℤ)) := by
    obtain ⟨f, v⟩ := lit_float M (x := (2 : ℝ) ^ (-104 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
    rw [kap, bounds.arb_tables.table_kappa]
    exact ⟨f, by rw [v]; positivity, by rw [v]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)⟩
  have h := band_apply_size M (d := nf) (n := nf) (by omega) (by omega) (kappa := B.kappa) (eta := B.eta) kapv
    (th := pick fun k => B.hi o k i) (tl := pick fun k => B.lo o k i) (c := pickC c) (T := T) (B := fun _ => Bc)
    (E := B.eta.val)
    (fun k hk => by
      have w := words ⟨k, hk⟩
      refine ⟨?_, ?_, ?_, le_rfl⟩ <;> simp only [pick, dif_pos hk]
      exacts [w.1, w.2.1, w.2.2])
    (fun k hk => by rw [show pickC c k = c ⟨k, hk⟩ from dif_pos hk]; exact hc _)
    (fun k hk => by
      have := term ⟨k, hk⟩
      have s : T k ≤ Sb := by simpa using (le_add_of_nonneg_right eta0).trans this
      exact s.trans SbP)
    (fun _ _ => le_trans BcT (le_trans (by norm_num) p4))
    ⟨etaf, eta0, le_rfl⟩
    (by
      have := term ⟨0, nf0⟩
      have s : B.eta.val ≤ Sb := (le_add_of_nonneg_left (T0 _)).trans this
      have e : (10 : ℝ) ^ 50 ≤ 10 ^ 120 / 4 := by norm_num
      linarith)
  have sumT : ∑ k ∈ Finset.range nf, T k + nf * B.eta.val ≤ Sb := by
    have e : ∑ k ∈ Finset.range nf, T k = ∑ k : Fin nf, (|(B.hi o k i).val| + |(B.lo o k i).val|) := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp only [hT, pick, k.isLt, dif_pos, Fin.eta]
    rw [e]
    refine le_trans (le_of_eq ?_) sum
    rw [Finset.sum_add_distrib (g := fun _ => B.eta.val), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have fin : BoundC (band1 M B o i c) (1001 / 1000 * Bc * Sb + 1 / 10 ^ 140) := by
    have h' : BoundC (band1 M B o i c) (wide * ((∑ k ∈ Finset.range nf, T k * Bc) +
        (grow * B.eta.val + etaMin) * ∑ _k ∈ Finset.range nf, Bc) + tiny) := h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h'
    refine ⟨a1, a2, a3, a4, a5, a6, a7.trans ?_⟩
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    set S := ∑ k ∈ Finset.range nf, T k with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => T0 k
    have nfR : (nf : ℝ) ≤ 49 := by exact_mod_cast nf49
    have n0 : (0 : ℝ) ≤ nf := Nat.cast_nonneg _
    have g1 : (1 : ℝ) ≤ grow := by unfold grow; have : (0 : ℝ) ≤ 2 ^ (-40 : ℤ) := by positivity
                                   linarith
    have inner : S * Bc + (grow * B.eta.val + etaMin) * (nf * Bc) ≤ grow * (Sb * Bc) + 1 / 10 ^ 149 := by
      have e1 : S * Bc + (grow * B.eta.val + etaMin) * (nf * Bc) =
          (S + grow * (nf * B.eta.val)) * Bc + etaMin * nf * Bc := by ring
      have s1 : S + grow * (nf * B.eta.val) ≤ grow * Sb := by
        refine le_trans (add_le_add (le_mul_of_one_le_left S0 g1) le_rfl) ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left sumT (by linarith)
      have s2 : etaMin * nf * Bc ≤ 1 / 10 ^ 149 := by
        have e : etaMin ≤ 1 / 10 ^ 201 := etaMin_le
        have : etaMin * nf * Bc ≤ 1 / 10 ^ 201 * 49 * 10 ^ 50 :=
          mul_le_mul (mul_le_mul e nfR n0 (by positivity)) BcT Bc0 (by positivity)
        exact this.trans (by norm_num)
      have s3 := mul_le_mul_of_nonneg_right s1 Bc0
      rw [e1, show grow * (Sb * Bc) = grow * Sb * Bc by ring]
      linarith
    have w1 : wide ≤ 1 + 1 / 10 ^ 8 := by unfold wide; norm_num
    have w0 : 0 ≤ wide := wide_pos.le
    have gl := grow_le
    have X0 : 0 ≤ Sb * Bc := mul_nonneg Sb0 Bc0
    have r0 : 0 ≤ grow * (Sb * Bc) + 1 / 10 ^ 149 :=
      add_nonneg (mul_nonneg grow_pos.le X0) (by positivity)
    have m1 := mul_le_mul_of_nonneg_left inner w0
    have m2 := mul_le_mul_of_nonneg_right w1 r0
    have m3 : grow * (Sb * Bc) ≤ (1 + 1 / 10 ^ 9) * (Sb * Bc) := mul_le_mul_of_nonneg_right gl X0
    have t : tiny ≤ 1 / 10 ^ 160 := le_trans tiny_le (by norm_num)
    have ex : 1001 / 1000 * Bc * Sb = 1001 / 1000 * (Sb * Bc) := by ring
    rw [ex]
    have e : (1001001 : ℝ) / 1000000 * (1 / 10 ^ 149) + 1 / 10 ^ 160 ≤ 1 / 10 ^ 148 := by norm_num
    have m4 : (1 + 1 / 10 ^ 8) * (grow * (Sb * Bc) + 1 / 10 ^ 149) ≤
        (1 + 1 / 10 ^ 8) * ((1 + 1 / 10 ^ 9) * (Sb * Bc) + 1 / 10 ^ 149) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  exact ⟨fin, small_band M _ _ _ _ _ _ _ fin.2.1 fin.2.2.2.1⟩

/-! ### One scalar -/

/-- The names of the scalars. -/
inductive Name
  | ur | utheta | psi | omega | swirl | pres
  deriving DecidableEq

/-- One scalar of a key: its name, its two tables and its coefficients. -/
structure Scalar (Nt Nx : ℕ) where
  name : Name
  nt : ℕ
  nx : ℕ
  e1 : ℕ
  Bt : BandTable 7 nt Nt
  Bx : BandTable 4 nx Nx
  re : Fin nt → Fin nx → ℝ
  im : Fin nt → Fin nx → ℝ

/-- A coefficient as an exact ball. -/
noncomputable def coeff (re im : ℝ) : BallOf .complex := ⟨lit M re, float64Zero, lit M im, float64Zero, float64Zero⟩

lemma coeff_size {re im : ℝ} (h1 : |re| ≤ 500000) (h2 : |im| ≤ 500000) :
    BoundC (coeff M re im) (10 ^ 6 + 1) ∧ SmallWords (coeff M re im) := by
  have z : (float64Zero).val = 0 := rfl
  have u0 := u_nonneg
  have part : ∀ x : ℝ, |x| ≤ 500000 → (lit M x).IsFin ∧ |(lit M x).val| ≤ 500000 + 1 / 2 := by
    intro x hx
    have om : |x| ≤ omegaMax := by
      have h : (500000 : ℝ) ≤ omegaMax := le_trans (by norm_num) ten_pow_100_le_omegaMax
      linarith
    obtain ⟨f, v⟩ := lit_val M om
    refine ⟨f, ?_⟩
    rw [v]
    refine (rn_abs_le M x).trans ?_
    have u1 : u ≤ 1 / 10 ^ 7 := by unfold u; norm_num
    have e : etaMin ≤ 1 / 10 := le_trans etaMin_le (by norm_num)
    have : (1 + u) * |x| ≤ (1 + 1 / 10 ^ 7) * 500000 := mul_le_mul (by linarith) hx (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨f1, v1⟩ := part re h1
  obtain ⟨f2, v2⟩ := part im h2
  refine ⟨⟨f1, trivial, f2, trivial, trivial, le_of_eq z.symm, ?_⟩, ?_, ?_⟩
  · change |(lit M re).val| + |(lit M im).val| + |(float64Zero).val| + |(float64Zero).val| + (float64Zero).val ≤ _
    rw [z, abs_zero]
    linarith
  · change |(float64Zero).val| ≤ 2 * u * |(lit M re).val|
    rw [z, abs_zero]; positivity
  · change |(float64Zero).val| ≤ 2 * u * |(lit M im).val|
    rw [z, abs_zero]; positivity

/-- The jet of one scalar at the node `(it, ix)`: row `a` of the table in `t`, order `b` in `x`. -/
noncomputable def jet {Nt Nx : ℕ} (s : Scalar Nt Nx) (it : Fin Nt) (ix : Fin Nx) (a : Fin 7) (b : Fin 4) :
    BallOf .complex :=
  band1 M s.Bt a it fun p => band1 M s.Bx b ix fun j => coeff M (s.re p j) (s.im p j)

/-- The size of a jet from a bound `Bc` of the coefficients. -/
private lemma jet_size_gen {Nt Nx : ℕ} (s : Scalar Nt Nx) (it : Fin Nt) (ix : Fin Nx) (a : Fin 7) (b : Fin 4) {ca cb : ℝ}
    {tn : Fin Nt → ℝ} (nt0 : 0 < s.nt) (nx0 : 0 < s.nx) (tt : TTable M ca cb s.e1 tn s.Bt) (xt : XTable M s.Bx)
    (b1 : cb ≤ 1 - 1 / 10 ^ 5) (ratio : 1 - ca ≤ 151 / 100 * (1 - cb)) (e14 : s.e1 ≤ 4)
    (tn_mem : ∀ i, tn i ∈ Icc ca cb) (t0 : 0 ≤ tn it) (t1 : 1 / 10 ^ 5 ≤ 1 - tn it)
    {Bc : ℝ} (Bc0 : 0 ≤ Bc) (BcT : Bc ≤ 10 ^ 6 + 1)
    (coef : ∀ p j, BoundC (coeff M (s.re p j) (s.im p j)) Bc ∧ SmallWords (coeff M (s.re p j) (s.im p j))) :
    BoundC (jet M s it ix a b)
      (1001 / 1000 * (1001 / 1000 * Bc * (2500000 * 25000000 ^ (b : ℕ)) + 1 / 10 ^ 140) *
        (1200 * (1 - tn it) ^ s.e1 * 930000 ^ rowOrder a) + 1 / 10 ^ 140) := by
  obtain ⟨l, r, φ, e0, q, space, l0, lr, r1, check, la, br, e04, st, mem, etaf⟩ := tt
  obtain ⟨l', r', φ', e0', e1', x, q', space', l0', lr', r1', check', e02, e12, xmem, st', mem', etaf'⟩ := xt
  have T := basis_tables M space l0 lr r1
  have X := basis_tables M space' l0' lr' r1'
  have nt49 : s.nt ≤ 49 := T.1.1
  have nx49 : s.nx ≤ 49 := X.1.1
  have sumT := (T.2.2 check ca cb la br b1 ratio e0 s.e1 e04 e14 Nt tn tn_mem q st 7 id s.Bt mem etaf).2 a it
  have sumX := (X.2.1 check' e0' e1' e02 e12 Nx x xmem q' st' 4 id s.Bx mem' etaf').2 b ix
  rw [CellGrid.table_def] at mem mem'
  obtain ⟨eta, heta, eqT⟩ := Prog.mem_bind.1 mem
  obtain ⟨eta', heta', eqX⟩ := Prog.mem_bind.1 mem'
  rw [Prog.mem_pure] at eqT eqX
  have wT := table_words M _ q st (fun e : Fin 7 × Fin s.nt × Fin Nt => (e.1, e.2.1, e.2.2)) heta
    (by rw [eqT] at etaf; exact etaf)
  have wX := table_words M _ q' st' (fun e : Fin 4 × Fin s.nx × Fin Nx => (e.1, e.2.1, e.2.2)) heta'
    (by rw [eqX] at etaf'; exact etaf')
  have kT : s.Bt.kappa = table_kappa M := by rw [eqT]
  have kX : s.Bx.kappa = table_kappa M := by rw [eqX]
  have eT : 0 ≤ s.Bt.eta.val := by rw [eqT]; exact wT.1
  have eX : 0 ≤ s.Bx.eta.val := by rw [eqX]; exact wX.1
  have hT : ∀ k, (s.Bt.hi a k it).IsFin ∧ (s.Bt.lo a k it).IsFin ∧
      |(s.Bt.lo a k it).val| ≤ 2 * u * |(s.Bt.hi a k it).val| := by
    intro k; rw [eqT]; exact wT.2 (a, k, it)
  have hX : ∀ k, (s.Bx.hi b k ix).IsFin ∧ (s.Bx.lo b k ix).IsFin ∧
      |(s.Bx.lo b k ix).val| ≤ 2 * u * |(s.Bx.hi b k ix).val| := by
    intro k; rw [eqX]; exact wX.2 (b, k, ix)
  set z := 1 - tn it with hz
  have z0 : 0 ≤ z := le_trans (by norm_num) t1
  have z1 : z ≤ 1 := by linarith
  have b3 : (b : ℕ) ≤ 3 := by omega
  have ro : rowOrder a ≤ 3 := by fin_cases a <;> decide
  set Xb : ℝ := 25000000 ^ (b : ℕ) with hXb
  have Xb1 : 1 ≤ Xb := one_le_pow₀ (by norm_num)
  have XbT : Xb ≤ 25000000 ^ 3 := pow_le_pow_right₀ (by norm_num) b3
  have sumX' : ∑ k, (|(s.Bx.hi b k ix).val| + |(s.Bx.lo b k ix).val| + s.Bx.eta.val) ≤ 2500000 * Xb := by
    refine sumX.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  set Yb : ℝ := 1001 / 1000 * Bc * (2500000 * Xb) + 1 / 10 ^ 140 with hYb
  have Xb0 : 0 ≤ Xb := le_trans zero_le_one Xb1
  have Yb0 : 0 ≤ Yb := by positivity
  have YbT : Yb ≤ 10 ^ 40 := by
    have h1 : 1001 / 1000 * Bc * (2500000 * Xb) ≤ 1001 / 1000 * (10 ^ 6 + 1) * (2500000 * 25000000 ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left BcT (by norm_num)) (mul_le_mul_of_nonneg_left XbT (by norm_num))
        (by positivity) (by norm_num)
    exact (add_le_add h1 le_rfl).trans (by norm_num)
  have first : ∀ p, BoundC (band1 M s.Bx b ix fun j => coeff M (s.re p j) (s.im p j)) Yb ∧
      SmallWords (band1 M s.Bx b ix fun j => coeff M (s.re p j) (s.im p j)) := fun p =>
    band1_size M s.Bx b ix (fun j => coeff M (s.re p j) (s.im p j)) nx0 nx49 kX eX etaf' hX
      (Bc := Bc) (Sb := 2500000 * Xb) (fun j => coef p j) Bc0 (BcT.trans (by norm_num)) sumX'
      ((mul_le_mul_of_nonneg_left XbT (by norm_num)).trans (by norm_num))
  set Zt : ℝ := 1200 * z ^ s.e1 * 930000 ^ rowOrder a with hZt
  have ze1 : z ^ s.e1 ≤ 1 := pow_le_one₀ z0 z1
  have ze0 : 0 ≤ z ^ s.e1 := pow_nonneg z0 _
  have ZtT : Zt ≤ 10 ^ 30 := by
    have h1 : (930000 : ℝ) ^ rowOrder a ≤ 930000 ^ 3 := pow_le_pow_right₀ (by norm_num) ro
    have : Zt ≤ 1200 * 1 * 930000 ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ze1 (by norm_num)) h1 (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  have h := band1_size M s.Bt a it (fun p => band1 M s.Bx b ix fun j => coeff M (s.re p j) (s.im p j)) nt0 nt49 kT
    eT etaf hT (Bc := Yb) (Sb := Zt) first Yb0 (le_trans YbT (by norm_num)) sumT (le_trans ZtT (by norm_num))
  exact h.1

/-- **The size of a jet**, from the coefficients and the tables. -/
theorem jet_size {Nt Nx : ℕ} (s : Scalar Nt Nx) (it : Fin Nt) (ix : Fin Nx) (a : Fin 7) (b : Fin 4) {ca cb : ℝ}
    {tn : Fin Nt → ℝ} (nt0 : 0 < s.nt) (nx0 : 0 < s.nx) (tt : TTable M ca cb s.e1 tn s.Bt) (xt : XTable M s.Bx)
    (b1 : cb ≤ 1 - 1 / 10 ^ 5) (ratio : 1 - ca ≤ 151 / 100 * (1 - cb)) (e14 : s.e1 ≤ 4)
    (tn_mem : ∀ i, tn i ∈ Icc ca cb) (t0 : 0 ≤ tn it) (t1 : 1 / 10 ^ 5 ≤ 1 - tn it)
    (coef : ∀ p j, |s.re p j| ≤ 500000 ∧ |s.im p j| ≤ 500000) :
    BoundC (jet M s it ix a b)
      (31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) * (1 - tn it) ^ s.e1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := jet_size_gen M s it ix a b nt0 nx0 tt xt b1 ratio e14 tn_mem t0 t1
    (Bc := 10 ^ 6 + 1) (by norm_num) le_rfl fun p j => coeff_size M (coef p j).1 (coef p j).2
  refine ⟨a1, a2, a3, a4, a5, a6, a7.trans ?_⟩
  set z := 1 - tn it with hz
  have z0 : 0 ≤ z := le_trans (by norm_num) t1
  have z1 : z ≤ 1 := by linarith
  set Xb : ℝ := 25000000 ^ (b : ℕ) with hXb
  have Xb1 : 1 ≤ Xb := one_le_pow₀ (by norm_num)
  have ze : 1 / 10 ^ 20 ≤ z ^ s.e1 := by
    have h1 : (1 / 10 ^ 5 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) t1 4
    have h2 : z ^ 4 ≤ z ^ s.e1 := pow_le_pow_of_le_one z0 z1 e14
    exact le_trans (by norm_num) (h1.trans h2)
  have ze0 : 0 ≤ z ^ s.e1 := pow_nonneg z0 _
  have h1 : (930000 : ℝ) ^ rowOrder a ≤ 1250000 ^ rowOrder a := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  set P : ℝ := 1250000 ^ rowOrder a with hP
  have P1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have Q0 : (0 : ℝ) ≤ 930000 ^ rowOrder a := by positivity
  have inner : 1001 / 1000 * (10 ^ 6 + 1) * (2500000 * Xb) + 1 / 10 ^ 140 ≤ 251 * 10 ^ 10 * Xb := by
    have e : (1 : ℝ) / 10 ^ 140 ≤ 1 := by norm_num
    linarith
  have X0 : 0 ≤ Xb * z ^ s.e1 := mul_nonneg (le_trans zero_le_one Xb1) ze0
  have main : 1001 / 1000 * (1001 / 1000 * (10 ^ 6 + 1) * (2500000 * Xb) + 1 / 10 ^ 140) *
      (1200 * z ^ s.e1 * 930000 ^ rowOrder a) ≤ 302 * 10 ^ 13 * P * Xb * z ^ s.e1 := by
    have Z0 : 0 ≤ 1200 * z ^ s.e1 * 930000 ^ rowOrder a := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inner (by norm_num)) Z0).trans ?_
    have e : 1001 / 1000 * (251 * 10 ^ 10 * Xb) * (1200 * z ^ s.e1 * 930000 ^ rowOrder a) =
        (1001 / 1000 * 251 * 10 ^ 10 * 1200) * (930000 ^ rowOrder a * (Xb * z ^ s.e1)) := by ring
    have e' : 302 * 10 ^ 13 * P * Xb * z ^ s.e1 = 302 * 10 ^ 13 * (P * (Xb * z ^ s.e1)) := by ring
    rw [e, e']
    exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right h1 X0) (mul_nonneg Q0 X0) (by norm_num)
  have low : 1 / 10 ^ 20 ≤ P * Xb * z ^ s.e1 := by
    have : 1 * 1 * (1 / 10 ^ 20) ≤ P * Xb * z ^ s.e1 :=
      mul_le_mul (mul_le_mul P1 Xb1 zero_le_one (le_trans zero_le_one P1)) ze (by norm_num)
        (mul_nonneg (le_trans zero_le_one P1) (le_trans zero_le_one Xb1))
    simpa using this
  have e : (1 : ℝ) / 10 ^ 140 ≤ 10 ^ 13 * (1 / 10 ^ 20) := by norm_num
  have ex : 31 * 10 ^ 14 * P * Xb * z ^ s.e1 = 302 * 10 ^ 13 * P * Xb * z ^ s.e1 + 8 * 10 ^ 13 * (P * Xb * z ^ s.e1) := by
    ring
  rw [ex]
  refine add_le_add main (e.trans ?_)
  exact mul_le_mul (by norm_num) low (by norm_num) (by norm_num)

/-- **The jet of a scalar whose coefficients are all 0** is almost 0. The program makes such jets: a batch has all
signatures of its fields, and a field without the signature gets zero coefficients (`orbit/defect_program.py:366-374`). -/
theorem jet_size_zero {Nt Nx : ℕ} (s : Scalar Nt Nx) (it : Fin Nt) (ix : Fin Nx) (a : Fin 7) (b : Fin 4) {ca cb : ℝ}
    {tn : Fin Nt → ℝ} (nt0 : 0 < s.nt) (nx0 : 0 < s.nx) (tt : TTable M ca cb s.e1 tn s.Bt) (xt : XTable M s.Bx)
    (b1 : cb ≤ 1 - 1 / 10 ^ 5) (ratio : 1 - ca ≤ 151 / 100 * (1 - cb)) (e14 : s.e1 ≤ 4)
    (tn_mem : ∀ i, tn i ∈ Icc ca cb) (t0 : 0 ≤ tn it) (t1 : 1 / 10 ^ 5 ≤ 1 - tn it)
    (zero : ∀ p j, s.re p j = 0 ∧ s.im p j = 0) : BoundC (jet M s it ix a b) (1 / 10 ^ 100) := by
  have z00 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have l0 : (lit M 0).IsFin ∧ (lit M 0).val = 0 := by
    have h := lit_val M (x := (0 : ℝ)) z00.2
    exact ⟨h.1, by rw [h.2, rn_zero]⟩
  have zv : (float64Zero).val = 0 := rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := jet_size_gen M s it ix a b nt0 nx0 tt xt b1 ratio e14 tn_mem t0 t1
    (Bc := 0) le_rfl (by norm_num) fun p j => by
      rw [(zero p j).1, (zero p j).2]
      refine ⟨⟨l0.1, trivial, l0.1, trivial, trivial, le_of_eq zv.symm, ?_⟩, ?_, ?_⟩
      · change |(lit M 0).val| + |(lit M 0).val| + |(float64Zero).val| + |(float64Zero).val| + (float64Zero).val ≤ 0
        rw [zv, l0.2, abs_zero]; norm_num
      · change |(float64Zero).val| ≤ 2 * u * |(lit M 0).val|
        rw [zv, l0.2, abs_zero, mul_zero]
      · change |(float64Zero).val| ≤ 2 * u * |(lit M 0).val|
        rw [zv, l0.2, abs_zero, mul_zero]
  refine ⟨a1, a2, a3, a4, a5, a6, a7.trans ?_⟩
  have z0 : 0 ≤ 1 - tn it := le_trans (by norm_num) t1
  have ze1 : (1 - tn it) ^ s.e1 ≤ 1 := pow_le_one₀ z0 (by linarith)
  have ro : rowOrder a ≤ 3 := by fin_cases a <;> decide
  have h1 : (930000 : ℝ) ^ rowOrder a ≤ 930000 ^ 3 := pow_le_pow_right₀ (by norm_num) ro
  have h2 : 1200 * (1 - tn it) ^ s.e1 * 930000 ^ rowOrder a ≤ 1200 * 1 * 930000 ^ 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left ze1 (by norm_num)) h1 (by positivity) (by norm_num)
  rw [show (1001 : ℝ) / 1000 * 0 * (2500000 * 25000000 ^ (b : ℕ)) + 1 / 10 ^ 140 = 1 / 10 ^ 140 by ring]
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1001 / 1000 * (1 / 10 ^ 140) by positivity)
  refine (add_le_add h3 le_rfl).trans ?_
  norm_num

end Common.Lengths
