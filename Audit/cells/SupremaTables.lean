import Audit.cells.SupremaSupProofs

/-!
# `cells/suprema.py`: the tables are those of `BallBackend.table`

Page: `suprema.md`. `suprema.lean` and `SupremaSup.lean` take the tables as hypotheses (`TableEncloses`,
`TableContains`). Here the tables are calls of `arith.backends.BallBackend.table` on Arb balls, any balls that contain the
exact numbers (that Arb returns such balls is its specification), and both properties are theorems. So the contracts of
`roots_of_unity`, `sampled_bound`, `sup` and `sup_complex` hold here without a hypothesis on the tables.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common Assume
open arith.kernels.balls arith.kernels.exact_arith cells.kernels.sampled_bound
open scoped Matrix

namespace cells.suprema

/-- `BALLS.table` of the `m * n` exact numbers `X`: the Arb balls that the caller makes are any balls that contain them,
then `BallBackend.table`. -/
noncomputable def backendTable (M : ArithModel) (m n : ℕ) : TableCall (Fin m × Fin n) := fun X => do
  let V ← Prog.any fun V : Fin m → Fin n → Arb => ∀ i j, (V i j).Contains (X (i, j))
  let P ← arith.backends.BallBackend.table M V
  pure fun p => (P p.1 p.2 : RealBall)

/-- `BALLS.table` of one exact number. -/
noncomputable def backendNumber (M : ArithModel) : ℝ → Prog RealBall := fun x => do
  let T ← backendTable M 1 1 fun _ => x
  pure (T (0, 0))

/-- The test of line 209 passed: the low word is at most `u |h| + η`. -/
private lemma low_of_test (M : ArithModel) {h l : Float64Val} (hh : h.IsFin) (hl : l.IsFin)
    (test : NormalisedTest M h l) : |l.val| ≤ u * |h.val| + etaMin := by
  have key : |l.val| ≤ M.rn (u * |h.val|) := by
    change leF l.abs (M.mul_rn float64Pow2Neg53 h.abs) at test
    obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin hh
    obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin hl
    have hab : (Float64Val.finite a ha).abs.IsFin := isFin_abs_iff.2 trivial
    have hm : (M.mul_rn float64Pow2Neg53 (Float64Val.finite a ha).abs).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨trivial, hab, abs_rn_le_omegaMax M ?_⟩
      rw [val_abs]
      show abs ((2 : ℝ) ^ (-53 : ℤ) * abs a) ≤ omegaMax
      rw [abs_mul, abs_abs, abs_of_nonneg (zpow_nonneg zero_le_two _)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)) ha.2
    have ev := mul_rn_val M hm
    rw [val_abs] at ev
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin hm
    rw [ew] at test ev
    have t : |b| ≤ w := test
    have e2 : float64Pow2Neg53.val = u := by rw [u_eq]; rfl
    rw [e2] at ev
    exact ev ▸ t
  have near := abs_rn_sub_le M (u * |h.val|)
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  have p : 0 ≤ u * |h.val| := mul_nonneg u0 (abs_nonneg _)
  have e0 := etaMin_nonneg
  have r := (abs_le.1 near).2
  rw [abs_of_nonneg p] at r
  rcases le_total (etaMin / 2) (u * (u * |h.val|)) with c | c
  · -- `u |h|` is large: it is a number of the card, so the rounding returns it
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ u * |h.val| := by
      have c' : (2 : ℝ) ^ (-1022 : ℤ) * u ≤ etaMin / 2 := by
        have e2 : u = (2 : ℝ) ^ (-53 : ℤ) := by rw [u_eq]
        have e3 : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
          rw [etaMin_eq, show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub₀ two_ne_zero, zpow_one]
        rw [e3, e2, ← zpow_add₀ two_ne_zero]; norm_num
      have upos : 0 < u := by rw [u_eq]; positivity
      refine le_of_mul_le_mul_right ?_ upos
      rw [mul_comm (u * |h.val|)]
      exact c'.trans c
    have exact_ : M.rn (u * |h.val|) = u * |h.val| := by
      have hfin : IsFloat64 h.val := by
        obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin hh
        exact ha
      refine rn_of_unbounded M ?_
      obtain ⟨k, e, hk, he, hx⟩ := hfin.1
      have pow : ∀ j : ℤ, (0 : ℝ) < 2 ^ j := fun j => zpow_pos two_pos j
      refine ⟨|k|, e - 53, by rwa [abs_abs], ?_, ?_⟩
      · by_contra hlt
        have h1 : |(k : ℝ)| < 2 ^ (53 : ℤ) := by
          have : (|k| : ℤ) < 2 ^ 53 := by omega
          exact_mod_cast this
        have h2 : (2 : ℝ) ^ (e - 53) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
        have h3 : u * |h.val| = |(k : ℝ)| * 2 ^ (e - 53) := by
          rw [hx, abs_mul, abs_of_pos (pow e), u_eq, sub_eq_add_neg, zpow_add₀ two_ne_zero]; ring
        have h4 : u * |h.val| < 2 ^ (53 : ℤ) * 2 ^ (-1075 : ℤ) := by
          rw [h3]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2 (abs_nonneg _) (pow _)
        have h5 : (2 : ℝ) ^ (53 : ℤ) * 2 ^ (-1075 : ℤ) = 2 ^ (-1022 : ℤ) := by
          rw [← zpow_add₀ two_ne_zero]; norm_num
        linarith
      · rw [hx, abs_mul, abs_of_pos (pow e), u_eq, sub_eq_add_neg, zpow_add₀ two_ne_zero]
        push_cast; ring
    rw [exact_] at key
    linarith
  · linarith

/-- The tables of `BallBackend.table` have the property that `roots_of_unity` and `sampled_bound` assume. -/
theorem backendTable_encloses (M : ArithModel) (m n : ℕ) : TableEncloses (backendTable M m n) := by
  intro X T ran p
  unfold backendTable at ran
  simp only [Prog.mem_bind, Prog.mem_pure] at ran
  obtain ⟨V, hV, P, hP, rfl⟩ := ran
  have contains : ∀ i j, (V i j).Contains (X (i, j)) := Prog.mem_any.1 hV
  have C := arith.backends.BallBackend.table.contract M contains hP
  obtain ⟨fin, zero, other⟩ := C.2 p.1 p.2
  have test : NormalisedTest M (show RealBall from P p.1 p.2).hi (show RealBall from P p.1 p.2).lo := by
    have h := hP
    rw [arith.backends.BallBackend.table_def] at h
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at h
    obtain ⟨a, -, -, test, e⟩ := h
    have eP : P = a := e
    subst eP
    exact (test p.1 p.2).2.2.2.1
  refine ⟨fin, ?_, low_of_test M fin.1 fin.2.1 test⟩
  change |X p - ((show RealBall from P p.1 p.2).hi.val + (show RealBall from P p.1 p.2).lo.val)| ≤
    (show RealBall from P p.1 p.2).rad.val
  by_cases z : (V p.1 p.2).mid = 0 ∧ (V p.1 p.2).rad = 0
  · have x0 : X p = 0 := by
      have h : |X p - (V p.1 p.2).mid| ≤ (V p.1 p.2).rad := contains p.1 p.2
      rw [z.1, z.2, sub_zero] at h
      exact abs_nonpos_iff.1 h
    have e : (show RealBall from P p.1 p.2) = exactBall float64Zero := zero z
    rw [e, x0]
    simp [exactBall, float64Zero, Float64Val.val]
  · have := other z
    have e0 := etaMin_nonneg
    linarith

/-- The table of one number has the property that `CellSuprema.__init__` assumes. -/
theorem backendNumber_contains (M : ArithModel) : TableContains (backendNumber M) := by
  intro x b ran
  unfold backendNumber backendTable at ran
  simp only [Prog.mem_bind, Prog.mem_pure] at ran
  obtain ⟨T, ⟨V, hV, P, hP, rfl⟩, rfl⟩ := ran
  have contains : ∀ i j : Fin 1, (V i j).Contains x := Prog.mem_any.1 hV
  have C := (arith.backends.BallBackend.table.contract M (x := fun _ _ => x) contains hP).1 0 0
  have h : _root_.Encloses (show RealBall from P 0 0) ((x : ℂ).re) ∧ (x : ℂ).im = 0 := C
  simpa using h.1

/-! ## The contracts with these tables -/

/-- `roots_of_unity` with the table of `BallBackend.table`. -/
theorem roots_of_unity.backend_contract (M : ArithModel) {N : ℕ} {out : Fin N → ComplexF}
    (ran : out ∈ roots_of_unity M N (backendTable M N 2)) (m : Fin N) :
    (out m).IsFin ∧ ‖(out m).val - root N (m.val : ℤ)‖ ≤ u * (1 + 1 / 2 ^ 40) ∧ ‖(out m).val‖ ≤ 1 + 2 * u :=
  roots_of_unity.contract M (backendTable_encloses M N 2) ran m

/-- `sampled_bound` with these tables. -/
theorem sampled_bound.backend_contract (M : ArithModel) {B : Values} {V : ℕ → ℕ → ℕ → ℂ}
    {lo : ℕ → ℕ → ℕ → ComplexF}
    (balls : ∀ x < B.n_points, ∀ h < B.n_harm, ∀ c < B.shape.nc,
      EnclosesC ⟨(B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).1, (lo x h c).1,
        (B.mid (x * B.n_harm * B.shape.nc + (h * B.shape.nc + c))).2, (lo x h c).2, B.rad x h c⟩ (V x h c))
    (symmetric : B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r s : Fin 3,
      B.exact V x a b (3 * r.val + s.val) = B.exact V x a b (3 * s.val + r.val))
    {U L : Float64Val} (ran : (U, L) ∈ sampled_bound M (fun N => backendTable M N 2) B) :
    U.IsFin ∧ L.IsFin ∧ (B.shape ≠ .symmetric → 1 / 10 ^ 90 ≤ U.val) ∧
    ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2,
      let g := B.exact V x a b
      (B.shape = .vector → Real.sqrt (∑ c ∈ Finset.range 3, ‖g c‖ ^ 2) ≤ U.val) ∧
      (B.shape = .matrix → ∀ v : Fin 3 → ℂ,
        Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, g (3 * r.val + s.val) * v s‖ ^ 2) ≤
          U.val * Real.sqrt (∑ s, ‖v s‖ ^ 2)) ∧
      (B.shape = .symmetric → ∀ v : Fin 3 → ℝ, ∑ r, v r ^ 2 = 1 →
        let q := ∑ r : Fin 3, ∑ s : Fin 3, v r * (g (3 * r.val + s.val)).re * v s
        L.val ≤ q ∧ q ≤ U.val) :=
  sampled_bound.contract M (fun N => backendTable_encloses M N 2) balls symmetric ran

/-- What a run of `__init__` with the table of `BallBackend.table` leaves. The table of the Legendre values remains a
hypothesis (`legendre_at_chebyshev_zeros` has no Lean). -/
theorem SupObject.of_init_backend (M : ArithModel) {legendre : LegendreCall}
    (legendre_encloses : LegendreEncloses legendre) {B : Cells.Box} (valid : B.Valid) {ι : Type}
    {G : ι → Fin 3 → Float64Val} {d os K : ℕ} {H : Fin K → ℤ × ℤ} (inj : Function.Injective H) {out : InitStep d os}
    (ran : out ∈ CellSuprema.__init__ M legendre (backendNumber M) B G d os (labelMax fun h => (H h).1)
      (labelMax fun h => (H h).2)) :
    ∃ φ ψ, SupObject d os H out.legendre_r out.legendre_z out.sampling_factor φ ψ ∧
      (∀ a x, (φ a).eval x =
        Cells.onBasis B.r1.val B.r2.val a.val (B.r1.val + (B.r2.val - B.r1.val) * (x + 1) / 2)) ∧
      ∀ b x, (ψ b).eval x =
        Cells.onBasis B.z1.val B.z2.val b.val (B.z1.val + (B.z2.val - B.z1.val) * (x + 1) / 2) :=
  SupObject.of_init M legendre_encloses (backendNumber_contains M) valid inj ran

/-- `sup` with these tables. -/
theorem CellSuprema.sup.backend_contract [NodeCalls] (M : ArithModel) (d os K D : ℕ)
    (Lr : BallMat .real (os * (d + 2)) (d + 3)) (Lz : BallMat .real (os * (d + 2)) (d + 1)) (F0 : Float64Val)
    (H : Fin K → ℤ × ℤ) (shape : Shape) (hD : D ≤ d + 3)
    (C : Fin K → Fin shape.nc → Fin D → Fin (d + 1) → ComplexF) (φ : Fin (d + 3) → Polynomial ℝ)
    (ψ : Fin (d + 1) → Polynomial ℝ) (object : SupObject d os H Lr Lz F0 φ ψ)
    (size : (∀ h c a b, Doubles (C h c a b)) ∨ SmallProducts d os K) :
    ∀ s ∈ CellSuprema.sup M (fun N => backendTable M N 2) Lr Lz F0 H shape hD C,
      s.IsFin ∧ (∀ h c a b, FinC (C h c a b)) ∧
      ((∀ h c a b, ¬ nonzero (C h c a b)) → s.val = 0) ∧
      (shape ≠ .symmetric → s.val = 0 ∨ 1 / 10 ^ 90 ≤ s.val) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : ℝ,
        let F : ℕ → ℂ := fun c => fieldAt H (fun a => φ (Fin.castLE hD a)) ψ (coefficient C c) x y α β
        (∀ c, (F c).im = 0) ∧
        (shape = .vector → Real.sqrt (∑ c : Fin 3, ‖F c.val‖ ^ 2) ≤ s.val) ∧
        (shape = .matrix → ∀ v : Fin 3 → ℂ,
          Real.sqrt (∑ r : Fin 3, ‖∑ t : Fin 3, F (3 * r.val + t.val) * v t‖ ^ 2) ≤
            s.val * Real.sqrt (∑ t, ‖v t‖ ^ 2)) ∧
        (shape = .symmetric → ∀ v : Fin 3 → ℝ, ∑ r, v r ^ 2 = 1 →
          ∑ r : Fin 3, ∑ t : Fin 3, v r * (F (3 * r.val + t.val)).re * v t ≤ s.val) :=
  CellSuprema.sup.contract M _ d os K D Lr Lz F0 H shape hD C φ ψ (fun N => backendTable_encloses M N 2) object size

/-- `sup_complex` with these tables. -/
theorem CellSuprema.sup_complex.backend_contract [NodeCalls] (M : ArithModel) (d os K : ℕ)
    (Lr : BallMat .real (os * (d + 2)) (d + 3)) (Lz : BallMat .real (os * (d + 2)) (d + 1)) (F0 : Float64Val)
    (H : Fin K → ℤ × ℤ) (shape : Shape) (C : Fin K → Fin shape.nc → Fin (d + 1) → Fin (d + 1) → ComplexF) (l : ℤ)
    (φ : Fin (d + 3) → Polynomial ℝ) (ψ : Fin (d + 1) → Polynomial ℝ) (object : SupObject d os H Lr Lz F0 φ ψ)
    (mirror : ∀ i, ∃ j, H j = -H i) (conj : ∀ i j, H j = -H i → ∀ c a b, conjugates (C j c a b) (C i c a b))
    (not_symmetric : shape ≠ .symmetric) :
    ∀ s ∈ CellSuprema.sup_complex M (fun N => backendTable M N 2) Lr Lz F0 H shape C l,
      s.IsFin ∧ (s.val = 0 ∨ 1 / 10 ^ 90 ≤ s.val) ∧
      ((∀ h, (H h).2 = l → ∀ c a b, ¬ nonzero (C h c a b)) → s.val = 0) ∧
      (SmallProducts d os K → ∀ h, (H h).2 = l ∨ (H h).2 = -l → ∀ c a b, FinC (C h c a b)) ∧
      ∀ l' : ℤ, l' = l ∨ l' = -l →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α : ℝ,
        let F : ℕ → ℂ := fun c => fieldAt (fun h => ((H h).1, 0)) (fun a => φ (Fin.castLE (by omega) a)) ψ
          (fun h a b => if (H h).2 = l' then coefficient C c h a b else 0) x y α 0
        (shape = .vector → Real.sqrt (∑ c : Fin 3, ‖F c.val‖ ^ 2) ≤ s.val) ∧
        (shape = .matrix → ∀ v : Fin 3 → ℂ,
          Real.sqrt (∑ r : Fin 3, ‖∑ t : Fin 3, F (3 * r.val + t.val) * v t‖ ^ 2) ≤
            s.val * Real.sqrt (∑ t, ‖v t‖ ^ 2)) :=
  CellSuprema.sup_complex.contract M _ d os K Lr Lz F0 H shape C l φ ψ (fun N => backendTable_encloses M N 2) object
    mirror conj not_symmetric

/-- The table of `BallBackend.table` can return: the roots of unity for `N = 1` (the numbers 1 and 0) have a result. So
the hypothesis `ran` of `roots_of_unity.backend_contract` can hold. -/
theorem roots_of_unity.backend_example (M : ArithModel) :
    ∃ out, out ∈ roots_of_unity M 1 (backendTable M 1 2) := by
  have one : IsFloat64 (1 : ℝ) := by
    have h := isFloat64_dyadic (m := 1) (e := 0) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  have zero : IsFloat64 (0 : ℝ) := by
    have h := isFloat64_dyadic (m := 0) (e := 0) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  let V : Fin 1 → Fin 2 → Arb := fun _ j => ⟨if j = 0 then 1 else 0, 0, le_rfl⟩
  have contains : ∀ i j, (V i j).Contains (exactRoots 1 (i, j)) := by
    intro i j
    have i0 : i = 0 := Subsingleton.elim _ _
    subst i0
    fin_cases j
    all_goals simp [V, Arb.Contains, exactRoots]
  -- the entries of the run: the exact words, and for the number 1 the smallest radius
  have tiny : |(1 / 10 ^ 320 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) (le_trans one_le_two two_le_omegaMax)
  obtain ⟨tf, tv⟩ := lit_val M tiny
  have t0 : 0 ≤ (lit M (1 / 10 ^ 320)).val := tv ▸ rn_nonneg M (by positivity)
  have t99 : (lit M (1 / 10 ^ 320)).val ≤ 2 ^ (-100 : ℤ) := by
    rw [tv]
    have h := (abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 320))).2
    have a : (1 / 10 ^ 320 : ℝ) ≤ 2 ^ (-102 : ℤ) := by
      rw [zpow_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc (2 : ℝ) ^ (102 : ℤ) ≤ 10 ^ 102 := by
            rw [show (102 : ℤ) = ((102 : ℕ) : ℤ) by rfl, zpow_natCast]; gcongr; norm_num
        _ ≤ 10 ^ 320 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have b : etaMin ≤ 2 ^ (-102 : ℤ) := by rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have c : u * |(1 / 10 ^ 320 : ℝ)| ≤ 2 ^ (-102 : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans (mul_le_of_le_one_left (by positivity) ?_) a
      rw [u_eq]; norm_num
    have d : (2 : ℝ) ^ (-102 : ℤ) + 2 ^ (-102 : ℤ) + 2 ^ (-102 : ℤ) ≤ 2 ^ (-100 : ℤ) := by norm_num
    have n := etaMin_nonneg
    generalize (1 / 10 ^ 320 : ℝ) = y at h a c ⊢
    generalize (2 : ℝ) ^ (-102 : ℤ) = q at a b c d
    generalize (2 : ℝ) ^ (-100 : ℤ) = w at d ⊢
    linarith
  have c0 : float64Zero.IsFin := trivial
  have p53 : float64Pow2Neg53.IsFin := trivial
  have zv : float64Zero.val = 0 := rfl
  -- a product and a sum with the number 0
  have mul0 : ∀ y : Float64Val, y.IsFin → (M.mul_rn float64Zero y).IsFin ∧ (M.mul_rn float64Zero y).val = 0 := by
    intro y hy
    have f : (M.mul_rn float64Zero y).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨c0, hy, abs_rn_le_omegaMax M ?_⟩
      rw [zv, zero_mul, abs_zero]; linarith only [two_le_omegaMax]
    exact ⟨f, by rw [mul_rn_val M f, zv, zero_mul, rn_zero]⟩
  have c50 : (lit M (1 + 2 ^ (-50 : ℤ))).IsFin := by
    refine (lit_val M ?_).1
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) two_le_omegaMax
  obtain ⟨m0, mv⟩ := mul0 _ c50
  set t := lit M (1 / 10 ^ 320) with ht
  set rad := M.add_rn (M.mul_rn float64Zero (lit M (1 + 2 ^ (-50 : ℤ)))) t with hrad
  have radv : M.rn ((M.mul_rn float64Zero (lit M (1 + 2 ^ (-50 : ℤ)))).val + t.val) = t.val := by
    rw [mv, zero_add, tv]
    exact rn_of_isFloat64 M ⟨M.rn_mem _, abs_rn_le_omegaMax M tiny⟩
  have radf : rad.IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨m0, tf, ?_⟩
    rw [radv, tv]
    exact abs_rn_le_omegaMax M tiny
  have radval : rad.val = t.val := by rw [hrad, add_rn_val M radf, radv]
  let h1 : Float64Val := .finite 1 one
  have h1v : h1.val = 1 := rfl
  have h1f : h1.IsFin := trivial
  -- the two entries
  let a : Fin 1 → Fin 2 → RealBall := fun _ j => if j = 0 then ⟨h1, float64Zero, rad⟩ else exactBall float64Zero
  have normalised : ∀ h : Float64Val, h.IsFin → NormalisedTest M h float64Zero := by
    intro h hh
    have f : (M.mul_rn float64Pow2Neg53 h.abs).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨p53, isFin_abs_iff.2 hh, abs_rn_le_omegaMax M ?_⟩
      obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
      rw [val_abs]
      show abs ((2 : ℝ) ^ (-53 : ℤ) * abs v) ≤ omegaMax
      rw [abs_mul, abs_abs, abs_of_nonneg (zpow_nonneg zero_le_two _)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)) hv.2
    have v := mul_rn_val M f
    have nn : 0 ≤ (M.mul_rn float64Pow2Neg53 h.abs).val := by
      rw [v, val_abs]
      exact rn_nonneg M (mul_nonneg (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity) (abs_nonneg _))
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin f
    rw [ew] at nn
    show leF float64Zero.abs (M.mul_rn float64Pow2Neg53 h.abs)
    rw [ew]
    have : float64Zero.abs = float64Zero := by simp [float64Zero, Float64Val.abs]
    rw [this]
    exact nn
  have le0 : ∀ r : Float64Val, r.IsFin → 0 ≤ r.val → leF float64Zero r := by
    intro r hr h
    obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hr
    exact h
  have test : ∀ i j, BackendTableTest M (a i j) := by
    intro i j
    fin_cases j
    · exact ⟨h1f, c0, radf, normalised _ h1f, le0 _ radf (radval ▸ t0)⟩
    · exact ⟨c0, c0, c0, normalised _ c0, le0 _ c0 (le_of_eq zv.symm)⟩
  have entry : ∀ i j, a i j ∈ arith.backends.BallBackend.table.entry M (V i j) := by
    intro i j
    rw [arith.backends.BallBackend.table.entry_def]
    fin_cases j
    · have nz : ¬ ((V i 0).mid = 0 ∧ (V i 0).rad = 0) := by simp [V]
      rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, if_neg nz]
      refine Prog.mem_bind.2 ⟨h1, ?_, Prog.mem_bind.2 ⟨⟨0, 0, le_rfl⟩, Prog.mem_any.2 ?_, Prog.mem_bind.2
        ⟨float64Zero, ?_, Prog.mem_bind.2 ⟨0, Prog.mem_any.2 ?_, Prog.mem_bind.2 ⟨float64Zero, ?_, ?_⟩⟩⟩⟩⟩
      · exact Arb.self_mem_floatL3 h1
      · intro s hs
        have e : s = 1 := by
          have h : |s - 1| ≤ 0 := hs
          have := abs_nonpos_iff.1 h
          linarith
        show |s - h1.val - 0| ≤ 0
        rw [e, h1v]; norm_num
      · exact Arb.self_mem_floatL3 float64Zero
      · intro s hs
        have e : s = 1 := by
          have h : |s - 1| ≤ 0 := hs
          have := abs_nonpos_iff.1 h
          linarith
        rw [e, h1v, zv]; norm_num
      · exact Arb.self_mem_floatL3 float64Zero
      · exact Prog.mem_pure.2 rfl
    · have z : (V i 1).mid = 0 ∧ (V i 1).rad = 0 := by simp [V]
      rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, if_pos z]
      exact Prog.mem_pure.2 rfl
  have run : (show BallMat .real 1 2 from a) ∈ arith.backends.BallBackend.table M V := by
    rw [arith.backends.BallBackend.table_def]
    refine Prog.mem_bind.2 ⟨a, Prog.mem_each.2 fun i => Prog.mem_each.2 fun j => entry i j, ?_⟩
    exact Prog.mem_bind.2 ⟨(), Prog.mem_require.2 test, Prog.mem_pure.2 rfl⟩
  refine roots_of_unity.exists_result M one_pos _ ⟨fun p => a p.1 p.2, ?_, fun p => ?_⟩
  · unfold backendTable
    exact Prog.mem_bind.2 ⟨V, Prog.mem_any.2 contains, Prog.mem_bind.2 ⟨_, run, Prog.mem_pure.2 rfl⟩⟩
  · have t99' : t.val ≤ 2 ^ (-99 : ℤ) := t99.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    obtain ⟨i, j⟩ := p
    fin_cases j
    · exact ⟨radf, radval ▸ t99'⟩
    · exact ⟨c0, show (0 : ℝ) ≤ 2 ^ (-99 : ℤ) by positivity⟩

end cells.suprema

#print axioms cells.suprema.backendTable_encloses
#print axioms cells.suprema.backendNumber_contains
#print axioms cells.suprema.roots_of_unity.backend_contract
#print axioms cells.suprema.sampled_bound.backend_contract
#print axioms cells.suprema.SupObject.of_init_backend
#print axioms cells.suprema.CellSuprema.sup.backend_contract
#print axioms cells.suprema.CellSuprema.sup_complex.backend_contract
#print axioms cells.suprema.roots_of_unity.backend_example
