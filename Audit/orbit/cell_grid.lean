import Audit.bounds.arb_tables
import Audit.arith.kernels.balls

/-!
# `orbit/cell_grid.py`

Page: `cell_grid.md`. So far one step of `CellGrid.table` (the common error `eta`, lines 192-193) and one step of
`CellGrid.weights` (the product of the weights, line 297, and the combined error `E`, line 300).

`CellGrid.table` uses the same lemma on `eta` as `bounds.arb_tables.band_table`; it stands there. The supporting theorems about
these lines of the program (RND-23 V2, RND-24, RND-310) say less or speak of other numbers: `eta` is proved there
without the part `e*` of the low words, and `E` is proved for `upDouble` weights.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common

namespace orbit.cell_grid

open bounds.arb_tables arith.kernels.balls

/-! ### Numbers that are `≥ 0` or `+∞` -/

/-- `x` is `+∞`, or finite and `≥ 0`: never "not a number". -/
def InfOrNonneg (x : Float64Val) : Prop := x = .posInf ∨ x.IsFin ∧ 0 ≤ x.val

lemma InfOrNonneg.of_fin {x : Float64Val} (h : InfOrNonneg x) (f : x.IsFin) : 0 ≤ x.val := by
  rcases h with rfl | h
  · exact f.elim
  · exact h.2

private lemma inn_finite {v : ℝ} (hv : IsFloat64 v) (v0 : 0 ≤ v) : InfOrNonneg (.finite v hv) := Or.inr ⟨trivial, v0⟩

private lemma inn_lit (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : InfOrNonneg (lit M x) := by
  unfold lit roundRNVal
  split_ifs with h1 h2
  · exact inn_finite _ (rn_nonneg M hx)
  · exact Or.inl rfl
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

private lemma inn_add (M : ArithModel) {a b : Float64Val} (ha : InfOrNonneg a) (hb : InfOrNonneg b) :
    InfOrNonneg (M.add_rn a b) := by
  rw [M.add_rn_eq]
  rcases ha with rfl | ⟨af, a0⟩ <;> rcases hb with rfl | ⟨bf, b0⟩
  · exact Or.inl rfl
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin bf; exact Or.inl rfl
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin af; exact Or.inl rfl
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin af
    obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin bf
    exact inn_lit M (add_nonneg a0 b0)

/-- A product of two finite numbers `≥ 0`. -/
private lemma inn_mul (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (a0 : 0 ≤ a.val) (bf : b.IsFin)
    (b0 : 0 ≤ b.val) : InfOrNonneg (M.mul_rn a b) := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin af
  obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin bf
  rw [mul_rn_fin]; exact inn_lit M (mul_nonneg a0 b0)

/-- A product of a number `≥ 0` or `+∞` with a finite number `> 0`. -/
private lemma inn_mul_pos (M : ArithModel) {a : Float64Val} {w : ℝ} (hw : IsFloat64 w) (w0 : 0 < w)
    (ha : InfOrNonneg a) : InfOrNonneg (M.mul_rn a (.finite w hw)) := by
  rcases ha with rfl | ⟨af, a0⟩
  · rw [M.mul_rn_eq]
    refine Or.inl ?_
    simp only [ieeeMul]
    rw [if_neg w0.ne', if_pos w0]
  · exact inn_mul M af a0 trivial w0.le

/-! ### `CellGrid.table` -/

/-- The step of `orbit.cell_grid.CellGrid.table` at lines 186-193: the table with its words, `start` 0, `kappa` and `eta`.
The entries `(order, function, node)` are the triples of `basis_table_on_cell`, put on the card by `ball_on_card`, which
are not part of this step. -/
noncomputable irreducible_def CellGrid.table (M : ArithModel) {n_orders F n : ℕ}
    (hi lo rad : Fin n_orders → Fin F → Fin n → Float64Val) : Prog (BandTable n_orders F n) := do
  let eta ← band_eta M (fun e : Fin n_orders × Fin F × Fin n => hi e.1 e.2.1 e.2.2) (fun e => rad e.1 e.2.1 e.2.2)
  pure ⟨hi, lo, fun _ => 0, table_kappa M, eta⟩

theorem CellGrid.table.exists_result (M : ArithModel) {n_orders F n : ℕ} (no : 0 < n_orders) (nF : 0 < F)
    (nn : 0 < n) (hi lo rad : Fin n_orders → Fin F → Fin n → Float64Val) : ∃ B, B ∈ CellGrid.table M hi lo rad := by
  have : Nonempty (Fin n_orders × Fin F × Fin n) := ⟨(⟨0, no⟩, ⟨0, nF⟩, ⟨0, nn⟩)⟩
  rw [CellGrid.table_def]
  exact Prog.exists_bind (band_eta.exists_result M _ _) fun _ _ => Prog.exists_pure _

/-- With radii that are not "not a number", `eta` is `≥ 0` or `+∞`. -/
private lemma eta_inn (M : ArithModel) {ι : Type} [Fintype ι] (h rad : ι → Float64Val) (h_fin : ∀ i, (h i).IsFin)
    (rad0 : ∀ i, InfOrNonneg (rad i)) (eta : Float64Val) (out : eta ∈ band_eta M h rad) : InfOrNonneg eta := by
  have κdbl : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have κeq : table_kappa M = .finite _ κdbl := roundRNVal_eq_self M κdbl
  have m8dbl : IsFloat64 (1 - (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_sub_pow2_neg50
  have m8eq : lit M (1 - 2 ^ (-50 : ℤ)) = .finite _ m8dbl := roundRNVal_eq_self M m8dbl
  have p8dbl : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8dbl := roundRNVal_eq_self M p8dbl
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have c_inn : ∀ i c, c ∈ Assume.torch.maximum
      (M.sub_rn (rad i) (M.mul_rn (M.mul_rn (table_kappa M) (h i).abs) (lit M (1 - 2 ^ (-50 : ℤ))))) float64Zero →
      InfOrNonneg c := by
    intro i c hc
    obtain ⟨hv, hhv, he⟩ := exists_finite_of_isFin (h_fin i)
    have habs : (h i).abs = .finite |hv| (isFloat64_abs hhv) := by rw [he]; rfl
    have κh : 0 ≤ (2 : ℝ) ^ (-104 : ℤ) * |hv| := mul_nonneg (by positivity) (abs_nonneg _)
    have κh_le : (2 : ℝ) ^ (-104 : ℤ) * |hv| ≤ omegaMax :=
      le_trans (mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))) hhv.2
    have a1 := lit_val M (x := 2 ^ (-104 : ℤ) * |hv|) (by rwa [abs_of_nonneg κh])
    obtain ⟨a, ha, ae⟩ := exists_finite_of_isFin a1.1
    have a0 : 0 ≤ a := by
      have := a1.2; rw [ae] at this; change a = _ at this; rw [this]; exact rn_nonneg M κh
    have am0 : 0 ≤ a * (1 - 2 ^ (-50 : ℤ)) := mul_nonneg a0 (by norm_num)
    have am_le : a * (1 - 2 ^ (-50 : ℤ)) ≤ a := mul_le_of_le_one_right a0 (sub_le_self _ (by positivity))
    have b1 := lit_val M (x := a * (1 - 2 ^ (-50 : ℤ)))
      (by rw [abs_of_nonneg am0]; exact am_le.trans (le_trans (le_abs_self a) ha.2))
    obtain ⟨y, hy, ye⟩ := exists_finite_of_isFin b1.1
    have y0 : 0 ≤ y := by
      have := b1.2; rw [ye] at this; change y = _ at this; rw [this]; exact rn_nonneg M am0
    have s : M.mul_rn (M.mul_rn (table_kappa M) (h i).abs) (lit M (1 - 2 ^ (-50 : ℤ))) = .finite y hy := by
      rw [κeq, habs, mul_rn_fin, ae, m8eq, mul_rn_fin, ye]
    rw [s] at hc
    obtain ⟨⟨k, hk⟩, c2⟩ := hc
    set x := M.sub_rn (rad i) (.finite y hy) with hx
    -- `x` is finite or `+∞`
    have xcase : x = .posInf ∨ x.IsFin := by
      rcases rad0 i with hr | ⟨rf, r0⟩
      · left; rw [hx, hr, M.sub_rn_eq]; rfl
      · right
        obtain ⟨rv, hrv, re⟩ := exists_finite_of_isFin rf
        rw [re] at r0
        change 0 ≤ rv at r0
        have diff : |rv - y| ≤ omegaMax := by
          have h1 : y ≤ omegaMax := le_trans (le_abs_self y) hy.2
          have h2 : rv ≤ omegaMax := le_trans (le_abs_self rv) hrv.2
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [hx, re, sub_rn_fin]; exact (lit_val M diff).1
    have zz : float64Zero = .finite 0 z0 := rfl
    have nn : c ≠ .nan := by
      rintro rfl
      rcases c2 with - | c2
      · fin_cases k
        · change Float64Val.nan = x at hk
          rcases xcase with hx | hx <;> rw [← hk] at hx
          · exact Float64Val.noConfusion hx
          · exact hx
        · change Float64Val.nan = float64Zero at hk
          exact Float64Val.noConfusion (hk.trans zz)
      · have := c2 1
        change Float64Val.le float64Zero .nan at this
        rw [zz] at this; exact this
    have ge : float64Zero.le c := by
      rcases c2 with h | h
      · exact (nn h).elim
      · exact h 1
    rw [zz] at ge
    rcases hc : c with ⟨cv, hcv⟩ | _ | _ | _
    · rw [hc] at ge; exact Or.inr ⟨trivial, ge⟩
    · exact Or.inl rfl
    · rw [hc] at ge; exact ge.elim
    · exact (nn hc).elim
  rw [band_eta_def] at out
  obtain ⟨c, hc, z, hz, rfl⟩ := out
  obtain ⟨k, hk⟩ := hz.1
  change z = c ((Fintype.equivFin ι).symm k) at hk
  have zinn : InfOrNonneg z := hk ▸ c_inn _ _ (hc _)
  rw [p8eq]
  exact inn_mul_pos M p8dbl (by positivity) zinn

/-- `CellGrid.table`, the step on `eta`. `T` are the exact entries. Assumed, with their suppliers:
* `h_fin`, `low`, `rad0`: the tests of `ball_on_card` (lines 32-42): high words finite, `|lo| ≤ RN(u |hi|)`, radius
  not negative and not "not a number" (`+∞` passes);
* `reserve`: a finite radius exceeds `|T - hi - lo|` by `2 etaMin` and is at least `2024 etaMin`
  (`basis_table_on_cell`, `orbit/tables.py:163-180`, with `arb_to_ball`).
1. `eta` is `+∞` or a finite number `≥ 0`. 2. If it is finite, the table stands for `T`
(`BandTable.Of`: `RN(eta (1 + 8u)) ≥ (1 + 2u) η₀ + e*`) and `|T - (hi + lo)| ≤ κ |hi| + eta`. 3. All starts are 0.
4. A slab of nodes keeps `eta`, and 2. holds for it. -/
theorem CellGrid.table.contract (M : ArithModel) {n_orders F n : ℕ}
    (hi lo rad : Fin n_orders → Fin F → Fin n → Float64Val) (T : Fin n_orders → Fin F → Fin n → ℝ)
    (h_fin : ∀ o f i, (hi o f i).IsFin) (low : ∀ o f i, NormalisedTest M (hi o f i) (lo o f i))
    (rad0 : ∀ o f i, NonNegOrInf (rad o f i) ∧ rad o f i ≠ .nan)
    (reserve : ∀ o f i, (rad o f i).IsFin →
      |T o f i - (hi o f i).val - (lo o f i).val| + 2 * etaMin ≤ (rad o f i).val ∧ 2024 * etaMin ≤ (rad o f i).val)
    (B : BandTable n_orders F n) (out : B ∈ CellGrid.table M hi lo rad) :
    (B.eta = .posInf ∨ B.eta.IsFin ∧ 0 ≤ B.eta.val) ∧
    (B.eta.IsFin →
      (∀ o f i, |T o f i - ((B.hi o f i).val + (B.lo o f i).val)| ≤
        2 ^ (-104 : ℤ) * |(B.hi o f i).val| + B.eta.val) ∧ B.Of M T ∧
      ∀ {J : Type} (pick : J → Fin n_orders × Fin F × Fin n),
        EtaReserve M (fun j => B.hi (pick j).1 (pick j).2.1 (pick j).2.2)
          (fun j => B.lo (pick j).1 (pick j).2.1 (pick j).2.2)
          (fun j => T (pick j).1 (pick j).2.1 (pick j).2.2) B.eta) ∧
    (∀ i, B.start i = 0) ∧
    (B.hi = hi ∧ B.lo = lo ∧ B.kappa.val = 2 ^ (-104 : ℤ)) ∧
    (B.eta.IsFin → ∀ {m : ℕ} (node : Fin m → Fin n),
      (⟨fun o f i => B.hi o f (node i), fun o f i => B.lo o f (node i), fun i => B.start (node i), B.kappa, B.eta⟩ :
        BandTable n_orders F m).Of M fun o f i => T o f (node i)) := by
  rw [CellGrid.table_def] at out
  obtain ⟨eta, heta, rfl⟩ := out
  have κdbl : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have κeq : table_kappa M = .finite _ κdbl := roundRNVal_eq_self M κdbl
  have κval : (table_kappa M).val = 2 ^ (-104 : ℤ) := by rw [κeq]; rfl
  have inn : ∀ o f i, InfOrNonneg (rad o f i) := by
    intro o f i
    obtain ⟨h0, hn⟩ := rad0 o f i
    rcases h : rad o f i with ⟨v, hv⟩ | _ | _ | _
    · rw [h] at h0; exact Or.inr ⟨trivial, h0.2 trivial⟩
    · exact Or.inl rfl
    · rw [h] at h0; exact (h0.1 rfl).elim
    · exact (hn h).elim
  have sign : InfOrNonneg eta :=
    eta_inn M (ι := Fin n_orders × Fin F × Fin n) _ _ (fun e => h_fin e.1 e.2.1 e.2.2)
      (fun e => inn e.1 e.2.1 e.2.2) eta heta
  have core := fun fin : eta.IsFin => band_eta.contract M
    (fun e : Fin n_orders × Fin F × Fin n => hi e.1 e.2.1 e.2.2) (fun e : Fin n_orders × Fin F × Fin n => lo e.1 e.2.1 e.2.2)
    (fun e : Fin n_orders × Fin F × Fin n => rad e.1 e.2.1 e.2.2)
    (fun e : Fin n_orders × Fin F × Fin n => T e.1 e.2.1 e.2.2) eta (fun e => h_fin e.1 e.2.1 e.2.2)
    (fun e => low e.1 e.2.1 e.2.2) (fun e => (rad0 e.1 e.2.1 e.2.2).1) (fun e => reserve e.1 e.2.1 e.2.2) heta fin
  have full : eta.IsFin → EtaReserve M (fun e : Fin n_orders × Fin F × Fin n => hi e.1 e.2.1 e.2.2)
      (fun e : Fin n_orders × Fin F × Fin n => lo e.1 e.2.1 e.2.2)
      (fun e : Fin n_orders × Fin F × Fin n => T e.1 e.2.1 e.2.2) eta := fun fin => by
    obtain ⟨-, -, η₀, e, η00, e01, ez, c3, -, parts⟩ := core fin
    exact etaReserve_of M η00 e01 ez c3 fun i => ⟨(parts i).2.2.1, (parts i).2.2.2⟩
  have of : eta.IsFin → ∀ {m : ℕ} (node : Fin m → Fin n),
      (⟨fun o f i => hi o f (node i), fun o f i => lo o f (node i), fun _ => 0, table_kappa M, eta⟩ :
        BandTable n_orders F m).Of M fun o f i => T o f (node i) := by
    intro fin m node
    obtain ⟨eta0, -, η₀, e, η00, e01, -, c3, -, parts⟩ := core fin
    refine ⟨⟨by rw [κeq]; trivial, by change 0 ≤ (table_kappa M).val; rw [κval]; positivity, ?_⟩,
      ⟨fin, eta0⟩, η₀, e, η00, ?_, c3, fun o f i => ?_⟩
    · change (table_kappa M).val < _
      rw [κval]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    · rcases e01 with h | h <;> rw [h]
      exact div_nonneg etaMin_nonneg zero_le_two
    · have p := parts (o, f, node i)
      refine ⟨h_fin o f (node i), p.1, p.2.1, p.2.2.1, ?_⟩
      change _ ≤ (table_kappa M).val * _ + _
      rw [κval]; exact p.2.2.2
  refine ⟨sign, fun fin => ⟨fun o f i => ?_, of fin id, fun pick => (full fin).part pick⟩, fun _ => rfl, ⟨rfl, rfl, κval⟩,
    fun fin m node => of fin node⟩
  have := (core fin).2.1 (o, f, i)
  rwa [sub_add_eq_sub_sub]

/-! ### `CellGrid.weights` -/

/-- The step of `orbit.cell_grid.CellGrid.weights` at lines 297-300. `wt`, `wx` are the balls of the radial weights (of
the slab) and of the angular weights, `Et`, `Ex` their errors. The product of the balls is that of the card
(`ball_mul_RR`); node `(i, j)` stands at place `i N₂ + j`. -/
noncomputable irreducible_def CellGrid.weights (M : ArithModel) {n m : ℕ} (wt : Fin n → RealBall) (Et : Float64Val)
    (wx : Fin m → RealBall) (Ex : Float64Val) : Prog ((Fin (n * m) → RealBall) × Float64Val) := do
  Prog.require (Et.IsFin ∧ Ex.IsFin ∧ 0 ≤ Et.val ∧ 0 ≤ Ex.val)
  pure (fun p => ball_mul_RR M (wt (finProdFinEquiv.symm p).1) (wx (finProdFinEquiv.symm p).2),
    M.mul_rn (M.add_rn (M.add_rn Et Ex) (M.mul_rn Et Ex)) (lit M (1 + 2 ^ (-50 : ℤ))))

/-- There is a result if the errors pass the test of line 298. -/
theorem CellGrid.weights.exists_result (M : ArithModel) {n m : ℕ} (wt : Fin n → RealBall) (Et : Float64Val)
    (wx : Fin m → RealBall) (Ex : Float64Val) (test : Et.IsFin ∧ Ex.IsFin ∧ 0 ≤ Et.val ∧ 0 ≤ Ex.val) :
    ∃ r, r ∈ CellGrid.weights M wt Et wx Ex := by
  rw [CellGrid.weights_def]
  exact Prog.exists_bind (Prog.exists_require test) fun _ _ => Prog.exists_pure _

/-- The bound for the two roundings of `E`, for errors `a`, `b` whose product does not underflow. -/
private lemma combined_bound (M : ArithModel) {Et Ex : Float64Val} (tf : Et.IsFin) (xf : Ex.IsFin)
    (a0 : 0 ≤ Et.val) (b0 : 0 ≤ Ex.val)
    (noUF : Et.val * Ex.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Et.val * Ex.val) :
    let E := M.mul_rn (M.add_rn (M.add_rn Et Ex) (M.mul_rn Et Ex)) (lit M (1 + 2 ^ (-50 : ℤ)))
    InfOrNonneg E ∧ (E.IsFin → Et.val + Ex.val + Et.val * Ex.val ≤ E.val) := by
  intro E
  have u0 : 0 ≤ u := u_nonneg
  have usmall : u ≤ 1 / 1000000 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have p8dbl : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8dbl := roundRNVal_eq_self M p8dbl
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have sinn : InfOrNonneg (M.add_rn Et Ex) := inn_add M (Or.inr ⟨tf, a0⟩) (Or.inr ⟨xf, b0⟩)
  have pinn : InfOrNonneg (M.mul_rn Et Ex) := inn_mul M tf a0 xf b0
  have tinn : InfOrNonneg (M.add_rn (M.add_rn Et Ex) (M.mul_rn Et Ex)) := inn_add M sinn pinn
  have Einn : InfOrNonneg E := by
    change InfOrNonneg (M.mul_rn _ (lit M (1 + 2 ^ (-50 : ℤ))))
    rw [p8eq]; exact inn_mul_pos M p8dbl (by positivity) tinn
  refine ⟨Einn, fun fin => ?_⟩
  have tfin : (M.add_rn (M.add_rn Et Ex) (M.mul_rn Et Ex)).IsFin := (mul_rn_isFin_args M fin).1
  have sfin := (add_rn_isFin_args M tfin).1
  have pfin := (add_rn_isFin_args M tfin).2
  have s0 := sinn.of_fin sfin
  have p0 := pinn.of_fin pfin
  have t0 := tinn.of_fin tfin
  set a := Et.val with ha
  set b := Ex.val with hb
  have sval : (M.add_rn Et Ex).val = M.rn (a + b) := add_rn_val M sfin
  have pval : (M.mul_rn Et Ex).val = M.rn (a * b) := mul_rn_val M pfin
  set t := (M.add_rn (M.add_rn Et Ex) (M.mul_rn Et Ex)).val with ht
  have tval : t = M.rn (M.rn (a + b) + M.rn (a * b)) := by rw [ht, add_rn_val M tfin, sval, pval]
  have Eval : E.val = M.rn (t * (1 + 2 ^ (-50 : ℤ))) := by
    change (M.mul_rn _ (lit M (1 + 2 ^ (-50 : ℤ)))).val = _
    rw [mul_rn_val M fin, p8eq, ← ht]; rfl
  have adbl : IsFloat64Unbounded a := isFloat64Unbounded_val tf
  have bdbl : IsFloat64Unbounded b := isFloat64Unbounded_val xf
  have tdbl : IsFloat64Unbounded t := isFloat64Unbounded_val tfin
  have tE : t ≤ E.val := by
    rw [Eval]; exact le_rn_of_le M tdbl (le_mul_of_one_le_right t0 (by rw [e8]; linarith))
  rcases lt_or_ge t ((2 : ℝ) ^ (-1022 : ℤ)) with small | large
  · -- all sums are exact, and the product is 0
    have ab0 : a * b = 0 := by
      refine noUF.resolve_right fun big => ?_
      have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (a * b) := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) big
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ t := by
        rw [tval]
        exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num))
          (p1.trans (le_add_of_nonneg_left (rn_nonneg M (add_nonneg a0 b0))))
      linarith
    have ts : t = M.rn (a + b) := by rw [tval, ab0, rn_zero, add_zero, rn_rn]
    have sm : a + b < (2 : ℝ) ^ (-1022 : ℤ) := by
      by_contra c
      have := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (not_lt.1 c)
      linarith
    have ex : M.rn (a + b) = a + b := rn_of_unbounded M
      (isFloat64Unbounded_add_of_small adbl bdbl (by rwa [abs_of_nonneg (add_nonneg a0 b0)]))
    rw [ab0, add_zero]; rw [ts, ex] at tE; exact tE
  -- a normal `t`: each rounding loses at most `1 - u`
  have S0 : 0 ≤ a + b + a * b := add_nonneg (add_nonneg a0 b0) (mul_nonneg a0 b0)
  have low : (1 - u) * (a + b) ≤ M.rn (a + b) := rn_add_ge M adbl bdbl (add_nonneg a0 b0)
  have plow : (1 - u) * (a * b) ≤ M.rn (a * b) := by
    rcases noUF with h | h
    · rw [h, rn_zero, mul_zero]
    · exact rn_ge_of_normal M h
  have tlow : (1 - u) * ((1 - u) * (a + b + a * b)) ≤ t := by
    have h := rn_add_ge M (M.rn_mem (a + b)) (M.rn_mem (a * b))
      (add_nonneg (rn_nonneg M (add_nonneg a0 b0)) (rn_nonneg M (mul_nonneg a0 b0)))
    rw [← tval] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h
    rw [mul_add]; exact add_le_add low plow
  have t1 : t ≤ t * (1 + 2 ^ (-50 : ℤ)) := le_mul_of_one_le_right t0 (by rw [e8]; linarith)
  have Elow : (1 - u) * (t * (1 + 8 * u)) ≤ E.val := by
    rw [Eval, ← e8]; exact rn_ge_of_normal M (large.trans t1)
  have fac : (1 : ℝ) ≤ (1 - u) * (1 + 8 * u) * ((1 - u) * (1 - u)) := by
    have h1 : 1 + 6 * u ≤ (1 - u) * (1 + 8 * u) := by nlinarith
    have h2 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by nlinarith
    have h3 : (1 : ℝ) ≤ (1 + 6 * u) * (1 - 2 * u) := by nlinarith
    exact h3.trans (mul_le_mul h1 h2 (by linarith) (le_trans (by linarith) h1))
  have k : 0 ≤ (1 - u) * (1 + 8 * u) := mul_nonneg (by linarith) (by linarith)
  calc a + b + a * b ≤ (1 - u) * (1 + 8 * u) * ((1 - u) * (1 - u)) * (a + b + a * b) :=
        le_mul_of_one_le_left S0 fac
    _ = (1 - u) * (1 + 8 * u) * ((1 - u) * ((1 - u) * (a + b + a * b))) := by ring
    _ ≤ (1 - u) * (1 + 8 * u) * t := mul_le_mul_of_nonneg_left tlow k
    _ = (1 - u) * (t * (1 + 8 * u)) := by ring
    _ ≤ _ := Elow

/-- What supplies `noUF` below: by conclusion 4 of `radial_weights_on_cell` and of `angular_weights_on_cell`
(`orbit/tables.md`; `orbit/tables.py:213-318`) each error is 0 or above `10^-86`. -/
theorem noUF_of_errors {a b : ℝ} (ha : a = 0 ∨ 1 / 10 ^ 86 < a) (hb : b = 0 ∨ 1 / 10 ^ 86 < b) :
    a * b = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ a * b := by
  rcases ha with rfl | ha
  · exact Or.inl (zero_mul _)
  rcases hb with rfl | hb
  · exact Or.inl (mul_zero _)
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 86 * (1 / 10 ^ 86) := by
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-600 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    -- the power is split: Lean does not evaluate an exponent above 256 by itself
    have e : (2 : ℝ) ^ (-600 : ℤ) = (1 / 2 ^ 200) ^ 3 := by
      rw [show (-600 : ℤ) = -((200 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) by norm_num, zpow_mul, zpow_neg, zpow_natCast,
        zpow_natCast, one_div]
    refine h2.trans (e.le.trans ?_)
    norm_num
  have p : (0 : ℝ) < 1 / 10 ^ 86 := by positivity
  exact Or.inr (h1.trans (mul_le_mul ha.le hb.le p.le (p.trans ha).le))

/-- `CellGrid.weights`, the step on the product and on `E`. `noUF`: the product `Et Ex` is 0 or does not underflow
(`noUF_of_errors`).
4. of the page: `Et`, `Ex` are finite and `≥ 0`. 1.: each ball encloses `W_i V_j`. `E` is `+∞` or a finite number with
`Et + Ex + Et Ex ≤ E`, so `|(1 + e_t)(1 + e_x) - 1| ≤ E` for all `|e_t| ≤ Et`, `|e_x| ≤ Ex`. -/
theorem CellGrid.weights.contract (M : ArithModel) {n m : ℕ} (wt : Fin n → RealBall) (Et : Float64Val)
    (wx : Fin m → RealBall) (Ex : Float64Val)
    (noUF : Et.val * Ex.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Et.val * Ex.val)
    (w : Fin (n * m) → RealBall) (E : Float64Val) (out : (w, E) ∈ CellGrid.weights M wt Et wx Ex) :
    (Et.IsFin ∧ Ex.IsFin ∧ 0 ≤ Et.val ∧ 0 ≤ Ex.val) ∧
    (∀ (i : Fin n) (j : Fin m) (W V : ℝ), Encloses (wt i) W → Encloses (wx j) V →
      Encloses (w (finProdFinEquiv (i, j))) (W * V)) ∧
    (E = .posInf ∨ E.IsFin ∧ 0 ≤ E.val) ∧
    (E.IsFin → Et.val + Ex.val + Et.val * Ex.val ≤ E.val ∧
      ∀ e_t e_x : ℝ, |e_t| ≤ Et.val → |e_x| ≤ Ex.val → |(1 + e_t) * (1 + e_x) - 1| ≤ E.val) := by
  rw [CellGrid.weights_def] at out
  obtain ⟨⟨⟩, test, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  obtain ⟨tf, xf, a0, b0⟩ := test
  have c := combined_bound M tf xf a0 b0 noUF
  refine ⟨⟨tf, xf, a0, b0⟩, fun i j W V hW hV => ?_, c.1, fun fin => ⟨c.2 fin, fun e_t e_x ht hx => ?_⟩⟩
  · simp only [Equiv.symm_apply_apply]
    exact (ball_mul_RR.contract M (wt i) (wx j)).1 W V hW hV
  refine le_trans ?_ (c.2 fin)
  have e : (1 + e_t) * (1 + e_x) - 1 = e_t + e_x + e_t * e_x := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht hx)) ?_)
  rw [abs_mul]
  exact mul_le_mul ht hx (abs_nonneg _) a0

/-! ### The assumptions can all hold -/

/-- `CellGrid.weights.contract`: errors 0. -/
example (M : ArithModel) : ∃ (Et Ex : Float64Val),
    (Et.val * Ex.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Et.val * Ex.val) ∧
    ∃ r, r ∈ CellGrid.weights M (n := 1) (m := 1) (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩) Et
      (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩) Ex :=
  ⟨float64Zero, float64Zero, Or.inl (mul_zero _),
    CellGrid.weights.exists_result M _ _ _ _ ⟨trivial, trivial, le_rfl, le_rfl⟩⟩

/-- `CellGrid.table.contract`: words 0, radius `+∞`, any exact entries. -/
example (M : ArithModel) (T : ℝ) :
    ∃ (hi lo rad : Fin 1 → Fin 1 → Fin 1 → Float64Val), (∀ o f i, (hi o f i).IsFin) ∧
      (∀ o f i, NormalisedTest M (hi o f i) (lo o f i)) ∧
      (∀ o f i, NonNegOrInf (rad o f i) ∧ rad o f i ≠ .nan) ∧
      (∀ o f i, (rad o f i).IsFin →
        |T - (hi o f i).val - (lo o f i).val| + 2 * etaMin ≤ (rad o f i).val ∧ 2024 * etaMin ≤ (rad o f i).val) ∧
      ∃ B, B ∈ CellGrid.table M hi lo rad := by
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have u53 : IsFloat64 ((2 : ℝ) ^ (-53 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have test : NormalisedTest M float64Zero float64Zero := by
    have a : (float64Zero).abs = .finite 0 z0 := by
      change Float64Val.finite |(0 : ℝ)| _ = _
      simp only [abs_zero]
    have p : float64Pow2Neg53 = .finite _ u53 := rfl
    unfold NormalisedTest
    rw [a, p, mul_rn_fin, mul_zero, show lit M 0 = .finite 0 z0 from roundRNVal_eq_self M z0]
    exact le_refl (0 : ℝ)
  refine ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ _ _ => .posInf, fun _ _ _ => trivial,
    fun _ _ _ => test, fun _ _ _ => ⟨⟨by simp, fun h => h.elim⟩, by simp⟩, fun _ _ _ h => h.elim,
    CellGrid.table.exists_result M one_pos one_pos one_pos _ _ _⟩

end orbit.cell_grid

#print axioms orbit.cell_grid.CellGrid.table.contract
#print axioms orbit.cell_grid.CellGrid.weights.contract
