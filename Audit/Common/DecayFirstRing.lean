import Audit.Common.MixedBound

/-!
# `decaying_enclosure` on a cell, with the first ring

`weights/functions.md`, `decaying_enclosure`. `decaying_enclosure.contract` (`weights/functions.lean`) takes as given
the pairs of `_derivative_hulls`, the fact `P_x(0, x) = 0`, the derivative `P_tx` of `P_x` in `t` and the bound of
`_mixed_bound`. `DecayFirstRing.decaying_on_cell` discharges all of them from the calls of `_derivative_hulls`
(order 1) and `_mixed_bound` and from the test of `_check_spline` on the first row of coefficients: the output bounds
the root of the page for the polynomial `P` of the cell and its two derivatives.
-/

open NSOrbit NSOrbit.KitFloat Common bounds.bernstein weights.functions MixedBound

namespace DecayFirstRing

/-- **`decaying_enclosure` at one point `(t, x)` of a cell, `t > 0`.** `run` is the call of `_derivative_hulls` with
order 1, `mrun` that of `_mixed_bound`, `mixed` its number for the cell. -/
theorem decaying_on_cell (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (FT FX : ℕ → Float64Val)
    (C : ℕ → ℕ → Float64Val) (rev : Bool)
    -- the data of the spline (`_check_spline`, data checks), as for the two calls
    (degT : T.d ≤ 12) (degX : X.d ≤ 12) (orderT : 1 ≤ T.d) (orderX : 1 ≤ X.d)
    (knotT : ∀ m, (FT m).IsFin ∧ (FT m).val = (T.k m : ℝ)) (knotX : ∀ m, (FX m).IsFin ∧ (FX m).val = (X.k m : ℝ))
    (C_fin : ∀ r < T.size, ∀ l < X.size, (sided rev X.size C r l).IsFin)
    (gapT : ∀ r < T.size - 1, T.k (r + 1) < T.k (r + T.d + 1) ∧ T.k (r + T.d + 1) - T.k (r + 1) ≤ 2)
    (gapX : ∀ l < X.size - 1, X.k (l + 1) < X.k (l + X.d + 1) ∧ X.k (l + X.d + 1) - X.k (l + 1) ≤ 2)
    (dataT : ∀ c, BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : ∀ n, BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    (sizeT : ∀ c, ∀ i ≤ 1, ∀ j ≤ T.d - i, ∀ r ≤ T.d - i,
      (exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).num < 2 ^ 1022 ∧
        ((exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).den : ℤ) < 2 ^ 1022)
    (sizeX : ∀ n, ∀ i ≤ 1, ∀ j ≤ X.d - i, ∀ r ≤ X.d - i,
      (exactWeight (X.deriv i).k (X.d - i) (X.mu n - i) (X.a n) (X.b n) j r).num < 2 ^ 1022 ∧
        ((exactWeight (X.deriv i).k (X.d - i) (X.mu n - i) (X.a n) (X.b n) j r).den : ℤ) < 2 ^ 1022)
    -- `_check_spline`, conclusion 6: the knots are clamped at `t = 0`, the first row of coefficients is constant
    (knot0 : T.k 0 = 0) (clamped : 0 < T.k (T.d + 1)) (first : ∀ l < X.size, C 0 l = C 0 0)
    -- the call of `_derivative_hulls` and that of `_mixed_bound`, monitors quiet
    {run : _derivative_hulls.Run T X} (call : run ∈ _derivative_hulls M T X FT FX C rev 1)
    (quiet : _derivative_hulls.Quiet M T X FT FX C rev 1 run)
    {mrun : MixedRun T X} (mcall : MixedIsRun M T X FT FX C rev mrun) (mquiet : MixedQuiet M T X FT FX mrun)
    (c : Fin nct) (n : Fin ncx) {mixed : Float64Val}
    (upper : mixed ∈ MidRad.upper M (k := .complex)
      (bernstein_hull.mid M mrun.hull c n, bernstein_hull.rad M mrun.hull c n))
    -- the left end `a` of the cell in `t` and the point
    {a : Float64Val} (a_fin : a.IsFin) (a_eq : a.val = (T.a c : ℝ)) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1)
    {t x : ℝ} (t_pos : 0 < t) (t_lo : (T.a c : ℝ) ≤ t) (t_hi : t ≤ T.b c) (x_lo : (X.a n : ℝ) ≤ x)
    (x_hi : x ≤ X.b n)
    -- the other operands, as in `decaying_enclosure.contract`
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (s Q : _root_.MidRad .real) (e1 : Float64Val) (e1_fin : e1.IsFin)
    (s_encloses : _root_.MidRad.Encloses s ((1 - t : ℝ) : ℂ))
    (Q_encloses : _root_.MidRad.Encloses Q ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))
    (Q_floor : Q.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ Q.2.val)
    -- nothing is lost by underflow (range monitor, lines 163 and 165)
    (kept_g : a ≠ float64Zero → ∀ v ∈ bounds.bernstein.MidRad.upper M (_derivative_hulls.pair M run 0 1 c n),
      Monitor.small (v.val * (_inverse_t M a).2.val) (M.mul_rn v (_inverse_t M a).2) = false)
    (kept_B : ∀ v ∈ bounds.bernstein.MidRad.upper M (_derivative_hulls.pair M run 0 1 c n),
      ∀ w ∈ bounds.bernstein.MidRad.upper M Q,
      let gX := open Classical in if a = float64Zero then mixed else M.mul_rn v (_inverse_t M a).2
      Monitor.small (w.val * gX.val) (M.mul_rn w gX) = false)
    {out : _root_.MidRad .real × Float64Val}
    (ecall : out ∈ decaying_enclosure M a add mul s Q (_derivative_hulls.pair M run 0 0 c n)
      (_derivative_hulls.pair M run 1 0 c n) (_derivative_hulls.pair M run 0 1 c n) e1 mixed) :
    let P : ℝ → ℝ → ℝ := fun t x => cellPoly T X (fun r l => (sided rev X.size C r l).val) c n t x
    out.1 = _derivative_hulls.pair M run 0 0 c n ∧ out.2 ≠ .negInf ∧
    (out.2.IsFin → 0 ≤ out.2.val ∧
      (1 + 60 * u) * Real.sqrt (((1 - t) * deriv (fun τ => P τ x) t - e1.val * P t x) ^ 2
        + (Real.sqrt (1 - x ^ 2)) ^ 2 * (deriv (fun y => P t y) x / t) ^ 2) ≤ out.2.val) := by
  intro P
  set F : ℕ → ℕ → ℝ := fun r l => (sided rev X.size C r l).val with hF
  have dX1 : BezierData (X.deriv 1).k (X.deriv 1).nk (X.deriv 1).d ((X.deriv 1).mu n) ((X.deriv 1).a n)
      ((X.deriv 1).b n) := (dataX n).deriv (by omega) (sizeX n 1 le_rfl)
  have dT1 : BezierData (T.deriv 1).k (T.deriv 1).nk (T.deriv 1).d ((T.deriv 1).mu c) ((T.deriv 1).a c)
      ((T.deriv 1).b c) := (dataT c).deriv (by omega) (sizeT c 1 le_rfl)
  have dT : ∀ i ≤ 1, BezierData (T.deriv i).k (T.deriv i).nk (T.deriv i).d ((T.deriv i).mu c)
      ((T.deriv i).a c) ((T.deriv i).b c) := fun i hi => (dataT c).deriv (by omega) (sizeT c i hi)
  have dX : ∀ j ≤ 1, BezierData (X.deriv j).k (X.deriv j).nk (X.deriv j).d ((X.deriv j).mu n)
      ((X.deriv j).a n) ((X.deriv j).b n) := fun j hj => (dataX n).deriv (by omega) (sizeX n j hj)
  -- the pairs of `_derivative_hulls` enclose `P`, `P_t`, `P_x`
  have enc : ∀ i j, i + j ≤ 1 → _root_.MidRad.Encloses (_derivative_hulls.pair M run i j c n)
      ((iteratedDeriv j (fun y => iteratedDeriv i (fun s => P s y) t) x : ℝ) : ℂ) := by
    intro i j hij
    have h := _derivative_hulls.contract M T X FT FX C rev 1 (by omega) degT degX orderT orderX knotT knotX C_fin
      (fun i hi r hr => by
        have i0 : i = 0 := by omega
        subst i0
        exact gapT r hr)
      (fun j hj l hl => by
        have j0 : j = 0 := by omega
        subst j0
        exact gapX l hl)
      dataT dataX sizeT sizeX call quiet i j hij c n
    exact h.2.2 t x t_lo t_hi x_lo x_hi
  have e00 : iteratedDeriv 0 (fun y => iteratedDeriv 0 (fun s => P s y) t) x = P t x := by
    simp only [iteratedDeriv_zero]
  have e10 : iteratedDeriv 0 (fun y => iteratedDeriv 1 (fun s => P s y) t) x = deriv (fun τ => P τ x) t := by
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
  have e01 : iteratedDeriv 1 (fun y => iteratedDeriv 0 (fun s => P s y) t) x = deriv (fun y => P t y) x := by
    simp only [iteratedDeriv_zero, iteratedDeriv_one]
  -- `P_x` as the polynomial of the differences in `x`
  set f : ℝ → ℝ := fun τ => cellPoly T (X.deriv 1) (diffX X F) c n τ x with hf
  set f' : ℝ → ℝ := fun τ => cellPoly (T.deriv 1) (X.deriv 1) (diffX X (diffT T F)) c n τ x with hf'
  have Px : ∀ τ, iteratedDeriv 1 (fun y => iteratedDeriv 0 (fun s => P s y) τ) x = f τ := fun τ =>
    iteratedDeriv_cellPoly T X F c n (p := 0) (q := 1) (Nat.zero_le _) orderX
      (fun i hi => dT i (by omega)) dX τ x
  have Ptx : ∀ τ, iteratedDeriv 1 (fun y => iteratedDeriv 1 (fun s => P s y) τ) x = f' τ := fun τ =>
    iteratedDeriv_cellPoly T X F c n (p := 1) (q := 1) orderT orderX dT dX τ x
  have D00 := enc 0 0 (by omega)
  rw [e00] at D00
  have D10 := enc 1 0 (by omega)
  rw [e10] at D10
  have D01 := enc 0 1 (by omega)
  rw [Px t] at D01
  -- the first ring
  have Px_zero : a.val = 0 → f 0 = 0 := by
    intro a0
    have ac : T.a c = 0 := by
      have h : ((T.a c : ℚ) : ℝ) = 0 := by rw [← a_eq]; exact a0
      exact_mod_cast h
    refine first_ring_zero T X F c n (dataT c) (dataX n) dX1 orderX ac knot0 clamped (fun l hl => ?_) x
    have pos : 0 < X.size := by omega
    have row : ∀ l < X.size, sided rev X.size C 0 l = C 0 0 := by
      intro l hl
      unfold sided
      refine first _ ?_
      split <;> omega
    change (sided rev X.size C 0 l).val = (sided rev X.size C 0 0).val
    rw [row l hl, row 0 pos]
  have Px_deriv : a.val = 0 → ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt f (f' τ) (Set.Icc 0 t) τ := fun _ τ _ =>
    (first_ring_deriv T X F c n (dataT c) dT1 dX1 orderT τ x).hasDerivWithinAt
  have bound : a.val = 0 → mixed.IsFin → ∀ τ ∈ Set.Icc 0 t, |f' τ| ≤ mixed.val := by
    intro a0 fin τ hτ
    have h := (mixed_bound.contract M T X FT FX C rev degT degX orderT orderX knotT knotX C_fin gapT gapX dataT
      dataX sizeT sizeX mcall mquiet c n upper).2 fin τ x (by rw [← a_eq, a0]; exact hτ.1) (hτ.2.trans t_hi)
      x_lo x_hi
    rwa [Ptx τ] at h
  obtain ⟨o1, o2, o3⟩ := decaying_enclosure.contract M a ops s Q _ _ _ e1 mixed (t := t) (x := x) (P00 := P t x)
    (P10 := deriv (fun τ => P τ x) t) (f := f) (f' := f') a_fin a_nonneg a_le_one (by rw [a_eq]; exact t_lo)
    t_pos e1_fin s_encloses Q_encloses Q_floor D00 D10 D01 Px_zero Px_deriv bound kept_g kept_B ecall
  have e : f t = deriv (fun y => P t y) x := by
    rw [← Px t, e01]
  rw [← e]
  exact ⟨o1, o2, o3⟩

end DecayFirstRing

#print axioms DecayFirstRing.decaying_on_cell
