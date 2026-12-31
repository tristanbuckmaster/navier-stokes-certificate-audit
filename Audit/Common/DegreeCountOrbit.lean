import Audit.Common.DegreeCount

/-!
# The degree count of the folder `orbit` is sound

Pages `orbit/polynomials.md` (`join_degrees`, `count_degree`) and `orbit/cell_grid.md` (`weight_rule`). Twin of
`Common/DegreeCount.lean`, which is about `bounds/traced_modes.py`; the tuple here has seven entries.

A tuple `(nt, pt, ps, pd, nx, py, pv)` *holds* for a function `f` of `(t, x)` on `0 < t < 1`, `-1 < x < 1` if
`f = t^pt (1-t)^ps d(t)^(-pd) (1-x)^py (1+x)^pv P(t, x)` with a complex polynomial `P` of degree at most `nt` in `t`
and `nx` in `x` (`P = 0` if one of the two is negative), `d` any polynomial of degree at most 2 without a zero in
`(0, 1)`. That the tuples of the table `orbit/defect_program.py:39-52` and of `slot_degrees` hold for their symbols is
not proved here (pages).

`count_holds`: if the tuples of the symbols hold, the counted tuple of every expression tree holds.
`weight_rule_holds`: the integrand divided by the singular factor that `weight_rule` returns is a polynomial of at most
the two degrees `need`.
-/

open Polynomial DegreeCount

noncomputable section

namespace DegreeCountOrbit

/-- The degree tuple. -/
structure Tup where
  nt : ℤ
  pt : ℤ
  ps : ℤ
  pd : ℤ
  nx : ℤ
  py : ℤ
  pv : ℤ

/-- The real factor `t^pt (1-t)^ps d^(-pd) (1-x)^py (1+x)^pv`. -/
noncomputable def front (d : ℝ[X]) (a : Tup) (t x : ℝ) : ℝ :=
  t ^ a.pt * (1 - t) ^ a.ps * (d.eval t) ^ (-a.pd) * (1 - x) ^ a.py * (1 + x) ^ a.pv

/-- The tuple `a` holds for `f`. -/
def Holds (d : ℝ[X]) (a : Tup) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ P ∈ V a.nt a.nx, ∀ t x : ℝ, 0 < t → t < 1 → -1 < x → x < 1 → f t x = (front d a t x : ℂ) * P t x

/-- `join_degrees` (`orbit/polynomials.py:88-103`), both arguments given. -/
def join (a b : Tup) : Tup :=
  let lt := min a.pt b.pt
  let ls := min a.ps b.ps
  let ly := min a.py b.py
  let lv := min a.pv b.pv
  let hd := max a.pd b.pd
  { nt := max (a.nt + (a.pt - lt) + (a.ps - ls) + 2 * (hd - a.pd)) (b.nt + (b.pt - lt) + (b.ps - ls) + 2 * (hd - b.pd))
    pt := lt
    ps := ls
    pd := hd
    nx := max (a.nx + (a.py - ly) + (a.pv - lv)) (b.nx + (b.py - ly) + (b.pv - lv))
    py := ly
    pv := lv }

/-- The product: the sum of the tuples. -/
def tmul (a b : Tup) : Tup :=
  ⟨a.nt + b.nt, a.pt + b.pt, a.ps + b.ps, a.pd + b.pd, a.nx + b.nx, a.py + b.py, a.pv + b.pv⟩

/-- The inverse: all seven entries with the opposite sign. -/
def tneg (a : Tup) : Tup := ⟨-a.nt, -a.pt, -a.ps, -a.pd, -a.nx, -a.py, -a.pv⟩

variable {σ : Type}

/-- `count_degree` (`orbit/polynomials.py:109-137`). The trees are those of `DegreeCount.Expr`. -/
def count (leaf : σ → Tup) : Expr σ → Tup
  | .sym s => leaf s
  | .const _ => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | .add a b => join (count leaf a) (count leaf b)
  | .mul a b => tmul (count leaf a) (count leaf b)
  | .keep _ a => count leaf a
  | .inv s => tneg (leaf s)

/-- The program takes a reciprocal of the symbols R and q only (line 130); their tuples have `n_t = n_x = 0`. -/
def Tested (leaf : σ → Tup) : Expr σ → Prop
  | .sym _ => True
  | .const _ => True
  | .add a b => Tested leaf a ∧ Tested leaf b
  | .mul a b => Tested leaf a ∧ Tested leaf b
  | .keep _ a => Tested leaf a
  | .inv s => (leaf s).nt = 0 ∧ (leaf s).nx = 0

section Sound

variable (d : ℝ[X]) (dd : d.natDegree ≤ 2) (dpos : ∀ t : ℝ, 0 < t → t < 1 → d.eval t ≠ 0)

include dd dpos in
/-- One summand, brought to the factor of the sum. -/
lemma lift (a c : Tup) (f : ℝ → ℝ → ℂ) (h : Holds d a f) (l1 : c.pt ≤ a.pt) (l2 : c.ps ≤ a.ps)
    (l3 : a.pd ≤ c.pd) (l4 : c.py ≤ a.py) (l5 : c.pv ≤ a.pv)
    (nt : a.nt + (a.pt - c.pt) + (a.ps - c.ps) + 2 * (c.pd - a.pd) ≤ c.nt)
    (nx : a.nx + (a.py - c.py) + (a.pv - c.pv) ≤ c.nx) : Holds d c f := by
  obtain ⟨P, hP, e⟩ := h
  set m1 : ℕ := (a.pt - c.pt).toNat with h1
  set m2 : ℕ := (a.ps - c.ps).toNat with h2
  set m3 : ℕ := (c.pd - a.pd).toNat with h3
  set m4 : ℕ := (a.py - c.py).toNat with h4
  set m5 : ℕ := (a.pv - c.pv).toNat with h5
  have e1 : (m1 : ℤ) = a.pt - c.pt := by omega
  have e2 : (m2 : ℤ) = a.ps - c.ps := by omega
  have e3 : (m3 : ℤ) = c.pd - a.pd := by omega
  have e4 : (m4 : ℤ) = a.py - c.py := by omega
  have e5 : (m5 : ℤ) = a.pv - c.pv := by omega
  set pt : ℝ[X] := X ^ m1 * (1 - X) ^ m2 * d ^ m3 with hpt
  set px : ℝ[X] := (1 - X) ^ m4 * (1 + X) ^ m5 with hpx
  have one : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have two : (1 + X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  have pw : ∀ (p : ℝ[X]) (k m : ℕ), p.natDegree ≤ k → (p ^ m).natDegree ≤ m * k := fun p k m h =>
    natDegree_pow_le.trans (Nat.mul_le_mul le_rfl h)
  have dt : pt.natDegree ≤ m1 + m2 + 2 * m3 := by
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le m1) ?_)) ?_)
    · exact (pw _ 1 m2 one).trans (by omega)
    · exact (pw _ 2 m3 dd).trans (by omega)
  have dx : px.natDegree ≤ m4 + m5 :=
    natDegree_mul_le.trans (add_le_add ((pw _ 1 m4 one).trans (by omega)) ((pw _ 1 m5 two).trans (by omega)))
  refine ⟨(fun t _ : ℝ => ((pt.eval t : ℝ) : ℂ)) * (fun _ x : ℝ => ((px.eval x : ℝ) : ℂ)) * P, ?_,
    fun t x t0 t1 x0 x1 => ?_⟩
  · have a1 := poly_t_mem pt (n := (m1 : ℤ) + m2 + 2 * m3) (by exact_mod_cast dt)
    have a2 := poly_x_mem px (n := (m4 : ℤ) + m5) (by exact_mod_cast dx)
    have a3 := V_mul (V_mul a1 a2) hP
    refine V_mono ?_ ?_ a3
    · omega
    · omega
  · rw [e t x t0 t1 x0 x1]
    have key : front d a t x = front d c t x * (pt.eval t * px.eval x) := by
      have f1 : t ^ a.pt = t ^ c.pt * t ^ m1 := by
        rw [← zpow_natCast t m1, ← zpow_add₀ t0.ne', e1]; congr 1; ring
      have f2 : (1 - t) ^ a.ps = (1 - t) ^ c.ps * (1 - t) ^ m2 := by
        rw [← zpow_natCast (1 - t) m2, ← zpow_add₀ (by linarith : (1 - t) ≠ 0), e2]; congr 1; ring
      have f3 : (d.eval t) ^ (-a.pd) = (d.eval t) ^ (-c.pd) * (d.eval t) ^ m3 := by
        rw [← zpow_natCast (d.eval t) m3, ← zpow_add₀ (dpos t t0 t1), e3]; congr 1; ring
      have f4 : (1 - x) ^ a.py = (1 - x) ^ c.py * (1 - x) ^ m4 := by
        rw [← zpow_natCast (1 - x) m4, ← zpow_add₀ (by linarith : (1 - x) ≠ 0), e4]; congr 1; ring
      have f5 : (1 + x) ^ a.pv = (1 + x) ^ c.pv * (1 + x) ^ m5 := by
        rw [← zpow_natCast (1 + x) m5, ← zpow_add₀ (by linarith : (1 + x) ≠ 0), e5]; congr 1; ring
      have pe : pt.eval t = t ^ m1 * (1 - t) ^ m2 * (d.eval t) ^ m3 := by simp [hpt]
      have pf : px.eval x = (1 - x) ^ m4 * (1 + x) ^ m5 := by simp [hpx]
      unfold front
      rw [f1, f2, f3, f4, f5, pe, pf]; ring
    simp only [Pi.mul_apply]
    rw [key]; push_cast; ring

include dd dpos in
/-- **`join_degrees`**: the returned tuple holds for each summand and for the sum. -/
theorem join_holds (a b : Tup) (f g : ℝ → ℝ → ℂ) (hf : Holds d a f) (hg : Holds d b g) :
    Holds d (join a b) f ∧ Holds d (join a b) g ∧ Holds d (join a b) (fun t x => f t x + g t x) := by
  have h1 : Holds d (join a b) f := by
    refine lift d dd dpos a (join a b) f hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [join] <;> omega
  have h2 : Holds d (join a b) g := by
    refine lift d dd dpos b (join a b) g hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [join] <;> omega
  refine ⟨h1, h2, ?_⟩
  obtain ⟨P, hP, e⟩ := h1
  obtain ⟨Q, hQ, e'⟩ := h2
  refine ⟨P + Q, add_mem hP hQ, fun t x t0 t1 x0 x1 => ?_⟩
  simp only [Pi.add_apply]
  rw [e t x t0 t1 x0 x1, e' t x t0 t1 x0 x1]; ring

include dpos in
lemma mul_holds (a b : Tup) (f g : ℝ → ℝ → ℂ) (hf : Holds d a f) (hg : Holds d b g) :
    Holds d (tmul a b) (fun t x => f t x * g t x) := by
  obtain ⟨P, hP, e⟩ := hf
  obtain ⟨Q, hQ, e'⟩ := hg
  refine ⟨P * Q, V_mul hP hQ, fun t x t0 t1 x0 x1 => ?_⟩
  have key : front d (tmul a b) t x = front d a t x * front d b t x := by
    unfold front tmul
    simp only [neg_add]
    rw [zpow_add₀ t0.ne', zpow_add₀ (by linarith : (1 - t) ≠ 0), zpow_add₀ (dpos t t0 t1),
      zpow_add₀ (by linarith : (1 - x) ≠ 0), zpow_add₀ (by linarith : (1 + x) ≠ 0)]
    ring
  simp only [Pi.mul_apply]
  rw [e t x t0 t1 x0 x1, e' t x t0 t1 x0 x1, key]; push_cast; ring

/-- The reciprocal of a symbol with `n_t = n_x = 0` (a constant times the powers of its tuple). -/
lemma inv_holds (a : Tup) (f : ℝ → ℝ → ℂ) (hf : Holds d a f) (z1 : a.nt = 0) (z3 : a.nx = 0) :
    Holds d (tneg a) (fun t x => (f t x)⁻¹) := by
  obtain ⟨P, hP, e⟩ := hf
  have const : ∃ c : ℂ, ∀ t x : ℝ, P t x = c := by
    clear e
    rw [z1, z3] at hP
    induction hP using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, i, j, hi, hj, rfl⟩ := hg
      have i0 : i = 0 := by omega
      have j0 : j = 0 := by omega
      exact ⟨c, fun t x => by simp [i0, j0]⟩
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add g h _ _ hg hh =>
      obtain ⟨c, hc⟩ := hg
      obtain ⟨c', hc'⟩ := hh
      exact ⟨c + c', fun t x => by simp [hc, hc']⟩
    | smul r g _ hg =>
      obtain ⟨c, hc⟩ := hg
      exact ⟨r • c, fun t x => by simp only [Pi.smul_apply, hc]⟩
  obtain ⟨c, hc⟩ := const
  refine ⟨fun t x => c⁻¹ * (t : ℂ) ^ 0 * (x : ℂ) ^ 0,
    mono_mem _ (by simp [tneg, z1]) (by simp [tneg, z3]), fun t x t0 t1 x0 x1 => ?_⟩
  have key : front d (tneg a) t x = (front d a t x)⁻¹ := by
    unfold front tneg
    simp only [zpow_neg]
    rw [mul_inv, mul_inv, mul_inv, mul_inv]
  show (f t x)⁻¹ = ((front d (tneg a) t x : ℝ) : ℂ) * (c⁻¹ * (t : ℂ) ^ 0 * (x : ℂ) ^ 0)
  rw [e t x t0 t1 x0 x1, key, hc, mul_inv]; push_cast; ring

include dd dpos in
/-- **`count_degree` is sound**: if the tuple of every symbol holds for its value, the counted tuple of an expression
tree holds for the value of the tree. -/
theorem count_holds (leaf : σ → Tup) (env : σ → ℝ → ℝ → ℂ) (leaves : ∀ s, Holds d (leaf s) (env s))
    (e : Expr σ) (tested : Tested leaf e) : Holds d (count leaf e) (eval env e) := by
  induction e with
  | sym s => exact leaves s
  | const c =>
    refine ⟨fun t x => c * (t : ℂ) ^ 0 * (x : ℂ) ^ 0, mono_mem _ le_rfl le_rfl, fun t x _ _ _ _ => ?_⟩
    simp [DegreeCount.eval, count, front]
  | add a b iha ihb => exact (join_holds d dd dpos _ _ _ _ (iha tested.1) (ihb tested.2)).2.2
  | mul a b iha ihb => exact mul_holds d dpos _ _ _ _ (iha tested.1) (ihb tested.2)
  | keep L a ih =>
    obtain ⟨P, hP, eq⟩ := ih tested
    refine ⟨fun t x => L (P t x), V_map L hP, fun t x t0 t1 x0 x1 => ?_⟩
    change L (eval env a t x) = (front d (count leaf a) t x : ℂ) * L (P t x)
    rw [eq t x t0 t1 x0 x1, ← Complex.real_smul, map_smul, Complex.real_smul]
  | inv s => exact inv_holds d _ _ (leaves s) tested.1 tested.2

/-! ## `weight_rule` -/

include dd dpos in
/-- **`CellGrid.weight_rule`** (`orbit/cell_grid.py:256-278`). Let the tuple `a` hold for `G`, and let `p` be a
polynomial of degrees at most `wt` in `t` and `wx` in `x` (the page's weight polynomial: `nw` or 0). The singular
factor is `om = t^(-mt0) (1-t)^(-mt1) d^(-pd)`, `(1-x)^(-mx0) (1+x)^(-mx1)` with the returned `mt`, `mx`. Then
`t^2 (1-t)^(-4) G p = om Q` with a polynomial `Q` of degrees at most `need`. -/
theorem weight_rule_holds (a : Tup) (G p : ℝ → ℝ → ℂ) (hG : Holds d a G) (wt wx : ℤ) (hp : p ∈ V wt wx) :
    let pt := a.pt + 2
    let ps := a.ps - 4
    let om : Tup := ⟨0, -max (-pt) 0, -max (-ps) 0, a.pd, 0, -max (-a.py) 0, -max (-a.pv) 0⟩
    ∃ Q ∈ V (a.nt + max pt 0 + max ps 0 + wt) (a.nx + max a.py 0 + max a.pv 0 + wx),
      ∀ t x : ℝ, 0 < t → t < 1 → -1 < x → x < 1 →
        ((t ^ 2 / (1 - t) ^ 4 : ℝ) : ℂ) * G t x * p t x = (front d om t x : ℂ) * Q t x := by
  intro pt ps om
  have h2 : Holds d ⟨a.nt, pt, ps, a.pd, a.nx, a.py, a.pv⟩ (fun t x => ((t ^ 2 / (1 - t) ^ 4 : ℝ) : ℂ) * G t x) := by
    obtain ⟨P, hP, e⟩ := hG
    refine ⟨P, hP, fun t x t0 t1 x0 x1 => ?_⟩
    have s0 : (1 - t) ≠ 0 := by linarith
    have key : front d ⟨a.nt, pt, ps, a.pd, a.nx, a.py, a.pv⟩ t x = t ^ 2 / (1 - t) ^ 4 * front d a t x := by
      have f1 : t ^ pt = t ^ a.pt * t ^ 2 := by
        rw [show pt = a.pt + ((2 : ℕ) : ℤ) from rfl, zpow_add₀ t0.ne', zpow_natCast]
      have f2 : (1 - t) ^ ps = (1 - t) ^ a.ps / (1 - t) ^ 4 := by
        rw [show ps = a.ps - ((4 : ℕ) : ℤ) from rfl, zpow_sub₀ s0, zpow_natCast]
      simp only [front]
      rw [f1, f2]; ring
    simp only
    rw [e t x t0 t1 x0 x1, key]; push_cast; ring
  set c : Tup := ⟨a.nt + max pt 0 + max ps 0, om.pt, om.ps, a.pd, a.nx + max a.py 0 + max a.pv 0, om.py, om.pv⟩
    with hc
  have h3 : Holds d c (fun t x => ((t ^ 2 / (1 - t) ^ 4 : ℝ) : ℂ) * G t x) := by
    refine lift d dd dpos _ c _ h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [hc, om] <;> omega
  obtain ⟨P, hP, e⟩ := h3
  refine ⟨P * p, V_mul hP hp, fun t x t0 t1 x0 x1 => ?_⟩
  have key : front d c t x = front d om t x := rfl
  have e' := e t x t0 t1 x0 x1
  beta_reduce at e'
  simp only [Pi.mul_apply]
  rw [e', key]; push_cast; ring

end Sound

end DegreeCountOrbit

#print axioms DegreeCountOrbit.join_holds
#print axioms DegreeCountOrbit.count_holds
#print axioms DegreeCountOrbit.weight_rule_holds
