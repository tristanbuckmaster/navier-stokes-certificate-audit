import Mathlib

/-!
# The degree count of `bounds/traced_modes.py` is sound

Pages `bounds/traced_modes.md` (`join_degrees`, `count_degree`) and `bounds/cell_polynomials.md` (`counted_degrees`).

A tuple `(nt, pt, ps, pd, nx, k)` *holds* for a function `f` of `(t, x)` on `0 < t < 1`, `-1 < x < 1` if
`f = t^pt (1-t)^ps d(t)^(-pd) (sqrt q)^k P(t, x)` with `q = 1 - x^2` and a complex polynomial `P` of degree at most
`nt` in `t` and `nx` in `x` (`P = 0` if one of the two is negative). Here `k` is twice the exponent `p_q` of the page,
and `d` is any polynomial of degree at most 2 without a zero in `(0, 1)`. The page's last entry `ε` (a phase factor
is left or not) is not carried: no symbol of an amplitude has one.

`count_holds`: if the tuples of the symbols hold and the two summands of every sum have the same parity of `k`,
the counted tuple of every expression tree holds. `total_join`, `nx_count_nonneg`: the facts on `n_x`.
-/

open Polynomial

noncomputable section

namespace DegreeCount

/-! ## Complex polynomials of two real variables with bounded degrees -/

/-- The monomials `c t^a x^b` with `a <= nt`, `b <= nx`. -/
def monos (nt nx : ℤ) : Set (ℝ → ℝ → ℂ) :=
  {f | ∃ (c : ℂ) (a b : ℕ), (a : ℤ) ≤ nt ∧ (b : ℤ) ≤ nx ∧ f = fun t x : ℝ => c * (t : ℂ) ^ a * (x : ℂ) ^ b}

/-- The polynomials of degree at most `nt` in `t` and `nx` in `x`. -/
def V (nt nx : ℤ) : Submodule ℝ (ℝ → ℝ → ℂ) := Submodule.span ℝ (monos nt nx)

lemma mono_mem {nt nx : ℤ} (c : ℂ) {a b : ℕ} (ha : (a : ℤ) ≤ nt) (hb : (b : ℤ) ≤ nx) :
    (fun t x : ℝ => c * (t : ℂ) ^ a * (x : ℂ) ^ b) ∈ V nt nx :=
  Submodule.subset_span ⟨c, a, b, ha, hb, rfl⟩

lemma V_mono {nt nx nt' nx' : ℤ} (h1 : nt ≤ nt') (h2 : nx ≤ nx') : V nt nx ≤ V nt' nx' := by
  refine Submodule.span_mono ?_
  rintro f ⟨c, a, b, ha, hb, e⟩
  exact ⟨c, a, b, ha.trans h1, hb.trans h2, e⟩

lemma V_mul {nt nx mt mx : ℤ} {P Q : ℝ → ℝ → ℂ} (hP : P ∈ V nt nx) (hQ : Q ∈ V mt mx) :
    P * Q ∈ V (nt + mt) (nx + mx) := by
  have h : V nt nx * V mt mx ≤ V (nt + mt) (nx + mx) := by
    unfold V
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro f ⟨g, ⟨c, a, b, ha, hb, rfl⟩, h, ⟨c', a', b', ha', hb', rfl⟩, rfl⟩
    have e : ((fun t x : ℝ => c * (t : ℂ) ^ a * (x : ℂ) ^ b) * fun t x : ℝ => c' * (t : ℂ) ^ a' * (x : ℂ) ^ b') =
        fun t x : ℝ => (c * c') * (t : ℂ) ^ (a + a') * (x : ℂ) ^ (b + b') := by
      funext t x
      simp only [Pi.mul_apply, pow_add]; ring
    show _ * _ ∈ V (nt + mt) (nx + mx)
    rw [e]
    exact mono_mem _ (by push_cast; omega) (by push_cast; omega)
  exact h (Submodule.mul_mem_mul hP hQ)

/-- An operation that is linear over the reals (negation, conjugate, real and imaginary part, a factor `i` or a power
of two) keeps the degrees. -/
lemma V_map {nt nx : ℤ} (L : ℂ →ₗ[ℝ] ℂ) {P : ℝ → ℝ → ℂ} (hP : P ∈ V nt nx) :
    (fun t x => L (P t x)) ∈ V nt nx := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, a, b, ha, hb, rfl⟩ := hf
    have e : (fun t x : ℝ => L (c * (t : ℂ) ^ a * (x : ℂ) ^ b)) =
        fun t x : ℝ => L c * (t : ℂ) ^ a * (x : ℂ) ^ b := by
      funext t x
      have h : c * (t : ℂ) ^ a * (x : ℂ) ^ b = (t ^ a * x ^ b : ℝ) • c := by
        rw [Complex.real_smul]; push_cast; ring
      rw [h, map_smul, Complex.real_smul]; push_cast; ring
    rw [e]
    exact mono_mem _ ha hb
  | zero =>
    have e : (fun t x : ℝ => L ((0 : ℝ → ℝ → ℂ) t x)) = 0 := by funext t x; simp
    rw [e]; exact zero_mem _
  | add f g _ _ hf hg =>
    have e : (fun t x : ℝ => L ((f + g) t x)) = (fun t x => L (f t x)) + fun t x => L (g t x) := by
      funext t x; simp
    rw [e]; exact add_mem hf hg
  | smul r f _ hf =>
    have e : (fun t x : ℝ => L ((r • f) t x)) = r • fun t x => L (f t x) := by
      funext t x; simp only [Pi.smul_apply, map_smul]
    rw [e]; exact Submodule.smul_mem _ _ hf

/-- A real polynomial in `t` is in `V`. -/
lemma poly_t_mem (p : ℝ[X]) {n : ℤ} (h : (p.natDegree : ℤ) ≤ n) :
    (fun t _ : ℝ => ((p.eval t : ℝ) : ℂ)) ∈ V n 0 := by
  have e : (fun t _ : ℝ => ((p.eval t : ℝ) : ℂ)) = ∑ a ∈ Finset.range (p.natDegree + 1),
      fun t x : ℝ => ((p.coeff a : ℝ) : ℂ) * (t : ℂ) ^ a * (x : ℂ) ^ 0 := by
    funext t x
    rw [Finset.sum_apply, Finset.sum_apply, p.eval_eq_sum_range]
    push_cast
    simp
  rw [e]
  refine Submodule.sum_mem _ fun a ha => mono_mem _ ?_ le_rfl
  have := Finset.mem_range.1 ha
  omega

lemma poly_x_mem (p : ℝ[X]) {n : ℤ} (h : (p.natDegree : ℤ) ≤ n) :
    (fun _ x : ℝ => ((p.eval x : ℝ) : ℂ)) ∈ V 0 n := by
  have e : (fun _ x : ℝ => ((p.eval x : ℝ) : ℂ)) = ∑ b ∈ Finset.range (p.natDegree + 1),
      fun t x : ℝ => ((p.coeff b : ℝ) : ℂ) * (t : ℂ) ^ 0 * (x : ℂ) ^ b := by
    funext t x
    rw [Finset.sum_apply, Finset.sum_apply, p.eval_eq_sum_range]
    push_cast
    simp
  rw [e]
  refine Submodule.sum_mem _ fun a ha => mono_mem _ le_rfl ?_
  have := Finset.mem_range.1 ha
  omega

/-! ## Tuples, expression trees, the count -/

/-- The degree tuple. `k` is twice the exponent of `q`. -/
structure Tup where
  nt : ℤ
  pt : ℤ
  ps : ℤ
  pd : ℤ
  nx : ℤ
  k : ℤ

/-- The real factor `t^pt (1-t)^ps d^(-pd) (sqrt (1-x^2))^k`. -/
noncomputable def front (d : ℝ[X]) (a : Tup) (t x : ℝ) : ℝ :=
  t ^ a.pt * (1 - t) ^ a.ps * (d.eval t) ^ (-a.pd) * (Real.sqrt (1 - x ^ 2)) ^ a.k

/-- The tuple `a` holds for `f`. -/
def Holds (d : ℝ[X]) (a : Tup) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ P ∈ V a.nt a.nx, ∀ t x : ℝ, 0 < t → t < 1 → -1 < x → x < 1 → f t x = (front d a t x : ℂ) * P t x

/-- `join_degrees` (lines 103-114). -/
def join (a b : Tup) : Tup :=
  let lt := min a.pt b.pt
  let ls := min a.ps b.ps
  let hd := max a.pd b.pd
  let lq := min a.k b.k
  { nt := max (a.nt + a.pt - lt + a.ps - ls + 2 * (hd - a.pd)) (b.nt + b.pt - lt + b.ps - ls + 2 * (hd - b.pd))
    pt := lt
    ps := ls
    pd := hd
    nx := max (a.nx + (a.k - lq)) (b.nx + (b.k - lq))
    k := lq }

def tmul (a b : Tup) : Tup :=
  ⟨a.nt + b.nt, a.pt + b.pt, a.ps + b.ps, a.pd + b.pd, a.nx + b.nx, a.k + b.k⟩

def tinv (a : Tup) : Tup := ⟨0, -a.pt, -a.ps, 0, 0, -a.k⟩

/-- An expression tree of the program: symbols, constants, sums, products, the operations that keep the degrees, and
the reciprocal of a symbol. -/
inductive Expr (σ : Type) where
  | sym (s : σ)
  | const (c : ℂ)
  | add (a b : Expr σ)
  | mul (a b : Expr σ)
  | keep (L : ℂ →ₗ[ℝ] ℂ) (a : Expr σ)
  | inv (s : σ)

variable {σ : Type}

noncomputable def eval (env : σ → ℝ → ℝ → ℂ) : Expr σ → ℝ → ℝ → ℂ
  | .sym s => env s
  | .const c => fun _ _ => c
  | .add a b => fun t x => eval env a t x + eval env b t x
  | .mul a b => fun t x => eval env a t x * eval env b t x
  | .keep L a => fun t x => L (eval env a t x)
  | .inv s => fun t x => (env s t x)⁻¹

/-- `count_degree` (lines 117-146). -/
def count (leaf : σ → Tup) : Expr σ → Tup
  | .sym s => leaf s
  | .const _ => ⟨0, 0, 0, 0, 0, 0⟩
  | .add a b => join (count leaf a) (count leaf b)
  | .mul a b => tmul (count leaf a) (count leaf b)
  | .keep _ a => count leaf a
  | .inv s => tinv (leaf s)

/-- The two tests of the program: the powers of `q` in a sum differ by whole numbers (line 108), and a reciprocal is
taken only of a symbol with `n_t = p_d = n_x = 0` (line 135). -/
def Tested (leaf : σ → Tup) : Expr σ → Prop
  | .sym _ => True
  | .const _ => True
  | .add a b => Tested leaf a ∧ Tested leaf b ∧ (2 : ℤ) ∣ (count leaf a).k - (count leaf b).k
  | .mul a b => Tested leaf a ∧ Tested leaf b
  | .keep _ a => Tested leaf a
  | .inv s => (leaf s).nt = 0 ∧ (leaf s).pd = 0 ∧ (leaf s).nx = 0

section Sound

variable (d : ℝ[X]) (dd : d.natDegree ≤ 2) (dpos : ∀ t : ℝ, 0 < t → t < 1 → d.eval t ≠ 0)

lemma sqrt_pos_q {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : 0 < Real.sqrt (1 - x ^ 2) := by
  refine Real.sqrt_pos.2 ?_
  have : 0 < (1 - x) * (1 + x) := mul_pos (by linarith) (by linarith)
  linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]

include dd dpos in
/-- One summand, brought to the factor of the sum. -/
lemma lift (a c : Tup) (f : ℝ → ℝ → ℂ) (h : Holds d a f) (l1 : c.pt ≤ a.pt) (l2 : c.ps ≤ a.ps)
    (l3 : a.pd ≤ c.pd) (l4 : c.k ≤ a.k) (even : (2 : ℤ) ∣ a.k - c.k)
    (nt : a.nt + a.pt - c.pt + a.ps - c.ps + 2 * (c.pd - a.pd) ≤ c.nt) (nx : a.nx + (a.k - c.k) ≤ c.nx) :
    Holds d c f := by
  obtain ⟨P, hP, e⟩ := h
  set m1 : ℕ := (a.pt - c.pt).toNat with h1
  set m2 : ℕ := (a.ps - c.ps).toNat with h2
  set m3 : ℕ := (c.pd - a.pd).toNat with h3
  obtain ⟨m4, h4⟩ := even
  set m : ℕ := m4.toNat with hm
  have e1 : (m1 : ℤ) = a.pt - c.pt := by omega
  have e2 : (m2 : ℤ) = a.ps - c.ps := by omega
  have e3 : (m3 : ℤ) = c.pd - a.pd := by omega
  have e4 : 2 * (m : ℤ) = a.k - c.k := by omega
  set pt : ℝ[X] := X ^ m1 * (1 - X) ^ m2 * d ^ m3 with hpt
  set px : ℝ[X] := (1 - X ^ 2) ^ m with hpx
  have dt : pt.natDegree ≤ m1 + m2 + 2 * m3 := by
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le m1) ?_)) ?_)
    · refine natDegree_pow_le.trans ?_
      have : (1 - X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
      exact (Nat.mul_le_mul le_rfl this).trans (by omega)
    · exact natDegree_pow_le.trans ((Nat.mul_le_mul le_rfl dd).trans (by omega))
  have dx : px.natDegree ≤ 2 * m := by
    have : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_X_pow_le 2))
    exact natDegree_pow_le.trans ((Nat.mul_le_mul le_rfl this).trans (by omega))
  refine ⟨(fun t _ : ℝ => ((pt.eval t : ℝ) : ℂ)) * (fun _ x : ℝ => ((px.eval x : ℝ) : ℂ)) * P, ?_,
    fun t x t0 t1 x0 x1 => ?_⟩
  · have a1 := poly_t_mem pt (n := (m1 : ℤ) + m2 + 2 * m3) (by exact_mod_cast dt)
    have a2 := poly_x_mem px (n := 2 * (m : ℤ)) (by exact_mod_cast dx)
    have a3 := V_mul (V_mul a1 a2) hP
    refine V_mono ?_ ?_ a3
    · omega
    · omega
  · rw [e t x t0 t1 x0 x1]
    have s0 := (sqrt_pos_q x0 x1).ne'
    have key : front d a t x = front d c t x * (pt.eval t * px.eval x) := by
      have q : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := by
        refine Real.sq_sqrt ?_
        have : 0 < (1 - x) * (1 + x) := mul_pos (by linarith) (by linarith)
        linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
      have f1 : t ^ a.pt = t ^ c.pt * t ^ m1 := by
        rw [← zpow_natCast t m1, ← zpow_add₀ t0.ne', e1]; congr 1; ring
      have f2 : (1 - t) ^ a.ps = (1 - t) ^ c.ps * (1 - t) ^ m2 := by
        rw [← zpow_natCast (1 - t) m2, ← zpow_add₀ (by linarith : (1 - t) ≠ 0), e2]; congr 1; ring
      have f3 : (d.eval t) ^ (-a.pd) = (d.eval t) ^ (-c.pd) * (d.eval t) ^ m3 := by
        rw [← zpow_natCast (d.eval t) m3, ← zpow_add₀ (dpos t t0 t1), e3]; congr 1; ring
      have f4 : (Real.sqrt (1 - x ^ 2)) ^ a.k = (Real.sqrt (1 - x ^ 2)) ^ c.k * (1 - x ^ 2) ^ m := by
        conv_rhs => arg 2; rw [← q]
        rw [← pow_mul, ← zpow_natCast (Real.sqrt (1 - x ^ 2)) (2 * m), ← zpow_add₀ s0]
        congr 1; push_cast; omega
      have pe : pt.eval t = t ^ m1 * (1 - t) ^ m2 * (d.eval t) ^ m3 := by simp [hpt]
      have pf : px.eval x = (1 - x ^ 2) ^ m := by simp [hpx]
      unfold front
      rw [f1, f2, f3, f4, pe, pf]; ring
    simp only [Pi.mul_apply]
    rw [key]; push_cast; ring

include dd dpos in
/-- **`join_degrees`**: the returned tuple holds for the sum. -/
theorem join_holds (a b : Tup) (f g : ℝ → ℝ → ℂ) (hf : Holds d a f) (hg : Holds d b g)
    (parity : (2 : ℤ) ∣ a.k - b.k) : Holds d (join a b) (fun t x => f t x + g t x) := by
  have h1 : Holds d (join a b) f := by
    refine lift d dd dpos a (join a b) f hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [join] <;> omega
  have h2 : Holds d (join a b) g := by
    refine lift d dd dpos b (join a b) g hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [join] <;> omega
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
  have s0 := (sqrt_pos_q x0 x1).ne'
  have key : front d (tmul a b) t x = front d a t x * front d b t x := by
    unfold front tmul
    simp only [neg_add]
    rw [zpow_add₀ t0.ne', zpow_add₀ (by linarith : (1 - t) ≠ 0), zpow_add₀ (dpos t t0 t1), zpow_add₀ s0]
    ring
  simp only [Pi.mul_apply]
  rw [e t x t0 t1 x0 x1, e' t x t0 t1 x0 x1, key]; push_cast; ring

/-- The reciprocal of a symbol with `n_t = p_d = n_x = 0`. -/
lemma inv_holds (a : Tup) (f : ℝ → ℝ → ℂ) (hf : Holds d a f) (z1 : a.nt = 0) (z2 : a.pd = 0) (z3 : a.nx = 0) :
    Holds d (tinv a) (fun t x => (f t x)⁻¹) := by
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
  refine ⟨fun t x => c⁻¹ * (t : ℂ) ^ 0 * (x : ℂ) ^ 0, mono_mem _ le_rfl le_rfl, fun t x t0 t1 x0 x1 => ?_⟩
  have key : front d (tinv a) t x = (front d a t x)⁻¹ := by
    unfold front tinv
    simp only [neg_zero, zpow_zero, mul_one, z2, zpow_neg]
    rw [mul_inv, mul_inv]
  show (f t x)⁻¹ = ((front d (tinv a) t x : ℝ) : ℂ) * (c⁻¹ * (t : ℂ) ^ 0 * (x : ℂ) ^ 0)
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
    simp [eval, count, front]
  | add a b iha ihb =>
    exact join_holds d dd dpos _ _ _ _ (iha tested.1) (ihb tested.2.1) tested.2.2
  | mul a b iha ihb => exact mul_holds d dpos _ _ _ _ (iha tested.1) (ihb tested.2)
  | keep L a ih =>
    obtain ⟨P, hP, eq⟩ := ih tested
    refine ⟨fun t x => L (P t x), V_map L hP, fun t x t0 t1 x0 x1 => ?_⟩
    change L (eval env a t x) = (front d (count leaf a) t x : ℂ) * L (P t x)
    rw [eq t x t0 t1 x0 x1, ← Complex.real_smul, map_smul, Complex.real_smul]
  | inv s => exact inv_holds d _ _ (leaves s) tested.1 tested.2.1 tested.2.2

end Sound

/-! ## The count in `x` -/

/-- The page's number `n_x + 2 p_q` is the larger one in a sum ... -/
lemma total_join (a b : Tup) : (join a b).nx + (join a b).k = max (a.nx + a.k) (b.nx + b.k) := by
  simp only [join]; omega

/-- ... and adds in a product. -/
lemma total_mul (a b : Tup) : (tmul a b).nx + (tmul a b).k = (a.nx + a.k) + (b.nx + b.k) := by
  simp only [tmul]; ring

/-- `n_x >= 0` in every counted tuple if it is so for the symbols (hypothesis `dx_lo` of `mode_on_box.contract`). -/
lemma nx_count_nonneg (leaf : σ → Tup) (h : ∀ s, 0 ≤ (leaf s).nx) (e : Expr σ) : 0 ≤ (count leaf e).nx := by
  induction e with
  | sym s => exact h s
  | const c => exact le_refl (0 : ℤ)
  | add a b iha ihb =>
    simp only [count, join]; omega
  | mul a b iha ihb =>
    simp only [count, tmul]; omega
  | keep L a ih => exact ih
  | inv s => exact le_refl (0 : ℤ)

/-! ## The three extra symbols (`cell_polynomials.py:31-35`) -/

/-- `1/r = (1-t)/(L0 t)` with the tuple `(0, -1, 1, 0, 0, 0)`, `q^(1/2)` and `q^(-1/2)` with `p_q = 1/2, -1/2`. -/
theorem extra_leaves (d : ℝ[X]) (L0 : ℝ) :
    Holds d ⟨0, -1, 1, 0, 0, 0⟩ (fun t _ => (((1 - t) / (L0 * t) : ℝ) : ℂ)) ∧
    Holds d ⟨0, 0, 0, 0, 0, 1⟩ (fun _ x => ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)) ∧
    Holds d ⟨0, 0, 0, 0, 0, -1⟩ (fun _ x => (((Real.sqrt (1 - x ^ 2))⁻¹ : ℝ) : ℂ)) := by
  refine ⟨⟨fun t x => ((L0⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 0 * (x : ℂ) ^ 0, mono_mem _ le_rfl le_rfl, ?_⟩,
    ⟨fun t x => 1 * (t : ℂ) ^ 0 * (x : ℂ) ^ 0, mono_mem _ le_rfl le_rfl, ?_⟩,
    ⟨fun t x => 1 * (t : ℂ) ^ 0 * (x : ℂ) ^ 0, mono_mem _ le_rfl le_rfl, ?_⟩⟩
  · intro t x _ _ _ _
    simp only [front, zpow_neg, zpow_one, zpow_zero, neg_zero, mul_one, pow_zero]
    push_cast
    rw [div_eq_mul_inv, mul_inv]; ring
  · intro t x _ _ _ _
    simp [front]
  · intro t x _ _ _ _
    simp [front]

end DegreeCount

#print axioms DegreeCount.join_holds
#print axioms DegreeCount.count_holds
#print axioms DegreeCount.nx_count_nonneg
#print axioms DegreeCount.extra_leaves
