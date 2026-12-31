import Audit.Common.BoxCentre
import Audit.orbit.torus

/-!
# `orbit/box.py`, `cell_centre`: Why 1, the balls of the kernel enclose the components of `F` at the samples

Page: `box.md`, section `cell_centre`, Why 1. Program: `orbit/box.py`, lines 1020-1079, with `plan_centre` (961-1017),
`forcing_mix` (227-231), `orbit/torus.py`, `nonlinear_terms` (75-93) and `torus_samples` (96-116).

`cell_centre.contract` (`box.lean`) and `cell_centre.pairing` (`BoxCentre.lean`) take the balls of the components of `F`
at the samples as a hypothesis (`F_encl`, `y_encl`). Here these balls are built from the calls of `torus_samples`, and
the hypothesis is gone:

1. `cell_centre.sample_field`, `cell_centre.sample_modeSum`: the ball of one slot at one node and sample.
2. `cell_centre.MixEncloses`, `cell_centre.field_mix`: the forces. The conclusion of `forcing_mix` is the hypothesis
   `MixEncloses`, supplied by `orbit.box.forcing_mix.mixEncloses` (`ForcingMix.lean`); here the linearity is proved.
3. `cell_centre.component`, `cell_centre.kernel_encloses`: the formula of each component of `F_e` as a tree of ball
   operations, and its enclosure.
4. `cell_centre.modeSum_mul`, `cell_centre.exactF_modeSum`: each component is a `modeSum` on the keys of a box.
5. `cell_centre.contract_samples`, `cell_centre.pairing_samples`: the two theorems without `F_encl` and `y_encl`.
6. `cell_centre.contract_formula`, `cell_centre.pairing_formula`: the same two for the formula as the program builds it,
   without the terms of the components that are formally 0, and with the operations in any order.

The order of the additions in a tree is the order of the lines of `nonlinear_terms`. The program's `BoxPolynomial` adds
the terms of one power in the order of its dictionaries, which may differ, and the kernel sorts the operands; (6) covers
every such order. The two factors of a product are in the order in
which the program forms them. In `q * (...)` and `r_inv * N[i]` a `Ball` stands left of a `BoxPolynomial`;
`Ball.__mul__` answers `NotImplemented` (`arith/balls.py:395-398`), so `BoxPolynomial.__mul__` runs with the polynomial
first: the trees are `(...) · q̂` and `N_c · r⁻¹`.

Not modelled, as in the files that are imported: the bits of the fault word; the generated kernel is `BallExpr.eval` of
the formula (`FusedKernel.run`); the writing of the chunks of amplitudes into one array of zeros (`torus.py:100-105`),
which rounds nothing.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.balls

namespace orbit.box

/-! ## (1) One slot at one node and sample -/

/-- The real function that the amplitudes `A` on the keys `key` stand for: `Σ_k mult_k Re(A_k e^{i key_k·a})`. -/
noncomputable def cell_centre.field {n : ℕ} (key : Fin n → Label) (A : Fin n → ℂ) (a : ℝ × ℝ) : ℝ :=
  ∑ k, ((key k).mult : ℝ) * (A k * Complex.exp (Complex.I * ((key k).1 * a.1 + (key k).2 * a.2))).re

/-- On a list without repetitions that has all keys, `field` is `modeSum`, with the amplitude 0 at the other keys of the
list. So a slot sampled with `vel_keys` and one sampled with `all_keys` are functions on one list. -/
theorem cell_centre.modeSum_extend (K : List Label) (nodup : K.Nodup) {n : ℕ} (key : Fin n → Label)
    (inj : Function.Injective key) (mem : ∀ k, key k ∈ K) (A : Fin n → ℂ) (a : ℝ × ℝ) :
    modeSum K (Function.extend key A 0) a = cell_centre.field key A a := by
  unfold modeSum cell_centre.field
  rw [← List.sum_toFinset _ nodup]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image key)]
  · rw [Finset.sum_image inj.injOn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inj.extend_apply]
  · intro h hh
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hh
    exact List.mem_toFinset.2 (mem k)
  · intro h _ hh
    have : ¬ ∃ k, key k = h := fun ⟨k, e⟩ => hh (Finset.mem_image.2 ⟨k, Finset.mem_univ _, e⟩)
    rw [Function.extend_apply' _ _ _ this]
    simp

/-- The ball that `torus_samples` computes for the row `ν` and the sample `s` encloses the function of the row at the
angles of the sample. `kc`: contract of the kernel (`FusedKernel.run`); `mc`: what `ball_product` does before its radius;
`h1`, `h2`, `small1`, `small2`: the roots (`roots_of_unity.contract`); `hA`: the amplitude balls (contract of
`slot_values` or of `forcing_mix`; a key without a piece keeps the exact ball 0). -/
theorem cell_centre.sample_field (M : ArithModel) {kernel} (kc : orbit.torus.KernelContract kernel) {n K N1 N2 : ℕ}
    {middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * N2) → Fin K → ComplexBall) →
      Prog (orbit.torus.Middles n (N1 * N2))}
    (mc : orbit.torus.MiddlesContract middles) (N1pos : 0 < N1) (N2pos : 0 < N2) (key : Fin K → Label)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    (amps : Fin n → Fin K → ComplexBall) (A : Fin n → Fin K → ℂ) (hA : ∀ ν k, EnclosesC (amps ν k) (A ν k))
    {r : Fin n → Fin (N1 * N2) → RealBall}
    (out : r ∈ orbit.torus.torus_samples M kernel middles N1pos N2pos key roots1 roots2 amps) (ν : Fin n)
    (s : Fin (N1 * N2)) : Encloses (r ν s) (cell_centre.field key (A ν) (cell_centre.angle N1 N2 s)) := by
  obtain ⟨⟨s1, s2⟩, rfl⟩ := finProdFinEquiv.surjective s
  have h := (orbit.torus.torus_samples.contract M kc mc N1pos N2pos key roots1 roots2 h1 h2 small1 small2 amps A hA r
    out ν s1 s2).1
  have e : cell_centre.field key (A ν) (cell_centre.angle N1 N2 (finProdFinEquiv (s1, s2)))
      = ∑ k, orbit.torus.mult (key k) * (A ν k * Complex.exp (((2 * Real.pi * ((key k).1 * (s1 : ℕ)) / N1 +
          2 * Real.pi * ((key k).2 * (s2 : ℕ)) / N2 : ℝ) : ℂ) * Complex.I)).re := by
    unfold cell_centre.field
    refine Finset.sum_congr rfl fun k _ => ?_
    have m : ((key k).mult : ℝ) = orbit.torus.mult (key k) := by
      unfold Label.mult orbit.torus.mult
      split_ifs <;> simp
    rw [m]
    unfold cell_centre.angle
    simp only [Equiv.symm_apply_apply]
    rw [mul_comm Complex.I]
    push_cast
    ring_nf
  rw [e]
  exact h

/-- The same as `sample_field`, as a `modeSum` over a key list `KF` without repetitions that has all keys of the call
(`vel_keys` or `all_keys`; the amplitude of a key of `KF` outside them is 0). -/
theorem cell_centre.sample_modeSum (M : ArithModel) {kernel} (kc : orbit.torus.KernelContract kernel) {n K N1 N2 : ℕ}
    {middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * N2) → Fin K → ComplexBall) →
      Prog (orbit.torus.Middles n (N1 * N2))}
    (mc : orbit.torus.MiddlesContract middles) (N1pos : 0 < N1) (N2pos : 0 < N2) (key : Fin K → Label)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    (amps : Fin n → Fin K → ComplexBall) (A : Fin n → Fin K → ℂ) (hA : ∀ ν k, EnclosesC (amps ν k) (A ν k))
    {r : Fin n → Fin (N1 * N2) → RealBall}
    (out : r ∈ orbit.torus.torus_samples M kernel middles N1pos N2pos key roots1 roots2 amps)
    (KF : List Label) (nodup : KF.Nodup) (inj : Function.Injective key) (mem : ∀ k, key k ∈ KF) (ν : Fin n)
    (s : Fin (N1 * N2)) :
    Encloses (r ν s) (modeSum KF (Function.extend key (A ν) 0) (cell_centre.angle N1 N2 s)) := by
  rw [cell_centre.modeSum_extend KF nodup key inj mem]
  exact cell_centre.sample_field M kc mc N1pos N2pos key roots1 roots2 h1 h2 small1 small2 amps A hA out ν s

/-! ## (2) The forces -/

/-- What `forcing_mix` concludes (`box.md`, section `forcing_mix`, "Concludes": if bit 32 of the fault word is not set,
each entry encloses `Σ_l λ_l b_l` at that node and key). The theorems below take it as a hypothesis; its supplier is
`orbit.box.forcing_mix.mixEncloses` (`ForcingMix.lean`).
`amps b` is the array of the block `b`, row `(r, ν)` for the force component `r` and the node `ν`; `lam l` the number
`λ_l`; `B l r p k` the exact amplitude of the force `b_l`, component `r`, at the point `p`, key `k`. A key without a
piece has the exact ball 0 in the array of `torus_samples` (`torus.py:100-105`); there the statement says that the sum is
0 (`slot_values`, conclusion 3). -/
def cell_centre.MixEncloses {Bk nl nF nk : ℕ} {sz : Fin Bk → ℕ} {P : Type} (node : cell_centre.Node sz → P)
    (lam : Fin nl → ℝ) (B : Fin nl → Fin nF → P → Fin nk → ℂ)
    (amps : (b : Fin Bk) → Fin (nF * sz b) → Fin nk → ComplexBall) : Prop :=
  ∀ b r ν k, EnclosesC (amps b (finProdFinEquiv (r, ν)) k) (∑ l, (lam l : ℂ) * B l r (node ⟨b, ν⟩) k)

/-- The function of the amplitudes `Σ_l λ_l b_l` is `Σ_l λ_l` times the function of `b_l`. -/
theorem cell_centre.field_mix {nl n : ℕ} (key : Fin n → Label) (lam : Fin nl → ℝ) (B : Fin nl → Fin n → ℂ)
    (a : ℝ × ℝ) : cell_centre.field key (fun k => ∑ l, (lam l : ℂ) * B l k) a
      = ∑ l, lam l * cell_centre.field key (B l) a := by
  unfold cell_centre.field
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc (lam l : ℂ), Complex.re_ofReal_mul]
  ring

/-! ## (3) The components of `F_e` as formulas -/

/-- A sum in `plan_centre`, where `none` is the formal zero `ZERO`: a term that is formally 0 is left out. -/
def cell_centre.oadd {ι : Type} : Option (_root_.BallExpr ι .real) → Option (_root_.BallExpr ι .real) →
    Option (_root_.BallExpr ι .real)
  | none, b => b
  | some a, none => some a
  | some a, some b => some (.add a b)

/-- A product: it is formally 0 if one factor is. -/
def cell_centre.omul {ι : Type} : Option (_root_.BallExpr ι .real) → Option (_root_.BallExpr ι .real) →
    Option (_root_.BallExpr ι .real)
  | some a, some b => some (.mul a b)
  | _, _ => none

/-- A negation. -/
def cell_centre.oneg {ι : Type} (a : Option (_root_.BallExpr ι .real)) : Option (_root_.BallExpr ι .real) :=
  a.map .neg

/-- The coefficient of `κ^g` of the product of two slots (`BoxPolynomial.__mul__`): `u a e` is the leaf of the slot `a`
with the power `e`, or `none` if the plan does not have it. -/
def cell_centre.product {ι : Type} (u : ℕ → ℕ → Option (BallArr .real ι)) (a b g : ℕ) :
    Option (_root_.BallExpr ι .real) :=
  (List.range (g + 1)).foldl (fun t e => cell_centre.oadd t
    (cell_centre.omul ((u a e).map .leaf) ((u b (g - e)).map .leaf))) none

/-- The coefficient of `κ^g` of `N_c` (`nonlinear_terms` with `rot`, `orbit/torus.py:78-81`): the slots 0, 1, 2 are the
velocity, 3, 4, 5 the curl.
`N = [q (w_t u_p − w_p u_t), w_p u_r − w_r u_p, w_r u_t − w_t u_r]`; in the tree of `N_0` the factor `q̂` is second
(module docstring). -/
def cell_centre.bracket {ι : Type} (u : ℕ → ℕ → Option (BallArr .real ι)) (q : BallArr .real ι) (c : Fin 3) (g : ℕ) :
    Option (_root_.BallExpr ι .real) :=
  if c = 0 then
    cell_centre.omul (cell_centre.oadd (cell_centre.product u 4 2 g) (cell_centre.oneg (cell_centre.product u 5 1 g)))
      (some (.leaf (k := .real) q))
  else if c = 1 then
    cell_centre.oadd (cell_centre.product u 5 0 g) (cell_centre.oneg (cell_centre.product u 3 2 g))
  else
    cell_centre.oadd (cell_centre.product u 3 1 g) (cell_centre.oneg (cell_centre.product u 4 0 g))

/-- The component `c` of `F_g` (`plan_centre`, lines 978-981): the slot `12 + c`, plus `N_c r⁻¹`, plus, for `g = 0`, the
force `b c`. `none`: the component is formally 0. -/
def cell_centre.component {ι : Type} (u : ℕ → ℕ → Option (BallArr .real ι)) (b : Fin 3 → Option (BallArr .real ι))
    (q r : BallArr .real ι) (c : Fin 3) (g : ℕ) : Option (_root_.BallExpr ι .real) :=
  cell_centre.oadd
    (cell_centre.oadd ((u (12 + c.val) g).map .leaf)
      (cell_centre.omul (cell_centre.bracket u q c g) (some (.inv (.leaf (k := .real) r)))))
    (if g = 0 then (b c).map .leaf else none)

/-- The balls that the kernel computes for the component `c` of `F_g`, one rounded operation for each node of the tree
(`FusedKernel.run`). A component that is formally 0 is the exact ball 0 (the program leaves it out). -/
noncomputable def cell_centre.rows (M : ArithModel) (keepLow : Bool) {ι : Type}
    (u : ℕ → ℕ → Option (BallArr .real ι)) (b : Fin 3 → Option (BallArr .real ι)) (q r : BallArr .real ι) (c : Fin 3)
    (g : ℕ) : BallArr .real ι :=
  (cell_centre.component u b q r c g).elim (fun _ => (⟨float64Zero, float64Zero, float64Zero⟩ : RealBall))
    fun T => T.eval M keepLow

/-- The exact product: `Σ_{e ≤ g} v_a^e v_b^{g−e}`. -/
noncomputable def cell_centre.productValue (v : ℕ → ℕ → ℝ) (a b g : ℕ) : ℝ :=
  ∑ e ∈ Finset.range (g + 1), v a e * v b (g - e)

/-- The exact `N_c` at the power `g`. -/
noncomputable def cell_centre.bracketValue (q : ℝ) (v : ℕ → ℕ → ℝ) (c : Fin 3) (g : ℕ) : ℝ :=
  if c = 0 then q * (cell_centre.productValue v 4 2 g - cell_centre.productValue v 5 1 g)
  else if c = 1 then cell_centre.productValue v 5 0 g - cell_centre.productValue v 3 2 g
  else cell_centre.productValue v 3 1 g - cell_centre.productValue v 4 0 g

/-- The exact component `c` of `F_g`: `v a e` the value of the slot `a` with the power `e`, `f c` of the force, `q` of
`q̂`, `R` the radius. -/
noncomputable def cell_centre.Fvalue (q R : ℝ) (v : ℕ → ℕ → ℝ) (f : Fin 3 → ℝ) (c : Fin 3) (g : ℕ) : ℝ :=
  v (12 + c.val) g + R⁻¹ * cell_centre.bracketValue q v c g + (if g = 0 then f c else 0)

/-- The tree `t` stands for the numbers `X`; `none` stands for 0. -/
private def Means {ι : Type} (t : Option (_root_.BallExpr ι .real)) (X : ι → ℝ) : Prop :=
  t.elim (∀ x, X x = 0) fun T => T.Proper ∧ T.Denotes fun x => (X x : ℂ)

private lemma Means.congr {ι : Type} {t : Option (_root_.BallExpr ι .real)} {X Y : ι → ℝ} (h : Means t X)
    (e : ∀ x, Y x = X x) : Means t Y := by
  have : Y = X := funext e
  rw [this]; exact h

private lemma Means.leaf {ι : Type} (a : Option (BallArr .real ι)) (X : ι → ℝ) (none0 : a = none → ∀ x, X x = 0)
    (encl : ∀ t, a = some t → ∀ x, Encloses (t x) (X x)) : Means (a.map .leaf) X := by
  cases a with
  | none => exact none0 rfl
  | some t => exact ⟨trivial, fun x => ⟨by simpa using encl t rfl x, by simp⟩⟩

private lemma Means.add {ι : Type} {s t : Option (_root_.BallExpr ι .real)} {X Y : ι → ℝ} (hs : Means s X)
    (ht : Means t Y) : Means (cell_centre.oadd s t) (fun x => X x + Y x) := by
  cases s with
  | none =>
    have h0 : ∀ x, X x = 0 := hs
    exact ht.congr fun x => by rw [h0, zero_add]
  | some a =>
    cases t with
    | none =>
      have h0 : ∀ x, Y x = 0 := ht
      exact hs.congr fun x => by rw [h0, add_zero]
    | some b =>
      exact ⟨⟨hs.1, ht.1⟩, _, _, hs.2, ht.2, fun x => by simp⟩

private lemma Means.mul {ι : Type} {s t : Option (_root_.BallExpr ι .real)} {X Y : ι → ℝ} (hs : Means s X)
    (ht : Means t Y) : Means (cell_centre.omul s t) (fun x => X x * Y x) := by
  cases s with
  | none =>
    have h0 : ∀ x, X x = 0 := hs
    have z : ∀ x, X x * Y x = 0 := fun x => by rw [h0, zero_mul]
    cases t <;> exact z
  | some a =>
    cases t with
    | none =>
      have h0 : ∀ x, Y x = 0 := ht
      have z : ∀ x, X x * Y x = 0 := fun x => by rw [h0, mul_zero]
      exact z
    | some b => exact ⟨⟨hs.1, ht.1⟩, _, _, hs.2, ht.2, fun x => by simp⟩

private lemma Means.neg {ι : Type} {s : Option (_root_.BallExpr ι .real)} {X : ι → ℝ} (hs : Means s X) :
    Means (cell_centre.oneg s) (fun x => -X x) := by
  cases s with
  | none =>
    have h0 : ∀ x, X x = 0 := hs
    have z : ∀ x, -X x = 0 := fun x => by rw [h0, neg_zero]
    exact z
  | some a => exact ⟨hs.1, _, hs.2, fun x => by simp⟩

private lemma Means.sum {ι : Type} (t : ℕ → Option (_root_.BallExpr ι .real)) (X : ℕ → ι → ℝ)
    (h : ∀ e, Means (t e) (X e)) (n : ℕ) :
    Means ((List.range n).foldl (fun s e => cell_centre.oadd s (t e)) none) (fun x => ∑ e ∈ Finset.range n, X e x) := by
  induction n with
  | zero => exact fun x => by simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    exact (ih.add (h n)).congr fun x => Finset.sum_range_succ (fun e => X e x) n

private lemma component_means {ι : Type} (u : ℕ → ℕ → Option (BallArr .real ι)) (b : Fin 3 → Option (BallArr .real ι))
    (q r : BallArr .real ι) (v : ℕ → ℕ → ι → ℝ) (f : Fin 3 → ι → ℝ) (Q R : ι → ℝ)
    (u0 : ∀ a e, u a e = none → ∀ x, v a e x = 0) (u_encl : ∀ a e t, u a e = some t → ∀ x, Encloses (t x) (v a e x))
    (b0 : ∀ c, b c = none → ∀ x, f c x = 0) (b_encl : ∀ c t, b c = some t → ∀ x, Encloses (t x) (f c x))
    (q_encl : ∀ x, Encloses (q x) (Q x)) (r_encl : ∀ x, Encloses (r x) (R x)) (c : Fin 3) (g : ℕ) :
    Means (cell_centre.component u b q r c g)
      (fun x => cell_centre.Fvalue (Q x) (R x) (fun a e => v a e x) (fun c => f c x) c g) := by
  have lf : ∀ a e, Means ((u a e).map .leaf) (v a e) := fun a e => Means.leaf _ _ (u0 a e) (u_encl a e)
  have pr : ∀ a b' : ℕ, Means (cell_centre.product u a b' g)
      (fun x => cell_centre.productValue (fun a e => v a e x) a b' g) := fun a b' =>
    Means.sum _ (fun e x => v a e x * v b' (g - e) x) (fun e => (lf a e).mul (lf b' (g - e))) (g + 1)
  have diff : ∀ a b' c' d : ℕ,
      Means (cell_centre.oadd (cell_centre.product u a b' g) (cell_centre.oneg (cell_centre.product u c' d g)))
        (fun x => cell_centre.productValue (fun a e => v a e x) a b' g
          - cell_centre.productValue (fun a e => v a e x) c' d g) := fun a b' c' d =>
    ((pr a b').add (pr c' d).neg).congr fun x => sub_eq_add_neg _ _
  have ql : Means (some (.leaf (k := .real) q)) Q := ⟨trivial, fun x => ⟨by simpa using q_encl x, by simp⟩⟩
  have rinv : Means (some (.inv (.leaf (k := .real) r))) (fun x => (R x)⁻¹) :=
    ⟨trivial, _, (fun x => ⟨by simpa using r_encl x, by simp⟩ :
      _root_.BallExpr.Denotes (.leaf (k := .real) r) (fun x => (R x : ℂ))), fun x => by simp⟩
  have br : Means (cell_centre.bracket u q c g)
      (fun x => cell_centre.bracketValue (Q x) (fun a e => v a e x) c g) := by
    unfold cell_centre.bracket cell_centre.bracketValue
    split_ifs with h0 h1
    · exact ((diff 4 2 5 1).mul ql).congr fun x => mul_comm _ _
    · exact diff 5 0 3 2
    · exact diff 3 1 4 0
  have force : Means (if g = 0 then (b c).map .leaf else none) (fun x => if g = 0 then f c x else 0) := by
    by_cases hg : g = 0
    · simp only [if_pos hg]
      exact Means.leaf _ _ (b0 c) (b_encl c)
    · simp only [if_neg hg]
      exact fun _ => rfl
  have nr : Means (cell_centre.omul (cell_centre.bracket u q c g) (some (.inv (.leaf (k := .real) r))))
      (fun x => (R x)⁻¹ * cell_centre.bracketValue (Q x) (fun a e => v a e x) c g) :=
    (br.mul rinv).congr fun x => mul_comm _ _
  exact ((lf (12 + c.val) g).add nr).add force

private lemma zero_ball_real : Encloses (⟨float64Zero, float64Zero, float64Zero⟩ : RealBall) (0 : ℝ) :=
  Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val])
    (by simp [float64Zero, Float64Val.val])

/-- **(3).** The balls that the kernel computes for the component `c` of `F_g` enclose its exact value, at every index
(node and sample). `u a e`, `b c`: the leaves that the plan has; a missing one has the value 0 (`u0`, `b0`). `u_encl`,
`b_encl`: the leaves enclose the values of the slots and forces (`sample_field`); `q_encl`, `r_encl`: the balls of `q̂`
and of the radius (contract of `node_symbols`, `CellGrid`). A component that is formally 0 is 0. -/
theorem cell_centre.kernel_encloses (M : ArithModel) (keepLow : Bool) {ι : Type}
    (u : ℕ → ℕ → Option (BallArr .real ι)) (b : Fin 3 → Option (BallArr .real ι)) (q r : BallArr .real ι)
    (v : ℕ → ℕ → ι → ℝ) (f : Fin 3 → ι → ℝ) (Q R : ι → ℝ)
    (u0 : ∀ a e, u a e = none → ∀ x, v a e x = 0) (u_encl : ∀ a e t, u a e = some t → ∀ x, Encloses (t x) (v a e x))
    (b0 : ∀ c, b c = none → ∀ x, f c x = 0) (b_encl : ∀ c t, b c = some t → ∀ x, Encloses (t x) (f c x))
    (q_encl : ∀ x, Encloses (q x) (Q x)) (r_encl : ∀ x, Encloses (r x) (R x)) (c : Fin 3) (g : ℕ) :
    (∀ x, Encloses (cell_centre.rows M keepLow u b q r c g x)
      (cell_centre.Fvalue (Q x) (R x) (fun a e => v a e x) (fun c => f c x) c g)) ∧
    (cell_centre.component u b q r c g = none →
      ∀ x, cell_centre.Fvalue (Q x) (R x) (fun a e => v a e x) (fun c => f c x) c g = 0) := by
  have m := component_means u b q r v f Q R u0 u_encl b0 b_encl q_encl r_encl c g
  unfold cell_centre.rows
  cases h : cell_centre.component u b q r c g with
  | none =>
    rw [h] at m
    have m0 : ∀ x, cell_centre.Fvalue (Q x) (R x) (fun a e => v a e x) (fun c => f c x) c g = 0 := m
    refine ⟨fun x => ?_, fun _ => m0⟩
    rw [m0 x]
    exact zero_ball_real
  | some T =>
    rw [h] at m
    have e := _root_.BallExpr.eval_encloses M keepLow T m.1 m.2
    refine ⟨fun x => ?_, fun h => nomatch h⟩
    change Encloses (T.eval M keepLow x) _
    simpa using (e x).1

/-! ## (4) Products of real mode sums -/

/-- The keys `(m₁, m₂)` with `|m₁| ≤ J₁`, `|m₂| ≤ J₂`, each once. -/
noncomputable def cell_centre.keyBox (J1 J2 : ℕ) : List Label :=
  (Finset.Icc (-(J1 : ℤ)) J1 ×ˢ Finset.Icc (-(J2 : ℤ)) J2).toList

theorem cell_centre.mem_keyBox {J1 J2 : ℕ} {h : Label} :
    h ∈ cell_centre.keyBox J1 J2 ↔ |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ) := by
  simp [cell_centre.keyBox, abs_le]

theorem cell_centre.keyBox_nodup (J1 J2 : ℕ) : (cell_centre.keyBox J1 J2).Nodup := Finset.nodup_toList _

private noncomputable def keys (J1 J2 : ℕ) : Finset Label :=
  Finset.Icc (-(J1 : ℤ)) J1 ×ˢ Finset.Icc (-(J2 : ℤ)) J2

private lemma mem_keys {J1 J2 : ℕ} {h : Label} : h ∈ keys J1 J2 ↔ |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ) := by
  simp [keys, abs_le]

private noncomputable def E (h : Label) (a : ℝ × ℝ) : ℂ := Complex.exp (Complex.I * (h.1 * a.1 + h.2 * a.2))

private lemma E_add (h k : Label) (a : ℝ × ℝ) : E (h + k) a = E h a * E k a := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

private lemma E_sub (h k : Label) (a : ℝ × ℝ) : E (h - k) a = E h a * (starRingEnd ℂ) (E k a) := by
  unfold E
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
    map_intCast]
  ring

private lemma modeSum_keys (J1 J2 : ℕ) (Z : Label → ℂ) (a : ℝ × ℝ) :
    modeSum (cell_centre.keyBox J1 J2) Z a = ∑ h ∈ keys J1 J2, (h.mult : ℝ) * (Z h * E h a).re :=
  Finset.sum_map_toList _ _

/-- `f` is a `modeSum` on the box. -/
private def Trig (J1 J2 : ℕ) (f : ℝ × ℝ → ℝ) : Prop := ∃ Z : Label → ℂ, ∀ a, f a = modeSum (cell_centre.keyBox J1 J2) Z a

private lemma Trig.congr {J1 J2 : ℕ} {f g : ℝ × ℝ → ℝ} (h : Trig J1 J2 f) (e : ∀ a, g a = f a) : Trig J1 J2 g := by
  have : g = f := funext e
  rw [this]; exact h

private lemma Trig.waves {J1 J2 : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℂ) (m : ι → Label)
    (hm : ∀ j ∈ S, |(m j).1| ≤ (J1 : ℤ) ∧ |(m j).2| ≤ (J2 : ℤ)) :
    Trig J1 J2 (fun a => ∑ j ∈ S, (c j * E (m j) a).re) := by
  refine ⟨fun h => (∑ j ∈ S with m j = h, c j) / (h.mult : ℂ), fun a => ?_⟩
  beta_reduce
  rw [modeSum_keys, ← Finset.sum_fiberwise_of_maps_to (t := keys J1 J2) fun j hj => mem_keys.2 (hm j hj)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h0 : (h.mult : ℂ) ≠ 0 := by
    unfold Label.mult
    split_ifs <;> norm_num
  have cancel : ∀ z w : ℂ, (h.mult : ℝ) * (z / (h.mult : ℂ) * w).re = (z * w).re := fun z w => by
    rw [← Complex.re_ofReal_mul, Complex.ofReal_natCast, ← mul_assoc, mul_div_cancel₀ _ h0]
  rw [cancel, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma Trig.as_waves {J1 J2 : ℕ} {f : ℝ × ℝ → ℝ} (h : Trig J1 J2 f) :
    ∃ c : Label → ℂ, ∀ a, f a = ∑ k ∈ keys J1 J2, (c k * E k a).re := by
  obtain ⟨Z, hZ⟩ := h
  refine ⟨fun k => (k.mult : ℂ) * Z k, fun a => ?_⟩
  rw [hZ, modeSum_keys]
  refine Finset.sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [← Complex.ofReal_natCast, mul_assoc, Complex.re_ofReal_mul]

private lemma Trig.zero (J1 J2 : ℕ) : Trig J1 J2 (fun _ => 0) :=
  ⟨0, fun a => by beta_reduce; rw [modeSum_keys]; simp⟩

private lemma Trig.add {J1 J2 : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Trig J1 J2 f) (hg : Trig J1 J2 g) :
    Trig J1 J2 (fun a => f a + g a) := by
  obtain ⟨Z, hZ⟩ := hf
  obtain ⟨Y, hY⟩ := hg
  refine ⟨fun h => Z h + Y h, fun a => ?_⟩
  beta_reduce
  rw [hZ, hY, modeSum_keys, modeSum_keys, modeSum_keys, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [add_mul, Complex.add_re, mul_add]

private lemma Trig.smul {J1 J2 : ℕ} {f : ℝ × ℝ → ℝ} (r : ℝ) (hf : Trig J1 J2 f) : Trig J1 J2 (fun a => r * f a) := by
  obtain ⟨Z, hZ⟩ := hf
  refine ⟨fun h => (r : ℂ) * Z h, fun a => ?_⟩
  beta_reduce
  rw [hZ, modeSum_keys, modeSum_keys, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc (r : ℂ), Complex.re_ofReal_mul]
  ring

private lemma Trig.sub {J1 J2 : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Trig J1 J2 f) (hg : Trig J1 J2 g) :
    Trig J1 J2 (fun a => f a - g a) :=
  (hf.add (hg.smul (-1))).congr fun a => by ring

private lemma Trig.sum {J1 J2 : ℕ} {ι : Type} (S : Finset ι) (f : ι → ℝ × ℝ → ℝ) (h : ∀ j ∈ S, Trig J1 J2 (f j)) :
    Trig J1 J2 (fun a => ∑ j ∈ S, f j a) := by
  classical
  induction S using Finset.induction with
  | empty => exact (Trig.zero J1 J2).congr fun a => Finset.sum_empty
  | insert j S hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
      fun a => Finset.sum_insert hj

private lemma Trig.mono {J1 J2 I1 I2 : ℕ} {f : ℝ × ℝ → ℝ} (hf : Trig J1 J2 f) (h1 : J1 ≤ I1) (h2 : J2 ≤ I2) :
    Trig I1 I2 f := by
  obtain ⟨c, hc⟩ := hf.as_waves
  refine (Trig.waves (keys J1 J2) c (fun k => k) fun k hk => ?_).congr hc
  have h := mem_keys.1 hk
  exact ⟨h.1.trans (by exact_mod_cast h1), h.2.trans (by exact_mod_cast h2)⟩

private lemma Trig.mul {J1 J2 I1 I2 : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Trig J1 J2 f) (hg : Trig I1 I2 g) :
    Trig (J1 + I1) (J2 + I2) (fun a => f a * g a) := by
  obtain ⟨c, hc⟩ := hf.as_waves
  obtain ⟨d, hd⟩ := hg.as_waves
  have A := Trig.waves (J1 := J1 + I1) (J2 := J2 + I2) (keys J1 J2 ×ˢ keys I1 I2) (fun p => c p.1 * d p.2 / 2)
    (fun p => p.1 + p.2) fun p hp => by
      have a := mem_keys.1 (Finset.mem_product.1 hp).1
      have b := mem_keys.1 (Finset.mem_product.1 hp).2
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
      exact ⟨(abs_add_le _ _).trans (add_le_add a.1 b.1), (abs_add_le _ _).trans (add_le_add a.2 b.2)⟩
  have B := Trig.waves (J1 := J1 + I1) (J2 := J2 + I2) (keys J1 J2 ×ˢ keys I1 I2)
    (fun p => c p.1 * (starRingEnd ℂ) (d p.2) / 2) (fun p => p.1 - p.2) fun p hp => by
      have a := mem_keys.1 (Finset.mem_product.1 hp).1
      have b := mem_keys.1 (Finset.mem_product.1 hp).2
      simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add]
      exact ⟨(abs_sub _ _).trans (add_le_add a.1 b.1), (abs_sub _ _).trans (add_le_add a.2 b.2)⟩
  refine (A.add B).congr fun a => ?_
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e1 : c p.1 * d p.2 / 2 * E (p.1 + p.2) a = (c p.1 * E p.1 a) * (d p.2 * E p.2 a) / 2 := by
    rw [E_add]; ring
  have e2 : c p.1 * (starRingEnd ℂ) (d p.2) / 2 * E (p.1 - p.2) a
      = (c p.1 * E p.1 a) * (starRingEnd ℂ) (d p.2 * E p.2 a) / 2 := by rw [E_sub, map_mul]; ring
  have pr : ∀ X Y : ℂ, X.re * Y.re = (X * Y / 2).re + (X * (starRingEnd ℂ) Y / 2).re := by
    intro X Y
    simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [e1, e2]
  exact pr _ _

private lemma Trig.of_field {J1 J2 n : ℕ} (key : Fin n → Label) (A : Fin n → ℂ)
    (h : ∀ k, |(key k).1| ≤ (J1 : ℤ) ∧ |(key k).2| ≤ (J2 : ℤ)) : Trig J1 J2 (cell_centre.field key A) := by
  refine (Trig.waves Finset.univ (fun k => ((key k).mult : ℂ) * A k) key fun k _ => h k).congr fun a => ?_
  unfold cell_centre.field E
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_natCast, mul_assoc, Complex.re_ofReal_mul]

/-- **(4).** The product of two real mode sums is a mode sum over the sums and differences of the keys; its degree is at
most the sum of the degrees. -/
theorem cell_centre.modeSum_mul (J1 J2 I1 I2 : ℕ) (Z Y : Label → ℂ) :
    ∃ X : Label → ℂ, ∀ a, modeSum (cell_centre.keyBox J1 J2) Z a * modeSum (cell_centre.keyBox I1 I2) Y a
      = modeSum (cell_centre.keyBox (J1 + I1) (J2 + I2)) X a :=
  Trig.mul (f := modeSum (cell_centre.keyBox J1 J2) Z) (g := modeSum (cell_centre.keyBox I1 I2) Y)
    ⟨Z, fun _ => rfl⟩ ⟨Y, fun _ => rfl⟩

/-! ## The data of the slots and their exact values -/

/-- The value of the slot `a` with the power `e` of `κ` at the point `p` and the angles `x`. `W a e` says in which call of
`torus_samples` (`G`: the calls) and in which row the slot stands, or that the plan does not have it. `key g` are the
keys of the call `g`, `A g r p k` the exact amplitudes of its row `r`. -/
noncomputable def cell_centre.slotValue {G P : Type} {nk nr : G → ℕ} (key : (g : G) → Fin (nk g) → Label)
    (A : (g : G) → Fin (nr g) → P → Fin (nk g) → ℂ) (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (p : P) (x : ℝ × ℝ)
    (a e : ℕ) : ℝ :=
  (W a e).elim 0 fun y => cell_centre.field (key y.1) (A y.1 y.2 p) x

/-- The value of the component `c` of `Σ_l λ_l b_l`. `frc c` says in which row of the call of the forces it stands, or
that the plan does not have it. -/
noncomputable def cell_centre.forceValue {P : Type} {nl nF nk : ℕ} (key : Fin nk → Label) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → P → Fin nk → ℂ) (frc : Fin 3 → Option (Fin nF)) (p : P) (x : ℝ × ℝ) (c : Fin 3) : ℝ :=
  (frc c).elim 0 fun r => ∑ l, lam l * cell_centre.field key (B l r p) x

/-- The exact component `c` of `F_g` at the point `p` and the angles `x`. -/
noncomputable def cell_centre.exactF {G P : Type} {nk nr : G → ℕ} {nl nF nkF : ℕ}
    (key : (g : G) → Fin (nk g) → Label) (A : (g : G) → Fin (nr g) → P → Fin (nk g) → ℂ)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (keyF : Fin nkF → Label) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → P → Fin nkF → ℂ) (frc : Fin 3 → Option (Fin nF)) (q R : P → ℝ) (p : P) (c : Fin 3) (g : ℕ)
    (x : ℝ × ℝ) : ℝ :=
  cell_centre.Fvalue (q p) (R p) (cell_centre.slotValue key A W p x) (cell_centre.forceValue keyF lam B frc p x) c g

/-- The leaf of a slot: the row of the slot in the result of its call, for the node and the sample of the index. -/
def cell_centre.slotLeaves {G : Type} {nr : G → ℕ} {Bk N1 N2 : ℕ} {sz : Fin Bk → ℕ}
    (samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (a e : ℕ) :
    Option (BallArr .real (cell_centre.Node sz × (Fin N1 × Fin N2))) :=
  (W a e).map fun y i => samp y.1 i.1.1 (finProdFinEquiv (y.2, i.1.2)) (finProdFinEquiv i.2)

/-- The leaf of a force component. -/
def cell_centre.forceLeaves {nF Bk N1 N2 : ℕ} {sz : Fin Bk → ℕ}
    (sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall) (frc : Fin 3 → Option (Fin nF)) (c : Fin 3) :
    Option (BallArr .real (cell_centre.Node sz × (Fin N1 × Fin N2))) :=
  (frc c).map fun r i => sampF i.1.1 (finProdFinEquiv (r, i.1.2)) (finProdFinEquiv i.2)

/-- **(4), for the components of `F`.** Each component of `F_g` is a `modeSum` on the keys of the box `(J₁, J₂)`, at
every point `p`. `all`, `allF`: every key of a call and of the forces is in the box; `vel`: the keys of the velocity and
curl slots (`a < 6`) are in the box `(V₁, V₂)`; `half`: `2V ≤ J` (`plan_centre`, conclusion 5: `M ≥` twice the largest
index of the velocity keys and `M ≥` all indices of the keys of `W₀` and of the forces; no Lean). A component without a
tree is formally 0 and gets the amplitude 0. -/
theorem cell_centre.exactF_modeSum {G P ι : Type} {nk nr : G → ℕ} {nl nF nkF J1 J2 V1 V2 : ℕ}
    (key : (g : G) → Fin (nk g) → Label) (A : (g : G) → Fin (nr g) → P → Fin (nk g) → ℂ)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (keyF : Fin nkF → Label) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → P → Fin nkF → ℂ) (frc : Fin 3 → Option (Fin nF)) (q R : P → ℝ)
    (all : ∀ g k, |(key g k).1| ≤ (J1 : ℤ) ∧ |(key g k).2| ≤ (J2 : ℤ))
    (allF : ∀ k, |(keyF k).1| ≤ (J1 : ℤ) ∧ |(keyF k).2| ≤ (J2 : ℤ))
    (vel : ∀ a e y, a < 6 → W a e = some y → ∀ k, |(key y.1 k).1| ≤ (V1 : ℤ) ∧ |(key y.1 k).2| ≤ (V2 : ℤ))
    (half : 2 * V1 ≤ J1 ∧ 2 * V2 ≤ J2)
    (u : ℕ → ℕ → Option (BallArr .real ι)) (b : Fin 3 → Option (BallArr .real ι)) (qb rb : BallArr .real ι)
    (u0 : ∀ a e, u a e = none → W a e = none) (b0 : ∀ c, b c = none → frc c = none) (c : Fin 3) (g : ℕ) :
    ∃ Af : P → Label → ℂ,
      (∀ p x, cell_centre.exactF key A W keyF lam B frc q R p c g x = modeSum (cell_centre.keyBox J1 J2) (Af p) x) ∧
      (cell_centre.component u b qb rb c g = none → ∀ p h, Af p h = 0) := by
  have V : ∀ p a e, a < 6 → Trig V1 V2 (fun x => cell_centre.slotValue key A W p x a e) := by
    intro p a e ha
    unfold cell_centre.slotValue
    cases h : W a e with
    | none => exact Trig.zero _ _
    | some y => exact Trig.of_field _ _ (vel a e y ha h)
  have S : ∀ p a e, Trig J1 J2 (fun x => cell_centre.slotValue key A W p x a e) := by
    intro p a e
    unfold cell_centre.slotValue
    cases W a e with
    | none => exact Trig.zero _ _
    | some y => exact Trig.of_field _ _ (all y.1)
  have Fo : ∀ p, Trig J1 J2 (fun x => cell_centre.forceValue keyF lam B frc p x c) := by
    intro p
    unfold cell_centre.forceValue
    cases frc c with
    | none => exact Trig.zero _ _
    | some r =>
      exact Trig.sum Finset.univ (fun l x => lam l * cell_centre.field keyF (B l r p) x)
        fun l _ => (Trig.of_field _ _ allF).smul _
  have Pr : ∀ p a b', a < 6 → b' < 6 →
      Trig J1 J2 (fun x => cell_centre.productValue (cell_centre.slotValue key A W p x) a b' g) := by
    intro p a b' ha hb
    exact Trig.sum (Finset.range (g + 1))
      (fun e x => cell_centre.slotValue key A W p x a e * cell_centre.slotValue key A W p x b' (g - e))
      fun e _ => ((V p a e ha).mul (V p b' (g - e) hb)).mono (by omega) (by omega)
  have tr : ∀ p, Trig J1 J2 (cell_centre.exactF key A W keyF lam B frc q R p c g) := by
    intro p
    have br : Trig J1 J2 (fun x => cell_centre.bracketValue (q p) (cell_centre.slotValue key A W p x) c g) := by
      unfold cell_centre.bracketValue
      split_ifs
      · exact ((Pr p 4 2 (by norm_num) (by norm_num)).sub (Pr p 5 1 (by norm_num) (by norm_num))).smul _
      · exact (Pr p 5 0 (by norm_num) (by norm_num)).sub (Pr p 3 2 (by norm_num) (by norm_num))
      · exact (Pr p 3 1 (by norm_num) (by norm_num)).sub (Pr p 4 0 (by norm_num) (by norm_num))
    have force : Trig J1 J2 (fun x => if g = 0 then cell_centre.forceValue keyF lam B frc p x c else 0) := by
      by_cases hg : g = 0
      · simp only [if_pos hg]; exact Fo p
      · simp only [if_neg hg]; exact Trig.zero _ _
    exact ((S p (12 + c.val) g).add (br.smul (R p)⁻¹)).add force
  by_cases hn : cell_centre.component u b qb rb c g = none
  · refine ⟨fun _ _ => 0, fun p x => ?_, fun _ _ _ => rfl⟩
    -- the formula is 0: apply the enclosure argument to the exact numbers
    have zero : cell_centre.exactF key A W keyF lam B frc q R p c g x = 0 := by
      have pn : ∀ a b', cell_centre.product u a b' g = none →
          cell_centre.productValue (cell_centre.slotValue key A W p x) a b' g = 0 := by
        intro a b' h
        have some_add : ∀ s t : Option (_root_.BallExpr ι .real),
            cell_centre.oadd s t = none ↔ s = none ∧ t = none := by
          intro s t; cases s <;> cases t <;> simp [cell_centre.oadd]
        have fold : ∀ (l : List ℕ) (t : ℕ → Option (_root_.BallExpr ι .real)) (s : Option (_root_.BallExpr ι .real)),
            l.foldl (fun s e => cell_centre.oadd s (t e)) s = none → s = none ∧ ∀ e ∈ l, t e = none := by
          intro l t
          induction l with
          | nil => intro s h; exact ⟨h, by simp⟩
          | cons e l ih =>
            intro s h
            obtain ⟨h1, h2⟩ := ih _ h
            obtain ⟨h3, h4⟩ := (some_add _ _).1 h1
            exact ⟨h3, fun i hi => (List.mem_cons.1 hi).elim (fun e' => e' ▸ h4) (h2 i)⟩
        have each := (fold (List.range (g + 1))
          (fun e => cell_centre.omul ((u a e).map .leaf) ((u b' (g - e)).map .leaf)) none h).2
        refine Finset.sum_eq_zero fun e he => ?_
        have h1 := each e (List.mem_range.2 (Finset.mem_range.1 he))
        have z : ∀ a e, u a e = none → cell_centre.slotValue key A W p x a e = 0 := fun a e h => by
          unfold cell_centre.slotValue
          rw [u0 a e h]
          rfl
        cases ha : u a e with
        | none => rw [z a e ha, zero_mul]
        | some s =>
          cases hb : u b' (g - e) with
          | none => rw [z b' _ hb, mul_zero]
          | some t =>
            rw [ha, hb] at h1
            simp [cell_centre.omul] at h1
      have split : ∀ s t : Option (_root_.BallExpr ι .real), cell_centre.oadd s t = none → s = none ∧ t = none := by
        intro s t; cases s <;> cases t <;> simp [cell_centre.oadd]
      have neg : ∀ s : Option (_root_.BallExpr ι .real), cell_centre.oneg s = none → s = none := by
        intro s; cases s <;> simp [cell_centre.oneg]
      unfold cell_centre.component at hn
      obtain ⟨h12, h3⟩ := split _ _ hn
      obtain ⟨h1, h2⟩ := split _ _ h12
      have lin : cell_centre.slotValue key A W p x (12 + c.val) g = 0 := by
        unfold cell_centre.slotValue
        rw [u0 _ _ (Option.map_eq_none_iff.1 h1)]
        rfl
      have bz : cell_centre.bracket u qb c g = none := by
        cases h : cell_centre.bracket u qb c g with
        | none => rfl
        | some t =>
          rw [h] at h2
          simp [cell_centre.omul] at h2
      have br : cell_centre.bracketValue (q p) (cell_centre.slotValue key A W p x) c g = 0 := by
        unfold cell_centre.bracket at bz
        unfold cell_centre.bracketValue
        split_ifs at bz ⊢
        · have d : cell_centre.oadd (cell_centre.product u 4 2 g) (cell_centre.oneg (cell_centre.product u 5 1 g))
              = none := by
            cases h : cell_centre.oadd (cell_centre.product u 4 2 g)
              (cell_centre.oneg (cell_centre.product u 5 1 g)) with
            | none => rfl
            | some t =>
              rw [h] at bz
              simp [cell_centre.omul] at bz
          obtain ⟨a, b'⟩ := split _ _ d
          rw [pn _ _ a, pn _ _ (neg _ b'), sub_zero, mul_zero]
        · obtain ⟨a, b'⟩ := split _ _ bz
          rw [pn _ _ a, pn _ _ (neg _ b'), sub_zero]
        · obtain ⟨a, b'⟩ := split _ _ bz
          rw [pn _ _ a, pn _ _ (neg _ b'), sub_zero]
      have force : (if g = 0 then cell_centre.forceValue keyF lam B frc p x c else 0) = 0 := by
        by_cases hg : g = 0
        · rw [if_pos hg] at h3 ⊢
          unfold cell_centre.forceValue
          rw [b0 c (Option.map_eq_none_iff.1 h3)]
          rfl
        · rw [if_neg hg]
      unfold cell_centre.exactF cell_centre.Fvalue
      rw [lin, br, force]
      ring
    rw [zero, modeSum_keys]
    simp
  · choose Af hAf using tr
    exact ⟨Af, hAf, fun h => absurd h hn⟩

/-! ## (5) The joins -/

/-- The leaves of the slots and forces enclose their values at every node and sample. -/
private lemma leaves_enclose (M : ArithModel) {kernel} (kc : orbit.torus.KernelContract kernel) {G P : Type}
    {nk nr : G → ℕ} {nl nF nkF Bk N1 N2 : ℕ} {sz : Fin Bk → ℕ}
    {middles : (g : G) → (b : Fin Bk) → (Fin (nr g * sz b) → Fin (nk g) → ComplexBall) →
      (Fin (N1 * N2) → Fin (nk g) → ComplexBall) → Prog (orbit.torus.Middles (nr g * sz b) (N1 * N2))}
    {middlesF : (b : Fin Bk) → (Fin (nF * sz b) → Fin nkF → ComplexBall) →
      (Fin (N1 * N2) → Fin nkF → ComplexBall) → Prog (orbit.torus.Middles (nF * sz b) (N1 * N2))}
    (mc : ∀ g b, orbit.torus.MiddlesContract (middles g b)) (mcF : ∀ b, orbit.torus.MiddlesContract (middlesF b))
    (N1pos : 0 < N1) (N2pos : 0 < N2) (key : (g : G) → Fin (nk g) → Label) (keyF : Fin nkF → Label)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    (node : cell_centre.Node sz → P) (A : (g : G) → Fin (nr g) → P → Fin (nk g) → ℂ)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (lam : Fin nl → ℝ) (B : Fin nl → Fin nF → P → Fin nkF → ℂ)
    (frc : Fin 3 → Option (Fin nF))
    {amps : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (nk g) → ComplexBall}
    (amps_encl : ∀ g b r ν k, EnclosesC (amps g b (finProdFinEquiv (r, ν)) k) (A g r (node ⟨b, ν⟩) k))
    {ampsF : (b : Fin Bk) → Fin (nF * sz b) → Fin nkF → ComplexBall}
    (mix : cell_centre.MixEncloses node lam B ampsF)
    {samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall}
    (calls : ∀ g b, 0 < nr g → samp g b ∈
      orbit.torus.torus_samples M kernel (middles g b) N1pos N2pos (key g) roots1 roots2
      (amps g b))
    {sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall}
    (callsF : ∀ b, 0 < nF → sampF b ∈ orbit.torus.torus_samples M kernel (middlesF b) N1pos N2pos keyF roots1 roots2
      (ampsF b)) :
    (∀ a e t, cell_centre.slotLeaves samp W a e = some t → ∀ i, Encloses (t i)
      (cell_centre.slotValue key A W (node i.1) (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) a e)) ∧
    (∀ a e, cell_centre.slotLeaves samp W a e = none → W a e = none) ∧
    (∀ c t, cell_centre.forceLeaves sampF frc c = some t → ∀ i, Encloses (t i)
      (cell_centre.forceValue keyF lam B frc (node i.1) (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) c)) ∧
    (∀ c, cell_centre.forceLeaves sampF frc c = none → frc c = none) := by
  refine ⟨fun a e t ht i => ?_, fun a e h => Option.map_eq_none_iff.1 h, fun c t ht i => ?_,
    fun c h => Option.map_eq_none_iff.1 h⟩
  · unfold cell_centre.slotLeaves at ht
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ht
    unfold cell_centre.slotValue
    rw [hy]
    obtain ⟨⟨b, ν⟩, s⟩ := i
    have h := cell_centre.sample_field M kc (mc y.1 b) N1pos N2pos (key y.1) roots1 roots2 h1 h2 small1 small2
      (amps y.1 b) (fun m k => A y.1 (finProdFinEquiv.symm m).1 (node ⟨b, (finProdFinEquiv.symm m).2⟩) k)
      (fun m k => by
        have := amps_encl y.1 b (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 k
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this)
      (calls y.1 b (Fin.pos y.2)) (finProdFinEquiv (y.2, ν)) (finProdFinEquiv s)
    simpa only [Equiv.symm_apply_apply, Option.elim_some] using h
  · unfold cell_centre.forceLeaves at ht
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ht
    unfold cell_centre.forceValue
    rw [hr]
    obtain ⟨⟨b, ν⟩, s⟩ := i
    have h := cell_centre.sample_field M kc (mcF b) N1pos N2pos keyF roots1 roots2 h1 h2 small1 small2 (ampsF b)
      (fun m k => ∑ l, (lam l : ℂ) * B l (finProdFinEquiv.symm m).1 (node ⟨b, (finProdFinEquiv.symm m).2⟩) k)
      (fun m k => by
        have := mix b (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 k
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this)
      (callsF b (Fin.pos r)) (finProdFinEquiv (r, ν)) (finProdFinEquiv s)
    have h' : Encloses (sampF b (finProdFinEquiv (r, ν)) (finProdFinEquiv s))
        (cell_centre.field keyF (fun k => ∑ l, (lam l : ℂ) * B l r (node ⟨b, ν⟩) k)
          (cell_centre.angle N1 N2 (finProdFinEquiv s))) := by
      simpa only [Equiv.symm_apply_apply] using h
    rw [cell_centre.field_mix keyF lam (fun l k => B l r (node ⟨b, ν⟩) k)] at h'
    simpa only [Option.elim_some] using h'

/-- **(5), conclusion 1 of `cell_centre` without `F_encl`.** For each power `g` of `κ`.
Data: `Bk` blocks, block `b` with `sz b` nodes; `node` is the point of a node. `G`: the calls of `torus_samples` for the
slots of `W₀` (in the program two: `vel_keys` for the slots below 12, `all_keys` for the others), call `g` with the keys
`key g` and `nr g` names; `W` says where each slot stands. The forces: keys `keyF`, `nF` names, `frc`; `lam` the numbers
`λ_l`, `B` their amplitudes. `A` the exact amplitudes of the slots. `q`, `R`: `q̂` and the radius; `Wt` the number that
the weight ball of a node encloses. Balls: `amps` of the slot values, `ampsF` of `forcing_mix`, `roots1`, `roots2` of
`roots_of_unity`, `qb`, `rb`, `wt` of the nodes. Results of the calls: `samp`, `sampF`.
Conclusions: those of `cell_centre.contract` for `sq = |F_g|²`, the exact components `exactF`, and the balls that the
kernel computes (`cell_centre.rows`). -/
theorem cell_centre.contract_samples (M : ArithModel) (keepLow : Bool) {kernel}
    -- contract of `FusedKernel.run` for the kernel of `torus_matrix`
    (kc : orbit.torus.KernelContract kernel) {G P : Type} [MeasurableSpace P] {nk nr : G → ℕ}
    {nl nF nkF Bk N1 N2 J1 J2 V1 V2 : ℕ} {sz : Fin Bk → ℕ}
    {middles : (g : G) → (b : Fin Bk) → (Fin (nr g * sz b) → Fin (nk g) → ComplexBall) →
      (Fin (N1 * N2) → Fin (nk g) → ComplexBall) → Prog (orbit.torus.Middles (nr g * sz b) (N1 * N2))}
    {middlesF : (b : Fin Bk) → (Fin (nF * sz b) → Fin nkF → ComplexBall) →
      (Fin (N1 * N2) → Fin nkF → ComplexBall) → Prog (orbit.torus.Middles (nF * sz b) (N1 * N2))}
    -- what `ball_product` does before its radius
    (mc : ∀ g b, orbit.torus.MiddlesContract (middles g b)) (mcF : ∀ b, orbit.torus.MiddlesContract (middlesF b))
    -- `plan_centre`, conclusion 5 (data; no Lean): the samples and the largest indices of the keys
    (samples1 : 2 * J1 + 1 ≤ N1) (samples2 : 2 * J2 + 1 ≤ N2) (half : 2 * V1 ≤ J1 ∧ 2 * V2 ≤ J2)
    (key : (g : G) → Fin (nk g) → Label) (keyF : Fin nkF → Label)
    -- `J`, `V`: the largest indices (`plan_families`, conclusion 4; `plan_centre`, line 1007). `vel`: the slots below 12
    -- are sampled with `vel_keys` (lines 1038-1039). `W`, `frc`: the places of the slots and forces in the calls
    (all : ∀ g k, |(key g k).1| ≤ (J1 : ℤ) ∧ |(key g k).2| ≤ (J2 : ℤ))
    (allF : ∀ k, |(keyF k).1| ≤ (J1 : ℤ) ∧ |(keyF k).2| ≤ (J2 : ℤ))
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (frc : Fin 3 → Option (Fin nF))
    (vel : ∀ a e y, a < 6 → W a e = some y → ∀ k, |(key y.1 k).1| ≤ (V1 : ℤ) ∧ |(key y.1 k).2| ≤ (V2 : ℤ))
    -- contract of `roots_of_unity`
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    -- the exact numbers
    (node : cell_centre.Node sz → P) (A : (g : G) → Fin (nr g) → P → Fin (nk g) → ℂ) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → P → Fin nkF → ℂ) (q R : P → ℝ) (Wt : cell_centre.Node sz → ℝ)
    -- contract of `slot_values`
    {amps : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (nk g) → ComplexBall}
    (amps_encl : ∀ g b r ν k, EnclosesC (amps g b (finProdFinEquiv (r, ν)) k) (A g r (node ⟨b, ν⟩) k))
    -- conclusion of `forcing_mix` (page only)
    {ampsF : (b : Fin Bk) → Fin (nF * sz b) → Fin nkF → ComplexBall}
    (mix : cell_centre.MixEncloses node lam B ampsF)
    -- the calls of `torus_samples` (lines 1038-1051, 1060-1062); a call without names is not made (`if sel`,
    -- `if values_b`), so nothing is assumed of it
    {samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall}
    (calls : ∀ g b, 0 < nr g → samp g b ∈
      orbit.torus.torus_samples M kernel (middles g b) (by omega) (by omega) (key g) roots1
      roots2 (amps g b))
    {sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall}
    (callsF : ∀ b, 0 < nF → sampF b ∈
      orbit.torus.torus_samples M kernel (middlesF b) (by omega) (by omega) keyF roots1 roots2
      (ampsF b))
    -- contracts of `node_symbols` and `CellGrid.weights`
    {qb rb wt : cell_centre.Node sz → RealBall} (qb_encl : ∀ ν, Encloses (qb ν) (q (node ν)))
    (rb_encl : ∀ ν, Encloses (rb ν) (R (node ν))) (wt_encl : ∀ ν, Encloses (wt ν) (Wt ν))
    (g : ℕ) :
    let F : Fin 3 → BallArr .real (cell_centre.Node sz × (Fin N1 × Fin N2)) := fun c =>
      cell_centre.rows M keepLow (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc)
        (fun i => qb i.1) (fun i => rb i.1) c g
    let Fx : P → Fin 3 → ℝ × ℝ → ℝ := fun p c x => cell_centre.exactF key A W keyF lam B frc q R p c g x
    let sq : P → ℝ → ℝ → ℝ := fun p a1 a2 =>
      Fx p 0 (a1, a2) ^ 2 + q p * Fx p 1 (a1, a2) ^ 2 + q p * Fx p 2 (a1, a2) ^ 2
    let t : cell_centre.Node sz × (Fin N1 × Fin N2) → ℝ := fun i =>
      sq (node i.1) (2 * Real.pi * (i.2.1 : ℕ) / N1) (2 * Real.pi * (i.2.2 : ℕ) / N2) * Wt i.1
    let Gm : P → ℝ := fun p => torus_mean (sq p)
    BallArr.Encloses (cell_centre M keepLow F (fun i => qb i.1) (fun i => wt i.1)) (fun i => (t i : ℂ)) ∧
    (∀ p, (∑ s : Fin N1 × Fin N2, sq p (2 * Real.pi * (s.1 : ℕ) / N1) (2 * Real.pi * (s.2 : ℕ) / N2))
      / ((N1 * N2 : ℕ) : ℝ) = Gm p) ∧
    (∀ (μ : MeasureTheory.Measure P) (Adm : (P → ℝ) → Prop), UpperRule Wt node μ Adm → Adm Gm → (∀ p, 0 ≤ q p) →
      ∫ p, Gm p ∂μ ≤ (∑ b : Fin Bk, ∑ ν : Fin (sz b), ∑ s, t (⟨b, ν⟩, s)) / ((N1 * N2 : ℕ) : ℝ)) := by
  intro F Fx sq t Gm
  have N1pos : 0 < N1 := by omega
  have N2pos : 0 < N2 := by omega
  obtain ⟨u_encl, u0, b_encl, b0⟩ := leaves_enclose M kc mc mcF N1pos N2pos key keyF roots1 roots2 h1 h2 small1 small2
    node A W lam B frc amps_encl mix calls callsF
  have modes := fun c : Fin 3 => cell_centre.exactF_modeSum (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) key A W
    keyF lam B frc q R all allF vel half (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc)
    (fun i => qb i.1) (fun i => rb i.1) u0 b0 c g
  choose Af hAf _ using modes
  have F_encl : ∀ c ν (s : Fin N1 × Fin N2), Encloses (F c (ν, s))
      (modeSum (cell_centre.keyBox J1 J2) (Af c (node ν))
        (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2)) := by
    intro c ν s
    have h := (cell_centre.kernel_encloses M keepLow (cell_centre.slotLeaves samp W)
      (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1)
      (fun a e i => cell_centre.slotValue key A W (node i.1) (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) a e)
      (fun c i => cell_centre.forceValue keyF lam B frc (node i.1) (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) c)
      (fun i => q (node i.1)) (fun i => R (node i.1))
      (fun a e h i => by unfold cell_centre.slotValue; rw [u0 a e h]; rfl) u_encl
      (fun c h i => by unfold cell_centre.forceValue; rw [b0 c h]; rfl) b_encl
      (fun i => qb_encl i.1) (fun i => rb_encl i.1) c g).1 (ν, s)
    have e : cell_centre.angle N1 N2 (finProdFinEquiv s)
        = (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2) := by
      unfold cell_centre.angle
      rw [Equiv.symm_apply_apply]
    rw [← hAf, ← e]
    exact h
  have main := cell_centre.contract M keepLow N1pos N2pos (cell_centre.keyBox J1 J2) (cell_centre.keyBox_nodup J1 J2)
    (fun k hk => by
      have h := cell_centre.mem_keyBox.1 hk
      constructor
      · have : (2 * J1 + 1 : ℤ) ≤ N1 := by exact_mod_cast samples1
        omega
      · have : (2 * J2 + 1 : ℤ) ≤ N2 := by exact_mod_cast samples2
        omega)
    node Af q F (fun i => qb i.1) (fun i => wt i.1) Wt F_encl (fun ν _ => qb_encl ν) (fun ν _ => wt_encl ν)
  have same : sq = fun p a1 a2 => modeSum (cell_centre.keyBox J1 J2) (Af 0 p) (a1, a2) ^ 2 +
      q p * modeSum (cell_centre.keyBox J1 J2) (Af 1 p) (a1, a2) ^ 2 +
      q p * modeSum (cell_centre.keyBox J1 J2) (Af 2 p) (a1, a2) ^ 2 := by
    funext p a1 a2
    simp only [sq, Fx, hAf]
  dsimp only at main
  simp only [t, Gm, same]
  exact main

/-! ## (6) The formula as the program builds it

`weighted_square` starts with the formal zero `ZERO` and adds a term only for a component that is not formally 0
(`box.py:138-144`). The weight 1 of the first component makes no operation (`Ball.__mul__`), and `ZERO + term` is the
term itself. `plan_centre` multiplies the sum by the weight (`box.py:991`). `FusedKernel.__init__` sorts the two operands
of each addition and multiplication by their names (`arith/balls.py:561-562`), so the ball need not be the one of the
order in which the formula is written: `cell_centre.Reordered`. -/

/-- `weighted_square(F, q)`: `F₀² + q̂ F₁² + q̂ F₂²` with only the terms of the components that are not formally 0, added
from the left. `none`: nothing is left. -/
def cell_centre.weightedSquare {ι : Type} (F : Fin 3 → Option (_root_.BallExpr ι .real)) (q : BallArr .real ι) :
    Option (_root_.BallExpr ι .real) :=
  cell_centre.oadd
    (cell_centre.oadd (cell_centre.omul (F 0) (F 0))
      (cell_centre.omul (some (.leaf (k := .real) q)) (cell_centre.omul (F 1) (F 1))))
    (cell_centre.omul (some (.leaf (k := .real) q)) (cell_centre.omul (F 2) (F 2)))

/-- The integrand of the kernel of the power `g`: `weighted_square` of the three components, times the weight.
`none`: the three components are formally 0. The program then has no kernel for this power: `plan_centre` takes only the
powers that some component has (`box.py:984-985`). -/
def cell_centre.integrand {ι : Type} (u : ℕ → ℕ → Option (BallArr .real ι)) (b : Fin 3 → Option (BallArr .real ι))
    (q r wt : BallArr .real ι) (g : ℕ) : Option (_root_.BallExpr ι .real) :=
  cell_centre.omul (cell_centre.weightedSquare (fun c => cell_centre.component u b q r c g) q)
    (some (.leaf (k := .real) wt))

/-- The same operations in another order: the two operands of an addition or multiplication exchanged, or a sum of three
terms bracketed the other way. -/
inductive cell_centre.Reordered {ι : Type} : _root_.BallExpr ι .real → _root_.BallExpr ι .real → Prop
  | refl (s : _root_.BallExpr ι .real) : cell_centre.Reordered s s
  | symm {s t : _root_.BallExpr ι .real} : cell_centre.Reordered s t → cell_centre.Reordered t s
  | trans {s t v : _root_.BallExpr ι .real} : cell_centre.Reordered s t → cell_centre.Reordered t v → cell_centre.Reordered s v
  | add {s s' t t' : _root_.BallExpr ι .real} : cell_centre.Reordered s s' → cell_centre.Reordered t t' →
      cell_centre.Reordered (.add s t) (.add s' t')
  | mul {s s' t t' : _root_.BallExpr ι .real} : cell_centre.Reordered s s' → cell_centre.Reordered t t' →
      cell_centre.Reordered (.mul s t) (.mul s' t')
  | neg {s s' : _root_.BallExpr ι .real} : cell_centre.Reordered s s' → cell_centre.Reordered (.neg s) (.neg s')
  | inv {s s' : _root_.BallExpr ι .real} : cell_centre.Reordered s s' → cell_centre.Reordered (.inv s) (.inv s')
  | add_comm (s t : _root_.BallExpr ι .real) : cell_centre.Reordered (.add s t) (.add t s)
  | mul_comm (s t : _root_.BallExpr ι .real) : cell_centre.Reordered (.mul s t) (.mul t s)
  | add_assoc (s t v : _root_.BallExpr ι .real) : cell_centre.Reordered (.add (.add s t) v) (.add s (.add t v))

/-- A reordered tree has the same exact value. -/
theorem cell_centre.Reordered.denotes {ι : Type} {s t : _root_.BallExpr ι .real} (h : cell_centre.Reordered s t) :
    ∀ X : ι → ℂ, (s.Proper ∧ s.Denotes X) ↔ (t.Proper ∧ t.Denotes X) := by
  induction h with
  | refl s => exact fun _ => Iff.rfl
  | symm _ ih => exact fun X => (ih X).symm
  | trans _ _ ih1 ih2 => exact fun X => (ih1 X).trans (ih2 X)
  | add _ _ ih1 ih2 =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).1 ⟨p1, a⟩
      have b' := (ih2 Z).1 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).2 ⟨p1, a⟩
      have b' := (ih2 Z).2 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
  | mul _ _ ih1 ih2 =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).1 ⟨p1, a⟩
      have b' := (ih2 Z).1 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).2 ⟨p1, a⟩
      have b' := (ih2 Z).2 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
  | neg _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | inv _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | add_comm s t =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.add_comm _ _)⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.add_comm _ _)⟩
  | mul_comm s t =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.mul_comm _ _)⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.mul_comm _ _)⟩
  | add_assoc s t v =>
    intro X
    constructor
    · rintro ⟨⟨⟨p1, p2⟩, p3⟩, Y, Z, ⟨V, W, a, b, e'⟩, c, e⟩
      exact ⟨⟨p1, p2, p3⟩, V, fun i => W i + Z i, a, ⟨W, Z, b, c, fun _ => rfl⟩,
        fun i => by rw [e i, e' i, _root_.add_assoc]⟩
    · rintro ⟨⟨p1, p2, p3⟩, Y, Z, a, ⟨V, W, b, c, e'⟩, e⟩
      exact ⟨⟨⟨p1, p2⟩, p3⟩, fun i => Y i + V i, W, ⟨Y, V, a, b, fun _ => rfl⟩, c,
        fun i => by rw [e i, e' i, _root_.add_assoc]⟩

/-- **(6), conclusion 1 of `cell_centre` for the formula of the program.** Data and hypotheses of
`cell_centre.contract_samples`. `tree` is the integrand that `plan_centre` builds for the power `g`. Conclusions:
(1) if there is one, the ball of the tree, in every order of its operations, encloses `t = |F_g(ν, a_s)|² W_ν`;
(2) if there is none, the exact `|F_g|²` is 0 at every point and all angles, so nothing is missing from the sum;
(3), (4) conclusions 2 and 3 of `cell_centre.contract_samples`. -/
theorem cell_centre.contract_formula (M : ArithModel) (keepLow : Bool) {kernel}
    -- contract of `FusedKernel.run` for the kernel of `torus_matrix`
    (kc : orbit.torus.KernelContract kernel) {G P : Type} [MeasurableSpace P] {nk nr : G → ℕ}
    {nl nF nkF Bk N1 N2 J1 J2 V1 V2 : ℕ} {sz : Fin Bk → ℕ}
    {middles : (g : G) → (b : Fin Bk) → (Fin (nr g * sz b) → Fin (nk g) → ComplexBall) →
      (Fin (N1 * N2) → Fin (nk g) → ComplexBall) → Prog (orbit.torus.Middles (nr g * sz b) (N1 * N2))}
    {middlesF : (b : Fin Bk) → (Fin (nF * sz b) → Fin nkF → ComplexBall) →
      (Fin (N1 * N2) → Fin nkF → ComplexBall) → Prog (orbit.torus.Middles (nF * sz b) (N1 * N2))}
    -- what `ball_product` does before its radius
    (mc : ∀ g b, orbit.torus.MiddlesContract (middles g b)) (mcF : ∀ b, orbit.torus.MiddlesContract (middlesF b))
    -- `plan_centre`, conclusion 5 (data; no Lean): the samples and the largest indices of the keys
    (samples1 : 2 * J1 + 1 ≤ N1) (samples2 : 2 * J2 + 1 ≤ N2) (half : 2 * V1 ≤ J1 ∧ 2 * V2 ≤ J2)
    (key : (g : G) → Fin (nk g) → Label) (keyF : Fin nkF → Label)
    -- `J`, `V`: the largest indices (`plan_families`, conclusion 4; `plan_centre`, line 1007). `vel`: the slots below 12
    -- are sampled with `vel_keys` (lines 1038-1039). `W`, `frc`: the places of the slots and forces in the calls
    (all : ∀ g k, |(key g k).1| ≤ (J1 : ℤ) ∧ |(key g k).2| ≤ (J2 : ℤ))
    (allF : ∀ k, |(keyF k).1| ≤ (J1 : ℤ) ∧ |(keyF k).2| ≤ (J2 : ℤ))
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (frc : Fin 3 → Option (Fin nF))
    (vel : ∀ a e y, a < 6 → W a e = some y → ∀ k, |(key y.1 k).1| ≤ (V1 : ℤ) ∧ |(key y.1 k).2| ≤ (V2 : ℤ))
    -- contract of `roots_of_unity`
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    -- the exact numbers
    (node : cell_centre.Node sz → P) (A : (g : G) → Fin (nr g) → P → Fin (nk g) → ℂ) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → P → Fin nkF → ℂ) (q R : P → ℝ) (Wt : cell_centre.Node sz → ℝ)
    -- contract of `slot_values`
    {amps : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (nk g) → ComplexBall}
    (amps_encl : ∀ g b r ν k, EnclosesC (amps g b (finProdFinEquiv (r, ν)) k) (A g r (node ⟨b, ν⟩) k))
    -- conclusion of `forcing_mix` (page only)
    {ampsF : (b : Fin Bk) → Fin (nF * sz b) → Fin nkF → ComplexBall}
    (mix : cell_centre.MixEncloses node lam B ampsF)
    -- the calls of `torus_samples` (lines 1038-1051, 1060-1062); a call without names is not made (`if sel`,
    -- `if values_b`), so nothing is assumed of it
    {samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall}
    (calls : ∀ g b, 0 < nr g → samp g b ∈
      orbit.torus.torus_samples M kernel (middles g b) (by omega) (by omega) (key g) roots1
      roots2 (amps g b))
    {sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall}
    (callsF : ∀ b, 0 < nF → sampF b ∈
      orbit.torus.torus_samples M kernel (middlesF b) (by omega) (by omega) keyF roots1 roots2
      (ampsF b))
    -- contracts of `node_symbols` and `CellGrid.weights`
    {qb rb wt : cell_centre.Node sz → RealBall} (qb_encl : ∀ ν, Encloses (qb ν) (q (node ν)))
    (rb_encl : ∀ ν, Encloses (rb ν) (R (node ν))) (wt_encl : ∀ ν, Encloses (wt ν) (Wt ν))
    (g : ℕ) :
    let tree := cell_centre.integrand (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc)
      (fun i : cell_centre.Node sz × (Fin N1 × Fin N2) => qb i.1) (fun i => rb i.1) (fun i => wt i.1) g
    let Fx : P → Fin 3 → ℝ × ℝ → ℝ := fun p c x => cell_centre.exactF key A W keyF lam B frc q R p c g x
    let sq : P → ℝ → ℝ → ℝ := fun p a1 a2 =>
      Fx p 0 (a1, a2) ^ 2 + q p * Fx p 1 (a1, a2) ^ 2 + q p * Fx p 2 (a1, a2) ^ 2
    let t : cell_centre.Node sz × (Fin N1 × Fin N2) → ℝ := fun i =>
      sq (node i.1) (2 * Real.pi * (i.2.1 : ℕ) / N1) (2 * Real.pi * (i.2.2 : ℕ) / N2) * Wt i.1
    let Gm : P → ℝ := fun p => torus_mean (sq p)
    (∀ E, tree = some E → ∀ E', cell_centre.Reordered E E' →
      BallArr.Encloses (E'.eval M keepLow) (fun i => (t i : ℂ))) ∧
    (tree = none → ∀ p a1 a2, sq p a1 a2 = 0) ∧
    (∀ p, (∑ s : Fin N1 × Fin N2, sq p (2 * Real.pi * (s.1 : ℕ) / N1) (2 * Real.pi * (s.2 : ℕ) / N2))
      / ((N1 * N2 : ℕ) : ℝ) = Gm p) ∧
    (∀ (μ : MeasureTheory.Measure P) (Adm : (P → ℝ) → Prop), UpperRule Wt node μ Adm → Adm Gm → (∀ p, 0 ≤ q p) →
      ∫ p, Gm p ∂μ ≤ (∑ b : Fin Bk, ∑ ν : Fin (sz b), ∑ s, t (⟨b, ν⟩, s)) / ((N1 * N2 : ℕ) : ℝ)) := by
  intro tree Fx sq t Gm
  have base := cell_centre.contract_samples M keepLow kc mc mcF samples1 samples2 half key keyF all allF W frc vel
    roots1 roots2 h1 h2 small1 small2 node A lam B q R Wt amps_encl mix calls callsF qb_encl rb_encl wt_encl g
  have N1pos : 0 < N1 := by omega
  have N2pos : 0 < N2 := by omega
  obtain ⟨u_encl, u0, b_encl, b0⟩ := leaves_enclose M kc mc mcF N1pos N2pos key keyF roots1 roots2 h1 h2 small1 small2
    node A W lam B frc amps_encl mix calls callsF
  refine ⟨fun E hE E' hr => ?_, fun hn p a1 a2 => ?_, base.2.1, base.2.2⟩
  · have C := fun c : Fin 3 => component_means (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
      (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1)
      (fun a e i => cell_centre.slotValue key A W (node i.1) (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) a e)
      (fun c i => cell_centre.forceValue keyF lam B frc (node i.1) (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) c)
      (fun i => q (node i.1)) (fun i => R (node i.1))
      (fun a e h i => by unfold cell_centre.slotValue; rw [u0 a e h]; rfl) u_encl
      (fun c h i => by unfold cell_centre.forceValue; rw [b0 c h]; rfl) b_encl
      (fun i => qb_encl i.1) (fun i => rb_encl i.1) c g
    have ql : Means (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) (some (.leaf (k := .real) (fun i => qb i.1)))
        (fun i => q (node i.1)) := ⟨trivial, fun x => ⟨by simpa using qb_encl x.1, by simp⟩⟩
    have wl : Means (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) (some (.leaf (k := .real) (fun i => wt i.1)))
        (fun i => Wt i.1) := ⟨trivial, fun x => ⟨by simpa using wt_encl x.1, by simp⟩⟩
    have m : Means tree t := by
      refine (((((C 0).mul (C 0)).add (ql.mul ((C 1).mul (C 1)))).add (ql.mul ((C 2).mul (C 2)))).mul wl).congr
        fun i => ?_
      have e : cell_centre.angle N1 N2 (finProdFinEquiv i.2)
          = (2 * Real.pi * (i.2.1 : ℕ) / N1, 2 * Real.pi * (i.2.2 : ℕ) / N2) := by
        unfold cell_centre.angle
        rw [Equiv.symm_apply_apply]
      simp only [t, sq, Fx, cell_centre.exactF, e]
      ring
    rw [hE] at m
    have m' := (hr.denotes _).1 m
    exact _root_.BallExpr.eval_encloses M keepLow E' m'.1 m'.2
  · have none3 : ∀ c : Fin 3, cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
        (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) c g
          = none := by
      simp only [tree, cell_centre.integrand, cell_centre.weightedSquare] at hn
      intro c
      cases h0 : cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
          (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) 0 g <;>
        cases h1' : cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
          (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) 1 g <;>
        cases h2' : cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
          (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) 2 g <;>
        rw [h0, h1', h2'] at hn <;> simp [cell_centre.oadd, cell_centre.omul] at hn
      fin_cases c
      · exact h0
      · exact h1'
      · exact h2'
    have zero : ∀ c : Fin 3, Fx p c (a1, a2) = 0 := by
      intro c
      obtain ⟨Af, hAf, Af0⟩ := cell_centre.exactF_modeSum (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) key A W
        keyF lam B frc q R all allF vel half (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc)
        (fun i => qb i.1) (fun i => rb i.1) u0 b0 c g
      simp only [Fx]
      rw [hAf, modeSum_keys]
      simp [Af0 (none3 c)]
    simp only [sq, zero]
    ring

/-- The balls of the components of `F_()` at the samples of the block `b`, as `analyse_samples` gets them. -/
noncomputable def cell_centre.kernelRows (M : ArithModel) (keepLow : Bool) {G : Type} {nr : G → ℕ} {nF Bk N1 N2 : ℕ}
    {sz : Fin Bk → ℕ} (samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall)
    (frc : Fin 3 → Option (Fin nF)) (qb rb : cell_centre.Node sz → RealBall) (b : Fin Bk) (c : Fin 3) (ν : Fin (sz b))
    (s : Fin (N1 * N2)) : RealBall :=
  cell_centre.rows M keepLow (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1)
    (fun i => rb i.1) c 0 (⟨b, ν⟩, finProdFinEquiv.symm s)

/-- The components that are not formally 0 (`e_slots`, line 982). It depends on the plan alone: on which slots and
forces there are, not on the numbers in the balls. -/
def cell_centre.eSlots {G : Type} {nr : G → ℕ} {nF Bk N1 N2 : ℕ} {sz : Fin Bk → ℕ}
    (samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall)
    (frc : Fin 3 → Option (Fin nF)) (qb rb : cell_centre.Node sz → RealBall) : Finset (Fin 3) :=
  Finset.univ.filter fun c => (cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
    (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) c 0).isSome

/-- **(6), conclusion 2 of `cell_centre` for the rows of the program.** `cell_centre.pairing_samples` for any balls
`rows` of the components that are not formally 0, computed by their trees with the operations in any order
(`cell_centre.Reordered`): the kernel of the power `()` sorts the operands. The other data, hypotheses and the conclusion
are the same. -/
theorem cell_centre.pairing_formula (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (keepLow : Bool) {kernel}
    -- contract of `FusedKernel.run` for the kernel of `torus_matrix`
    (kc : orbit.torus.KernelContract kernel) {G : Type} {nk_s nr : G → ℕ}
    {nl nF nkF Bk J nk N1 N2 J1 J2 V1 V2 Z1 Z2 : ℕ} {sz : Fin Bk → ℕ} {Kc : Fin J → Fin 3 → ℕ}
    {size : (j : Fin J) → (c : Fin 3) → Fin (Kc j c) → ℕ}
    {middles : (g : G) → (b : Fin Bk) → (Fin (nr g * sz b) → Fin (nk_s g) → ComplexBall) →
      (Fin (N1 * N2) → Fin (nk_s g) → ComplexBall) → Prog (orbit.torus.Middles (nr g * sz b) (N1 * N2))}
    {middlesF : (b : Fin Bk) → (Fin (nF * sz b) → Fin nkF → ComplexBall) →
      (Fin (N1 * N2) → Fin nkF → ComplexBall) → Prog (orbit.torus.Middles (nF * sz b) (N1 * N2))}
    -- what `ball_product` does before its radius
    (mc : ∀ g b, orbit.torus.MiddlesContract (middles g b)) (mcF : ∀ b, orbit.torus.MiddlesContract (middlesF b))
    -- `plan_centre`, conclusion 5 (data; no Lean), and the sizes of the data (`defect/ranges.py:80`)
    (samples1 : 2 * J1 + 1 ≤ N1) (samples2 : 2 * J2 + 1 ≤ N2) (half : 2 * V1 ≤ J1 ∧ 2 * V2 ≤ J2)
    (tested1 : J1 + Z1 + 1 ≤ N1) (tested2 : J2 + Z2 + 1 ≤ N2) (own1 : 2 * Z1 + 1 ≤ N1) (own2 : 2 * Z2 + 1 ≤ N2)
    (samples : N1 * N2 ≤ 10 ^ 6) (some_key : 0 < nk) (keys_le : nk ≤ 40401)
    (key_s : (g : G) → Fin (nk_s g) → Label) (keyF : Fin nkF → Label)
    -- as in `contract_samples`
    (all : ∀ g k, |(key_s g k).1| ≤ (J1 : ℤ) ∧ |(key_s g k).2| ≤ (J2 : ℤ))
    (allF : ∀ k, |(keyF k).1| ≤ (J1 : ℤ) ∧ |(keyF k).2| ≤ (J2 : ℤ))
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (frc : Fin 3 → Option (Fin nF))
    (vel : ∀ a e y, a < 6 → W a e = some y → ∀ k, |(key_s y.1 k).1| ≤ (V1 : ℤ) ∧ |(key_s y.1 k).2| ≤ (V2 : ℤ))
    -- the test keys and their chunks (`plan_families`, conclusions 3 and 4; `slot_values`, conclusions 2 and 3)
    (chunks : ∀ j c k, 0 < size j c k)
    (place : (j : Fin J) → (c : Fin 3) → (Σ k : Fin (Kc j c), Fin (size j c k)) → Fin nk)
    (place_inj : ∀ j c, Function.Injective (place j c))
    (key : Fin nk → Label) (keys : Function.Injective key)
    (test_keys : ∀ m, |(key m).1| ≤ (Z1 : ℤ) ∧ |(key m).2| ≤ (Z2 : ℤ))
    (ζ : Fin J → Fin 3 → cell_centre.Node sz → Label → ℂ)
    (no_piece : ∀ j c ν m, m ∉ Set.range (place j c) → ζ j c ν (key m) = 0)
    -- contract of `roots_of_unity`
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    -- the exact numbers
    (A : (g : G) → Fin (nr g) → cell_centre.Node sz → Fin (nk_s g) → ℂ) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → cell_centre.Node sz → Fin nkF → ℂ) (Wt q R : cell_centre.Node sz → ℝ)
    -- contract of `slot_values`
    {amps : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (nk_s g) → ComplexBall}
    (amps_encl : ∀ g b r ν k, EnclosesC (amps g b (finProdFinEquiv (r, ν)) k) (A g r ⟨b, ν⟩ k))
    -- conclusion of `forcing_mix` (page only)
    {ampsF : (b : Fin Bk) → Fin (nF * sz b) → Fin nkF → ComplexBall}
    (mix : cell_centre.MixEncloses id lam B ampsF)
    -- the calls of `torus_samples`
    {samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall}
    (calls : ∀ g b, 0 < nr g → samp g b ∈
      orbit.torus.torus_samples M kernel (middles g b) (by omega) (by omega) (key_s g) roots1
      roots2 (amps g b))
    {sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall}
    (callsF : ∀ b, 0 < nF → sampF b ∈
      orbit.torus.torus_samples M kernel (middlesF b) (by omega) (by omega) keyF roots1 roots2
      (ampsF b))
    -- the balls of the test fields, of the nodes (`node_symbols`, `CellGrid.weights`) and of `torus_matrix`
    {zb : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexBall}
    (zb_encl : ∀ j c ν k m, EnclosesC (zb j c ν k m) (ζ j c ν (key (place j c ⟨k, m⟩))))
    {wb qb rb : cell_centre.Node sz → RealBall} (wb_encl : ∀ ν, Encloses (wb ν) (Wt ν))
    (qb_encl : ∀ ν, Encloses (qb ν) (q ν)) (rb_encl : ∀ ν, Encloses (rb ν) (R ν))
    {T : Fin (N1 * N2) → Fin nk → ComplexBall}
    (T_encl : ∀ s m, EnclosesC (T s m)
      (orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val))
    -- what `cudaGetLastError` returns (contract of `product`)
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    -- the calls of the pairing
    {D : Fin (N1 * N2) → Fin nk → ComplexF}
    {Zh : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexF}
    {z2 : Fin J → Fin 3 → cell_centre.Node sz → Float64Val}
    (tests : ∀ j c ν, (Zh j c ν, D, z2 j c ν) ∈ test_field_analysis M
      (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T)
    {rows : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (N1 * N2) → RealBall}
    (rows_def : ∀ b, ∀ c ∈ cell_centre.eSlots samp W sampF frc qb rb, ∀ E,
      cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) (cell_centre.slotLeaves samp W)
        (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) c 0 = some E →
      ∃ E', cell_centre.Reordered E E' ∧
        ∀ ν s, rows b c ν s = E'.eval M keepLow (⟨b, ν⟩, finProdFinEquiv.symm s))
    {amp : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (nk * 2) → Float64Val}
    {err2 : (b : Fin Bk) → Fin 3 → Fin (sz b) → Float64Val}
    (analyses : ∀ b, ∀ c ∈ cell_centre.eSlots samp W sampF frc qb rb, (amp b c, err2 b c) ∈ analyse_samples M M0
      lastError (rows b c) (cell_centre.matrix D))
    (zeros : ∀ b c, c ∉ cell_centre.eSlots samp W sampF frc qb rb →
      amp b c = (fun _ _ => float64Zero) ∧ err2 b c = fun _ => float64Zero)
    {ea : Fin Bk → Fin 1 → Float64Val} {ec : Fin Bk → Fin J → Float64Val}
    (pairs : ∀ b, (ea b, ec b) ∈ pair_with_tests M (fun _ : Fin 1 => cell_centre.pieces (err2 b))
      (fun j => cell_centre.pieces fun c ν => z2 j c ⟨b, ν⟩))
    {table : Fin (Bk + 1) → Fin 1 → Fin J → Float64Val × Float64Val}
    (adds : ∀ b : Fin Bk, table b.succ ∈ add_pairing M M0 lastError (fun _ : Fin 1 => cell_centre.ampRow (amp b))
      (ea b) (fun j => cell_centre.testRow fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) (ec b) id
      (table b.castSucc))
    (start : ∀ j, NonNegOrInf (table 0 0 j).2)
    (j : Fin J) :
    let total := ∑ ν : cell_centre.Node sz, Wt ν * torus_mean fun a1 a2 => ∑ c : Fin 3, (if c = 0 then 1 else q ν) *
      (cell_centre.exactF key_s A W keyF lam B frc q R ν c 0 (a1, a2) * modeSum (List.ofFn key) (ζ j c ν) (a1, a2))
    let old := table 0 0 j
    let new := table (Fin.last Bk) 0 j
    let tiny_a := fun b => (ea b 0).val < 2 / 10 ^ 149 ∧
      l2 (fun l => (cell_centre.ampRow (amp b) l).val) < 1 / 10 ^ 132
    let tiny_c := fun b => (ec b j).val < 2 / 10 ^ 149 ∧
      l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) l).val)
        < 1 / 10 ^ 132
    NonNegOrInf new.2 ∧
    (new.2.IsFin → old.2.IsFin ∧ (0 < Bk → new.1.IsFin) ∧ old.2.val ≤ new.2.val ∧
      ∀ L : ℝ, 1 ≤ L →
        (∀ b, tiny_a b →
          l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) l).val) ≤ L
            ∧ (ec b j).val ≤ L) →
        (∀ b, tiny_c b → l2 (fun l => (cell_centre.ampRow (amp b) l).val) ≤ L ∧ (ea b 0).val ≤ L) →
        ∃ loss : Fin Bk → ℝ, (∀ b, 0 ≤ loss b ∧ loss b ≤ 7 * L / 10 ^ 157) ∧
          (∀ b, ¬ tiny_a b → ¬ tiny_c b → loss b = 0) ∧
          (∀ S : ℝ, |S - old.1.val| ≤ old.2.val → |S + total - new.1.val| ≤ new.2.val + ∑ b, loss b) ∧
          ∀ S lam' : ℝ, |S - old.1.val| ≤ (1 - 3 / 10 ^ 7) * old.2.val + lam' →
            |S + total - new.1.val| ≤ (1 - 3 / 10 ^ 7) * new.2.val + lam' + ∑ b, loss b) := by
  have N1pos : 0 < N1 := by omega
  have N2pos : 0 < N2 := by omega
  obtain ⟨u_encl, u0, b_encl, b0⟩ := leaves_enclose M kc mc mcF N1pos N2pos key_s keyF roots1 roots2 h1 h2 small1
    small2 id A W lam B frc amps_encl mix calls callsF
  have modes := fun c : Fin 3 => cell_centre.exactF_modeSum (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) key_s A W
    keyF lam B frc q R all allF vel half (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc)
    (fun i => qb i.1) (fun i => rb i.1) u0 b0 c 0
  choose Af hAf Af0 using modes
  have y_encl : ∀ b, ∀ c ∈ cell_centre.eSlots samp W sampF frc qb rb, ∀ ν s,
      Encloses (rows b c ν s) (modeSum (cell_centre.keyBox J1 J2) (Af c ⟨b, ν⟩) (cell_centre.angle N1 N2 s)) := by
    intro b c hc ν s
    have some_c := (Finset.mem_filter.1 hc).2
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 some_c
    obtain ⟨E', hr, eq⟩ := rows_def b c hc E hE
    have m := component_means (ι := cell_centre.Node sz × (Fin N1 × Fin N2))
      (cell_centre.slotLeaves samp W) (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1)
      (fun a e i => cell_centre.slotValue key_s A W i.1 (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) a e)
      (fun c i => cell_centre.forceValue keyF lam B frc i.1 (cell_centre.angle N1 N2 (finProdFinEquiv i.2)) c)
      (fun i => q i.1) (fun i => R i.1)
      (fun a e h i => by unfold cell_centre.slotValue; rw [u0 a e h]; rfl) u_encl
      (fun c h i => by unfold cell_centre.forceValue; rw [b0 c h]; rfl) b_encl
      (fun i => qb_encl i.1) (fun i => rb_encl i.1) c 0
    rw [hE] at m
    have m' := (hr.denotes _).1 m
    have h := (_root_.BallExpr.eval_encloses M keepLow E' m'.1 m'.2 (⟨b, ν⟩, finProdFinEquiv.symm s)).1
    dsimp only at h
    rw [Equiv.apply_symm_apply] at h
    rw [eq, ← hAf]
    exact h
  have main := cell_centre.pairing M M0 lastError (Bk := Bk) (J := J) (nk := nk) (N1 := N1) (N2 := N2) (sz := sz)
    (Kc := Kc) (size := size) key (cell_centre.keyBox J1 J2) (cell_centre.eSlots samp W sampF frc qb rb) Af ζ Wt q
    (Nat.mul_pos N1pos N2pos) samples some_key keys_le chunks place place_inj keys
    (fun m => by
      have h := test_keys m
      have a : (2 * Z1 + 1 : ℤ) ≤ N1 := by exact_mod_cast own1
      have b : (2 * Z2 + 1 : ℤ) ≤ N2 := by exact_mod_cast own2
      constructor <;> omega)
    (cell_centre.keyBox_nodup J1 J2)
    (fun k hk m => by
      have h := test_keys m
      have h' := cell_centre.mem_keyBox.1 hk
      have a : (J1 + Z1 + 1 : ℤ) ≤ N1 := by exact_mod_cast tested1
      have b : (J2 + Z2 + 1 : ℤ) ≤ N2 := by exact_mod_cast tested2
      constructor <;> omega)
    (fun c hc ν k _ => by
      refine Af0 c ?_ ν k
      unfold cell_centre.eSlots at hc
      simpa using hc)
    no_piece y_encl zb_encl wb_encl qb_encl T_encl last kept tests analyses zeros pairs adds start j
  have tot : (∑ ν : cell_centre.Node sz, cell_centre.value (cell_centre.keyBox J1 J2) (List.ofFn key) (Wt ν) (q ν)
        (fun c => Af c ν) (fun c => ζ j c ν))
      = ∑ ν : cell_centre.Node sz, Wt ν * torus_mean fun a1 a2 => ∑ c : Fin 3, (if c = 0 then 1 else q ν) *
        (cell_centre.exactF key_s A W keyF lam B frc q R ν c 0 (a1, a2) *
          modeSum (List.ofFn key) (ζ j c ν) (a1, a2)) := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold cell_centre.value
    simp only [hAf]
  dsimp only at main ⊢
  rw [tot] at main
  exact main

/-- The rows in the written order, `cell_centre.kernelRows`, are one choice of `rows` in `cell_centre.pairing_formula`. -/
theorem cell_centre.kernelRows_reordered (M : ArithModel) (keepLow : Bool) {G : Type} {nr : G → ℕ} {nF Bk N1 N2 : ℕ}
    {sz : Fin Bk → ℕ} (samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall)
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall)
    (frc : Fin 3 → Option (Fin nF)) (qb rb : cell_centre.Node sz → RealBall) :
    ∀ b, ∀ c ∈ cell_centre.eSlots samp W sampF frc qb rb, ∀ E,
      cell_centre.component (ι := cell_centre.Node sz × (Fin N1 × Fin N2)) (cell_centre.slotLeaves samp W)
        (cell_centre.forceLeaves sampF frc) (fun i => qb i.1) (fun i => rb i.1) c 0 = some E →
      ∃ E', cell_centre.Reordered E E' ∧ ∀ ν s,
        cell_centre.kernelRows M keepLow samp W sampF frc qb rb b c ν s
          = E'.eval M keepLow (⟨b, ν⟩, finProdFinEquiv.symm s) := by
  intro b c _ E hE
  refine ⟨E, .refl _, fun ν s => ?_⟩
  unfold cell_centre.kernelRows cell_centre.rows
  rw [hE]
  rfl

/-- **(5), conclusion 2 of `cell_centre` without `y_encl`.** Data of the fields as in `cell_centre.contract_samples`,
here with the exact numbers given node by node (the point of a node is the node). Data of the tests and calls as in
`cell_centre.pairing`; `key`, `nk`, `size`, `place`, `ζ`, `zb`, `T`, `D`, `Zh`, `z2`, `amp`, `err2`, `ea`, `ec`, `table`
are those of that theorem. `F_()` is the exact `exactF` with `g = 0`, its balls are `cell_centre.kernelRows`.
Conclusion: that of `cell_centre.pairing`, with `total = Σ_ν W°_ν · mean(F_() · ζ_j)`. -/
theorem cell_centre.pairing_samples (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (keepLow : Bool) {kernel}
    -- contract of `FusedKernel.run` for the kernel of `torus_matrix`
    (kc : orbit.torus.KernelContract kernel) {G : Type} {nk_s nr : G → ℕ}
    {nl nF nkF Bk J nk N1 N2 J1 J2 V1 V2 Z1 Z2 : ℕ} {sz : Fin Bk → ℕ} {Kc : Fin J → Fin 3 → ℕ}
    {size : (j : Fin J) → (c : Fin 3) → Fin (Kc j c) → ℕ}
    {middles : (g : G) → (b : Fin Bk) → (Fin (nr g * sz b) → Fin (nk_s g) → ComplexBall) →
      (Fin (N1 * N2) → Fin (nk_s g) → ComplexBall) → Prog (orbit.torus.Middles (nr g * sz b) (N1 * N2))}
    {middlesF : (b : Fin Bk) → (Fin (nF * sz b) → Fin nkF → ComplexBall) →
      (Fin (N1 * N2) → Fin nkF → ComplexBall) → Prog (orbit.torus.Middles (nF * sz b) (N1 * N2))}
    -- what `ball_product` does before its radius
    (mc : ∀ g b, orbit.torus.MiddlesContract (middles g b)) (mcF : ∀ b, orbit.torus.MiddlesContract (middlesF b))
    -- `plan_centre`, conclusion 5 (data; no Lean), and the sizes of the data (`defect/ranges.py:80`)
    (samples1 : 2 * J1 + 1 ≤ N1) (samples2 : 2 * J2 + 1 ≤ N2) (half : 2 * V1 ≤ J1 ∧ 2 * V2 ≤ J2)
    (tested1 : J1 + Z1 + 1 ≤ N1) (tested2 : J2 + Z2 + 1 ≤ N2) (own1 : 2 * Z1 + 1 ≤ N1) (own2 : 2 * Z2 + 1 ≤ N2)
    (samples : N1 * N2 ≤ 10 ^ 6) (some_key : 0 < nk) (keys_le : nk ≤ 40401)
    (key_s : (g : G) → Fin (nk_s g) → Label) (keyF : Fin nkF → Label)
    -- as in `contract_samples`
    (all : ∀ g k, |(key_s g k).1| ≤ (J1 : ℤ) ∧ |(key_s g k).2| ≤ (J2 : ℤ))
    (allF : ∀ k, |(keyF k).1| ≤ (J1 : ℤ) ∧ |(keyF k).2| ≤ (J2 : ℤ))
    (W : ℕ → ℕ → Option (Σ g, Fin (nr g))) (frc : Fin 3 → Option (Fin nF))
    (vel : ∀ a e y, a < 6 → W a e = some y → ∀ k, |(key_s y.1 k).1| ≤ (V1 : ℤ) ∧ |(key_s y.1 k).2| ≤ (V2 : ℤ))
    -- the test keys and their chunks (`plan_families`, conclusions 3 and 4; `slot_values`, conclusions 2 and 3)
    (chunks : ∀ j c k, 0 < size j c k)
    (place : (j : Fin J) → (c : Fin 3) → (Σ k : Fin (Kc j c), Fin (size j c k)) → Fin nk)
    (place_inj : ∀ j c, Function.Injective (place j c))
    (key : Fin nk → Label) (keys : Function.Injective key)
    (test_keys : ∀ m, |(key m).1| ≤ (Z1 : ℤ) ∧ |(key m).2| ≤ (Z2 : ℤ))
    (ζ : Fin J → Fin 3 → cell_centre.Node sz → Label → ℂ)
    (no_piece : ∀ j c ν m, m ∉ Set.range (place j c) → ζ j c ν (key m) = 0)
    -- contract of `roots_of_unity`
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    -- the exact numbers
    (A : (g : G) → Fin (nr g) → cell_centre.Node sz → Fin (nk_s g) → ℂ) (lam : Fin nl → ℝ)
    (B : Fin nl → Fin nF → cell_centre.Node sz → Fin nkF → ℂ) (Wt q R : cell_centre.Node sz → ℝ)
    -- contract of `slot_values`
    {amps : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (nk_s g) → ComplexBall}
    (amps_encl : ∀ g b r ν k, EnclosesC (amps g b (finProdFinEquiv (r, ν)) k) (A g r ⟨b, ν⟩ k))
    -- conclusion of `forcing_mix` (page only)
    {ampsF : (b : Fin Bk) → Fin (nF * sz b) → Fin nkF → ComplexBall}
    (mix : cell_centre.MixEncloses id lam B ampsF)
    -- the calls of `torus_samples`
    {samp : (g : G) → (b : Fin Bk) → Fin (nr g * sz b) → Fin (N1 * N2) → RealBall}
    (calls : ∀ g b, 0 < nr g → samp g b ∈
      orbit.torus.torus_samples M kernel (middles g b) (by omega) (by omega) (key_s g) roots1
      roots2 (amps g b))
    {sampF : (b : Fin Bk) → Fin (nF * sz b) → Fin (N1 * N2) → RealBall}
    (callsF : ∀ b, 0 < nF → sampF b ∈
      orbit.torus.torus_samples M kernel (middlesF b) (by omega) (by omega) keyF roots1 roots2
      (ampsF b))
    -- the balls of the test fields, of the nodes (`node_symbols`, `CellGrid.weights`) and of `torus_matrix`
    {zb : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexBall}
    (zb_encl : ∀ j c ν k m, EnclosesC (zb j c ν k m) (ζ j c ν (key (place j c ⟨k, m⟩))))
    {wb qb rb : cell_centre.Node sz → RealBall} (wb_encl : ∀ ν, Encloses (wb ν) (Wt ν))
    (qb_encl : ∀ ν, Encloses (qb ν) (q ν)) (rb_encl : ∀ ν, Encloses (rb ν) (R ν))
    {T : Fin (N1 * N2) → Fin nk → ComplexBall}
    (T_encl : ∀ s m, EnclosesC (T s m)
      (orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val))
    -- what `cudaGetLastError` returns (contract of `product`)
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    -- the calls of the pairing
    {D : Fin (N1 * N2) → Fin nk → ComplexF}
    {Zh : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexF}
    {z2 : Fin J → Fin 3 → cell_centre.Node sz → Float64Val}
    (tests : ∀ j c ν, (Zh j c ν, D, z2 j c ν) ∈ test_field_analysis M
      (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T)
    {amp : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (nk * 2) → Float64Val}
    {err2 : (b : Fin Bk) → Fin 3 → Fin (sz b) → Float64Val}
    (analyses : ∀ b, ∀ c ∈ cell_centre.eSlots samp W sampF frc qb rb, (amp b c, err2 b c) ∈ analyse_samples M M0
      lastError (cell_centre.kernelRows M keepLow samp W sampF frc qb rb b c) (cell_centre.matrix D))
    (zeros : ∀ b c, c ∉ cell_centre.eSlots samp W sampF frc qb rb →
      amp b c = (fun _ _ => float64Zero) ∧ err2 b c = fun _ => float64Zero)
    {ea : Fin Bk → Fin 1 → Float64Val} {ec : Fin Bk → Fin J → Float64Val}
    (pairs : ∀ b, (ea b, ec b) ∈ pair_with_tests M (fun _ : Fin 1 => cell_centre.pieces (err2 b))
      (fun j => cell_centre.pieces fun c ν => z2 j c ⟨b, ν⟩))
    {table : Fin (Bk + 1) → Fin 1 → Fin J → Float64Val × Float64Val}
    (adds : ∀ b : Fin Bk, table b.succ ∈ add_pairing M M0 lastError (fun _ : Fin 1 => cell_centre.ampRow (amp b))
      (ea b) (fun j => cell_centre.testRow fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) (ec b) id
      (table b.castSucc))
    (start : ∀ j, NonNegOrInf (table 0 0 j).2)
    (j : Fin J) :
    let total := ∑ ν : cell_centre.Node sz, Wt ν * torus_mean fun a1 a2 => ∑ c : Fin 3, (if c = 0 then 1 else q ν) *
      (cell_centre.exactF key_s A W keyF lam B frc q R ν c 0 (a1, a2) * modeSum (List.ofFn key) (ζ j c ν) (a1, a2))
    let old := table 0 0 j
    let new := table (Fin.last Bk) 0 j
    let tiny_a := fun b => (ea b 0).val < 2 / 10 ^ 149 ∧
      l2 (fun l => (cell_centre.ampRow (amp b) l).val) < 1 / 10 ^ 132
    let tiny_c := fun b => (ec b j).val < 2 / 10 ^ 149 ∧
      l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) l).val)
        < 1 / 10 ^ 132
    NonNegOrInf new.2 ∧
    (new.2.IsFin → old.2.IsFin ∧ (0 < Bk → new.1.IsFin) ∧ old.2.val ≤ new.2.val ∧
      ∀ L : ℝ, 1 ≤ L →
        (∀ b, tiny_a b →
          l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) l).val) ≤ L
            ∧ (ec b j).val ≤ L) →
        (∀ b, tiny_c b → l2 (fun l => (cell_centre.ampRow (amp b) l).val) ≤ L ∧ (ea b 0).val ≤ L) →
        ∃ loss : Fin Bk → ℝ, (∀ b, 0 ≤ loss b ∧ loss b ≤ 7 * L / 10 ^ 157) ∧
          (∀ b, ¬ tiny_a b → ¬ tiny_c b → loss b = 0) ∧
          (∀ S : ℝ, |S - old.1.val| ≤ old.2.val → |S + total - new.1.val| ≤ new.2.val + ∑ b, loss b) ∧
          ∀ S lam' : ℝ, |S - old.1.val| ≤ (1 - 3 / 10 ^ 7) * old.2.val + lam' →
            |S + total - new.1.val| ≤ (1 - 3 / 10 ^ 7) * new.2.val + lam' + ∑ b, loss b) := by
  exact cell_centre.pairing_formula M M0 lastError keepLow kc mc mcF samples1 samples2 half tested1 tested2 own1 own2
    samples some_key keys_le key_s keyF all allF W frc vel chunks place place_inj key keys test_keys ζ no_piece roots1
    roots2 h1 h2 small1 small2 A lam B Wt q R amps_encl mix calls callsF zb_encl wb_encl qb_encl rb_encl T_encl last
    kept tests (cell_centre.kernelRows_reordered M keepLow samp W sampF frc qb rb) analyses zeros pairs adds start j

/-! ## The assumptions can hold together -/

private lemma zero_ball_words : EnclosesC
    (⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩ : ComplexBall) 0 := by
  have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
  have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
  rwa [v] at h

/-- All assumptions of `cell_centre.pairing_samples` and of `cell_centre.contract_samples` hold together: one block with
one node, one test field, one key `(0, 0)` everywhere, one sample, all slots and all three forces present, all amplitudes
0, the matrix 1. The example applies both theorems to these data. -/
example (M M0 : ArithModel) : ∃ table : Fin (1 + 1) → Fin 1 → Fin 1 → Float64Val × Float64Val,
    NonNegOrInf (table (Fin.last 1) 0 0).2 := by
  let lastError : List Bool → Prog ℤ := fun l => if l = [true] ∨ l = [true, true] then pure 0 else pure 1
  have one : (0 : ℤ) ∈ lastError [true] := by simp [lastError, Prog.mem_pure]
  have two : (0 : ℤ) ∈ lastError [true, true] := by simp [lastError, Prog.mem_pure]
  have last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0 := by
    intro l s h
    have ne : ¬ (l ++ [false] = [true] ∨ l ++ [false] = [true, true]) := by
      rintro (h | h) <;> · have := congrArg List.getLast? h; simp at this
    dsimp only [lastError] at h
    rw [if_neg ne, Prog.mem_pure] at h
    omega
  have kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0 := by
    intro s h
    dsimp only [lastError] at h
    rw [if_neg (by decide), Prog.mem_pure] at h
    omega
  have only : Function.Injective (fun _ : Σ _k : Fin 1, Fin 1 => (0 : Fin 1)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ -
    rw [Subsingleton.elim a c, Subsingleton.elim b d]
  -- the kernel of `torus_matrix` answers with the radius `+∞`
  let z : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩
  have enc : ∀ w : ℂ, EnclosesC z w := fun w => .of_not_isFin _ ⟨by simp [z], fun h => h.elim⟩ (fun h => h)
  have z0 : float64Zero.val = 0 := rfl
  have small : SmallLow float64Zero float64Zero := fun _ => ⟨trivial, by simp [z0]⟩
  let kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall := fun _ _ _ => Prog.any fun r => r = z
  have kc : orbit.torus.KernelContract kernel :=
    ⟨fun _ _ _ r h _ _ _ _ _ _ _ _ _ _ _ => by
      have e : r = z := h
      rw [e]; exact ⟨enc _, small, small⟩, fun _ _ _ => ⟨z, rfl⟩⟩
  obtain ⟨middles, mc, total⟩ := orbit.torus.middlesContract_can_hold (1 * 1) (1 * 1) 1
  let amps : Fin (1 * 1) → Fin 1 → ComplexBall :=
    fun _ _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩
  obtain ⟨r, hr⟩ : ∃ r, r ∈ orbit.torus.torus_samples M kernel middles (N1 := 1) (N2 := 1) (n2 := 1)
      Nat.one_pos Nat.one_pos
      (fun _ => (0 : Label)) (fun _ => z) (fun _ => z) amps := by
    refine orbit.torus.torus_samples.exists_result M kc _ _ _ _ _ _ fun T hT => ?_
    refine total _ _ (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) fun i k => ?_
    have h : T i k = z := hT i k
    rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
  let samp : (g : Fin 1) → (b : Fin 1) → Fin (1 * 1) → Fin (1 * 1) → RealBall := fun _ _ => r
  let sampF : (b : Fin 1) → Fin (1 * 1) → Fin (1 * 1) → RealBall := fun _ => r
  let W : ℕ → ℕ → Option (Σ _g : Fin 1, Fin 1) := fun _ _ => some ⟨0, 0⟩
  let frc : Fin 3 → Option (Fin 1) := fun _ => some 0
  let zr : RealBall := ⟨float64Zero, float64Zero, float64Zero⟩
  have zr_encl : Encloses zr (0 : ℝ) := zero_ball_real
  let T : Fin (1 * 1) → Fin 1 → ComplexBall := fun _ _ => BallOf.point (k := .complex) (float64One, float64Zero)
  have T_encl : ∀ (s : Fin (1 * 1)) (_m : Fin 1), EnclosesC (T s _m)
      (orbit.torus.entry 1 1 (0 : ℤ × ℤ) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val) := by
    intro s _
    have t : orbit.torus.entry 1 1 (0 : ℤ × ℤ) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val = 1 := by
      simp [orbit.torus.entry]
    have v : NumOf.val (k := .complex) (float64One, float64Zero) = 1 := by
      apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64One, float64Zero, Float64Val.val]
    have h := BallOf.point_encloses (k := .complex) (float64One, float64Zero)
    rw [v] at h
    rw [t]
    exact h
  obtain ⟨D, Zh, z2, amp, err2, ea, ec, table, tests, analyses, zeros, pairs, adds, first⟩ :=
    cell_centre.exists_result M M0 one two (Bk := 1) (J := 1) (nk := 1) (N1 := 1) (N2 := 1) (sz := fun _ => 1)
      (Kc := fun _ _ => 1) (size := fun _ _ _ => 1) (fun _ => 0) (fun _ _ _ => 0)
      (cell_centre.eSlots (sz := fun _ => 1) samp W sampF frc (fun _ => zr) (fun _ => zr))
      (cell_centre.kernelRows M true (sz := fun _ => 1) samp W sampF frc (fun _ => zr) (fun _ => zr))
      (fun _ _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩)
      (fun _ => zr) (fun _ => zr) T (by norm_num) (by simp) (fun _ => by simp)
      (fun _ => by simp [arith.fma_products.ceil_div])
      (by simp [arith.fma_products.ceil_div]) (fun _ _ => (float64Zero, float64Zero))
  have _first := cell_centre.contract_samples M true (kernel := kernel) kc (G := Fin 1) (P := Unit)
    (nk := fun _ => 1) (nr := fun _ => 1) (nl := 1) (nF := 1) (nkF := 1) (Bk := 1) (N1 := 1) (N2 := 1) (J1 := 0)
    (J2 := 0) (V1 := 0) (V2 := 0) (sz := fun _ => 1) (middles := fun _ _ => middles) (middlesF := fun _ => middles)
    (fun _ _ => mc) (fun _ => mc) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => 0) (fun _ => 0)
    (fun _ _ => by simp) (fun _ => by simp) W frc (fun _ _ _ _ _ _ => by simp) (fun _ => z) (fun _ => z)
    (fun _ => enc _) (fun _ => enc _) (fun _ => ⟨small, small⟩) (fun _ => ⟨small, small⟩) (fun _ => ())
    (fun _ _ _ _ => 0) (fun _ => 0) (fun _ _ _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (amps := fun _ _ => amps) (fun _ _ _ _ _ => zero_ball_words) (ampsF := fun _ => amps)
    (fun _ _ _ _ => by
      simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
      exact zero_ball_words)
    (samp := samp) (fun _ _ _ => hr) (sampF := sampF) (fun _ _ => hr)
    (qb := fun _ => zr) (rb := fun _ => zr) (wt := fun _ => zr) (fun _ => zr_encl) (fun _ => zr_encl)
    (fun _ => zr_encl) 0
  refine ⟨table, (cell_centre.pairing_samples M M0 lastError true (kernel := kernel) kc (G := Fin 1)
    (nk_s := fun _ => 1) (nr := fun _ => 1) (nl := 1) (nF := 1) (nkF := 1) (Bk := 1) (J := 1) (nk := 1) (N1 := 1)
    (N2 := 1) (J1 := 0) (J2 := 0) (V1 := 0) (V2 := 0) (Z1 := 0) (Z2 := 0) (sz := fun _ => 1) (Kc := fun _ _ => 1)
    (size := fun _ _ _ => 1) (middles := fun _ _ => middles) (middlesF := fun _ => middles) (fun _ _ => mc)
    (fun _ => mc) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ => 0) (fun _ => 0) (fun _ _ => by simp) (fun _ => by simp)
    W frc (fun _ _ _ _ _ _ => by simp) (fun _ _ _ => Nat.one_pos) (fun _ _ _ => 0) (fun _ _ => only) (fun _ => 0)
    (fun a b _ => Subsingleton.elim a b) (fun _ => by simp) (fun _ _ _ _ => 0) (fun _ _ _ _ _ => rfl) (fun _ => z)
    (fun _ => z) (fun _ => enc _) (fun _ => enc _) (fun _ => ⟨small, small⟩) (fun _ => ⟨small, small⟩)
    (fun _ _ _ _ => 0) (fun _ => 0) (fun _ _ _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (amps := fun _ _ => amps) (fun _ _ _ _ _ => zero_ball_words) (ampsF := fun _ => amps)
    (fun _ _ _ _ => by
      simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
      exact zero_ball_words)
    (samp := samp) (fun _ _ _ => hr) (sampF := sampF) (fun _ _ => hr) (fun _ _ _ _ _ => zero_ball_words)
    (wb := fun _ => zr) (qb := fun _ => zr) (rb := fun _ => zr) (fun _ => zr_encl) (fun _ => zr_encl)
    (fun _ => zr_encl) T_encl last kept tests analyses zeros pairs adds (fun j => ?_) 0).1⟩
  rw [first]
  exact nonNegOrInf_zero

end orbit.box

#print axioms orbit.box.cell_centre.sample_modeSum
#print axioms orbit.box.cell_centre.kernel_encloses
#print axioms orbit.box.cell_centre.modeSum_mul
#print axioms orbit.box.cell_centre.exactF_modeSum
#print axioms orbit.box.cell_centre.contract_samples
#print axioms orbit.box.cell_centre.pairing_samples
#print axioms orbit.box.cell_centre.contract_formula
#print axioms orbit.box.cell_centre.pairing_formula
