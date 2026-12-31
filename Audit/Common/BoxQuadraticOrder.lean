import Audit.Common.BoxQuadratic
import Audit.Common.KernelOrder

/-!
# `orbit/box.py`, `cell_quadratic`: the kernels for the operands in either order

`cell_quadratic.sq_kernel` and `cell_quadratic.cross_kernel` (`BoxQuadratic.lean`) are about the trees in the order in
which the formulas are written. `FusedKernel.__init__` sorts the two operands of each addition and multiplication by
their names (`arith/balls.py:561-562`; `KernelOrder.lean`). Here the same enclosures for every tree `E` with
`BallExpr.Reordered`.

`cell_quadratic.sq_kernel_any_order` also takes the trees over the slots that are present: `weighted_square`
(`box.py:138-144`) leaves out the term of a component that is formally 0.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls

namespace orbit.box

/-- **`cross_program`, for the operands in either order**: every ball that the kernel can compute for the component `c`
encloses `q̂ R⁻¹ w (v × z)_c`. Data and hypotheses of `cell_quadratic.cross_kernel`. -/
theorem cell_quadratic.cross_kernel_any_order (M : ArithModel) (keepLow : Bool) {ι : Type}
    (v z : Fin 3 → BallArr .real ι) (q r wt : BallArr .real ι) (V Z : Fin 3 → ι → ℝ) (Q R W : ι → ℝ)
    (v_encl : ∀ c x, Encloses (v c x) (V c x)) (z_encl : ∀ c x, Encloses (z c x) (Z c x))
    (q_encl : ∀ x, Encloses (q x) (Q x)) (r_encl : ∀ x, Encloses (r x) (R x)) (w_encl : ∀ x, Encloses (wt x) (W x))
    (c : Fin 3) (E : _root_.BallExpr ι .real)
    (order : _root_.BallExpr.Reordered (cell_quadratic.cross_formula v z q r wt c) E) (x : ι) :
    Encloses (E.eval M keepLow x)
      (cell_quadratic.cross_row (Q x) (R x) (W x) (fun d => V d x) (fun d => Z d x) c) := by
  have leaf : ∀ (a : BallArr .real ι) (X : ι → ℝ), (∀ y, Encloses (a y) (X y)) →
      BallArr.Encloses (k := .real) a (fun y => (X y : ℂ)) := fun a X h y => ⟨by simpa using h y, by simp⟩
  have hq := leaf q Q q_encl
  have hr := leaf r R r_encl
  have hw := leaf wt W w_encl
  have hv := fun d => leaf (v d) (V d) (v_encl d)
  have hz := fun d => leaf (z d) (Z d) (z_encl d)
  have row : ∀ y, cell_quadratic.cross_row (Q y) (R y) (W y) (fun d => V d y) (fun d => Z d y) c
      = Q y * (R y)⁻¹ * W y * (V (c + 1) y * Z (c + 2) y - V (c + 2) y * Z (c + 1) y) := by
    intro y
    fin_cases c <;> rfl
  have D : (cell_quadratic.cross_formula v z q r wt c).Denotes (fun y =>
      (cell_quadratic.cross_row (Q y) (R y) (W y) (fun d => V d y) (fun d => Z d y) c : ℂ)) := by
    refine ⟨_, _, ⟨_, _, ⟨_, _, hq, ⟨_, hr, fun _ => rfl⟩, fun _ => rfl⟩, hw, fun _ => rfl⟩,
      ⟨_, _, ⟨_, _, hv (c + 1), hz (c + 2), fun _ => rfl⟩,
        ⟨_, ⟨_, _, hv (c + 2), hz (c + 1), fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, fun y => ?_⟩
    dsimp only
    rw [row y]
    push_cast
    ring
  have e := order.encloses M keepLow
    (show (cell_quadratic.cross_formula v z q r wt c).Proper from
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩) D x
  simpa using e.1

/-! ## The squares over the slots that are present -/

/-- The square of one component; `none`: the component is formally 0. -/
def cell_quadratic.squareTerm {ι : Type} (a : Option (BallArr .real ι)) : Option (_root_.BallExpr ι .real) :=
  a.map fun a => .mul (.leaf (k := .real) a) (.leaf (k := .real) a)

/-- A term times the weight `q̂`. -/
def cell_quadratic.weighted {ι : Type} (q : BallArr .real ι) (t : Option (_root_.BallExpr ι .real)) :
    Option (_root_.BallExpr ι .real) :=
  t.map fun t => (_root_.BallExpr.mul (k₁ := .real) (k₂ := .real) (.leaf q) t : _root_.BallExpr ι .real)

/-- `total + term` with the formal zero left out. -/
def cell_quadratic.plus {ι : Type} :
    Option (_root_.BallExpr ι .real) → Option (_root_.BallExpr ι .real) → Option (_root_.BallExpr ι .real)
  | none, b => b
  | some a, none => some a
  | some a, some b => some (.add a b)

/-- `weighted_square` as the program builds it, over the components that are present. `none`: the formal zero. -/
def cell_quadratic.squareTree {ι : Type} (a : Fin 3 → Option (BallArr .real ι)) (q : BallArr .real ι) :
    Option (_root_.BallExpr ι .real) :=
  cell_quadratic.plus
    (cell_quadratic.plus (cell_quadratic.squareTerm (a 0)) (cell_quadratic.weighted q (cell_quadratic.squareTerm (a 1))))
    (cell_quadratic.weighted q (cell_quadratic.squareTerm (a 2)))

/-- `curl_sq`: `R⁻¹ R⁻¹` times the square; the formal zero stays one. -/
def cell_quadratic.curlTree {ι : Type} (o : Fin 3 → Option (BallArr .real ι)) (q r : BallArr .real ι) :
    Option (_root_.BallExpr ι .real) :=
  (cell_quadratic.squareTree o q).map fun t =>
    (_root_.BallExpr.mul (k₁ := .real) (k₂ := .real)
      (.mul (.inv (.leaf (k := .real) r)) (.inv (.leaf (k := .real) r))) t : _root_.BallExpr ι .real)

/-- With all six slots these are the trees of `cell_quadratic.sq_kernel`. -/
example {ι : Type} (a : Fin 3 → BallArr .real ι) (q r : BallArr .real ι) :
    cell_quadratic.squareTree (fun c => some (a c)) q = some (cell_quadratic.square_formula a q) ∧
    cell_quadratic.curlTree (fun c => some (a c)) q r = some (cell_quadratic.curl_formula a q r) := ⟨rfl, rfl⟩

/-- A tree, or the formal zero, stands for the numbers `X`. -/
private def Stands {ι : Type} (t : Option (_root_.BallExpr ι .real)) (X : ι → ℝ) : Prop :=
  (∀ E, t = some E → E.Proper ∧ E.Denotes (fun y => (X y : ℂ))) ∧ (t = none → ∀ y, X y = 0)

private lemma Stands.plus {ι : Type} {s t : Option (_root_.BallExpr ι .real)} {X Y : ι → ℝ} (hs : Stands s X)
    (ht : Stands t Y) : Stands (cell_quadratic.plus s t) (fun y => X y + Y y) := by
  cases s with
  | none =>
    have z : (fun y => X y + Y y) = Y := funext fun y => by rw [hs.2 rfl y, zero_add]
    rw [z]; exact ht
  | some a =>
    cases t with
    | none =>
      have z : (fun y => X y + Y y) = X := funext fun y => by rw [ht.2 rfl y, add_zero]
      rw [z]; exact hs
    | some b =>
      refine ⟨fun E hE => ?_, fun h => by simp [cell_quadratic.plus] at h⟩
      obtain rfl := (Option.some.inj hE).symm
      have ha := hs.1 a rfl
      have hb := ht.1 b rfl
      exact ⟨⟨ha.1, hb.1⟩, _, _, ha.2, hb.2, fun y => by push_cast; rfl⟩

private lemma Stands.square {ι : Type} (a : Option (BallArr .real ι)) (A : ι → ℝ)
    (encl : ∀ u, a = some u → ∀ y, Encloses (u y) (A y)) (zero : a = none → ∀ y, A y = 0) :
    Stands (cell_quadratic.squareTerm a) (fun y => A y ^ 2) := by
  cases a with
  | none => exact ⟨fun E h => (nomatch h), fun _ y => by simp [zero rfl y]⟩
  | some u =>
    refine ⟨fun E hE => ?_, fun h => (nomatch h)⟩
    obtain rfl := (Option.some.inj hE).symm
    have hu : BallArr.Encloses (k := .real) u (fun y => (A y : ℂ)) :=
      fun y => ⟨by simpa using encl u rfl y, by simp⟩
    exact ⟨⟨trivial, trivial⟩, _, _, hu, hu, fun y => by push_cast; ring⟩

private lemma Stands.weighted {ι : Type} {t : Option (_root_.BallExpr ι .real)} {X Q : ι → ℝ} {q : BallArr .real ι}
    (ht : Stands t X) (hq : ∀ y, Encloses (q y) (Q y)) :
    Stands (cell_quadratic.weighted q t) (fun y => Q y * X y) := by
  cases t with
  | none => exact ⟨fun E h => (nomatch h), fun _ y => by simp [ht.2 rfl y]⟩
  | some a =>
    refine ⟨fun E hE => ?_, fun h => (nomatch h)⟩
    obtain rfl := (Option.some.inj hE).symm
    have ha := ht.1 a rfl
    have q' : BallArr.Encloses (k := .real) q (fun y => (Q y : ℂ)) := fun y => ⟨by simpa using hq y, by simp⟩
    exact ⟨⟨trivial, ha.1⟩, _, _, q', ha.2, fun y => by push_cast; rfl⟩

private lemma Stands.sum_of_squares {ι : Type} (a : Fin 3 → Option (BallArr .real ι)) (A : Fin 3 → ι → ℝ)
    (q : BallArr .real ι) (Q : ι → ℝ) (encl : ∀ c u, a c = some u → ∀ y, Encloses (u y) (A c y))
    (zero : ∀ c, a c = none → ∀ y, A c y = 0) (hq : ∀ y, Encloses (q y) (Q y)) :
    Stands (cell_quadratic.squareTree a q) (fun y => cell_quadratic.vel_sq (Q y) (fun c => A c y)) :=
  ((Stands.square (a 0) (A 0) (encl 0) (zero 0)).plus
    ((Stands.square (a 1) (A 1) (encl 1) (zero 1)).weighted hq)).plus
    ((Stands.square (a 2) (A 2) (encl 2) (zero 2)).weighted hq)

/-- **`sq_kernel`, for the slots that are present and the operands in either order.** `o c`, `v c`: the balls of a slot
of the plan, `none` for a slot that is not in it, whose number is 0. `curlTree`, `squareTree`: the formulas as the
program builds them. Every ball that the kernel can compute for them encloses `|ω|²` and `|U|²`; if a formula is the
formal zero, the number is 0. -/
theorem cell_quadratic.sq_kernel_any_order (M : ArithModel) (keepLow : Bool) {ι : Type}
    (o v : Fin 3 → Option (BallArr .real ι)) (q r : BallArr .real ι) (O V : Fin 3 → ι → ℝ) (Q R : ι → ℝ)
    (o_encl : ∀ c u, o c = some u → ∀ x, Encloses (u x) (O c x)) (o_zero : ∀ c, o c = none → ∀ x, O c x = 0)
    (v_encl : ∀ c u, v c = some u → ∀ x, Encloses (u x) (V c x)) (v_zero : ∀ c, v c = none → ∀ x, V c x = 0)
    (q_encl : ∀ x, Encloses (q x) (Q x)) (r_encl : ∀ x, Encloses (r x) (R x)) :
    (∀ E₀, cell_quadratic.curlTree o q r = some E₀ → ∀ E : _root_.BallExpr ι .real, _root_.BallExpr.Reordered E₀ E → ∀ x,
      Encloses (E.eval M keepLow x) (cell_quadratic.curl_sq (Q x) (R x) (fun c => O c x))) ∧
    (cell_quadratic.curlTree o q r = none → ∀ x, cell_quadratic.curl_sq (Q x) (R x) (fun c => O c x) = 0) ∧
    (∀ E₀, cell_quadratic.squareTree v q = some E₀ → ∀ E : _root_.BallExpr ι .real, _root_.BallExpr.Reordered E₀ E → ∀ x,
      Encloses (E.eval M keepLow x) (cell_quadratic.vel_sq (Q x) (fun c => V c x))) ∧
    (cell_quadratic.squareTree v q = none → ∀ x, cell_quadratic.vel_sq (Q x) (fun c => V c x) = 0) := by
  have so := Stands.sum_of_squares o O q Q o_encl o_zero q_encl
  have sv := Stands.sum_of_squares v V q Q v_encl v_zero q_encl
  have hr : BallArr.Encloses (k := .real) r (fun y => (R y : ℂ)) := fun y => ⟨by simpa using r_encl y, by simp⟩
  have curl_eq : ∀ x, cell_quadratic.curl_sq (Q x) (R x) (fun c => O c x)
      = (R x)⁻¹ * (R x)⁻¹ * cell_quadratic.vel_sq (Q x) (fun c => O c x) := fun x => by
    simp only [cell_quadratic.curl_sq, cell_quadratic.vel_sq]
    ring
  refine ⟨fun E₀ h E order x => ?_, fun h x => ?_, fun E₀ h E order x => ?_, fun h x => sv.2 h x⟩
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    have s := so.1 t ht
    have D : (_root_.BallExpr.mul (.mul (.inv (.leaf (k := .real) r)) (.inv (.leaf (k := .real) r))) t).Denotes
        (fun y => (cell_quadratic.curl_sq (Q y) (R y) (fun c => O c y) : ℂ)) := by
      refine ⟨_, _, ⟨_, _, ⟨_, hr, fun _ => rfl⟩, ⟨_, hr, fun _ => rfl⟩, fun _ => rfl⟩, s.2, fun y => ?_⟩
      dsimp only
      rw [curl_eq y]
      push_cast
      ring
    have e := order.encloses M keepLow
      (show (_root_.BallExpr.mul (.mul (.inv (.leaf (k := .real) r)) (.inv (.leaf (k := .real) r))) t).Proper from
        ⟨⟨trivial, trivial⟩, s.1⟩) D x
    simpa using e.1
  · have z : cell_quadratic.vel_sq (Q x) (fun c => O c x) = 0 := so.2 (Option.map_eq_none_iff.1 h) x
    rw [curl_eq x, z, mul_zero]
  · have s := sv.1 E₀ h
    have e : BallArr.Encloses (k := .real) (E.eval M keepLow) (fun y => (cell_quadratic.vel_sq (Q y) (fun c => V c y) : ℂ)) :=
      order.encloses M keepLow s.1 s.2
    simpa using (e x).1

end orbit.box
