import Audit.Common.Lengths.Keys
import Audit.Common.KernelOrder

/-!
# The sizes of the values of one key, for the operands in either order

`values_of_one_key` (`Keys.lean`) is about the formulas of `Formulas.lean` in the order and bracketing in which they are
written. The kernel of the program sorts the two operands of each addition and multiplication by their names
(`arith/balls.py:561-562`), and the sums over the scalars of one name are built from a list of the program. It also takes `scale2` for a factor 2 or 4,
where `Formulas.lean` has a product with the ball of the number (`timesNum`). Here the
same sizes for the sets of the balls of all these orders: `values_of_one_key_any_order`. The written order is in the
sets (`values_in_the_sets`).

The formulas below are those of `Formulas.lean` with sets of balls in place of balls (`Common/KernelOrder.lean`), and
the proofs of the sizes are those of `Rules.lean`, `Spherical.lean` and `Keys.lean` for sets. The limits of
`Formulas.lean` remain: no theorem says that the trees are those of the program.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables

namespace Common.Lengths.Order

/-! ### The size of every ball of a set -/

def SBnd {k : Kind} (S : Set (BallOf k)) (C : ℝ) : Prop := ∀ r ∈ S, Bnd r C

theorem SBnd.mono {k : Kind} {S : Set (BallOf k)} {A B : ℝ} (h : SBnd S A) (le : A ≤ B) : SBnd S B :=
  fun r hr => Bnd.mono (h r hr) le

theorem SBnd.up {k : Kind} {S : Set (BallOf k)} {σ c c' : ℝ} (h : SBnd S (c * σ)) (le : c ≤ c') (s0 : 0 ≤ σ) :
    SBnd S (c' * σ) := h.mono (mul_le_mul_of_nonneg_right le s0)

theorem SBnd.single {k : Kind} {a : BallOf k} {C : ℝ} (h : Bnd a C) : SBnd {a} C := fun r hr => by
  rw [Set.mem_singleton_iff.1 hr]; exact h

private lemma bnd_addSwap (M : ArithModel) : {k₁ k₂ : Kind} → {a : BallOf k₁} → {b : BallOf k₂} → {A B : ℝ} →
    Bnd a A → Bnd b B → A + B ≤ P900 → Bnd (BallOf.addSwap M a b) (grow * (A + B) + tiny)
  | .real, .real, _, _, A, B, ha, hb, h => by rw [add_comm A B] at h ⊢; exact add_RR_size M hb ha h
  | .real, .complex, _, _, A, B, ha, hb, h => by rw [add_comm A B] at h ⊢; exact add_CR_size M hb ha h
  | .complex, .real, _, _, A, B, ha, hb, h => by rw [add_comm A B] at h ⊢; exact add_RC_size M hb ha h
  | .complex, .complex, _, _, A, B, ha, hb, h => by rw [add_comm A B] at h ⊢; exact add_CC_size M hb ha h

private lemma bnd_mulSwap (M : ArithModel) : {k₁ k₂ : Kind} → {a : BallOf k₁} → {b : BallOf k₂} → {A B : ℝ} →
    Bnd a A → Bnd b B → A ≤ P400 → B ≤ P400 → Bnd (BallOf.mulSwap M a b) (grow * (A * B) + tiny * (1 + A + B))
  | .real, .real, _, _, A, B, ha, hb, h, h' => by
    rw [mul_comm A B, add_right_comm 1 A B]; exact mul_RR_size M hb ha h' h
  | .real, .complex, _, _, A, B, ha, hb, h, h' => by
    rw [mul_comm A B, add_right_comm 1 A B]; exact mul_CR_size M hb ha h' h
  | .complex, .real, _, _, A, B, ha, hb, h, h' => by
    rw [mul_comm A B, add_right_comm 1 A B]; exact mul_RC_size M hb ha h' h
  | .complex, .complex, _, _, A, B, ha, hb, h, h' => by
    rw [mul_comm A B, add_right_comm 1 A B]; exact mul_CC_size M hb ha h' h

private lemma bnd_add (M : ArithModel) {k₁ k₂ : Kind} {a : Set (BallOf k₁)} {b : Set (BallOf k₂)} {A B : ℝ}
    (ha : SBnd a A) (hb : SBnd b B) (h : A + B ≤ P900) : SBnd (AnyOrder.add M a b) (grow * (A + B) + tiny) := by
  rintro r ⟨u, hu, v, hv, rfl | rfl⟩
  · exact Common.Lengths.bnd_add M (ha u hu) (hb v hv) h
  · exact bnd_addSwap M (ha u hu) (hb v hv) h

private lemma bnd_mul (M : ArithModel) {k₁ k₂ : Kind} {a : Set (BallOf k₁)} {b : Set (BallOf k₂)} {A B : ℝ}
    (ha : SBnd a A) (hb : SBnd b B) (h : A ≤ P400) (h' : B ≤ P400) :
    SBnd (AnyOrder.mul M a b) (grow * (A * B) + tiny * (1 + A + B)) := by
  rintro r ⟨u, hu, v, hv, rfl | rfl⟩
  · exact Common.Lengths.bnd_mul M (ha u hu) (hb v hv) h h'
  · exact bnd_mulSwap M (ha u hu) (hb v hv) h h'

private lemma bnd_neg {k : Kind} {a : Set (BallOf k)} {A : ℝ} (h : SBnd a A) : SBnd (AnyOrder.neg a) A := by
  rintro r ⟨u, hu, rfl⟩
  exact Common.Lengths.bnd_neg (h u hu)

private lemma bnd_timesI {k : Kind} {a : Set (BallOf k)} {A : ℝ} (h : SBnd a A) :
    SBnd (k := .complex) (AnyOrder.timesI a) A := by
  rintro r ⟨u, hu, rfl⟩
  exact Common.Lengths.bnd_timesI (h u hu)

private lemma bnd_scale2 (M : ArithModel) (keepLow : Bool) {f : Float64Val} (hf : f.IsFin) (hF : |f.val| ≤ P400)
    {k : Kind} {a : Set (BallOf k)} {B : ℝ} (h : SBnd a B) (hB : B ≤ P400) :
    SBnd (AnyOrder.scale2 M keepLow f a) (grow * (|f.val| * B) + tiny) := by
  rintro r ⟨u, hu, rfl⟩
  exact Common.Lengths.bnd_scale2 M keepLow hf hF (h u hu) hB

private lemma inv_sizeS (M : ArithModel) {a : RealBall} {x : ℝ} (enc : Encloses a x) (fin : (ball_inv M a).rad.IsFin) :
    SBnd (k := .real) (AnyOrder.inv M {(a : BallOf .real)}) (31 / 10 / |x|) := by
  rintro r ⟨u, hu, rfl⟩
  have e : u = a := hu
  rw [e]
  exact (inv_size M enc fin).2

noncomputable def numS (M : ArithModel) (x : ℝ) : Set (BallOf .real) := {numBall M x}

/-- `scale2` by the number `x`, if `x` is a power of two: what `Ball.__mul__` does with such a number
(`arith/balls.py:395-412`). Empty for any other `x`. -/
def pow2S (M : ArithModel) (x : ℝ) {k : Kind} (S : Set (BallOf k)) : Set (BallOf k) :=
  {r | ∃ (e : ℕ) (keepLow : Bool), e ≤ 9 ∧ x = 2 ^ e ∧ r ∈ AnyOrder.scale2 M keepLow (lit M x) S}

/-- A number `x` of Python times a ball: the product with the exact ball of `x`, or `scale2` for a power of two. The
program takes the second for `2 x`, `4 x` and `2 F` in `dx_q` and `slots`. -/
noncomputable def timesNum (M : ArithModel) (x : ℝ) : {k : Kind} → Set (BallOf k) → Set (BallOf k)
  | .real, S => (AnyOrder.mul M (numS M x) S : Set (BallOf .real)) ∪ pow2S M x S
  | .complex, S => (AnyOrder.mul M (numS M x) S : Set (BallOf .complex)) ∪ pow2S M x S

def zeroS : Set (BallOf .complex) := {zeroC}

private lemma zeroS_size : SBnd (k := .complex) zeroS 0 := SBnd.single (k := .complex) zeroC_size

private lemma numS_size (M : ArithModel) {x X : ℝ} (hx : |x| ≤ X) (X6 : X ≤ 10 ^ 6) :
    SBnd (k := .real) (numS M x) (101 / 100 * X + 1 / 10 ^ 100) := SBnd.single (k := .real) (numBall_size M hx X6)

/-! ### The sums over the scalars of one name -/

/-- `r` is a sum of the balls of `l`, taken in some order and bracketing; a term may also be added to the zero ball. -/
inductive AnySum (M : ArithModel) : List (BallOf .complex) → BallOf .complex → Prop
  | one (a : BallOf .complex) : AnySum M [a] a
  | fromZero (a r : BallOf .complex) : r = BallOf.add M (k₁ := .complex) (k₂ := .complex) zeroC a ∨
      r = BallOf.add M (k₁ := .complex) (k₂ := .complex) a zeroC → AnySum M [a] r
  | add {l₁ l₂ : List (BallOf .complex)} {r s t : BallOf .complex} : AnySum M l₁ r → AnySum M l₂ s →
      t = BallOf.add M (k₁ := .complex) (k₂ := .complex) r s ∨
      t = BallOf.add M (k₁ := .complex) (k₂ := .complex) s r → AnySum M (l₁ ++ l₂) t
  | perm {l l' : List (BallOf .complex)} {r : BallOf .complex} : l.Perm l' → AnySum M l r → AnySum M l' r

/-- The sums, in any order and bracketing, of one ball from each set of `L`. -/
def fsumS (M : ArithModel) (L : List (Set (BallOf .complex))) : Set (BallOf .complex) :=
  {r | (L = [] ∧ r = zeroC) ∨ ∃ l, List.Forall₂ (fun a S => a ∈ S) l L ∧ AnySum M l r}

private lemma one_le_grow : (1 : ℝ) ≤ grow := by
  unfold grow; have : (0 : ℝ) ≤ 2 ^ (-40 : ℤ) := by positivity
  linarith

private lemma AnySum.size (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (xT : x ≤ 10 ^ 90) {l : List (BallOf .complex)}
    {r : BallOf .complex} (h : AnySum M l r) (hl : ∀ a ∈ l, Bnd (k := .complex) a x) (len : l.length ≤ 682) :
    1 ≤ l.length ∧ Bnd (k := .complex) r (grow ^ (l.length + 1) * (l.length * x + (2 * l.length - 1) * tiny)) := by
  have g1 := one_le_grow
  have t0 : 0 ≤ tiny := tiny_pos.le
  have z : Bnd (k := .complex) zeroC 0 := zeroC_size
  have xP : x ≤ P900 := xT.trans (le_trans (by norm_num) P900_ge)
  have single : grow * x + tiny ≤ grow ^ 2 * (x + tiny) := by
    have a : grow * x ≤ grow ^ 2 * x := mul_le_mul_of_nonneg_right (le_self_pow₀ g1 (by norm_num)) x0
    have b : tiny ≤ grow ^ 2 * tiny := le_mul_of_one_le_left t0 (one_le_pow₀ g1)
    rw [mul_add]; linarith
  have e1 : grow ^ (1 + 1) * (((1 : ℕ) : ℝ) * x + (2 * ((1 : ℕ) : ℝ) - 1) * tiny) = grow ^ 2 * (x + tiny) := by
    push_cast; ring
  induction h with
  | one a =>
    refine ⟨le_rfl, Bnd.mono (k := .complex) (hl a List.mem_cons_self) ?_⟩
    rw [List.length_singleton, e1]
    exact (le_add_of_nonneg_right t0).trans
      ((add_le_add_left (le_mul_of_one_le_left x0 g1) tiny).trans single)
  | fromZero a r h =>
    have ha := hl a List.mem_cons_self
    refine ⟨le_rfl, ?_⟩
    rw [List.length_singleton, e1]
    rcases h with rfl | rfl
    · have b := Common.Lengths.bnd_add M (k₁ := .complex) (k₂ := .complex) z ha (by rw [zero_add]; exact xP)
      rw [zero_add] at b
      exact Bnd.mono (k := .complex) b single
    · have b := Common.Lengths.bnd_add M (k₁ := .complex) (k₂ := .complex) ha z (by rw [add_zero]; exact xP)
      rw [add_zero] at b
      exact Bnd.mono (k := .complex) b single
  | @add l₁ l₂ r s t _ _ h ih1 ih2 =>
    rw [List.length_append] at len ⊢
    obtain ⟨n1, b1⟩ := ih1 (fun a ha => hl a (List.mem_append_left _ ha)) (by omega)
    obtain ⟨n2, b2⟩ := ih2 (fun a ha => hl a (List.mem_append_right _ ha)) (by omega)
    refine ⟨by omega, ?_⟩
    set n := l₁.length + l₂.length with hn
    have part : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ n → grow ^ (m + 1) * ((m : ℝ) * x + (2 * (m : ℝ) - 1) * tiny)
        ≤ grow ^ n * ((m : ℝ) * x + (2 * (m : ℝ) - 1) * tiny) := by
      intro m m1 mn
      have m' : (1 : ℝ) ≤ m := by exact_mod_cast m1
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g1 mn)
        (add_nonneg (mul_nonneg (by linarith) x0) (mul_nonneg (by linarith) t0))
    have p1 := part l₁.length n1 (by omega)
    have p2 := part l₂.length n2 (by omega)
    have nr : (n : ℝ) = l₁.length + l₂.length := by rw [hn]; push_cast; ring
    have n682 : (n : ℝ) ≤ 682 := by exact_mod_cast len
    have n2' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have sum : grow ^ n * ((l₁.length : ℝ) * x + (2 * (l₁.length : ℝ) - 1) * tiny)
        + grow ^ n * ((l₂.length : ℝ) * x + (2 * (l₂.length : ℝ) - 1) * tiny)
        = grow ^ n * ((n : ℝ) * x + (2 * (n : ℝ) - 2) * tiny) := by rw [nr]; ring
    have inner0 : 0 ≤ (n : ℝ) * x + (2 * (n : ℝ) - 2) * tiny :=
      add_nonneg (mul_nonneg (by linarith) x0) (mul_nonneg (by linarith) t0)
    have small : grow ^ n * ((n : ℝ) * x + (2 * (n : ℝ) - 2) * tiny) ≤ P900 := by
      have g := grow_pow_le len
      have t1 : tiny ≤ 1 := tiny_le.trans (by norm_num)
      have a : (n : ℝ) * x ≤ 682 * 10 ^ 90 := mul_le_mul n682 xT x0 (by norm_num)
      have b : (2 * (n : ℝ) - 2) * tiny ≤ 1362 * 1 := mul_le_mul (by linarith) t1 t0 (by norm_num)
      have c : (1001 : ℝ) / 1000 * (682 * 10 ^ 90 + 1362 * 1) ≤ 10 ^ 201 := by norm_num
      exact (mul_le_mul g (add_le_add a b) inner0 (by norm_num)).trans (c.trans P900_ge)
    have final : grow * (grow ^ n * ((n : ℝ) * x + (2 * (n : ℝ) - 2) * tiny)) + tiny
        ≤ grow ^ (n + 1) * ((n : ℝ) * x + (2 * (n : ℝ) - 1) * tiny) := by
      have b : tiny ≤ grow ^ (n + 1) * tiny := le_mul_of_one_le_left t0 (one_le_pow₀ g1)
      have e : grow ^ (n + 1) * ((n : ℝ) * x + (2 * (n : ℝ) - 1) * tiny)
          = grow * (grow ^ n * ((n : ℝ) * x + (2 * (n : ℝ) - 2) * tiny)) + grow ^ (n + 1) * tiny := by
        rw [pow_succ]; ring
      rw [e]; linarith
    have B1 := Bnd.mono (k := .complex) b1 p1
    have B2 := Bnd.mono (k := .complex) b2 p2
    rcases h with rfl | rfl
    · have b := Common.Lengths.bnd_add M (k₁ := .complex) (k₂ := .complex) B1 B2 (sum.le.trans small)
      rw [sum] at b
      exact Bnd.mono (k := .complex) b final
    · have b := Common.Lengths.bnd_add M (k₁ := .complex) (k₂ := .complex) B2 B1
        (by rw [add_comm, sum]; exact small)
      rw [add_comm (grow ^ n * _), sum] at b
      exact Bnd.mono (k := .complex) b final
  | perm p _ ih =>
    rw [← p.length_eq] at len ⊢
    exact ih (fun a ha => hl a (p.mem_iff.1 ha)) len

private lemma fsum_size (M : ArithModel) {L : List (Set (BallOf .complex))} {σ c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ)
    (G1 : σ ≤ 1) (h : ∀ S ∈ L, SBnd (k := .complex) S (c * σ)) (len : L.length ≤ 682) (c1 : 1 ≤ c)
    (cT : c ≤ 10 ^ 90) (h3 : 683 * c ≤ c₃) : SBnd (k := .complex) (fsumS M L) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have c0 : 0 ≤ c := by linarith
  have cs0 : 0 ≤ c * σ := mul_nonneg c0 s0
  have up : 683 * (c * σ) ≤ c₃ * σ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 s0
  rintro r (⟨-, rfl⟩ | ⟨l, f, s⟩)
  · exact Bnd.mono (k := .complex) zeroC_size (le_trans (mul_nonneg (by norm_num) cs0) up)
  have cs : c * σ ≤ 10 ^ 90 := by
    have := mul_le_mul cT G1 s0 (by positivity)
    linarith
  have all : ∀ (l : List (BallOf .complex)) (L : List (Set (BallOf .complex))),
      List.Forall₂ (fun a S => a ∈ S) l L → (∀ S ∈ L, SBnd (k := .complex) S (c * σ)) →
      ∀ a ∈ l, Bnd (k := .complex) a (c * σ) := by
    intro l L f
    induction f with
    | nil => intro _ a ha; simp at ha
    | cons hd _ ih =>
      intro h a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h _ List.mem_cons_self _ hd
      · exact ih (fun S hS => h S (List.mem_cons_of_mem _ hS)) a ha
  have n : l.length ≤ 682 := by rw [f.length_eq]; exact len
  obtain ⟨n1, b⟩ := s.size M cs0 cs (all l L f h) n
  refine Bnd.mono (k := .complex) b (le_trans ?_ up)
  have low : 1 / 10 ^ 30 ≤ c * σ := le_trans G (le_mul_of_one_le_left s0 c1)
  have g : grow ^ (l.length + 1) ≤ 1001 / 1000 * (1 + 1 / 10 ^ 9) := by
    rw [pow_succ]
    exact mul_le_mul ((pow_le_pow_right₀ one_le_grow n).trans (grow_pow_le le_rfl)) grow_le
      grow_pos.le (by norm_num)
  have nr : (l.length : ℝ) ≤ 682 := by exact_mod_cast n
  have nr1 : (1 : ℝ) ≤ l.length := by exact_mod_cast n1
  have t0 : 0 ≤ tiny := tiny_pos.le
  have t : (2 * (l.length : ℝ) - 1) * tiny ≤ 1363 * (1 / 10 ^ 201) :=
    mul_le_mul (by linarith) tiny_le t0 (by norm_num)
  have inner : (l.length : ℝ) * (c * σ) + (2 * (l.length : ℝ) - 1) * tiny ≤ 6821 / 10 * (c * σ) := by
    have a : (l.length : ℝ) * (c * σ) ≤ 682 * (c * σ) := mul_le_mul_of_nonneg_right nr cs0
    have e : (1363 : ℝ) * (1 / 10 ^ 201) ≤ 1 / 10 * (1 / 10 ^ 30) := by norm_num
    linarith
  have inner0 : 0 ≤ (l.length : ℝ) * (c * σ) + (2 * (l.length : ℝ) - 1) * tiny :=
    add_nonneg (mul_nonneg (by linarith) cs0) (mul_nonneg (by linarith) t0)
  refine (mul_le_mul g inner inner0 (by norm_num)).trans ?_
  have e : (1001 : ℝ) / 1000 * (1 + 1 / 10 ^ 9) * (6821 / 10) ≤ 683 := by norm_num
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right e cs0

/-- The sum in the order of the list is one of the sums. -/
private lemma anySum_fsum (M : ArithModel) (l : List (BallOf .complex)) (ne : l ≠ []) : AnySum M l (fsum M l) := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl ne
  | append_singleton l a ih =>
    have e : fsum M (l ++ [a]) = BallOf.add M (k₁ := .complex) (k₂ := .complex) (fsum M l) a := by
      unfold fsum; rw [List.foldl_append]; rfl
    rw [e]
    by_cases h : l = []
    · subst h
      exact .fromZero a _ (Or.inl rfl)
    · exact .add (ih h) (.one a) (Or.inl rfl)

private lemma fsum_mem (M : ArithModel) {l : List (BallOf .complex)} {L : List (Set (BallOf .complex))}
    (f : List.Forall₂ (fun a S => a ∈ S) l L) : fsum M l ∈ fsumS M L := by
  by_cases h : l = []
  · subst h
    cases f
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨l, f, anySum_fsum M l h⟩

/-! ### The rules for sizes, for sets -/

section
variable (M : ArithModel)

/-- A sum of two sizes with the same factor. -/
private lemma vadd {k₁ k₂ : Kind} {a : Set (BallOf k₁)} {b : Set (BallOf k₂)} {σ c₁ c₂ c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (ha : SBnd a (c₁ * σ)) (hb : SBnd b (c₂ * σ)) (h1 : 1 ≤ c₁) (h2 : 1 ≤ c₂) (h3 : 101 / 100 * (c₁ + c₂) ≤ c₃)
    (h4 : c₃ ≤ 10 ^ 100) : SBnd (AnyOrder.add M a b) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have p9 := P900_ge
  have le : c₁ * σ + c₂ * σ ≤ P900 := by
    have : (c₁ + c₂) * σ ≤ 10 ^ 100 * 1 :=
      mul_le_mul (by linarith) G1 s0 (by positivity)
    have e : (10 : ℝ) ^ 100 * 1 ≤ 10 ^ 201 := by norm_num
    linarith
  refine (bnd_add M ha hb le).mono ?_
  have gs : grow * (c₁ * σ + c₂ * σ) ≤ (1 + 1 / 10 ^ 9) * ((c₁ + c₂) * σ) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right grow_le (mul_nonneg (by linarith) s0)
  have t := tiny_le
  have low : 2 * (1 / 10 ^ 30) ≤ (c₁ + c₂) * σ := mul_le_mul (by linarith) G (by norm_num) (by linarith)
  have up : 101 / 100 * ((c₁ + c₂) * σ) ≤ c₃ * σ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 s0
  have e : (1 : ℝ) / 10 ^ 201 ≤ 1 / 10 ^ 40 := by norm_num
  linarith

/-- `timesNum` has the bound of the product. -/
private lemma bnd_timesNum {x : ℝ} {k : Kind} {S : Set (BallOf k)} {N B : ℝ} (hn : SBnd (k := .real) (numS M x) N)
    (hb : SBnd S B) (B0 : 0 ≤ B) (h : N ≤ P400) (h' : B ≤ P400) :
    SBnd (timesNum M x S) (grow * (N * B) + tiny * (1 + N + B)) := by
  have n : (lit M x).IsFin ∧ |(lit M x).val| ≤ N := by
    obtain ⟨f, -, -, -, hs⟩ := hn _ rfl
    have z : (float64Zero).val = 0 := rfl
    change |(lit M x).val| + |(float64Zero).val| + (float64Zero).val ≤ N at hs
    rw [z, abs_zero, add_zero, add_zero] at hs
    exact ⟨f, hs⟩
  have N0 : 0 ≤ N := (abs_nonneg _).trans n.2
  have p : SBnd (pow2S M x S) (grow * (N * B) + tiny * (1 + N + B)) := by
    rintro r ⟨e, keepLow, -, -, hr⟩
    refine Bnd.mono (bnd_scale2 M keepLow n.1 (n.2.trans h) hb h' r hr) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n.2 B0) grow_pos.le
    · exact le_mul_of_one_le_right tiny_pos.le (by linarith)
  cases k
  · rintro r (hr | hr)
    · exact bnd_mul M (k₁ := .real) (k₂ := .real) hn hb h h' r hr
    · exact p r hr
  · rintro r (hr | hr)
    · exact bnd_mul M (k₁ := .real) (k₂ := .complex) hn hb h h' r hr
    · exact p r hr

/-- A number of a node times a value. `T`: the set of the products. -/
private lemma smul_of {k : Kind} {T : Set (BallOf k)} {σ N c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (hT : N ≤ P400 → 0 ≤ c * σ → c * σ ≤ P400 → SBnd T (grow * (N * (c * σ)) + tiny * (1 + N + c * σ)))
    (N0 : 0 ≤ N) (NT : N ≤ 10 ^ 20) (c1 : 1 ≤ c) (cT : c ≤ 10 ^ 100)
    (h : 101 / 100 * N * c + 1 ≤ c₃) : SBnd T (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have p4 := P400_ge
  have cs : c * σ ≤ 10 ^ 100 := by
    have := mul_le_mul cT G1 s0 (by positivity)
    linarith
  have cs0 : 0 ≤ c * σ := mul_nonneg (by linarith) s0
  have l1 : N ≤ P400 := le_trans NT (le_trans (by norm_num) p4)
  have l2 : c * σ ≤ P400 := le_trans cs (le_trans (by norm_num) p4)
  refine (hT l1 cs0 l2).mono ?_
  have gs : grow * (N * (c * σ)) ≤ (1 + 1 / 10 ^ 9) * (N * (c * σ)) :=
    mul_le_mul_of_nonneg_right grow_le (mul_nonneg N0 cs0)
  have t : tiny * (1 + N + c * σ) ≤ 1 / 10 ^ 201 * 10 ^ 101 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    have e : (1 : ℝ) + 10 ^ 20 + 10 ^ 100 ≤ 10 ^ 101 := by norm_num
    linarith
  have e : (1 : ℝ) / 10 ^ 201 * 10 ^ 101 ≤ 1 / 10 ^ 30 := by norm_num
  have up : (101 / 100 * N * c + 1) * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h s0
  have z : 0 ≤ N * (c * σ) := mul_nonneg N0 cs0
  have ex : (101 / 100 * N * c + 1) * σ = 101 / 100 * (N * (c * σ)) + σ := by ring
  linarith
/-- A number of a node times a value. -/
private lemma smul {k₁ k₂ : Kind} {n : Set (BallOf k₁)} {a : Set (BallOf k₂)} {σ N c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (hn : SBnd n N) (ha : SBnd a (c * σ)) (N0 : 0 ≤ N) (NT : N ≤ 10 ^ 20) (c1 : 1 ≤ c) (cT : c ≤ 10 ^ 100)
    (h : 101 / 100 * N * c + 1 ≤ c₃) : SBnd (AnyOrder.mul M n a) (c₃ * σ) :=
  smul_of G G1 (fun l1 _ l2 => bnd_mul M hn ha l1 l2) N0 NT c1 cT h

/-- A number of Python times a value. -/
private lemma stimes {x : ℝ} {k : Kind} {a : Set (BallOf k)} {σ N c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (hn : SBnd (k := .real) (numS M x) N) (ha : SBnd a (c * σ)) (N0 : 0 ≤ N) (NT : N ≤ 10 ^ 20) (c1 : 1 ≤ c)
    (cT : c ≤ 10 ^ 100) (h : 101 / 100 * N * c + 1 ≤ c₃) : SBnd (timesNum M x a) (c₃ * σ) :=
  smul_of G G1 (fun l1 l0 l2 => bnd_timesNum M hn ha l0 l1 l2) N0 NT c1 cT h

/-- `T`: the set of the products of two numbers of a node. -/
private lemma nmul_of {k : Kind} {T : Set (BallOf k)} {A B C : ℝ}
    (hT : A ≤ P400 → B ≤ P400 → SBnd T (grow * (A * B) + tiny * (1 + A + B))) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (AT : A ≤ 10 ^ 20) (BT : B ≤ 10 ^ 20) (h : 101 / 100 * (A * B) + 1 / 10 ^ 100 ≤ C) : SBnd T C := by
  have p4 := P400_ge
  refine (hT (le_trans AT (le_trans (by norm_num) p4)) (le_trans BT (le_trans (by norm_num) p4))).mono ?_
  have gs : grow * (A * B) ≤ (1 + 1 / 10 ^ 9) * (A * B) := mul_le_mul_of_nonneg_right grow_le (mul_nonneg A0 B0)
  have t : tiny * (1 + A + B) ≤ 1 / 10 ^ 201 * 10 ^ 21 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    have e : (1 : ℝ) + 10 ^ 20 + 10 ^ 20 ≤ 10 ^ 21 := by norm_num
    linarith
  have e : (1 : ℝ) / 10 ^ 201 * 10 ^ 21 ≤ 1 / 10 ^ 100 := by norm_num
  have z : 0 ≤ A * B := mul_nonneg A0 B0
  linarith

/-- A product of two numbers of a node. -/
private lemma nmul {k₁ k₂ : Kind} {a : Set (BallOf k₁)} {b : Set (BallOf k₂)} {A B C : ℝ} (ha : SBnd a A) (hb : SBnd b B) (A0 : 0 ≤ A)
    (B0 : 0 ≤ B) (AT : A ≤ 10 ^ 20) (BT : B ≤ 10 ^ 20) (h : 101 / 100 * (A * B) + 1 / 10 ^ 100 ≤ C) :
    SBnd (AnyOrder.mul M a b) C :=
  nmul_of (fun l1 l2 => bnd_mul M ha hb l1 l2) A0 B0 AT BT h

/-- A number of Python times a number of a node. -/
private lemma ntimes {x : ℝ} {k : Kind} {b : Set (BallOf k)} {A B C : ℝ} (ha : SBnd (k := .real) (numS M x) A)
    (hb : SBnd b B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (AT : A ≤ 10 ^ 20) (BT : B ≤ 10 ^ 20)
    (h : 101 / 100 * (A * B) + 1 / 10 ^ 100 ≤ C) : SBnd (timesNum M x b) C :=
  nmul_of (fun l1 l2 => bnd_timesNum M ha hb B0 l1 l2) A0 B0 AT BT h

/-- A sum of two numbers of a node. -/
private lemma nadd {k₁ k₂ : Kind} {a : Set (BallOf k₁)} {b : Set (BallOf k₂)} {A B C : ℝ} (ha : SBnd a A) (hb : SBnd b B) (A0 : 0 ≤ A)
    (B0 : 0 ≤ B) (AT : A ≤ 10 ^ 20) (BT : B ≤ 10 ^ 20) (h : 101 / 100 * (A + B) + 1 / 10 ^ 100 ≤ C) :
    SBnd (AnyOrder.add M a b) C := by
  have p9 := P900_ge
  have le : A + B ≤ P900 := by
    have e : (10 : ℝ) ^ 20 + 10 ^ 20 ≤ 10 ^ 201 := by norm_num
    linarith
  refine (bnd_add M ha hb le).mono ?_
  have gs : grow * (A + B) ≤ (1 + 1 / 10 ^ 9) * (A + B) := mul_le_mul_of_nonneg_right grow_le (add_nonneg A0 B0)
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  linarith

end

section
variable (M : ArithModel)

private lemma vtwo (kl : Bool) {k : Kind} {a : Set (BallOf k)} {σ c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (ha : SBnd a (c * σ)) (c1 : 1 ≤ c) (cT : c ≤ 10 ^ 100) (h : 101 / 100 * 2 * c ≤ c₃) :
    SBnd (AnyOrder.scale2 M kl (two M) a) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have p4 := P400_ge
  have cs : c * σ ≤ 10 ^ 100 := by
    have := mul_le_mul cT G1 s0 (by positivity)
    linarith
  obtain ⟨tf, tv⟩ := two_val M
  have t2 : |(two M).val| = 2 := by rw [tv]; norm_num
  have tP : |(two M).val| ≤ P400 := by rw [t2]; exact le_trans (by norm_num) p4
  refine (bnd_scale2 M kl tf tP ha (le_trans cs (le_trans (by norm_num) p4))).mono ?_
  rw [t2]
  have gs : grow * (2 * (c * σ)) ≤ (1 + 1 / 10 ^ 9) * (2 * (c * σ)) :=
    mul_le_mul_of_nonneg_right grow_le (mul_nonneg (by norm_num) (mul_nonneg (by linarith) s0))
  have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
  have low : 1 * (1 / 10 ^ 30) ≤ c * σ := mul_le_mul c1 G (by norm_num) (by linarith)
  have up : (101 / 100 * 2 * c) * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h s0
  have ex : (101 / 100 * 2 * c) * σ = 101 / 50 * (c * σ) := by ring
  have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 33 := by norm_num
  linarith

private lemma nhalf (kl : Bool) {k : Kind} {a : Set (BallOf k)} {A C : ℝ} (ha : SBnd a A) (A0 : 0 ≤ A) (AT : A ≤ 10 ^ 20)
    (h : 101 / 200 * A + 1 / 10 ^ 100 ≤ C) : SBnd (AnyOrder.scale2 M kl (half M) a) C := by
  have p4 := P400_ge
  obtain ⟨tf, tv⟩ := half_val M
  have t2 : |(half M).val| = 1 / 2 := by rw [tv]; norm_num
  have tP : |(half M).val| ≤ P400 := by rw [t2]; exact le_trans (by norm_num) p4
  refine (bnd_scale2 M kl tf tP ha (le_trans AT (le_trans (by norm_num) p4))).mono ?_
  rw [t2]
  have gs : grow * (1 / 2 * A) ≤ (1 + 1 / 10 ^ 9) * (1 / 2 * A) :=
    mul_le_mul_of_nonneg_right grow_le (by linarith)
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  linarith


private lemma ntwo (kl : Bool) {k : Kind} {a : Set (BallOf k)} {A C : ℝ} (ha : SBnd a A) (A0 : 0 ≤ A) (AT : A ≤ 10 ^ 20)
    (h : 101 / 50 * A + 1 / 10 ^ 100 ≤ C) : SBnd (AnyOrder.scale2 M kl (two M) a) C := by
  have p4 := P400_ge
  obtain ⟨tf, tv⟩ := two_val M
  have t2 : |(two M).val| = 2 := by rw [tv]; norm_num
  have tP : |(two M).val| ≤ P400 := by rw [t2]; exact le_trans (by norm_num) p4
  refine (bnd_scale2 M kl tf tP ha (le_trans AT (le_trans (by norm_num) p4))).mono ?_
  rw [t2]
  have gs : grow * (2 * A) ≤ (1 + 1 / 10 ^ 9) * (2 * A) := mul_le_mul_of_nonneg_right grow_le (by linarith)
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  linarith


private lemma numb {x X C : ℝ} (hx : |x| ≤ X) (X6 : X ≤ 10 ^ 6) (h : 101 / 100 * X + 1 / 10 ^ 100 ≤ C) :
    SBnd (k := .real) (numS M x) C := SBnd.mono (k := .real) (numS_size M hx X6) h

end

section
variable (M : ArithModel) (kl : Bool)

local notation:65 x " ⊞ " y => AnyOrder.add M x y
local notation:70 x " ⊠ " y => AnyOrder.mul M x y
local notation "neg" => AnyOrder.neg
local notation "iu" => AnyOrder.timesI

/-! ### The phase (lines 97-122) -/

/-- The jet of one scalar with the phase: `S a` the raw jets at one order in `x`. -/
noncomputable def phased (s0 s1 s2 z : Set (BallOf .complex)) (S : Fin 7 → Set (BallOf .complex)) : Fin 7 → Set (BallOf .complex) :=
  let three : Set (BallOf .real) := numS M 3
  let P1 : Set (BallOf .complex) := S 1 ⊞ (s0 ⊠ S 0)
  ![S 0,
    P1,
    (S 2 ⊞ (AnyOrder.scale2 M kl (two M) s0 ⊠ S 1)) ⊞ ((s1 ⊞ (s0 ⊠ s0)) ⊠ S 0),
    ((S 3 ⊞ ((three ⊠ s0) ⊠ S 2)) ⊞ ((three ⊠ (s1 ⊞ (s0 ⊠ s0))) ⊠ S 1)) ⊞
      (((s2 ⊞ ((three ⊠ s0) ⊠ s1)) ⊞ ((s0 ⊠ s0) ⊠ s0)) ⊠ S 0),
    S 4 ⊞ (z ⊠ S 0),
    ((S 5 ⊞ (s0 ⊠ S 4)) ⊞ (z ⊠ P1)) ⊞ (AnyOrder.scale2 M kl (half M) s1 ⊠ S 0),
    S 6 ⊞ (z ⊠ S 0)]

/-- The coefficient of `κ` in the jets (lines 86, 98, 107): only the rows 4, 5, 6, only through `z'`. -/
noncomputable def phasedK (zk s0 : Set (BallOf .complex)) (S : Fin 7 → Set (BallOf .complex)) : Fin 3 → Set (BallOf .complex) :=
  ![zk ⊠ S 0, zk ⊠ (S 1 ⊞ (s0 ⊠ S 0)), zk ⊠ S 0]

/-! ### `dx_q` (lines 128-132) -/

/-- `q F[b] - 2b x F[b-1] - b(b-1) F[b-2]`, the factors `2b` and `b(b-1)` as `timesNum` says. -/
noncomputable def dq (q x : Set (BallOf .real)) (F : ℕ → Set (BallOf .complex)) (b : ℕ) : Set (BallOf .complex) :=
  if b = 0 then q ⊠ F 0
  else if b = 1 then (q ⊠ F 1) ⊞ (neg (timesNum M 2 x ⊠ F 0))
  else ((q ⊠ F b) ⊞ (neg (timesNum M (2 * b) x ⊠ F (b - 1)))) ⊞
    (neg (timesNum M (b * (b - 1)) (F (b - 2))))

/-! ### `spherical` (lines 136-154) -/

/-- The numbers of the velocity that the slots read: `U[a][b]`, `V`, `W` and the three time derivatives. -/
structure Values where
  U00 : Set (BallOf .complex)
  U01 : Set (BallOf .complex)
  U02 : Set (BallOf .complex)
  U10 : Set (BallOf .complex)
  U11 : Set (BallOf .complex)
  V00 : Set (BallOf .complex)
  V01 : Set (BallOf .complex)
  V10 : Set (BallOf .complex)
  V11 : Set (BallOf .complex)
  V20 : Set (BallOf .complex)
  W00 : Set (BallOf .complex)
  W01 : Set (BallOf .complex)
  W02 : Set (BallOf .complex)
  W10 : Set (BallOf .complex)
  W20 : Set (BallOf .complex)
  t0 : Set (BallOf .complex)
  t1 : Set (BallOf .complex)
  t2 : Set (BallOf .complex)

/-- `azim(a, b)` of a key with `k ≠ 0`. -/
noncomputable def azim1 (q x ki : Set (BallOf .real)) (U V : ℕ → ℕ → Set (BallOf .complex)) (a b : ℕ) : Set (BallOf .complex) :=
  (iu ki) ⊠ ((U (a + 1) b ⊞ AnyOrder.scale2 M kl (two M) (U a b)) ⊞ (neg (dq M q x (V a) (b + 1))))

/-- `k ≠ 0`: the fields are `u_r`, `u_theta`; the third component comes from the divergence. -/
noncomputable def values1 (q x ki : Set (BallOf .real)) (F : Name → ℕ → ℕ → Set (BallOf .complex)) : Values :=
  let U := F .ur
  let V := F .utheta
  let W := azim1 M kl q x ki U V
  ⟨U 0 0, U 0 1, U 0 2, U 1 0, U 1 1, V 0 0, V 0 1, V 1 0, V 1 1, V 2 0, W 0 0, W 0 1, W 0 2, W 1 0, W 2 0,
    U 4 0, V 4 0, W 4 0⟩

/-- `k = 0`: the fields are `psi`, `omega`, `swirl`. -/
noncomputable def values0 (q x r : Set (BallOf .real)) (F : Name → ℕ → ℕ → Set (BallOf .complex)) : Values :=
  let U := fun a b => neg (dq M q x (F .psi a) (b + 1))
  let V := fun a b => neg (F .psi (a + 1) b ⊞ AnyOrder.scale2 M kl (two M) (F .psi a b))
  let o := F .omega
  let sw := F .swirl
  let W := fun (c : ℕ → Set (BallOf .complex)) a b => (r ⊠ c b) ⊞ sw a b
  ⟨U 0 0, U 0 1, U 0 2, U 1 0, U 1 1, V 0 0, V 0 1, V 1 0, V 1 1, V 2 0,
    W (o 0) 0 0, W (o 0) 0 1, W (o 0) 0 2,
    W (fun b => o 0 b ⊞ o 1 b) 1 0,
    W (fun b => (o 0 b ⊞ AnyOrder.scale2 M kl (two M) (o 1 b)) ⊞ o 2 b) 2 0,
    U 4 0,
    neg (F .psi 5 0 ⊞ AnyOrder.scale2 M kl (two M) (F .psi 4 0)),
    (r ⊠ o 6 0) ⊞ sw 4 0⟩

/-- The time derivatives of the coefficient of `κ` (`k ≠ 0`); `G a b`: the `κ`-jets of the rows 4, 5, 6 (here `a`). -/
noncomputable def timed1 (q x ki : Set (BallOf .real)) (G : Name → ℕ → ℕ → Set (BallOf .complex)) : Fin 3 → Set (BallOf .complex) :=
  ![G .ur 4 0, G .utheta 4 0, azim1 M kl q x ki (G .ur) (G .utheta) 4 0]

/-- The same for `k = 0`. -/
noncomputable def timed0 (q x r : Set (BallOf .real)) (G : Name → ℕ → ℕ → Set (BallOf .complex)) : Fin 3 → Set (BallOf .complex) :=
  ![neg (dq M q x (G .psi 4) 1),
    neg (G .psi 5 0 ⊞ AnyOrder.scale2 M kl (two M) (G .psi 4 0)),
    (r ⊠ G .omega 6 0) ⊞ G .swirl 4 0]

/-! ### The slots (lines 156-212) -/

/-- Slots 0 to 2: the velocity. -/
def velocity (v : Values) : Fin 3 → Set (BallOf .complex) := ![v.U00, v.V00, v.W00]

/-- Slots 3 to 5: `R·curl`. -/
noncomputable def curl (q x qinv : Set (BallOf .real)) (ik : Set (BallOf .complex)) (v : Values) : Fin 3 → Set (BallOf .complex) :=
  ![(neg (dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1)) ⊞ (neg (ik ⊠ v.V00)),
    ((ik ⊠ (qinv ⊠ v.U00)) ⊞ (neg v.W10)) ⊞ (neg v.W00),
    (v.V10 ⊞ v.V00) ⊞ v.U01]

/-- The `g` of the second curl. -/
noncomputable def curl2 (q x qinv : Set (BallOf .real)) (ik : Set (BallOf .complex)) (v : Values) : Fin 3 → Set (BallOf .complex) :=
  let c := curl M q x qinv ik v
  let c0x : Set (BallOf .complex) :=
    (neg (dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2)) ⊞ (neg (ik ⊠ v.V01))
  let c1D : Set (BallOf .complex) := ((ik ⊠ (qinv ⊠ v.U10)) ⊞ (neg v.W20)) ⊞ (neg v.W10)
  let c2D : Set (BallOf .complex) := (v.V20 ⊞ v.V10) ⊞ v.U11
  let c2x : Set (BallOf .complex) := (v.V11 ⊞ v.V01) ⊞ v.U02
  ![(neg ((q ⊠ c2x) ⊞ (neg (timesNum M 2 x ⊠ c 2)))) ⊞ (neg (ik ⊠ c 1)),
    (ik ⊠ (qinv ⊠ c 0)) ⊞ (neg c2D),
    c1D ⊞ c0x]

/-- `r⁻¹ dP`; `P00, P10, P01` the jets of the pressure. -/
noncomputable def pressure (qinv : Set (BallOf .real)) (ik P00 P10 P01 : Set (BallOf .complex)) : Fin 3 → Set (BallOf .complex) :=
  ![P10, neg P01, ik ⊠ (qinv ⊠ P00)]

/-- Slots 12 to 14. -/
noncomputable def full (q x qinv rinv : Set (BallOf .real)) (ik : Set (BallOf .complex)) (v : Values)
    (P00 P10 P01 : Set (BallOf .complex)) (i : Fin 3) : Set (BallOf .complex) :=
  (![v.t0, v.t1, v.t2] i ⊞ ((rinv ⊠ rinv) ⊠ curl2 M q x qinv ik v i)) ⊞ (rinv ⊠ pressure M qinv ik P00 P10 P01 i)

end

section
variable (M : ArithModel) (kl : Bool)

/-- `dx_q`. -/
private lemma dq_size {q x : Set (BallOf .real)} {F : ℕ → Set (BallOf .complex)} {b : ℕ} (b3 : b ≤ 3) {σ C : ℝ} {c : ℕ → ℝ}
    (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1) (hq : SBnd q (105 / 100)) (hx : SBnd x (105 / 100))
    (hF : ∀ j ≤ b, SBnd (F j) (c j * σ)) (c1 : ∀ j ≤ b, 1 ≤ c j) (cT : ∀ j ≤ b, c j ≤ 10 ^ 90)
    (hC : 2 * c b + 8 * c (b - 1) + 8 * c (b - 2) ≤ C) (CT : C ≤ 10 ^ 99) : SBnd (dq M q x F b) (C * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have x2 : SBnd (timesNum M 2 x) (22 / 10) :=
    ntimes M (numb M (x := 2) (X := 2) (C := 203 / 100) (by norm_num) (by norm_num) (by norm_num)) hx (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have top : (10 : ℝ) ^ 90 * 1000 ≤ 10 ^ 99 := by norm_num
  have top2 : (10 : ℝ) ^ 99 ≤ 10 ^ 100 := by norm_num
  have t90 : (10 : ℝ) ^ 90 ≤ 10 ^ 100 := by norm_num
  interval_cases b
  · have a0 := c1 0 le_rfl
    have u0 := cT 0 le_rfl
    simp only [Nat.zero_sub] at hC
    refine smul M G G1 hq (hF 0 le_rfl) (by norm_num) (by norm_num) a0 (u0.trans t90) ?_
    linarith
  · have a0 := c1 0 (by norm_num)
    have a1 := c1 1 le_rfl
    have u0 := cT 0 (by norm_num)
    have u1 := cT 1 le_rfl
    norm_num only at hC
    simp only [dq, one_ne_zero, if_false, if_true]
    have h1 : SBnd (AnyOrder.mul M q (F 1)) ((107 / 100 * c 1 + 1) * σ) :=
      smul M G G1 hq (hF 1 le_rfl) (by norm_num) (by norm_num) a1 (u1.trans t90) (by linarith)
    have h2 := smul M G G1 x2 (hF 0 (by norm_num)) (by norm_num) (by norm_num) a0 (u0.trans t90)
      (c₃ := 223 / 100 * c 0 + 1) (by linarith)
    exact vadd M G G1 h1 (bnd_neg h2) (by linarith) (by linarith) (by linarith) (by linarith)
  · have a0 := c1 0 (by norm_num)
    have a1 := c1 1 (by norm_num)
    have a2 := c1 2 le_rfl
    have u0 := cT 0 (by norm_num)
    have u1 := cT 1 (by norm_num)
    have u2 := cT 2 le_rfl
    norm_num only at hC
    simp only [dq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false, Nat.cast_ofNat]
    have x4 : SBnd (timesNum M (2 * 2) x) (44 / 10) :=
      ntimes M (numb M (x := 2 * 2) (X := 4) (C := 405 / 100) (by norm_num) (by norm_num) (by norm_num)) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n2 : SBnd (k := .real) (numS M (2 * (2 - 1))) (203 / 100) :=
      numb M (X := 2) (by norm_num) (by norm_num) (by norm_num)
    have h1 : SBnd (AnyOrder.mul M q (F 2)) ((107 / 100 * c 2 + 1) * σ) :=
      smul M G G1 hq (hF 2 le_rfl) (by norm_num) (by norm_num) a2 (u2.trans t90) (by linarith)
    have h2 := smul M G G1 x4 (hF 1 (by norm_num)) (by norm_num) (by norm_num) a1 (u1.trans t90)
      (c₃ := 445 / 100 * c 1 + 1) (by linarith)
    have h3 := stimes M G G1 n2 (hF 0 (by norm_num)) (by norm_num) (by norm_num) a0 (u0.trans t90)
      (c₃ := 206 / 100 * c 0 + 1) (by linarith)
    have h12 := vadd M G G1 h1 (bnd_neg h2) (by linarith) (by linarith)
      (c₃ := 109 / 100 * c 2 + 45 / 10 * c 1 + 3) (by linarith) (by linarith)
    exact vadd M G G1 h12 (bnd_neg h3) (by linarith) (by linarith) (by linarith) (by linarith)
  · have a1 := c1 1 (by norm_num)
    have a2 := c1 2 (by norm_num)
    have a3 := c1 3 le_rfl
    have u1 := cT 1 (by norm_num)
    have u2 := cT 2 (by norm_num)
    have u3 := cT 3 le_rfl
    norm_num only at hC
    simp only [dq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, if_false, Nat.cast_ofNat]
    have x6 : SBnd (timesNum M (2 * 3) x) (65 / 10) :=
      ntimes M (numb M (x := 2 * 3) (X := 6) (C := 607 / 100) (by norm_num) (by norm_num) (by norm_num)) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n6 : SBnd (k := .real) (numS M (3 * (3 - 1))) (607 / 100) :=
      numb M (X := 6) (by norm_num) (by norm_num) (by norm_num)
    have h1 : SBnd (AnyOrder.mul M q (F 3)) ((107 / 100 * c 3 + 1) * σ) :=
      smul M G G1 hq (hF 3 le_rfl) (by norm_num) (by norm_num) a3 (u3.trans t90) (by linarith)
    have h2 := smul M G G1 x6 (hF 2 (by norm_num)) (by norm_num) (by norm_num) a2 (u2.trans t90)
      (c₃ := 657 / 100 * c 2 + 1) (by linarith)
    have h3 := stimes M G G1 n6 (hF 1 (by norm_num)) (by norm_num) (by norm_num) a1 (u1.trans t90)
      (c₃ := 614 / 100 * c 1 + 1) (by linarith)
    have h12 := vadd M G G1 h1 (bnd_neg h2) (by linarith) (by linarith)
      (c₃ := 10807 / 10000 * c 3 + 66357 / 10000 * c 2 + 202 / 100) (by linarith) (by linarith)
    exact vadd M G G1 h12 (bnd_neg h3) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The sizes of the numbers of the velocity. `uA`, `uB` are those of `U[0][0]` and `U[1][0]`, which the slots divide
by `q` and multiply by `k`. -/
private structure VB (v : Values) (σ uA uB : ℝ) : Prop where
  U00 : SBnd v.U00 (uA * σ)
  U01 : SBnd v.U01 (3 * 10 ^ 33 * σ)
  U02 : SBnd v.U02 (7 * 10 ^ 40 * σ)
  U10 : SBnd v.U10 (uB * σ)
  U11 : SBnd v.U11 (4 * 10 ^ 39 * σ)
  V00 : SBnd v.V00 (3 * 10 ^ 24 * σ)
  V01 : SBnd v.V01 (74 * 10 ^ 30 * σ)
  V10 : SBnd v.V10 (37 * 10 ^ 29 * σ)
  V11 : SBnd v.V11 (92 * 10 ^ 36 * σ)
  V20 : SBnd v.V20 (49 * 10 ^ 35 * σ)
  W00 : SBnd v.W00 (3 * 10 ^ 26 * σ)
  W01 : SBnd v.W01 (7 * 10 ^ 33 * σ)
  W02 : SBnd v.W02 (2 * 10 ^ 41 * σ)
  W10 : SBnd v.W10 (4 * 10 ^ 32 * σ)
  W20 : SBnd v.W20 (5 * 10 ^ 38 * σ)
  t0 : SBnd v.t0 (15 * 10 ^ 31 * σ)
  t1 : SBnd v.t1 (4 * 10 ^ 30 * σ)
  t2 : SBnd v.t2 (4 * 10 ^ 32 * σ)

private lemma azim1_size {q x ki : Set (BallOf .real)} {U V : ℕ → ℕ → Set (BallOf .complex)} {a b : ℕ} (b2 : b ≤ 2) {σ C c0 c1 : ℝ}
    {cv : ℕ → ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1) (hq : SBnd q (105 / 100)) (hx : SBnd x (105 / 100))
    (hk : SBnd ki 2) (h1 : SBnd (U (a + 1) b) (c1 * σ)) (h0 : SBnd (U a b) (c0 * σ))
    (hv : ∀ j ≤ b + 1, SBnd (V a j) (cv j * σ)) (a0 : 1 ≤ c0) (a1 : 1 ≤ c1) (av : ∀ j ≤ b + 1, 1 ≤ cv j)
    (u0 : c0 ≤ 10 ^ 60) (u1 : c1 ≤ 10 ^ 60) (uv : ∀ j ≤ b + 1, cv j ≤ 10 ^ 60)
    (hC : 21 / 10 * (c1 + 21 / 10 * c0 + 2 * cv (b + 1) + 8 * cv b + 8 * cv (b - 1)) + 1 ≤ C)
    (CT : C ≤ 10 ^ 90) : SBnd (azim1 M kl q x ki U V a b) (C * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have m1 := uv (b + 1) le_rfl
  have m2 := uv b (by omega)
  have m3 := uv (b - 1) (by omega)
  have p1 := av (b + 1) le_rfl
  have p2 := av b (by omega)
  have p3 := av (b - 1) (by omega)
  have big : (10 : ℝ) ^ 60 * 1000 ≤ 10 ^ 90 := by norm_num
  have big2 : (10 : ℝ) ^ 90 ≤ 10 ^ 99 := by norm_num
  have big3 : (10 : ℝ) ^ 90 ≤ 10 ^ 100 := by norm_num
  have d := dq_size M (F := V a) (b := b + 1) (by omega) (c := cv)
    (C := 2 * cv (b + 1) + 8 * cv b + 8 * cv (b - 1)) G G1 hq hx hv av (fun j hj => (uv j hj).trans (by norm_num))
    (by rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega]) (by linarith)
  have t := vtwo M kl G G1 h0 a0 (u0.trans (by norm_num)) (c₃ := 101 / 100 * 2 * c0) le_rfl
  have s := vadd M G G1 h1 t a1 (by linarith) (c₃ := 101 / 100 * (c1 + 101 / 100 * 2 * c0)) le_rfl (by linarith)
  have s' := vadd M G G1 s (bnd_neg d) (by linarith) (by linarith)
    (c₃ := 101 / 100 * (101 / 100 * (c1 + 101 / 100 * 2 * c0) + (2 * cv (b + 1) + 8 * cv b + 8 * cv (b - 1))))
    le_rfl (by linarith)
  exact smul M G G1 (bnd_timesI hk) s' (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)

/-- Evaluate the numbers `fb`. -/
local macro "nums" : tactic => `(tactic| (simp only [fb, gb, Fa]; norm_num))

/-- `k ≠ 0`. -/
private lemma values1_size {q x ki : Set (BallOf .real)} {F : Name → ℕ → ℕ → Set (BallOf .complex)} {σ : ℝ} (G : 1 / 10 ^ 30 ≤ σ)
    (G1 : σ ≤ 1) (hq : SBnd q (105 / 100)) (hx : SBnd x (105 / 100)) (hk : SBnd ki 2)
    (hU : ∀ a < 7, ∀ b < 4, SBnd (F .ur a b) (fb a b * σ))
    (hV : ∀ a < 7, ∀ b < 4, SBnd (F .utheta a b) (fb a b * σ)) :
    VB (values1 M kl q x ki F) σ (22 * 10 ^ 17) (29 * 10 ^ 23) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have U : ∀ a b (c : ℝ), a < 7 → b < 4 → fb a b ≤ c → SBnd (F .ur a b) (c * σ) :=
    fun a b c ha hb h => (hU a ha b hb).up h s0
  have V : ∀ a b (c : ℝ), a < 7 → b < 4 → fb a b ≤ c → SBnd (F .utheta a b) (c * σ) :=
    fun a b c ha hb h => (hV a ha b hb).up h s0
  have fb1 : ∀ a b, 1 ≤ fb a b := by
    intro a b
    have h : (1 : ℝ) ≤ Fa a := by unfold Fa; split <;> norm_num
    exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))
  have fbT : ∀ a b, b ≤ 3 → fb a b ≤ 10 ^ 60 := by
    intro a b hb
    have h : Fa a ≤ 10 ^ 37 := by unfold Fa; split <;> norm_num
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)).trans (by norm_num)
  have W : ∀ a b (C : ℝ), a + 1 < 7 → b ≤ 2 →
      21 / 10 * (fb (a + 1) b + 21 / 10 * fb a b + 2 * fb a (b + 1) + 8 * fb a b + 8 * fb a (b - 1)) + 1 ≤ C →
      C ≤ 10 ^ 90 → SBnd (azim1 M kl q x ki (F .ur) (F .utheta) a b) (C * σ) := by
    intro a b C ha hb h hC
    exact azim1_size M kl hb (cv := fb a) (c0 := fb a b) (c1 := fb (a + 1) b) G G1 hq hx hk
      (hU _ ha b (by omega)) (hU a (by omega) b (by omega)) (fun j hj => hV a (by omega) j (by omega))
      (fb1 _ _) (fb1 _ _) (fun j _ => fb1 _ _) (fbT _ _ (by omega)) (fbT _ _ (by omega))
      (fun j hj => fbT _ _ (by omega)) h hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact U 0 0 _ (by norm_num) (by norm_num) (by nums)
  · exact U 0 1 _ (by norm_num) (by norm_num) (by nums)
  · exact U 0 2 _ (by norm_num) (by norm_num) (by nums)
  · exact U 1 0 _ (by norm_num) (by norm_num) (by nums)
  · exact U 1 1 _ (by norm_num) (by norm_num) (by nums)
  · exact V 0 0 _ (by norm_num) (by norm_num) (by nums)
  · exact V 0 1 _ (by norm_num) (by norm_num) (by nums)
  · exact V 1 0 _ (by norm_num) (by norm_num) (by nums)
  · exact V 1 1 _ (by norm_num) (by norm_num) (by nums)
  · exact V 2 0 _ (by norm_num) (by norm_num) (by nums)
  · exact W 0 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 0 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 0 2 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 1 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 2 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact U 4 0 _ (by norm_num) (by norm_num) (by nums)
  · exact V 4 0 _ (by norm_num) (by norm_num) (by nums)
  · exact W 4 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)

/-- `r` times a jet with one more factor `s = 1 - t`. -/
private lemma rmul {r : Set (BallOf .real)} {a : Set (BallOf .complex)} {σ s c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (s5 : 1 / 10 ^ 5 ≤ s) (s1 : s ≤ 1) (hr : SBnd r (105 / s)) (ha : SBnd a (c * (σ * s))) (c1 : 1 ≤ c)
    (cT : c ≤ 10 ^ 60) (h : 107 * c ≤ c₃) : SBnd (AnyOrder.mul M r a) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) s5
  have p4 := P400_ge
  have rT : 105 / s ≤ 105 * 10 ^ 5 := by
    rw [div_le_iff₀ sp]
    linarith
  have r0 : (0 : ℝ) ≤ 105 / s := div_nonneg (by norm_num) sp.le
  have cs : c * (σ * s) ≤ 10 ^ 60 := by
    have h1 : σ * s ≤ 1 * 1 := mul_le_mul G1 s1 sp.le zero_le_one
    have := mul_le_mul cT h1 (mul_nonneg s0 sp.le) (by positivity)
    linarith
  have cs0 : 0 ≤ c * (σ * s) := mul_nonneg (by linarith) (mul_nonneg s0 sp.le)
  refine (bnd_mul M hr ha (rT.trans (le_trans (by norm_num) p4)) (cs.trans (le_trans (by norm_num) p4))).mono ?_
  have e : grow * (105 / s * (c * (σ * s))) = grow * (105 * (c * σ)) := by
    have : 105 / s * (c * (σ * s)) = 105 * (c * σ) := by
      field_simp
    rw [this]
  rw [e]
  have gs : grow * (105 * (c * σ)) ≤ (1 + 1 / 10 ^ 9) * (105 * (c * σ)) :=
    mul_le_mul_of_nonneg_right grow_le (mul_nonneg (by norm_num) (mul_nonneg (by linarith) s0))
  have t : tiny * (1 + 105 / s + c * (σ * s)) ≤ 1 / 10 ^ 201 * 10 ^ 61 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    have e : (1 : ℝ) + 105 * 10 ^ 5 + 10 ^ 60 ≤ 10 ^ 61 := by norm_num
    linarith
  have e' : (1 : ℝ) / 10 ^ 201 * 10 ^ 61 ≤ 1 / 10 ^ 30 := by norm_num
  have low : 1 * (1 / 10 ^ 30) ≤ c * σ := mul_le_mul c1 G (by norm_num) (by linarith)
  have up : 107 * c * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h s0
  have ex : 107 * c * σ = 107 * (c * σ) := by ring
  linarith

/-- `k = 0`. -/
private lemma values0_size {q x r : Set (BallOf .real)} {F : Name → ℕ → ℕ → Set (BallOf .complex)} {σ s : ℝ} (G : 1 / 10 ^ 30 ≤ σ)
    (G1 : σ ≤ 1) (s5 : 1 / 10 ^ 5 ≤ s) (s1 : s ≤ 1) (hq : SBnd q (105 / 100)) (hx : SBnd x (105 / 100))
    (hr : SBnd r (105 / s)) (hP : ∀ a < 7, ∀ b < 4, SBnd (F .psi a b) (fb a b * σ))
    (hS : ∀ a < 7, ∀ b < 4, SBnd (F .swirl a b) (fb a b * σ))
    (hO : ∀ a < 7, ∀ b < 4, SBnd (F .omega a b) (fb a b * (σ * s))) :
    VB (values0 M kl q x r F) σ (12 * 10 ^ 25) (15 * 10 ^ 31) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have sp : 0 ≤ s := le_trans (by norm_num) s5
  have σs : 0 ≤ σ * s := mul_nonneg s0 sp
  have fb1 : ∀ a b, 1 ≤ fb a b := by
    intro a b
    have h : (1 : ℝ) ≤ Fa a := by unfold Fa; split <;> norm_num
    exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))
  have fbT : ∀ a b, b ≤ 3 → fb a b ≤ 10 ^ 60 := by
    intro a b hb
    have h : Fa a ≤ 10 ^ 37 := by unfold Fa; split <;> norm_num
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)).trans (by norm_num)
  have big : (10 : ℝ) ^ 60 * 1000 ≤ 10 ^ 90 := by norm_num
  have big2 : (10 : ℝ) ^ 90 ≤ 10 ^ 99 := by norm_num
  have Ub : ∀ a b (C : ℝ), a < 7 → b + 1 ≤ 3 → 2 * fb a (b + 1) + 8 * fb a b + 8 * fb a (b - 1) ≤ C → C ≤ 10 ^ 90 →
      SBnd (AnyOrder.neg (dq M q x (F .psi a) (b + 1))) (C * σ) := by
    intro a b C ha hb h hC
    refine bnd_neg (dq_size M hb (c := fb a) G G1 hq hx (fun j hj => hP a ha j (by omega)) (fun j _ => fb1 _ _)
      (fun j hj => (fbT _ _ (by omega)).trans (by norm_num)) ?_ (hC.trans big2))
    rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega]
    exact h
  have Vb : ∀ a b (C : ℝ), a + 1 < 7 → b < 4 → 101 / 100 * (fb (a + 1) b + 101 / 50 * fb a b) ≤ C → C ≤ 10 ^ 90 →
      SBnd (AnyOrder.neg (AnyOrder.add M (F .psi (a + 1) b) (AnyOrder.scale2 M kl (two M) (F .psi a b)))) (C * σ) := by
    intro a b C ha hb h hC
    have b3 : b ≤ 3 := by omega
    have p1 := fb1 (a + 1) b
    have p0 := fb1 a b
    have q1 := fbT (a + 1) b b3
    have q0 := fbT a b b3
    have t := vtwo M kl G G1 (hP a (by omega) b hb) p0 (q0.trans (by norm_num)) (c₃ := 101 / 50 * fb a b) (by linarith)
    exact bnd_neg (vadd M G G1 (hP _ ha b hb) t p1 (by linarith) h
      (hC.trans (by norm_num)))
  have Wb : ∀ (o : Set (BallOf .complex)) a b (co C : ℝ), a < 7 → b < 4 → SBnd o (co * (σ * s)) → 1 ≤ co → co ≤ 10 ^ 50 →
      101 / 100 * (107 * co + fb a b) ≤ C → C ≤ 10 ^ 90 →
      SBnd (AnyOrder.add M (AnyOrder.mul M r o) (F .swirl a b)) (C * σ) := by
    intro o a b co C ha hb ho o1 oT h hC
    have b3 : b ≤ 3 := by omega
    have p0 := fb1 a b
    have m := rmul M G G1 s5 s1 hr ho o1 (oT.trans (by norm_num)) (c₃ := 107 * co) le_rfl
    exact vadd M G G1 m (hS a ha b hb) (by linarith) p0 h (hC.trans (by norm_num))
  have O : ∀ a b, a < 7 → b < 4 → SBnd (F .omega a b) (fb a b * (σ * s)) := fun a b ha hb => hO a ha b hb
  have small : ∀ a b, a < 3 → b < 3 → fb a b ≤ 10 ^ 46 := by
    intro a b ha hb
    have h : Fa a ≤ 36 * 10 ^ 29 := by
      interval_cases a <;> (simp only [Fa]; norm_num)
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num) (show b ≤ 2 by omega)) (by positivity)
      (by positivity)).trans (by norm_num)
  -- the two sums over `i ≤ a` of `omega`, for `a = 1, 2`; `s` enters only through the product with `r`
  have σsG : 1 / 10 ^ 35 ≤ σ * s := by
    have := mul_le_mul G s5 (by norm_num) s0
    exact le_trans (by norm_num) this
  have o10 : SBnd (AnyOrder.add M (F .omega 0 0) (F .omega 1 0)) (3 * 10 ^ 24 * (σ * s)) := by
    refine (bnd_add M (O 0 0 (by norm_num) (by norm_num)) (O 1 0 (by norm_num) (by norm_num)) ?_).mono ?_
    · have h : (fb 0 0 + fb 1 0) * (σ * s) ≤ 10 ^ 40 * 1 :=
        mul_le_mul (by nums) (mul_le_one₀ G1 sp s1) σs (by positivity)
      have e : (10 : ℝ) ^ 40 * 1 ≤ 10 ^ 201 := by norm_num
      have := P900_ge
      linarith
    · have c : fb 0 0 + fb 1 0 ≤ 291 * 10 ^ 22 := by nums
      have h : grow * (fb 0 0 * (σ * s) + fb 1 0 * (σ * s)) ≤ (1 + 1 / 10 ^ 9) * (291 * 10 ^ 22 * (σ * s)) := by
        rw [← add_mul]
        exact mul_le_mul grow_le (mul_le_mul_of_nonneg_right c σs)
          (mul_nonneg (add_nonneg (le_trans zero_le_one (fb1 _ _)) (le_trans zero_le_one (fb1 _ _))) σs)
          (by positivity)
      have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
      have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
      linarith
  have o20 : SBnd (AnyOrder.add M (AnyOrder.add M (F .omega 0 0) (AnyOrder.scale2 M kl (two M) (F .omega 1 0)))
      (F .omega 2 0)) (38 * 10 ^ 29 * (σ * s)) := by
    have σs1 : σ * s ≤ 1 := mul_le_one₀ G1 sp s1
    have p4 := P400_ge
    have p9 := P900_ge
    have c1 : fb 1 0 * (σ * s) ≤ 10 ^ 30 * 1 := mul_le_mul (by nums) σs1 σs (by positivity)
    obtain ⟨tf, tv⟩ := two_val M
    have t2 : |(two M).val| = 2 := by rw [tv]; norm_num
    have tw : SBnd (AnyOrder.scale2 M kl (two M) (F .omega 1 0)) (59 * 10 ^ 23 * (σ * s)) := by
      refine (bnd_scale2 M kl tf (by rw [t2]; exact le_trans (by norm_num) p4) (O 1 0 (by norm_num) (by norm_num))
        (c1.trans (le_trans (by norm_num) p4))).mono ?_
      rw [t2]
      have c : fb 1 0 ≤ 29 * 10 ^ 23 := by nums
      have h : grow * (2 * (fb 1 0 * (σ * s))) ≤ (1 + 1 / 10 ^ 9) * (2 * (29 * 10 ^ 23 * (σ * s))) :=
        mul_le_mul grow_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c σs) (by norm_num))
          (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (fb1 _ _)) σs)) (by positivity)
      have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
      have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
      linarith
    have s1' : SBnd (AnyOrder.add M (F .omega 0 0) (AnyOrder.scale2 M kl (two M) (F .omega 1 0)))
        (60 * 10 ^ 23 * (σ * s)) := by
      refine (bnd_add M (O 0 0 (by norm_num) (by norm_num)) tw ?_).mono ?_
      · have h : (fb 0 0 + 59 * 10 ^ 23) * (σ * s) ≤ 10 ^ 40 * 1 :=
          mul_le_mul (by nums) σs1 σs (by positivity)
        have e : (10 : ℝ) ^ 40 * 1 ≤ 10 ^ 201 := by norm_num
        linarith
      · have c : fb 0 0 + 59 * 10 ^ 23 ≤ 591 * 10 ^ 22 := by nums
        have h : grow * (fb 0 0 * (σ * s) + 59 * 10 ^ 23 * (σ * s)) ≤ (1 + 1 / 10 ^ 9) * (591 * 10 ^ 22 * (σ * s)) := by
          rw [← add_mul]
          exact mul_le_mul grow_le (mul_le_mul_of_nonneg_right c σs)
            (mul_nonneg (add_nonneg (le_trans zero_le_one (fb1 _ _)) (by positivity)) σs) (by positivity)
        have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
        have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
        linarith
    refine (bnd_add M s1' (O 2 0 (by norm_num) (by norm_num)) ?_).mono ?_
    · have h : (60 * 10 ^ 23 + fb 2 0) * (σ * s) ≤ 10 ^ 40 * 1 := mul_le_mul (by nums) σs1 σs (by positivity)
      have e : (10 : ℝ) ^ 40 * 1 ≤ 10 ^ 201 := by norm_num
      linarith
    · have c : 60 * 10 ^ 23 + fb 2 0 ≤ 37 * 10 ^ 29 := by nums
      have h : grow * (60 * 10 ^ 23 * (σ * s) + fb 2 0 * (σ * s)) ≤ (1 + 1 / 10 ^ 9) * (37 * 10 ^ 29 * (σ * s)) := by
        rw [← add_mul]
        exact mul_le_mul grow_le (mul_le_mul_of_nonneg_right c σs)
          (mul_nonneg (add_nonneg (by positivity) (le_trans zero_le_one (fb1 _ _))) σs) (by positivity)
      have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
      have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ub 0 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 0 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 0 2 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 1 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 1 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 0 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 0 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 1 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 1 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 2 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Wb _ 0 0 (fb 0 0) _ (by norm_num) (by norm_num) (O 0 0 (by norm_num) (by norm_num)) (fb1 _ _)
      ((small 0 0 (by norm_num) (by norm_num)).trans (by norm_num)) (by nums) (by norm_num)
  · exact Wb _ 0 1 (fb 0 1) _ (by norm_num) (by norm_num) (O 0 1 (by norm_num) (by norm_num)) (fb1 _ _)
      ((small 0 1 (by norm_num) (by norm_num)).trans (by norm_num)) (by nums) (by norm_num)
  · exact Wb _ 0 2 (fb 0 2) _ (by norm_num) (by norm_num) (O 0 2 (by norm_num) (by norm_num)) (fb1 _ _)
      ((small 0 2 (by norm_num) (by norm_num)).trans (by norm_num)) (by nums) (by norm_num)
  · exact Wb _ 1 0 (3 * 10 ^ 24) _ (by norm_num) (by norm_num) o10 (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Wb _ 2 0 (38 * 10 ^ 29) _ (by norm_num) (by norm_num) o20 (by norm_num) (by norm_num) (by nums)
      (by norm_num)
  · exact Ub 4 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 4 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Wb _ 4 0 (fb 6 0) _ (by norm_num) (by norm_num) (O 6 0 (by norm_num) (by norm_num)) (fb1 _ _)
      ((show fb 6 0 ≤ 10 ^ 50 by nums)) (by nums) (by norm_num)

end

section
variable (M : ArithModel) (kl : Bool)

private lemma phased_size {s0 s1 s2 z : Set (BallOf .complex)} {S : Fin 7 → Set (BallOf .complex)} {τ B : ℝ}
    (G : 1 / 10 ^ 30 ≤ τ) (G1 : τ ≤ 1) (h0 : SBnd s0 (10 ^ 4)) (h1 : SBnd s1 (10 ^ 4)) (h2 : SBnd s2 (10 ^ 4))
    (hz : SBnd z (10 ^ 4)) (B1 : 1 ≤ B) (BT : B ≤ 10 ^ 23)
    (hS : ∀ a, SBnd (S a) (31 * 10 ^ 14 * 1250000 ^ rowOrder a * B * τ)) (a : Fin 7) :
    SBnd (phased M kl s0 s1 s2 z S a) (Fa a / 683 * B * τ) := by
  have v0 : SBnd (S 0) (31 * 10 ^ 14 * B * τ) := by
    refine (hS 0).mono (le_of_eq ?_); rw [show rowOrder 0 = 0 from rfl]; ring
  have v1 : SBnd (S 1) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 1).mono (le_of_eq ?_); rw [show rowOrder 1 = 1 from rfl]; ring
  have v2 : SBnd (S 2) (484375 * 10 ^ 22 * B * τ) := by
    refine (hS 2).mono (le_of_eq ?_); rw [show rowOrder 2 = 2 from rfl]; ring
  have v3 : SBnd (S 3) (60546875 * 10 ^ 26 * B * τ) := by
    refine (hS 3).mono (le_of_eq ?_); rw [show rowOrder 3 = 3 from rfl]; ring
  have v4 : SBnd (S 4) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 4).mono (le_of_eq ?_); rw [show rowOrder 4 = 1 from rfl]; ring
  have v5 : SBnd (S 5) (484375 * 10 ^ 22 * B * τ) := by
    refine (hS 5).mono (le_of_eq ?_); rw [show rowOrder 5 = 2 from rfl]; ring
  have v6 : SBnd (S 6) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 6).mono (le_of_eq ?_); rw [show rowOrder 6 = 1 from rfl]; ring
  have B0 : 0 ≤ B := le_trans zero_le_one B1
  have three : SBnd (k := .real) (numS M 3) 4 := numb M (X := 3) (by norm_num) (by norm_num) (by norm_num)
  have ss : SBnd (AnyOrder.mul M s0 s0) (102 * 10 ^ 6) :=
    nmul M h0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1ss : SBnd (AnyOrder.add M s1 (AnyOrder.mul M s0 s0)) (104 * 10 ^ 6) :=
    nadd M h1 ss (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P1 : SBnd (AnyOrder.add M (S 1) (AnyOrder.mul M s0 (S 0))) (42 * 10 ^ 20 * B * τ) := by
    have m := smul M G G1 h0 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 314 * 10 ^ 17 * B) (by linarith)
    exact vadd M G G1 v1 m (by linarith) (by linarith) (by linarith) (by linarith)
  have zS0 := smul M G G1 hz v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 314 * 10 ^ 17 * B) (by linarith)
  have P4 : SBnd (AnyOrder.add M (S 4) (AnyOrder.mul M z (S 0))) (42 * 10 ^ 20 * B * τ) :=
    vadd M G G1 v4 zS0 (by linarith) (by linarith) (by linarith) (by linarith)
  fin_cases a
  · change SBnd (S 0) (Fa 0 / 683 * B * τ)
    refine v0.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change SBnd (AnyOrder.add M (S 1) (AnyOrder.mul M s0 (S 0))) (Fa 1 / 683 * B * τ)
    refine P1.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change SBnd (AnyOrder.add M (AnyOrder.add M (S 2) (AnyOrder.mul M (AnyOrder.scale2 M kl (two M) s0) (S 1)))
      (AnyOrder.mul M (AnyOrder.add M s1 (AnyOrder.mul M s0 s0)) (S 0))) (Fa 2 / 683 * B * τ)
    have tw : SBnd (AnyOrder.scale2 M kl (two M) s0) (21 * 10 ^ 3) :=
      ntwo M kl h0 (by norm_num) (by norm_num) (by norm_num)
    have m1 := smul M G G1 tw v1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 83 * 10 ^ 24 * B) (by linarith)
    have m2 := smul M G G1 s1ss v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 33 * 10 ^ 22 * B) (by linarith)
    have a1 := vadd M G G1 v2 m1 (by linarith) (by linarith) (c₃ := 498 * 10 ^ 25 * B) (by linarith) (by linarith)
    have a2 := vadd M G G1 a1 m2 (by linarith) (by linarith) (c₃ := 52 * 10 ^ 26 * B) (by linarith) (by linarith)
    refine a2.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change SBnd (AnyOrder.add M (AnyOrder.add M (AnyOrder.add M (S 3)
      (AnyOrder.mul M (AnyOrder.mul M (numS M 3) s0) (S 2)))
      (AnyOrder.mul M (AnyOrder.mul M (numS M 3) (AnyOrder.add M s1 (AnyOrder.mul M s0 s0))) (S 1)))
      (AnyOrder.mul M (AnyOrder.add M (AnyOrder.add M s2 (AnyOrder.mul M (AnyOrder.mul M (numS M 3) s0) s1))
        (AnyOrder.mul M (AnyOrder.mul M s0 s0) s0)) (S 0))) (Fa 3 / 683 * B * τ)
    have ts : SBnd (AnyOrder.mul M (numS M 3) s0) (41 * 10 ^ 3) :=
      nmul M three h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have tss : SBnd (AnyOrder.mul M (numS M 3) (AnyOrder.add M s1 (AnyOrder.mul M s0 s0))) (43 * 10 ^ 7) :=
      nmul M three s1ss (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have tsn : SBnd (AnyOrder.mul M (AnyOrder.mul M (numS M 3) s0) s1) (42 * 10 ^ 7) :=
      nmul M ts h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n1 : SBnd (AnyOrder.add M s2 (AnyOrder.mul M (AnyOrder.mul M (numS M 3) s0) s1)) (43 * 10 ^ 7) :=
      nadd M h2 tsn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n2 : SBnd (AnyOrder.mul M (AnyOrder.mul M s0 s0) s0) (104 * 10 ^ 10) :=
      nmul M ss h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n3 : SBnd (AnyOrder.add M (AnyOrder.add M s2 (AnyOrder.mul M (AnyOrder.mul M (numS M 3) s0) s1))
        (AnyOrder.mul M (AnyOrder.mul M s0 s0) s0)) (106 * 10 ^ 10) :=
      nadd M n1 n2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m1 := smul M G G1 ts v2 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 21 * 10 ^ 31 * B) (by linarith)
    have m2 := smul M G G1 tss v1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 17 * 10 ^ 29 * B) (by linarith)
    have m3 := smul M G G1 n3 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 34 * 10 ^ 26 * B) (by linarith)
    have a1 := vadd M G G1 v3 m1 (by linarith) (by linarith) (c₃ := 633 * 10 ^ 31 * B) (by linarith) (by linarith)
    have a2 := vadd M G G1 a1 m2 (by linarith) (by linarith) (c₃ := 64 * 10 ^ 32 * B) (by linarith) (by linarith)
    have a3 := vadd M G G1 a2 m3 (by linarith) (by linarith) (c₃ := 7 * 10 ^ 33 * B) (by linarith) (by linarith)
    refine a3.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change SBnd (AnyOrder.add M (S 4) (AnyOrder.mul M z (S 0))) (Fa 4 / 683 * B * τ)
    refine P4.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change SBnd (AnyOrder.add M (AnyOrder.add M (AnyOrder.add M (S 5) (AnyOrder.mul M s0 (S 4)))
      (AnyOrder.mul M z (AnyOrder.add M (S 1) (AnyOrder.mul M s0 (S 0)))))
      (AnyOrder.mul M (AnyOrder.scale2 M kl (half M) s1) (S 0))) (Fa 5 / 683 * B * τ)
    have hs1 : SBnd (AnyOrder.scale2 M kl (half M) s1) (51 * 10 ^ 2) :=
      nhalf M kl h1 (by norm_num) (by norm_num) (by norm_num)
    have m1 := smul M G G1 h0 v4 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 4 * 10 ^ 25 * B) (by linarith)
    have m2 := smul M G G1 hz P1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 43 * 10 ^ 24 * B) (by linarith)
    have m3 := smul M G G1 hs1 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 16 * 10 ^ 18 * B) (by linarith)
    have a1 := vadd M G G1 v5 m1 (by linarith) (by linarith) (c₃ := 494 * 10 ^ 25 * B) (by linarith) (by linarith)
    have a2 := vadd M G G1 a1 m2 (by linarith) (by linarith) (c₃ := 504 * 10 ^ 25 * B) (by linarith) (by linarith)
    have a3 := vadd M G G1 a2 m3 (by linarith) (by linarith) (c₃ := 52 * 10 ^ 26 * B) (by linarith) (by linarith)
    refine a3.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change SBnd (AnyOrder.add M (S 6) (AnyOrder.mul M z (S 0))) (Fa 6 / 683 * B * τ)
    have P6 : SBnd (AnyOrder.add M (S 6) (AnyOrder.mul M z (S 0))) (42 * 10 ^ 20 * B * τ) :=
      vadd M G G1 v6 zS0 (by linarith) (by linarith) (by linarith) (by linarith)
    refine P6.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num

private lemma phasedK_size {zk s0 : Set (BallOf .complex)} {S : Fin 7 → Set (BallOf .complex)} {τ B : ℝ}
    (G : 1 / 10 ^ 30 ≤ τ) (G1 : τ ≤ 1) (h0 : SBnd s0 (10 ^ 4)) (hz : SBnd zk 105) (B1 : 1 ≤ B) (BT : B ≤ 10 ^ 23)
    (hS : ∀ a, SBnd (S a) (31 * 10 ^ 14 * 1250000 ^ rowOrder a * B * τ)) (i : Fin 3) :
    SBnd (phasedK M zk s0 S i) ((if i = 1 then 45 * 10 ^ 22 else 33 * 10 ^ 16) * B * τ) := by
  have v0 : SBnd (S 0) (31 * 10 ^ 14 * B * τ) := by
    refine (hS 0).mono (le_of_eq ?_); rw [show rowOrder 0 = 0 from rfl]; ring
  have v1 : SBnd (S 1) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 1).mono (le_of_eq ?_); rw [show rowOrder 1 = 1 from rfl]; ring
  have zS0 := smul M G G1 hz v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 33 * 10 ^ 16 * B) (by linarith)
  have m := smul M G G1 h0 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 314 * 10 ^ 17 * B) (by linarith)
  have P1 : SBnd (AnyOrder.add M (S 1) (AnyOrder.mul M s0 (S 0))) (42 * 10 ^ 20 * B * τ) :=
    vadd M G G1 v1 m (by linarith) (by linarith) (by linarith) (by linarith)
  have zP1 := smul M G G1 hz P1 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 45 * 10 ^ 22 * B) (by linarith)
  fin_cases i
  · change SBnd (AnyOrder.mul M zk (S 0)) (33 * 10 ^ 16 * B * τ); exact zS0
  · change SBnd (AnyOrder.mul M zk (AnyOrder.add M (S 1) (AnyOrder.mul M s0 (S 0)))) (45 * 10 ^ 22 * B * τ); exact zP1
  · change SBnd (AnyOrder.mul M zk (S 0)) (33 * 10 ^ 16 * B * τ); exact zS0

end

private lemma slots_size (M : ArithModel) {q x qinv rinv : Set (BallOf .real)} {ik : Set (BallOf .complex)} {v : Values}
    {P00 P10 P01 : Set (BallOf .complex)} {σ N uA uB : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1) (hq : SBnd q (105 / 100))
    (hx : SBnd x (105 / 100)) (hqi : SBnd qinv (10 ^ 9)) (hri : SBnd rinv (3 * 10 ^ 7)) (hik : SBnd ik N) (N0 : 0 ≤ N)
    (NT : N ≤ 4050) (A1 : 1 ≤ uA) (AT : uA ≤ 2 * 10 ^ 26) (B1 : 1 ≤ uB) (BT : uB ≤ 2 * 10 ^ 32)
    (NA : N * uA ≤ 9 * 10 ^ 21) (NB : N * uB ≤ 12 * 10 ^ 27) (h : VB v σ uA uB)
    (p00 : SBnd P00 (22 * 10 ^ 17 * σ)) (p10 : SBnd P10 (3 * 10 ^ 24 * σ)) (p01 : SBnd P01 (56 * 10 ^ 24 * σ))
    (i : Fin 3) :
    SBnd (velocity v i) (3 * 10 ^ 26 * σ) ∧ SBnd (curl M q x qinv ik v i) (2 * 10 ^ 34 * σ) ∧
      SBnd (full M q x qinv rinv ik v P00 P10 P01 i) (10 ^ 62 * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have NT' : N ≤ 10 ^ 20 := NT.trans (by norm_num)
  have big : (10 : ℝ) ^ 90 ≤ 10 ^ 99 := by norm_num
  -- `dx_q W`
  have dqW1 : SBnd (dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1) (141 * 10 ^ 32 * σ) := by
    refine dq_size M (c := fun b => if b = 0 then 3 * 10 ^ 26 else 7 * 10 ^ 33) (by norm_num) G G1 hq hx
      (fun j hj => ?_) (fun j _ => ?_) (fun j _ => ?_) (by norm_num) (by norm_num)
    · interval_cases j
      · simpa using h.W00
      · simpa using h.W01
    · split <;> norm_num
    · split <;> norm_num
  have dqW2 : SBnd (dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2)
      (401 * 10 ^ 39 * σ) := by
    refine dq_size M (c := fun b => if b = 0 then 3 * 10 ^ 26 else if b = 1 then 7 * 10 ^ 33 else 2 * 10 ^ 41)
      (by norm_num) G G1 hq hx (fun j hj => ?_) (fun j _ => ?_) (fun j _ => ?_) (by norm_num) (by norm_num)
    · interval_cases j
      · simpa using h.W00
      · simpa using h.W01
      · simpa using h.W02
    · split
      · norm_num
      · split <;> norm_num
    · split
      · norm_num
      · split <;> norm_num
  -- the curl
  have c0 : SBnd (AnyOrder.add M (AnyOrder.neg (dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1))
      (AnyOrder.neg (AnyOrder.mul M ik v.V00))) (15 * 10 ^ 33 * σ) := by
    have m := smul M G G1 hik h.V00 N0 NT' (by norm_num) (by norm_num) (c₃ := 13 * 10 ^ 27) (by linarith)
    exact vadd M G G1 (bnd_neg dqW1) (bnd_neg m) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 : SBnd (AnyOrder.add M (AnyOrder.add M (AnyOrder.mul M ik (AnyOrder.mul M qinv v.U00)) (AnyOrder.neg v.W10))
      (AnyOrder.neg v.W00)) (5 * 10 ^ 32 * σ) := by
    have m := smul M G G1 hqi h.U00 (by norm_num) (by norm_num) A1 (AT.trans (by norm_num))
      (c₃ := 101 / 100 * 10 ^ 9 * uA + 1) le_rfl
    have m' := smul M G G1 hik m N0 NT' (by linarith) (by linarith) (c₃ := 10 ^ 31) (by
      have e : 101 / 100 * N * (101 / 100 * 10 ^ 9 * uA + 1) + 1 =
          10201 / 10000 * 10 ^ 9 * (N * uA) + 101 / 100 * N + 1 := by ring
      rw [e]; linarith)
    have a := vadd M G G1 m' (bnd_neg h.W10) (by norm_num) (by norm_num) (c₃ := 415 * 10 ^ 30) (by norm_num)
      (by norm_num)
    exact vadd M G G1 a (bnd_neg h.W00) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : SBnd (AnyOrder.add M (AnyOrder.add M v.V10 v.V00) v.U01) (4 * 10 ^ 33 * σ) := by
    have a := vadd M G G1 h.V10 h.V00 (by norm_num) (by norm_num) (c₃ := 374 * 10 ^ 28) (by norm_num) (by norm_num)
    exact vadd M G G1 a h.U01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcurl : ∀ i, SBnd (curl M q x qinv ik v i) (2 * 10 ^ 34 * σ) := by
    intro i
    fin_cases i
    · exact SBnd.up c0 (by norm_num) s0
    · exact SBnd.up c1 (by norm_num) s0
    · exact SBnd.up c2 (by norm_num) s0
  -- the second curl
  have c0x : SBnd (AnyOrder.add M
      (AnyOrder.neg (dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2))
      (AnyOrder.neg (AnyOrder.mul M ik v.V01))) (41 * 10 ^ 40 * σ) := by
    have m := smul M G G1 hik h.V01 N0 NT' (by norm_num) (by norm_num) (c₃ := 31 * 10 ^ 34) (by linarith)
    exact vadd M G G1 (bnd_neg dqW2) (bnd_neg m) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1D : SBnd (AnyOrder.add M (AnyOrder.add M (AnyOrder.mul M ik (AnyOrder.mul M qinv v.U10)) (AnyOrder.neg v.W20))
      (AnyOrder.neg v.W10)) (6 * 10 ^ 38 * σ) := by
    have m := smul M G G1 hqi h.U10 (by norm_num) (by norm_num) B1 (BT.trans (by norm_num))
      (c₃ := 101 / 100 * 10 ^ 9 * uB + 1) le_rfl
    have m' := smul M G G1 hik m N0 NT' (by linarith) (by linarith) (c₃ := 13 * 10 ^ 36) (by
      have e : 101 / 100 * N * (101 / 100 * 10 ^ 9 * uB + 1) + 1 =
          10201 / 10000 * 10 ^ 9 * (N * uB) + 101 / 100 * N + 1 := by ring
      rw [e]; linarith)
    have a := vadd M G G1 m' (bnd_neg h.W20) (by norm_num) (by norm_num) (c₃ := 52 * 10 ^ 37) (by norm_num)
      (by norm_num)
    exact vadd M G G1 a (bnd_neg h.W10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2D : SBnd (AnyOrder.add M (AnyOrder.add M v.V20 v.V10) v.U11) (42 * 10 ^ 38 * σ) := by
    have a := vadd M G G1 h.V20 h.V10 (by norm_num) (by norm_num) (c₃ := 5 * 10 ^ 36) (by norm_num) (by norm_num)
    exact vadd M G G1 a h.U11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2x : SBnd (AnyOrder.add M (AnyOrder.add M v.V11 v.V01) v.U02) (73 * 10 ^ 39 * σ) := by
    have a := vadd M G G1 h.V11 h.V01 (by norm_num) (by norm_num) (c₃ := 94 * 10 ^ 36) (by norm_num) (by norm_num)
    exact vadd M G G1 a h.U02 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have two2 : SBnd (timesNum M 2 x) (22 / 10) :=
    ntimes M (numb M (x := 2) (X := 2) (C := 203 / 100) (by norm_num) (by norm_num) (by norm_num)) hx (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g : ∀ i, SBnd (curl2 M q x qinv ik v i) (7 * 10 ^ 46 * σ) := by
    intro i
    have g0 : SBnd (curl2 M q x qinv ik v 0) (9 * 10 ^ 40 * σ) := by
      have m1 := smul M G G1 hq c2x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 78 * 10 ^ 39)
        (by norm_num)
      have m2 := smul M G G1 two2 c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 9 * 10 ^ 33)
        (by norm_num)
      have a := vadd M G G1 m1 (bnd_neg m2) (by norm_num) (by norm_num) (c₃ := 79 * 10 ^ 39) (by norm_num)
        (by norm_num)
      have m3 := smul M G G1 hik c1 N0 NT' (by norm_num) (by norm_num) (c₃ := 21 * 10 ^ 35) (by linarith)
      have b := vadd M G G1 (bnd_neg a) (bnd_neg m3) (by norm_num) (by norm_num) (c₃ := 9 * 10 ^ 40) (by norm_num)
        (by norm_num)
      exact b
    have g1 : SBnd (curl2 M q x qinv ik v 1) (67 * 10 ^ 45 * σ) := by
      have m1 := smul M G G1 hqi c0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 16 * 10 ^ 42)
        (by norm_num)
      have m2 := smul M G G1 hik m1 N0 NT' (by norm_num) (by norm_num) (c₃ := 66 * 10 ^ 45) (by linarith)
      have a := vadd M G G1 m2 (bnd_neg c2D) (by norm_num) (by norm_num) (c₃ := 67 * 10 ^ 45) (by norm_num)
        (by norm_num)
      exact a
    have g2 : SBnd (curl2 M q x qinv ik v 2) (42 * 10 ^ 40 * σ) := by
      have a := vadd M G G1 c1D c0x (by norm_num) (by norm_num) (c₃ := 42 * 10 ^ 40) (by norm_num) (by norm_num)
      exact a
    fin_cases i
    · exact SBnd.up g0 (by norm_num) s0
    · exact SBnd.up g1 (by norm_num) s0
    · exact SBnd.up g2 (by norm_num) s0
  have rr : SBnd (AnyOrder.mul M rinv rinv) (92 * 10 ^ 13) :=
    nmul M hri hri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have dP : ∀ i, SBnd (pressure M qinv ik P00 P10 P01 i) (10 ^ 31 * σ) := by
    intro i
    have p2 : SBnd (AnyOrder.mul M ik (AnyOrder.mul M qinv P00)) (10 ^ 31 * σ) := by
      have m1 := smul M G G1 hqi p00 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 23 * 10 ^ 26)
        (by norm_num)
      exact smul M G G1 hik m1 N0 NT' (by norm_num) (by norm_num) (by linarith)
    fin_cases i
    · exact SBnd.up p10 (by norm_num) s0
    · exact SBnd.up (bnd_neg p01) (by norm_num) s0
    · exact p2
  have timed : ∀ i : Fin 3, SBnd (![v.t0, v.t1, v.t2] i) (4 * 10 ^ 32 * σ) := by
    intro i
    fin_cases i
    · exact SBnd.up h.t0 (by norm_num) s0
    · exact SBnd.up h.t1 (by norm_num) s0
    · exact SBnd.up h.t2 (by norm_num) s0
  have vel : ∀ i, SBnd (velocity v i) (3 * 10 ^ 26 * σ) := by
    intro i
    fin_cases i
    · exact SBnd.up h.U00 (AT.trans (by norm_num)) s0
    · exact SBnd.up h.V00 (by norm_num) s0
    · exact h.W00
  refine ⟨vel i, hcurl i, ?_⟩
  have m1 := smul M G G1 rr (g i) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 66 * 10 ^ 60)
    (by norm_num)
  have a1 := vadd M G G1 (timed i) m1 (by norm_num) (by norm_num) (c₃ := 68 * 10 ^ 60) (by norm_num) (by norm_num)
  have m2 := smul M G G1 hri (dP i) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 4 * 10 ^ 38)
    (by norm_num)
  have a2 := vadd M G G1 a1 m2 (by norm_num) (by norm_num) (c₃ := 10 ^ 62) (by norm_num) (by norm_num)
  exact a2


/-! ### The values of one key -/

section
variable (M : ArithModel) (kl : Bool) {Nt Nx : ℕ} (K : Key Nt Nx) (it : Fin Nt) (ix : Fin Nx)

noncomputable def wbS : Set (BallOf .real) := numS M ((K.j1 : ℝ) - K.j2)
noncomputable def kbS : Set (BallOf .real) := numS M ((K.mm : ℝ) * ((K.j1 : ℝ) + K.j2))
noncomputable def s0S : Set (BallOf .complex) := AnyOrder.timesI (AnyOrder.mul M {K.node.K} (wbS M K))
noncomputable def s1S : Set (BallOf .complex) := AnyOrder.timesI (AnyOrder.mul M {K.node.K1} (wbS M K))
noncomputable def s2S : Set (BallOf .complex) := AnyOrder.timesI (AnyOrder.mul M {K.node.K2} (wbS M K))
noncomputable def zS : Set (BallOf .complex) :=
  AnyOrder.neg (AnyOrder.scale2 M kl (half M) (AnyOrder.timesI (AnyOrder.mul M {K.node.Z0} (wbS M K))))
noncomputable def zkS : Set (BallOf .complex) :=
  AnyOrder.neg (AnyOrder.scale2 M kl (half M) (AnyOrder.timesI (wbS M K)))

noncomputable def jetS (s : Scalar Nt Nx) (a : Fin 7) (b : Fin 4) : Set (BallOf .complex) := {jet M s it ix a b}

noncomputable def jetsS (s : Scalar Nt Nx) (b : Fin 4) : Fin 7 → Set (BallOf .complex) :=
  phased M kl (s0S M K) (s1S M K) (s2S M K) (zS M kl K) (fun a => jetS M it ix s a b)

noncomputable def jetsKS (s : Scalar Nt Nx) (b : Fin 4) : Fin 3 → Set (BallOf .complex) :=
  phasedK M (zkS M kl K) (s0S M K) (fun a => jetS M it ix s a b)

noncomputable def FS (n : Name) (a b : ℕ) : Set (BallOf .complex) :=
  if h : a < 7 ∧ b < 4 then fsumS M ((K.named n).map fun s => jetsS M kl K it ix s ⟨b, h.2⟩ ⟨a, h.1⟩) else zeroS

noncomputable def GS (n : Name) (a b : ℕ) : Set (BallOf .complex) :=
  if h : (4 ≤ a ∧ a < 7) ∧ b < 4 then
    fsumS M ((K.named n).map fun s => jetsKS M kl K it ix s ⟨b, h.2⟩ ⟨a - 4, by omega⟩) else zeroS

noncomputable def ikS : Set (BallOf .complex) := if K.j1 + K.j2 = 0 then zeroS else AnyOrder.timesI (kbS M K)

noncomputable def valuesS : Values :=
  if K.j1 + K.j2 = 0 then values0 M kl {K.node.q} {K.node.x} {K.node.r} (FS M kl K it ix)
  else values1 M kl {K.node.q} {K.node.x} {K.node.ki} (FS M kl K it ix)

/-- The balls of slots 0 to 2. -/
noncomputable def velS (i : Fin 3) : Set (BallOf .complex) := velocity (valuesS M kl K it ix) i

/-- The balls of slots 3 to 5. -/
noncomputable def rcurlS (i : Fin 3) : Set (BallOf .complex) :=
  curl M {K.node.q} {K.node.x} (AnyOrder.inv M {K.node.q}) (ikS M K) (valuesS M kl K it ix) i

/-- The balls of slots 12 to 14. -/
noncomputable def slotS (i : Fin 3) : Set (BallOf .complex) :=
  full M {K.node.q} {K.node.x} (AnyOrder.inv M {K.node.q}) (AnyOrder.inv M {K.node.r}) (ikS M K)
    (valuesS M kl K it ix) (FS M kl K it ix .pres 0 0) (FS M kl K it ix .pres 1 0) (FS M kl K it ix .pres 0 1) i

/-- The balls of the coefficient of `κ` in slots 12 to 14. -/
noncomputable def kslotS (i : Fin 3) : Set (BallOf .complex) :=
  if K.j1 + K.j2 = 0 then timed0 M kl {K.node.q} {K.node.x} {K.node.r} (GS M kl K it ix) i
  else timed1 M kl {K.node.q} {K.node.x} {K.node.ki} (GS M kl K it ix) i

end

/-! ### The written order is in the sets -/

section
variable (M : ArithModel) (kl : Bool)

local macro "mems" : tactic => `(tactic| repeat' (first | assumption | exact rfl | apply AnyOrder.add_mem | apply AnyOrder.mul_mem | apply AnyOrder.neg_mem | apply AnyOrder.timesI_mem | apply AnyOrder.scale2_mem | apply AnyOrder.inv_mem))

private lemma phased_mem {s0 s1 s2 z : BallOf .complex} {S : Fin 7 → BallOf .complex}
    {t0 t1 t2 w : Set (BallOf .complex)} {T : Fin 7 → Set (BallOf .complex)} (h0 : s0 ∈ t0) (h1 : s1 ∈ t1)
    (h2 : s2 ∈ t2) (hz : z ∈ w) (hS : ∀ a, S a ∈ T a) (a : Fin 7) :
    Common.Lengths.phased M kl s0 s1 s2 z S a ∈ phased M kl t0 t1 t2 w T a := by
  have S0 := hS 0; have S1 := hS 1; have S2 := hS 2; have S3 := hS 3; have S4 := hS 4; have S5 := hS 5
  have S6 := hS 6
  have three : Common.Lengths.numBall M 3 ∈ numS M 3 := rfl
  fin_cases a <;> dsimp [Common.Lengths.phased, phased] <;> mems

private lemma phasedK_mem {zk s0 : BallOf .complex} {S : Fin 7 → BallOf .complex} {wk t0 : Set (BallOf .complex)}
    {T : Fin 7 → Set (BallOf .complex)} (hz : zk ∈ wk) (h0 : s0 ∈ t0) (hS : ∀ a, S a ∈ T a) (i : Fin 3) :
    Common.Lengths.phasedK M zk s0 S i ∈ phasedK M wk t0 T i := by
  have S0 := hS 0; have S1 := hS 1
  fin_cases i <;> dsimp [Common.Lengths.phasedK, phasedK] <;> mems

private lemma timesNum_memR {x : ℝ} {a : BallOf .real} {S : Set (BallOf .real)} (h : a ∈ S) :
    BallOf.mul M (k₁ := .real) (k₂ := .real) (Common.Lengths.numBall M x) a ∈ timesNum M x (k := .real) S :=
  Or.inl (AnyOrder.mul_mem (k₁ := .real) (k₂ := .real) rfl h)

private lemma timesNum_memC {x : ℝ} {a : BallOf .complex} {S : Set (BallOf .complex)} (h : a ∈ S) :
    BallOf.mul M (k₁ := .real) (k₂ := .complex) (Common.Lengths.numBall M x) a ∈ timesNum M x (k := .complex) S :=
  Or.inl (AnyOrder.mul_mem (k₁ := .real) (k₂ := .complex) rfl h)

private lemma dq_mem {q x : BallOf .real} {F : ℕ → BallOf .complex} {Q X : Set (BallOf .real)}
    {E : ℕ → Set (BallOf .complex)} (hq : q ∈ Q) (hx : x ∈ X) (hF : ∀ j, F j ∈ E j) (b : ℕ) :
    Common.Lengths.dq M q x F b ∈ dq M Q X E b := by
  match b with
  | 0 => exact AnyOrder.mul_mem hq (hF _)
  | 1 =>
    exact AnyOrder.add_mem (AnyOrder.mul_mem hq (hF _))
      (AnyOrder.neg_mem (AnyOrder.mul_mem (timesNum_memR M hx) (hF _)))
  | j + 2 =>
    exact AnyOrder.add_mem (AnyOrder.add_mem (AnyOrder.mul_mem hq (hF _))
      (AnyOrder.neg_mem (AnyOrder.mul_mem (timesNum_memR M hx) (hF _))))
      (AnyOrder.neg_mem (timesNum_memC M (hF _)))

/-- Each number of the velocity is in its set. -/
private structure VMem (v : Common.Lengths.Values) (V : Values) : Prop where
  U00 : v.U00 ∈ V.U00
  U01 : v.U01 ∈ V.U01
  U02 : v.U02 ∈ V.U02
  U10 : v.U10 ∈ V.U10
  U11 : v.U11 ∈ V.U11
  V00 : v.V00 ∈ V.V00
  V01 : v.V01 ∈ V.V01
  V10 : v.V10 ∈ V.V10
  V11 : v.V11 ∈ V.V11
  V20 : v.V20 ∈ V.V20
  W00 : v.W00 ∈ V.W00
  W01 : v.W01 ∈ V.W01
  W02 : v.W02 ∈ V.W02
  W10 : v.W10 ∈ V.W10
  W20 : v.W20 ∈ V.W20
  t0 : v.t0 ∈ V.t0
  t1 : v.t1 ∈ V.t1
  t2 : v.t2 ∈ V.t2

private lemma azim1_mem {q x ki : BallOf .real} {U V : ℕ → ℕ → BallOf .complex} {Q X I : Set (BallOf .real)}
    {E H : ℕ → ℕ → Set (BallOf .complex)} (hq : q ∈ Q) (hx : x ∈ X) (hk : ki ∈ I) (hU : ∀ a b, U a b ∈ E a b)
    (hV : ∀ a b, V a b ∈ H a b) (a b : ℕ) :
    Common.Lengths.azim1 M kl q x ki U V a b ∈ azim1 M kl Q X I E H a b :=
  AnyOrder.mul_mem (AnyOrder.timesI_mem hk) (AnyOrder.add_mem (AnyOrder.add_mem (hU _ _)
    (AnyOrder.scale2_mem (hU _ _))) (AnyOrder.neg_mem (dq_mem M hq hx (fun j => hV a j) _)))

private lemma values1_mem {q x ki : BallOf .real} {F : Name → ℕ → ℕ → BallOf .complex} {Q X I : Set (BallOf .real)}
    {E : Name → ℕ → ℕ → Set (BallOf .complex)} (hq : q ∈ Q) (hx : x ∈ X) (hk : ki ∈ I)
    (hF : ∀ n a b, F n a b ∈ E n a b) : VMem (Common.Lengths.values1 M kl q x ki F) (values1 M kl Q X I E) := by
  have W := azim1_mem M kl hq hx hk (hF .ur) (hF .utheta)
  exact ⟨hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _, hF _ _ _,
    W _ _, W _ _, W _ _, W _ _, W _ _, hF _ _ _, hF _ _ _, W _ _⟩

private lemma values0_mem {q x r : BallOf .real} {F : Name → ℕ → ℕ → BallOf .complex} {Q X Rr : Set (BallOf .real)}
    {E : Name → ℕ → ℕ → Set (BallOf .complex)} (hq : q ∈ Q) (hx : x ∈ X) (hr : r ∈ Rr)
    (hF : ∀ n a b, F n a b ∈ E n a b) : VMem (Common.Lengths.values0 M kl q x r F) (values0 M kl Q X Rr E) := by
  have d := fun a b => dq_mem M hq hx (fun j => hF .psi a j) b
  constructor <;> dsimp only [Common.Lengths.values0, values0] <;>
    repeat' (first | exact hF _ _ _ | assumption | apply d | apply AnyOrder.add_mem | apply AnyOrder.mul_mem | apply AnyOrder.neg_mem | apply AnyOrder.scale2_mem)

private lemma velocity_mem {v : Common.Lengths.Values} {V : Values} (h : VMem v V) (i : Fin 3) :
    Common.Lengths.velocity v i ∈ velocity V i := by
  fin_cases i
  exacts [h.U00, h.V00, h.W00]

private lemma curl_mem {q x qinv : BallOf .real} {ik : BallOf .complex} {v : Common.Lengths.Values}
    {Q X Qi : Set (BallOf .real)} {J : Set (BallOf .complex)} {V : Values} (hq : q ∈ Q) (hx : x ∈ X)
    (hqi : qinv ∈ Qi) (hik : ik ∈ J) (h : VMem v V) (i : Fin 3) :
    Common.Lengths.curl M q x qinv ik v i ∈ curl M Q X Qi J V i := by
  have d : Common.Lengths.dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1
      ∈ dq M Q X (fun b => if b = 0 then V.W00 else V.W01) 1 :=
    dq_mem M hq hx (fun j => by split_ifs; exacts [h.W00, h.W01]) 1
  have := h.U00; have := h.U01; have := h.V00; have := h.V10; have := h.W00; have := h.W10
  fin_cases i <;> dsimp [Common.Lengths.curl, curl] <;> mems

private lemma curl2_mem {q x qinv : BallOf .real} {ik : BallOf .complex} {v : Common.Lengths.Values}
    {Q X Qi : Set (BallOf .real)} {J : Set (BallOf .complex)} {V : Values} (hq : q ∈ Q) (hx : x ∈ X)
    (hqi : qinv ∈ Qi) (hik : ik ∈ J) (h : VMem v V) (i : Fin 3) :
    Common.Lengths.curl2 M q x qinv ik v i ∈ curl2 M Q X Qi J V i := by
  have d : Common.Lengths.dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2
      ∈ dq M Q X (fun b => if b = 0 then V.W00 else if b = 1 then V.W01 else V.W02) 2 :=
    dq_mem M hq hx (fun j => by split_ifs; exacts [h.W00, h.W01, h.W02]) 2
  have c := curl_mem M hq hx hqi hik h
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  have := h.V01; have := h.U10; have := h.W20; have := h.W10; have := h.V20; have := h.V10; have := h.U11
  have := h.V11; have := h.U02
  have two := timesNum_memR M (x := 2) hx
  fin_cases i <;> dsimp [Common.Lengths.curl2, curl2] <;> mems

private lemma full_mem {q x qinv rinv : BallOf .real} {ik P00 P10 P01 : BallOf .complex} {v : Common.Lengths.Values}
    {Q X Qi Ri : Set (BallOf .real)} {J E00 E10 E01 : Set (BallOf .complex)} {V : Values} (hq : q ∈ Q) (hx : x ∈ X)
    (hqi : qinv ∈ Qi) (hri : rinv ∈ Ri) (hik : ik ∈ J) (h : VMem v V) (p0 : P00 ∈ E00) (p1 : P10 ∈ E10)
    (p2 : P01 ∈ E01) (i : Fin 3) :
    Common.Lengths.full M q x qinv rinv ik v P00 P10 P01 i ∈ full M Q X Qi Ri J V E00 E10 E01 i := by
  have t : ![v.t0, v.t1, v.t2] i ∈ ![V.t0, V.t1, V.t2] i := by
    fin_cases i
    exacts [h.t0, h.t1, h.t2]
  have pr : Common.Lengths.pressure M qinv ik P00 P10 P01 i ∈ pressure M Qi J E00 E10 E01 i := by
    fin_cases i <;> dsimp [Common.Lengths.pressure, pressure] <;> mems
  exact AnyOrder.add_mem (AnyOrder.add_mem t
    (AnyOrder.mul_mem (AnyOrder.mul_mem hri hri) (curl2_mem M hq hx hqi hik h i))) (AnyOrder.mul_mem hri pr)

private lemma timed1_mem {q x ki : BallOf .real} {G : Name → ℕ → ℕ → BallOf .complex} {Q X I : Set (BallOf .real)}
    {E : Name → ℕ → ℕ → Set (BallOf .complex)} (hq : q ∈ Q) (hx : x ∈ X) (hk : ki ∈ I)
    (hG : ∀ n a b, G n a b ∈ E n a b) (i : Fin 3) :
    Common.Lengths.timed1 M kl q x ki G i ∈ timed1 M kl Q X I E i := by
  fin_cases i
  exacts [hG _ _ _, hG _ _ _, azim1_mem M kl hq hx hk (hG .ur) (hG .utheta) _ _]

private lemma timed0_mem {q x r : BallOf .real} {G : Name → ℕ → ℕ → BallOf .complex} {Q X Rr : Set (BallOf .real)}
    {E : Name → ℕ → ℕ → Set (BallOf .complex)} (hq : q ∈ Q) (hx : x ∈ X) (hr : r ∈ Rr)
    (hG : ∀ n a b, G n a b ∈ E n a b) (i : Fin 3) :
    Common.Lengths.timed0 M kl q x r G i ∈ timed0 M kl Q X Rr E i := by
  have d := dq_mem M hq hx (fun j => hG .psi 4 j) 1
  fin_cases i <;> dsimp [Common.Lengths.timed0, timed0] <;>
    repeat' (first | exact hG _ _ _ | assumption | apply AnyOrder.add_mem | apply AnyOrder.mul_mem | apply AnyOrder.neg_mem | apply AnyOrder.scale2_mem)

/-- The balls of `values_of_one_key`, in the written order, are in the sets of `values_of_one_key_any_order`. So the
sets are not empty, and the theorem for them contains the old one. -/
theorem values_in_the_sets {Nt Nx : ℕ} (K : Key Nt Nx) (it : Fin Nt) (ix : Fin Nx) (i : Fin 3) :
    K.vel M kl it ix i ∈ velS M kl K it ix i ∧ K.rcurl M kl it ix i ∈ rcurlS M kl K it ix i ∧
    K.slot M kl it ix i ∈ slotS M kl K it ix i ∧ K.kslot M kl it ix i ∈ kslotS M kl K it ix i := by
  have wb : K.wb M ∈ wbS M K := rfl
  have node : ∀ a : BallOf .real, a ∈ ({a} : Set (BallOf .real)) := fun _ => rfl
  have s0 : K.s0 M ∈ s0S M K := AnyOrder.timesI_mem (AnyOrder.mul_mem (node _) wb)
  have s1 : K.s1 M ∈ s1S M K := AnyOrder.timesI_mem (AnyOrder.mul_mem (node _) wb)
  have s2 : K.s2 M ∈ s2S M K := AnyOrder.timesI_mem (AnyOrder.mul_mem (node _) wb)
  have z : K.z M kl ∈ zS M kl K :=
    AnyOrder.neg_mem (AnyOrder.scale2_mem (AnyOrder.timesI_mem (AnyOrder.mul_mem (node _) wb)))
  have zk : K.zk M kl ∈ zkS M kl K := AnyOrder.neg_mem (AnyOrder.scale2_mem (AnyOrder.timesI_mem wb))
  have terms : ∀ (l : List (Scalar Nt Nx)) (f : Scalar Nt Nx → BallOf .complex)
      (g : Scalar Nt Nx → Set (BallOf .complex)), (∀ s, f s ∈ g s) →
      List.Forall₂ (fun a S => a ∈ S) (l.map f) (l.map g) := by
    intro l f g h
    induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons (h x) ih
  have F : ∀ n a b, K.F M kl it ix n a b ∈ FS M kl K it ix n a b := by
    intro n a b
    unfold Key.F FS
    split_ifs with h
    · exact fsum_mem M (terms _ _ _ fun s => phased_mem M kl s0 s1 s2 z (T := fun a' => jetS M it ix s a' ⟨b, h.2⟩)
        (fun _ => rfl) _)
    · exact rfl
  have G : ∀ n a b, K.G M kl it ix n a b ∈ GS M kl K it ix n a b := by
    intro n a b
    unfold Key.G GS
    split_ifs with h
    · exact fsum_mem M (terms _ _ _ fun s => phasedK_mem M zk s0 (T := fun a' => jetS M it ix s a' ⟨b, h.2⟩)
        (fun _ => rfl) _)
    · exact rfl
  have ik : K.ik M ∈ ikS M K := by
    unfold Key.ik ikS
    split_ifs
    · exact rfl
    · exact AnyOrder.timesI_mem rfl
  have V : VMem (K.values M kl it ix) (valuesS M kl K it ix) := by
    unfold Key.values valuesS
    split_ifs
    · exact values0_mem M kl (node _) (node _) (node _) F
    · exact values1_mem M kl (node _) (node _) (node _) F
  have qi : (ball_inv M K.node.q : BallOf .real) ∈ AnyOrder.inv M {K.node.q} := AnyOrder.inv_mem rfl
  have ri : (ball_inv M K.node.r : BallOf .real) ∈ AnyOrder.inv M {K.node.r} := AnyOrder.inv_mem rfl
  refine ⟨velocity_mem V i, curl_mem M (node _) (node _) qi ik V i,
    full_mem M (node _) (node _) qi ri ik V (F _ _ _) (F _ _ _) (F _ _ _) i, ?_⟩
  unfold Key.kslot kslotS
  split_ifs
  · exact timed0_mem M kl (node _) (node _) (node _) G i
  · exact timed1_mem M kl (node _) (node _) (node _) G i

end

/-! ### The theorem -/

/-- **The values of one key, for the operands in either order.** `velS`, `rcurlS`, `slotS`, `kslotS` are the sets of
the balls that the formulas of `values_of_one_key` can give when every addition and multiplication may take its operands
in either order, and when the sums over the scalars of one name are taken in any order and bracketing. Every ball of
these sets has the size of `values_of_one_key`. The data and the hypotheses are the same. -/
theorem values_of_one_key_any_order (M : ArithModel) (kl : Bool) (C : Cell) (it : Fin C.Nt) (ix : Fin C.Nx)
    (K : Key C.Nt C.Nx) (H : KeyData M C it ix K) :
    K.scalars.length ≤ 682 ∧ ∀ i : Fin 3,
      SBnd (velS M kl K it ix i) (3 * 10 ^ 26 * sig C it K.e) ∧
      SBnd (rcurlS M kl K it ix i) (2 * 10 ^ 34 * sig C it K.e) ∧
      SBnd (slotS M kl K it ix i) (10 ^ 62 * sig C it K.e) ∧
      SBnd (kslotS M kl K it ix i) (10 ^ 29 * sig C it K.e) := by
  have card : K.scalars.length ≤ 682 := by have := H.argument; omega
  refine ⟨card, fun i => ?_⟩
  obtain ⟨b1, ratio, tmem⟩ := C.cell_facts
  obtain ⟨t0, s5, s1, Rpos, Rinv, Rle⟩ := C.t_facts it
  obtain ⟨x0, x1, qpos, qinvle⟩ := C.x_facts ix
  set s := 1 - C.t it with hs
  have s0 : 0 < s := lt_of_lt_of_le (by norm_num) s5
  obtain ⟨σlo, σ1⟩ := sig_range C it H.e
  set σ := sig C it K.e with hσ
  have G : 1 / 10 ^ 30 ≤ σ := le_trans (by norm_num) σlo
  have σ0 : 0 ≤ σ := le_trans (by norm_num) G
  -- the node
  have n := H.node
  have β0 := C.β_lo
  have β1 := C.β_hi
  have den : 0 < C.R it ^ 2 + C.rc ^ 2 := by
    have := C.rc_lo
    have h : (0 : ℝ) < C.rc ^ 2 := pow_pos (by linarith) 2
    have := sq_nonneg (C.R it)
    linarith
  have c0 : 0 ≤ C.cc it := div_nonneg (sq_nonneg _) den.le
  have e0 : 0 ≤ C.ee it := div_nonneg (sq_nonneg _) den.le
  have ce : C.cc it + C.ee it = 1 := by
    unfold Cell.cc Cell.ee; rw [← add_div, div_self den.ne']
  have prod : C.cc it * C.ee it ≤ 1 / 4 := by
    have h := sq_nonneg (C.cc it - C.ee it)
    have : (C.cc it + C.ee it) ^ 2 = 1 := by rw [ce]; norm_num
    linarith [show (C.cc it - C.ee it) ^ 2 = (C.cc it + C.ee it) ^ 2 - 4 * (C.cc it * C.ee it) by ring]
  have c1 : C.cc it ≤ 1 := by linarith
  have e1 : C.ee it ≤ 1 := by linarith
  have x2 : C.x ix ^ 2 ≤ 1 := pow_le_one₀ x0 x1.le
  have hq : SBnd (k := .real) {K.node.q} (105 / 100) :=
    SBnd.single (n.q.size (V := 1) (by rw [abs_of_pos qpos]; have := sq_nonneg (C.x ix); linarith) (by norm_num))
  have hx : SBnd (k := .real) {K.node.x} (105 / 100) :=
    SBnd.single (n.x.size (V := 1) (by rw [abs_of_nonneg x0]; exact x1.le) (by norm_num))
  have hr : SBnd (k := .real) {K.node.r} (105 / s) := by
    refine SBnd.single (n.r.size (V := 100 / s) (by rw [abs_of_pos Rpos]; exact Rle) ?_)
    have h1 : (100 : ℝ) ≤ 100 / s := by rw [le_div_iff₀ s0]; linarith
    have e : (105 : ℝ) / s = 103 / 100 * (100 / s) + 2 * (100 / s) / 100 := by ring
    have e2 : (1 : ℝ) / 10 ^ 190 ≤ 1 := by norm_num
    rw [e]; linarith
  have abs_le' : ∀ y z : ℝ, -z ≤ y → y ≤ z → |y| ≤ z := fun y z h1 h2 => abs_le.2 ⟨h1, h2⟩
  have hK : SBnd (k := .real) {K.node.K} 42 := by
    refine SBnd.single (n.K.size (V := 40) ?_ (by norm_num))
    rw [abs_of_nonneg (mul_nonneg β0.le c0)]
    exact (mul_le_mul β1 c1 c0 (by norm_num)).trans (by norm_num)
  have ce0 := mul_nonneg c0 e0
  have hK1 : SBnd (k := .real) {K.node.K1} 21 := by
    refine SBnd.single (n.K1.size (V := 20) ?_ (by norm_num))
    have e : 2 * C.β * C.cc it * C.ee it = 2 * C.β * (C.cc it * C.ee it) := by ring
    rw [e, abs_of_nonneg (mul_nonneg (by linarith) ce0)]
    exact (mul_le_mul (show 2 * C.β ≤ 80 by linarith) prod ce0 (by norm_num)).trans (by norm_num)
  have hK2 : SBnd (k := .real) {K.node.K2} 42 := by
    refine SBnd.single (n.K2.size (V := 40) ?_ (by norm_num))
    have e : 4 * C.β * (C.ee it - C.cc it) * C.cc it * C.ee it =
        (4 * C.β) * ((C.ee it - C.cc it) * (C.cc it * C.ee it)) := by ring
    rw [e, abs_mul, abs_mul (C.ee it - C.cc it), abs_of_nonneg (show 0 ≤ 4 * C.β by linarith), abs_of_nonneg ce0]
    have d : |C.ee it - C.cc it| ≤ 1 := abs_le' _ _ (by linarith) (by linarith)
    have h := mul_le_mul d prod ce0 (by norm_num : (0 : ℝ) ≤ 1)
    exact (mul_le_mul (show 4 * C.β ≤ 160 by linarith) h (mul_nonneg (abs_nonneg _) ce0) (by norm_num)).trans
      (by norm_num)
  have hZ0 : SBnd (k := .real) {K.node.Z0} 42 := by
    refine SBnd.single (n.Z0.size (V := 40) ?_ (by norm_num))
    rw [abs_of_nonneg (mul_nonneg β0.le e0)]
    exact (mul_le_mul β1 e1 e0 (by norm_num)).trans (by norm_num)
  have j1 : |(K.j1 : ℝ)| ≤ 100 := by exact_mod_cast H.j1
  have j2 : |(K.j2 : ℝ)| ≤ 100 := by exact_mod_cast H.j2
  have mlo : (3 : ℝ) ≤ K.mm := by exact_mod_cast H.m_lo
  have mhi : (K.mm : ℝ) ≤ 20 := by exact_mod_cast H.m_hi
  have hwb : SBnd (wbS M K) 203 := by
    refine numb M (X := 200) ?_ (by norm_num) (by norm_num)
    exact (abs_sub _ _).trans (by linarith)
  have sumj : |(K.j1 : ℝ) + K.j2| ≤ 200 := (abs_add_le _ _).trans (by linarith)
  have hkb : SBnd (kbS M K) 4050 := by
    refine numb M (X := 4000) ?_ (by norm_num) (by norm_num)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K.mm by linarith)]
    exact (mul_le_mul mhi sumj (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hqi : SBnd (k := .real) (AnyOrder.inv M {K.node.q}) (10 ^ 9) := by
    have enc : Encloses K.node.q (1 - C.x ix ^ 2) :=
      Encloses.of_finite n.q.1 n.q.2.1 n.q.2.2.1 n.q.2.2.2.2.2.1 n.q.2.2.2.2.2.2
    refine SBnd.mono (k := .real) (inv_sizeS M enc n.qinv) ?_
    rw [abs_of_pos qpos, div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left qinvle (by norm_num)).trans (by norm_num)
  have hri : SBnd (k := .real) (AnyOrder.inv M {K.node.r}) (3 * 10 ^ 7) := by
    have enc : Encloses K.node.r (C.R it) :=
      Encloses.of_finite n.r.1 n.r.2.1 n.r.2.2.1 n.r.2.2.2.2.2.1 n.r.2.2.2.2.2.2
    refine SBnd.mono (k := .real) (inv_sizeS M enc n.rinv) ?_
    rw [abs_of_pos Rpos, div_eq_mul_one_div]
    have h : 1 / C.R it ≤ 84 * 10 ^ 5 := Rinv.trans (mul_le_of_le_one_right (by norm_num) s1)
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)
  -- the phase
  have sn : ∀ (a : Set (BallOf .real)) (A : ℝ), SBnd a A → 0 ≤ A → A ≤ 42 →
      SBnd (AnyOrder.timesI (AnyOrder.mul M a (wbS M K))) (10 ^ 4) := by
    intro a A ha A0 AT
    refine bnd_timesI (nmul M ha hwb A0 (by norm_num) (AT.trans (by norm_num)) (by norm_num) ?_)
    have e : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  have hs0 : SBnd (s0S M K) (10 ^ 4) := sn _ _ hK (by norm_num) le_rfl
  have hs1 : SBnd (s1S M K) (10 ^ 4) := sn _ _ hK1 (by norm_num) (by norm_num)
  have hs2 : SBnd (s2S M K) (10 ^ 4) := sn _ _ hK2 (by norm_num) le_rfl
  have hz : SBnd (zS M kl K) (10 ^ 4) := by
    refine bnd_neg (nhalf M kl (sn _ _ hZ0 (by norm_num) le_rfl) (by norm_num) (by norm_num) ?_)
    have e : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  have hzk : SBnd (zkS M kl K) 105 := by
    refine bnd_neg (nhalf M kl (bnd_timesI hwb) (by norm_num) (by norm_num) ?_)
    have e : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  -- the jets
  have τ : ∀ sc ∈ K.scalars, ∀ d : ℕ, d ≤ 1 → (d = 1 → sc.name = .omega) →
      (1 + K.e ≤ sc.e1 ∧ (sc.name = .omega → 2 + K.e ≤ sc.e1)) → (1 - C.t it) ^ sc.e1 ≤ σ * s ^ d := by
    intro sc hsc d d1 hd h
    have le : 1 + K.e + d ≤ sc.e1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 d1 with rfl | rfl
      · have := h.1; omega
      · have := h.2 (hd rfl); omega
    rw [← hs]
    refine (pow_le_pow_of_le_one s0.le s1 le).trans (le_of_eq ?_)
    rw [hσ, sig, ← hs, pow_add]
  have range : ∀ d : ℕ, d ≤ 1 → 1 / 10 ^ 30 ≤ σ * s ^ d ∧ σ * s ^ d ≤ 1 := by
    intro d d1
    have h1 : 1 / 10 ^ 5 ≤ s ^ d := by
      refine le_trans ?_ (pow_le_pow_of_le_one s0.le s1 d1)
      rw [pow_one]; exact s5
    refine ⟨?_, mul_le_one₀ σ1 (pow_nonneg s0.le _) (pow_le_one₀ s0.le s1)⟩
    have := mul_le_mul σlo h1 (by norm_num) σ0
    exact le_trans (by norm_num) this
  have jets : ∀ sc ∈ K.scalars, ∀ d : ℕ, d ≤ 1 → (d = 1 → sc.name = .omega) → ∀ (b : Fin 4) (a : Fin 7),
      SBnd (jetS M it ix sc a b) (31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) * (σ * s ^ d)) := by
    intro sc hsc d d1 hd b a
    have h := H.scalars sc hsc
    have big : 1 / 10 ^ 100 ≤ 31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) * (σ * s ^ d) := by
      have h1 : (1 : ℝ) ≤ 1250000 ^ rowOrder a := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ 25000000 ^ (b : ℕ) := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ 31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2
      have h4 := (range d d1).1
      exact (le_trans (by norm_num) h4).trans (le_mul_of_one_le_left (le_trans (by norm_num) h4) h3)
    rcases h.low with zero | low
    · have j := jet_size_zero M sc it ix a b h.nt0 h.nx0 h.ttable h.xtable b1 ratio h.high tmem t0 s5 zero
      exact SBnd.single (Common.Lengths.Bnd.mono (k := .complex) j big)
    have j := jet_size M sc it ix a b h.nt0 h.nx0 h.ttable h.xtable b1 ratio h.high tmem t0 s5 h.coeff
    exact SBnd.single (Common.Lengths.Bnd.mono (k := .complex) j (mul_le_mul_of_nonneg_left (τ sc hsc d d1 hd low) (by positivity)))
  have Bb : ∀ b : Fin 4, 1 ≤ (25000000 : ℝ) ^ (b : ℕ) ∧ (25000000 : ℝ) ^ (b : ℕ) ≤ 10 ^ 23 := by
    intro b
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    refine (pow_le_pow_right₀ (by norm_num) (show (b : ℕ) ≤ 3 by omega)).trans (by norm_num)
  have Fa1 : ∀ a, 1 ≤ Fa a / 683 ∧ Fa a / 683 ≤ 10 ^ 34 := by
    intro a
    unfold Fa
    split <;> norm_num
  have len : ∀ nm, (K.named nm).length ≤ 682 := fun nm => le_trans (List.length_filter_le _ _) card
  have mem : ∀ nm, ∀ sc ∈ K.named nm, sc ∈ K.scalars ∧ sc.name = nm := by
    intro nm sc h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    exact ⟨h1, of_decide_eq_true h2⟩
  have F : ∀ (nm : Name) (d : ℕ), d ≤ 1 → (d = 1 → nm = .omega) → ∀ a < 7, ∀ b < 4,
      SBnd (FS M kl K it ix nm a b) (fb a b * (σ * s ^ d)) := by
    intro nm d d1 hd a ha b hb
    obtain ⟨g1, g2⟩ := range d d1
    have B := Bb ⟨b, hb⟩
    have fa := Fa1 a
    rw [FS, dif_pos ⟨ha, hb⟩]
    refine fsum_size M g1 g2 (c := Fa a / 683 * 25000000 ^ b) (fun y hy => ?_) (by rw [List.length_map]; exact len nm)
      (one_le_mul_of_one_le_of_one_le fa.1 B.1) ?_ (le_of_eq (by unfold fb; ring))
    · obtain ⟨sc, hsc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨m1, m2⟩ := mem nm sc hsc
      exact phased_size M kl g1 g2 hs0 hs1 hs2 hz B.1 B.2
        (fun a' => jets sc m1 d d1 (fun h => m2.trans (hd h)) ⟨b, hb⟩ a') ⟨a, ha⟩
    · exact (mul_le_mul fa.2 B.2 (le_trans zero_le_one B.1) (by norm_num)).trans (by norm_num)
  have Fσ : ∀ (nm : Name), ∀ a < 7, ∀ b < 4, SBnd (FS M kl K it ix nm a b) (fb a b * σ) := by
    intro nm a ha b hb
    have h := F nm 0 (by norm_num) (by norm_num) a ha b hb
    rwa [pow_zero, mul_one] at h
  have Fω : ∀ a < 7, ∀ b < 4, SBnd (FS M kl K it ix .omega a b) (fb a b * (σ * s)) := by
    intro a ha b hb
    have h := F .omega 1 le_rfl (fun _ => rfl) a ha b hb
    rwa [pow_one] at h
  have P00 : SBnd (FS M kl K it ix .pres 0 0) (22 * 10 ^ 17 * σ) :=
    (Fσ .pres 0 (by norm_num) 0 (by norm_num)).up (by simp only [fb, Fa]; norm_num) σ0
  have P10 : SBnd (FS M kl K it ix .pres 1 0) (3 * 10 ^ 24 * σ) :=
    (Fσ .pres 1 (by norm_num) 0 (by norm_num)).up (by simp only [fb, Fa]; norm_num) σ0
  have P01 : SBnd (FS M kl K it ix .pres 0 1) (56 * 10 ^ 24 * σ) :=
    (Fσ .pres 0 (by norm_num) 1 (by norm_num)).up (by simp only [fb, Fa]; norm_num) σ0
  -- the velocity and the slots
  have main : SBnd (velS M kl K it ix i) (3 * 10 ^ 26 * σ) ∧ SBnd (rcurlS M kl K it ix i) (2 * 10 ^ 34 * σ) ∧
      SBnd (slotS M kl K it ix i) (10 ^ 62 * σ) := by
    unfold velS rcurlS slotS ikS valuesS
    by_cases k : K.j1 + K.j2 = 0
    · rw [if_pos k, if_pos k]
      have V := values0_size M kl G σ1 s5 s1 hq hx hr (Fσ .psi) (Fσ .swirl) Fω
      exact slots_size M G σ1 hq hx hqi hri (N := 0) zeroS_size le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) V P00 P10 P01 i
    · rw [if_neg k, if_neg k]
      have hk : SBnd (k := .real) {K.node.ki} 2 := by
        refine SBnd.single ((n.ki k).size (V := 1) ?_ (by norm_num))
        have k' : (1 : ℝ) ≤ |(K.j1 : ℝ) + K.j2| := by
          have : (1 : ℤ) ≤ |K.j1 + K.j2| := Int.one_le_abs k
          exact_mod_cast this
        have h : (1 : ℝ) ≤ |(K.mm : ℝ) * ((K.j1 : ℝ) + K.j2)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K.mm by linarith)]
          exact one_le_mul_of_one_le_of_one_le (by linarith) k'
        rw [abs_div, abs_one, div_le_one (lt_of_lt_of_le one_pos h)]
        exact h
      have V := values1_size M kl G σ1 hq hx hk (Fσ .ur) (Fσ .utheta)
      exact slots_size M G σ1 hq hx hqi hri (N := 4050) (bnd_timesI hkb) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V P00 P10 P01 i
  refine ⟨main.1, main.2.1, main.2.2, ?_⟩
  -- the coefficient of `κ`
  have Gk : ∀ (nm : Name) (d : ℕ), d ≤ 1 → (d = 1 → nm = .omega) → ∀ a, 4 ≤ a → a < 7 → ∀ b < 4,
      SBnd (GS M kl K it ix nm a b) (gb a b * (σ * s ^ d)) := by
    intro nm d d1 hd a a4 ha b hb
    obtain ⟨g1, g2⟩ := range d d1
    have B := Bb ⟨b, hb⟩
    rw [GS, dif_pos ⟨⟨a4, ha⟩, hb⟩]
    set i3 : Fin 3 := ⟨a - 4, by omega⟩ with hi3
    have e : ((if i3 = 1 then 45 * 10 ^ 22 else 33 * 10 ^ 16 : ℝ)) * 683 ≤
        (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19) := by
      have : (i3 = 1) ↔ a = 5 := by
        rw [hi3, Fin.ext_iff]; simp only [Fin.val_one]; omega
      by_cases h : a = 5
      · rw [if_pos (this.2 h), if_pos h]; norm_num
      · rw [if_neg (mt this.1 h), if_neg h]; norm_num
    set c : ℝ := if i3 = 1 then 45 * 10 ^ 22 else 33 * 10 ^ 16 with hc
    have c1 : 1 ≤ c ∧ c ≤ 10 ^ 30 := by rw [hc]; split <;> norm_num
    refine fsum_size M g1 g2 (c := c * 25000000 ^ b) (fun y hy => ?_) (by rw [List.length_map]; exact len nm)
      (one_le_mul_of_one_le_of_one_le c1.1 B.1) ?_ ?_
    · obtain ⟨sc, hsc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨m1, m2⟩ := mem nm sc hsc
      exact phasedK_size M g1 g2 hs0 hzk B.1 B.2
        (fun a' => jets sc m1 d d1 (fun h => m2.trans (hd h)) ⟨b, hb⟩ a') i3
    · exact (mul_le_mul c1.2 B.2 (le_trans zero_le_one B.1) (by norm_num)).trans (by norm_num)
    · unfold gb
      rw [show 683 * (c * 25000000 ^ b) = c * 683 * 25000000 ^ b by ring]
      exact mul_le_mul_of_nonneg_right e (by positivity)
  have Gσ : ∀ (nm : Name) a, 4 ≤ a → a < 7 → ∀ b < 4, SBnd (GS M kl K it ix nm a b) (gb a b * σ) := by
    intro nm a a4 ha b hb
    have h := Gk nm 0 (by norm_num) (by norm_num) a a4 ha b hb
    rwa [pow_zero, mul_one] at h
  have gv : ∀ (nm : Name) a b (c : ℝ), 4 ≤ a → a < 7 → b < 4 → gb a b ≤ c → SBnd (GS M kl K it ix nm a b) (c * σ) :=
    fun nm a b c a4 ha hb h => (Gσ nm a a4 ha b hb).up h σ0
  have gb1 : ∀ a b, 1 ≤ gb a b ∧ (b ≤ 1 → gb a b ≤ 10 ^ 34) := by
    intro a b
    have h : (1 : ℝ) ≤ (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19) ∧
        (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19 : ℝ) ≤ 31 * 10 ^ 25 := by split <;> norm_num
    refine ⟨one_le_mul_of_one_le_of_one_le h.1 (one_le_pow₀ (by norm_num)), fun hb => ?_⟩
    exact (mul_le_mul h.2 (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)).trans (by norm_num)
  have dqG : ∀ nm, SBnd (dq M {K.node.q} {K.node.x} (GS M kl K it ix nm 4) 1) (12 * 10 ^ 27 * σ) := by
    intro nm
    refine dq_size M (c := gb 4) (by norm_num) G σ1 hq hx
      (fun j hj => Gσ nm 4 le_rfl (by norm_num) j (by omega)) (fun j _ => (gb1 _ _).1)
      (fun j hj => ((gb1 4 j).2 hj).trans (by norm_num)) ?_ (by norm_num)
    simp only [gb]; norm_num
  unfold kslotS
  by_cases k : K.j1 + K.j2 = 0
  · rw [if_pos k]
    have G40 : SBnd (AnyOrder.mul M {K.node.r} (GS M kl K it ix .omega 6 0)) (3 * 10 ^ 22 * σ) := by
      have h := Gk .omega 1 le_rfl (fun _ => rfl) 6 (by norm_num) (by norm_num) 0 (by norm_num)
      rw [pow_one] at h
      have e : gb 6 0 = 23 * 10 ^ 19 := by simp only [gb]; norm_num
      rw [e] at h
      exact rmul M G σ1 s5 s1 hr h (by norm_num) (by norm_num) (by norm_num)
    fin_cases i
    · exact SBnd.up (bnd_neg (dqG .psi)) (by norm_num) σ0
    · have t := vtwo M kl G σ1 (gv .psi 4 0 (23 * 10 ^ 19) le_rfl (by norm_num) (by norm_num)
        (by simp only [gb]; norm_num)) (by norm_num) (by norm_num) (c₃ := 47 * 10 ^ 19) (by norm_num)
      have a := vadd M G σ1 (gv .psi 5 0 (31 * 10 ^ 25) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [gb]; norm_num)) t (by norm_num) (by norm_num) (c₃ := 32 * 10 ^ 25) (by norm_num) (by norm_num)
      exact SBnd.up (bnd_neg a) (by norm_num) σ0
    · have a := vadd M G σ1 G40 (gv .swirl 4 0 (23 * 10 ^ 19) le_rfl (by norm_num) (by norm_num)
        (by simp only [gb]; norm_num)) (by norm_num) (by norm_num) (c₃ := 4 * 10 ^ 22) (by norm_num) (by norm_num)
      exact SBnd.up a (by norm_num) σ0
  · rw [if_neg k]
    have hk : SBnd (k := .real) {K.node.ki} 2 := by
      refine SBnd.single ((n.ki k).size (V := 1) ?_ (by norm_num))
      have k' : (1 : ℝ) ≤ |(K.j1 : ℝ) + K.j2| := by
        have : (1 : ℤ) ≤ |K.j1 + K.j2| := Int.one_le_abs k
        exact_mod_cast this
      have h : (1 : ℝ) ≤ |(K.mm : ℝ) * ((K.j1 : ℝ) + K.j2)| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K.mm by linarith)]
        exact one_le_mul_of_one_le_of_one_le (by linarith) k'
      rw [abs_div, abs_one, div_le_one (lt_of_lt_of_le one_pos h)]
      exact h
    fin_cases i
    · exact gv .ur 4 0 _ le_rfl (by norm_num) (by norm_num) (by simp only [gb]; norm_num)
    · exact gv .utheta 4 0 _ le_rfl (by norm_num) (by norm_num) (by simp only [gb]; norm_num)
    · refine azim1_size M kl (by norm_num : 0 ≤ 2) (cv := gb 4) (c0 := gb 4 0) (c1 := gb 5 0) G σ1 hq hx hk
        (Gσ .ur 5 (by norm_num) (by norm_num) 0 (by norm_num)) (Gσ .ur 4 le_rfl (by norm_num) 0 (by norm_num))
        (fun j hj => Gσ .utheta 4 le_rfl (by norm_num) j (by omega)) (gb1 _ _).1 (gb1 _ _).1
        (fun j _ => (gb1 _ _).1) (((gb1 4 0).2 (by norm_num)).trans (by norm_num))
        (((gb1 5 0).2 (by norm_num)).trans (by norm_num))
        (fun j hj => ((gb1 4 j).2 hj).trans (by norm_num)) ?_ (by norm_num)
      simp only [gb]; norm_num

end Common.Lengths.Order
