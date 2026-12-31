import Audit.Common.Assumptions
import Audit.arith.kernels.balls

/-!
# `orbit/defect_program.py`: `evaluate_batch`

Page: `defect_program.md`. The step of lines 389-393 and 404: ball products with the tables in x, then in t, give the jets
at the nodes; the compiled kernel gives the slot values.

What is taken from other files, as named hypotheses:
* `BandContract`: conclusions 1 and 4 of `band_apply` (`arith/balls.md`, `arith/balls.py:767-790`), for one real table.
* `KernelContract`: conclusions 1 and 2 of `FusedKernel.run` (`arith/balls.md`, `arith/balls.py:634-674`) for the kernel
  of `slot_program`.
No Lean file defines these two functions as a whole yet.

What Lean has for them: `band_kernel.contract` gives the enclosure of `band_apply` for the kernel, but not the floor
`2^-1000` of the radii (conclusion 4 of `band_apply` is proved on the page only). That `FusedKernel.run` of `slot_program`
keeps `KernelContract` is not proved in Lean.

The two hypotheses ask that the inputs enclose, and no more. For a finite radius this contains that the low words are
small. For a radius that is not finite nothing is known about the low words: `band_apply` concludes nothing about them
there (its conclusion 2), and `band_kernel.contract` in Lean does not either.

Outside Lean: step 1 of the page (lines 375-387, each coefficient is copied to its place in `coef`; no rounding), the
planning call (conclusion 1 of the page), the balls of the other symbols (hypothesis `symbols`), and that the slot formulas
are the right formulas (exact, `slot_program`). Also outside: the page concludes that the call changes only stores and does
not write the fault word; nothing here says that.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace orbit.defect_program

/-- The floor of a radius: at least `2^-1000`, or not finite. -/
def Floored (r : Float64Val) : Prop := r.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ r.val

/-- A stored complex number as a ball without low words and radius. -/
def ballOf (z : ComplexF) : ComplexBall := ⟨z.1, float64Zero, z.2, float64Zero, float64Zero⟩

/-- How a kernel builds a radius from the radii of its jets (conclusion 2 of `FusedKernel.run`, and the slot formulas,
in which every term has a jet as a factor): a jet itself (also after a sign, a factor `i` or the change to a complex
number); a sum, which has at least the radius of a summand; a product or a scaling, which adds `2^-1000`. -/
inductive FromJets {J : Type} (jets : J → Float64Val) : Float64Val → Prop
  | jet (n : J) : FromJets jets (jets n)
  | sum {r out : Float64Val} : FromJets jets r → (out.IsFin → r.IsFin ∧ r.val ≤ out.val) → FromJets jets out
  | product {out : Float64Val} : Floored out → FromJets jets out

/-- `band_apply` with one real table. `T p q` are the exact entries. -/
structure BandContract {G N : ℕ} {κ : Type}
    (band : (Fin G → κ → ComplexBall) → Prog (Fin N → κ → ComplexBall)) (T : Fin N → Fin G → ℝ) : Prop where
  run : ∀ (X : Fin G → κ → ComplexBall) (Y : Fin G → κ → ℂ), (∀ q k, EnclosesC (X q k) (Y q k)) →
    ∀ out, out ∈ band X → ∀ p k, EnclosesC (out p k) (∑ q, (T p q : ℂ) * Y q k) ∧ Floored (out p k).rad

/-- The compiled kernel for one place. `J` are the names of the jets, `S` of the other symbols, `O` of the expressions.
`f e` is the exact value of the expression `e`. -/
structure KernelContract {J S O : Type} (kernel : (J → ComplexBall) → (S → RealBall) → Prog (O → ComplexBall))
    (f : O → (J → ℂ) → (S → ℝ) → ℂ) : Prop where
  run : ∀ jb sb (jv : J → ℂ) (sv : S → ℝ), (∀ n, EnclosesC (jb n) (jv n)) → (∀ s, Encloses (sb s) (sv s)) →
    ∀ out, out ∈ kernel jb sb → ∀ e,
      EnclosesC (out e) (f e jv sv) ∧ FromJets (fun n => (jb n).rad) (out e).rad
  exists_result : ∀ jb sb, ∃ out, out ∈ kernel jb sb

/-- `evaluate_batch`, lines 388-393 and 404. `β` counts the pairs (signature, order `b` in x), `α b` the rows `a` in t
for it. `coef b` is the matrix of step 1: row `l` of the table in x, column (row `i` of the table in t, column `c` for a
field and a key). Nodes: `ν` in t, `j` in x. -/
noncomputable def evaluate_batch {β S O : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
    (band_x : ∀ b, (Fin (G b) → Fin (F b) × Fin C → ComplexBall) → Prog (Fin Nx → Fin (F b) × Fin C → ComplexBall))
    (band_t : ∀ b, α b → (Fin (F b) → Fin Nx × Fin C → ComplexBall) → Prog (Fin Nt → Fin Nx × Fin C → ComplexBall))
    (kernel : ((Σ b, α b) → ComplexBall) → (S → RealBall) → Prog (O → ComplexBall))
    (coef : ∀ b, Fin (G b) → Fin (F b) × Fin C → ComplexF) (sym : Fin Nt → Fin Nx → Fin C → S → RealBall) :
    Prog (Fin Nt → Fin Nx → Fin C → O → ComplexBall) := do
  let in_x ← Prog.each fun b => band_x b (fun l ic => ballOf (coef b l ic))
  let jets ← Prog.each fun n : Σ b, α b => band_t n.1 n.2 (fun i jc => in_x n.1 jc.1 (i, jc.2))
  Prog.each fun ν => Prog.each fun j => Prog.each fun c => kernel (fun n => jets n ν (j, c)) (sym ν j c)

/-- The exact jet `J_{a,b}` at the node `(ν, j)`: `Σ_{i,l} c_{il} T_a(t_ν, i) X_b(x_j, l)`. -/
noncomputable def exact_jet {β : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
    (Xs : ∀ b, Fin Nx → Fin (G b) → ℝ) (Ts : ∀ b, α b → Fin Nt → Fin (F b) → ℝ)
    (coef : ∀ b, Fin (G b) → Fin (F b) × Fin C → ComplexF) (ν : Fin Nt) (j : Fin Nx) (c : Fin C)
    (n : Σ b, α b) : ℂ :=
  ∑ i, (Ts n.1 n.2 ν i : ℂ) * ∑ l, (Xs n.1 j l : ℂ) * (coef n.1 l (i, c)).val

/-- The statement: conclusions 2 and 3 of the page. `x_tables`, `t_tables`: `band_apply` with the tables of the exact
nodes (`CellGrid.table`, `basis_table_on_cell`). `finite`: conclusion 2 of `_Family.close` (the coefficients are
finite). `symbols`: `node_ball` and `number_keys` enclose the numbers `sv` of the node (for each `κ` of the ball). -/
def evaluate_batch.Contract : Prop :=
  ∀ (β S O : Type) (α : β → Type) (G F : β → ℕ) (Nt Nx C : ℕ)
    (band_x : ∀ b, (Fin (G b) → Fin (F b) × Fin C → ComplexBall) → Prog (Fin Nx → Fin (F b) × Fin C → ComplexBall))
    (band_t : ∀ b, α b → (Fin (F b) → Fin Nx × Fin C → ComplexBall) → Prog (Fin Nt → Fin Nx × Fin C → ComplexBall))
    (kernel : ((Σ b, α b) → ComplexBall) → (S → RealBall) → Prog (O → ComplexBall))
    (coef : ∀ b, Fin (G b) → Fin (F b) × Fin C → ComplexF) (sym : Fin Nt → Fin Nx → Fin C → S → RealBall)
    (Xs : ∀ b, Fin Nx → Fin (G b) → ℝ) (Ts : ∀ b, α b → Fin Nt → Fin (F b) → ℝ)
    (f : O → ((Σ b, α b) → ℂ) → (S → ℝ) → ℂ) (sv : Fin Nt → Fin Nx → Fin C → S → ℝ),
    (x_tables : ∀ b, BandContract (band_x b) (Xs b)) →
    (t_tables : ∀ b a, BandContract (band_t b a) (Ts b a)) →
    KernelContract kernel f →
    (finite : ∀ b l ic, (coef b l ic).IsFin) →
    (symbols : ∀ ν j c s, Encloses (sym ν j c s) (sv ν j c s)) →
    ∀ out, out ∈ evaluate_batch band_x band_t kernel coef sym → ∀ ν j c e,
      EnclosesC (out ν j c e) (f e (exact_jet Xs Ts coef ν j c) (sv ν j c)) ∧ Floored (out ν j c e).rad

/-! ## Proof -/

/-- A stored finite number as a ball encloses its value. -/
lemma ballOf_encloses {z : ComplexF} (hz : z.IsFin) : EnclosesC (ballOf z) z.val := by
  have n : ∀ h : Float64Val, h.IsFin → arith.kernels.balls.Normal h float64Zero := fun h hh =>
    ⟨fun _ => ⟨trivial, by simpa [float64Zero, Float64Val.val] using mul_nonneg u_nonneg (abs_nonneg h.val)⟩,
      fun _ => hh⟩
  refine arith.kernels.balls.enclosesC_of_parts (a := ballOf z) (z := z.val) (δ := 0) (e₁ := 0) (e₂ := 0)
    (show float64Zero.IsFin from trivial) (n _ hz.1) (n _ hz.2) (fun _ => ?_) (fun _ => ?_) le_rfl le_rfl ?_
  · simp [ballOf, ComplexF.val, float64Zero, Float64Val.val]
  · simp [ballOf, ComplexF.val, float64Zero, Float64Val.val]
  · simp [ballOf, float64Zero, Float64Val.val]

/-- A radius built from floored jets is floored. -/
lemma FromJets.floored {J : Type} {jets : J → Float64Val} (h : ∀ n, Floored (jets n)) {r : Float64Val}
    (hr : FromJets jets r) : Floored r := by
  induction hr with
  | jet n => exact h n
  | sum _ le ih => exact fun fin => (ih (le fin).1).trans (le fin).2
  | product f => exact f

theorem evaluate_batch.contract : evaluate_batch.Contract := by
  intro β S O α G F Nt Nx C band_x band_t kernel coef sym Xs Ts f sv x_tables t_tables hk finite symbols
    out result ν j c e
  unfold evaluate_batch at result
  obtain ⟨in_x, hx, result⟩ := Prog.mem_bind.1 result
  obtain ⟨jets, ht, result⟩ := Prog.mem_bind.1 result
  have hx' : ∀ b, in_x b ∈ band_x b (fun l ic => ballOf (coef b l ic)) := Prog.mem_each.1 hx
  have ht' : ∀ n : Σ b, α b, jets n ∈ band_t n.1 n.2 (fun i jc => in_x n.1 jc.1 (i, jc.2)) := Prog.mem_each.1 ht
  have hker : out ν j c ∈ kernel (fun n => jets n ν (j, c)) (sym ν j c) :=
    Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 result ν) j) c
  -- the table in x
  have first : ∀ b j' ic, EnclosesC (in_x b j' ic) (∑ l, (Xs b j' l : ℂ) * (coef b l ic).val) := by
    intro b j' ic
    exact ((x_tables b).run _ (fun l ic => (coef b l ic).val) (fun l ic => ballOf_encloses (finite b l ic))
      _ (hx' b) j' ic).1
  -- the table in t
  have jet : ∀ n : Σ b, α b, EnclosesC (jets n ν (j, c)) (exact_jet Xs Ts coef ν j c n) ∧
      Floored (jets n ν (j, c)).rad := by
    intro n
    exact (t_tables n.1 n.2).run _ (fun i jc => ∑ l, (Xs n.1 jc.1 l : ℂ) * (coef n.1 l (i, jc.2)).val)
      (fun i jc => first n.1 jc.1 (i, jc.2)) _ (ht' n) ν (j, c)
  -- the kernel
  have kern := hk.run _ _ (exact_jet Xs Ts coef ν j c) (sv ν j c) (fun n => (jet n).1) (symbols ν j c) _ hker e
  exact ⟨kern.1, kern.2.floored fun n => (jet n).2⟩

/-- A result exists, if each call of `band_apply` and of the kernel returns. That a call of `band_apply` returns is
an assumption of this lemma only: the real call stops if a test of a size fails (lines 772-773 of `arith/balls.py`). -/
theorem evaluate_batch.exists_result {β S O : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
    {band_x : ∀ b, (Fin (G b) → Fin (F b) × Fin C → ComplexBall) → Prog (Fin Nx → Fin (F b) × Fin C → ComplexBall)}
    {band_t : ∀ b, α b → (Fin (F b) → Fin Nx × Fin C → ComplexBall) → Prog (Fin Nt → Fin Nx × Fin C → ComplexBall)}
    {kernel : ((Σ b, α b) → ComplexBall) → (S → RealBall) → Prog (O → ComplexBall)}
    {f : O → ((Σ b, α b) → ℂ) → (S → ℝ) → ℂ}
    (x_returns : ∀ b X, ∃ out, out ∈ band_x b X) (t_returns : ∀ b a X, ∃ out, out ∈ band_t b a X)
    (hk : KernelContract kernel f) (coef : ∀ b, Fin (G b) → Fin (F b) × Fin C → ComplexF)
    (sym : Fin Nt → Fin Nx → Fin C → S → RealBall) :
    ∃ out, out ∈ evaluate_batch band_x band_t kernel coef sym := by
  unfold evaluate_batch
  refine Prog.exists_bind (Prog.exists_each fun b => x_returns b _) fun in_x _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun n => t_returns n.1 n.2 _) fun jets _ => ?_
  exact Prog.exists_each fun ν => Prog.exists_each fun j => Prog.exists_each fun c => hk.exists_result _ _

/-- A ball that claims nothing: words 0, radius `+∞`. -/
private noncomputable def silent : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩

private lemma silent_encloses (z : ℂ) : EnclosesC silent z :=
  .of_not_isFin _ ⟨by simp [silent], fun h => h.elim⟩ (fun h => h)

/-- The hypothesis on `band_apply` can hold: a function that answers every call with radius `+∞` keeps it. -/
private lemma band_possible {G N : ℕ} {κ : Type} (T : Fin N → Fin G → ℝ) :
    BandContract (κ := κ) (fun _ => Prog.any fun r => r = fun _ _ => silent) T := by
  refine ⟨fun X Y _ out h p k => ?_⟩
  rw [Prog.mem_any.1 h]
  exact ⟨silent_encloses _, fun h => h.elim⟩

private lemma kernel_possible {J S O : Type} (f : O → (J → ℂ) → (S → ℝ) → ℂ) :
    KernelContract (fun _ _ => Prog.any fun r => r = fun _ => silent) f := by
  refine ⟨fun jb sb jv sv _ _ out h e => ?_, fun _ _ => ⟨_, rfl⟩⟩
  rw [Prog.mem_any.1 h]
  exact ⟨silent_encloses _, .product fun h => h.elim⟩

/-- The hypotheses of `evaluate_batch.contract` and of `evaluate_batch.exists_result` can hold together, for all tables
and formulas. -/
example {β S O : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
    (Xs : ∀ b, Fin Nx → Fin (G b) → ℝ) (Ts : ∀ b, α b → Fin Nt → Fin (F b) → ℝ)
    (f : O → ((Σ b, α b) → ℂ) → (S → ℝ) → ℂ) :
    ∃ (band_x : ∀ b, (Fin (G b) → Fin (F b) × Fin C → ComplexBall) → Prog (Fin Nx → Fin (F b) × Fin C → ComplexBall))
      (band_t : ∀ b, α b → (Fin (F b) → Fin Nx × Fin C → ComplexBall) → Prog (Fin Nt → Fin Nx × Fin C → ComplexBall))
      (kernel : ((Σ b, α b) → ComplexBall) → (S → RealBall) → Prog (O → ComplexBall))
      (coef : ∀ b, Fin (G b) → Fin (F b) × Fin C → ComplexF) (sym : Fin Nt → Fin Nx → Fin C → S → RealBall)
      (sv : Fin Nt → Fin Nx → Fin C → S → ℝ),
      (∀ b, BandContract (band_x b) (Xs b)) ∧ (∀ b a, BandContract (band_t b a) (Ts b a)) ∧
      KernelContract kernel f ∧ (∀ b l ic, (coef b l ic).IsFin) ∧ (∀ ν j c s, Encloses (sym ν j c s) (sv ν j c s)) ∧
      (∀ b X, ∃ out, out ∈ band_x b X) ∧ (∀ b a X, ∃ out, out ∈ band_t b a X) :=
  ⟨fun _ _ => Prog.any fun r => r = fun _ _ => silent, fun _ _ _ => Prog.any fun r => r = fun _ _ => silent,
    fun _ _ => Prog.any fun r => r = fun _ => silent, fun _ _ _ => (float64Zero, float64Zero),
    fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩, fun _ _ _ _ => float64Zero.val,
    fun b => band_possible (Xs b), fun b a => band_possible (Ts b a), kernel_possible f,
    fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ => encloses_point (h := float64Zero) trivial,
    fun _ _ => ⟨_, rfl⟩, fun _ _ _ => ⟨_, rfl⟩⟩

end orbit.defect_program

#print axioms orbit.defect_program.evaluate_batch.contract
#print axioms orbit.defect_program.evaluate_batch.exists_result
