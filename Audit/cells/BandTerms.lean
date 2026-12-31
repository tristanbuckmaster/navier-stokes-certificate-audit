import Audit.cells.band_closing
import Audit.Common.Cells
import Audit.Common.BallExpr
import Audit.Common.Sum
import Audit.cells.BandTermsGroups

/-!
# `cells/band_closing.py`: the lazy factor, the band terms, the closing of the sources

Page: `band_closing.md`. Here: `closing_factor_lazy`, `BandTerms.band_terms`, `BandTerms._band_port_terms`,
`Closings.close_sources`, `Closings.ports_times`. They stand beside `band_closing.lean` and not in it, because
`_largest_line_sum` is defined there and other files import it.

The calls into `arith/backends.py` (`mm`, `hm`, `scale`, `accumulate`, `evaluate` of a difference) are the fields of
`BandCalls`: each is a set of results with the properties that the page of the function concludes. The definitions and
theorems below hold for every `BandCalls`. Two of them matter:
* `BandCalls.backend M S fits dispatch smw keepLow`: the definitions of `arith/backends.lean` with one backend object
  `S`, `dispatch`, `smw`, as the program passes one object `ar`. `fits : BackendFits S` says that the tables of moduli
  of the object fit. Supplier: the maker of `ar` and `ModuliPlan.__init__` / `device_struct`
  (`MatrixCallsLow.backendOf_fits` derives it from the lists of `choose_moduli`, for 24 to 124 bits; that the program's
  struct is the Lean one is by reading).
* `BandCalls.anyResult`: every result with these properties. It meets `BandCalls.Total`: each call has a run with the
  mark off. The `exists_result` theorems assume `BandCalls.Total`, so they are about `anyResult`. They show that the
  assumptions of the contracts can hold together; they show nothing about runs of the backend object, for which `Total`
  is not proved. `closing_factor_lazy.exists_backend` shows one run of the backend object, for order 1.
* `subtract_square` and `leak` (`cells/cell_form.py`) are arguments with the property `SubtractsSquare`.
The other formulas of `evaluate` are written out as ball operations, place by place.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends
open scoped Matrix ComplexOrder
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)

namespace cells.band_closing

/-! ### The calls into `arith/backends.py` -/

/-- The calls into `arith/backends.py` of this file, each as a set of results with what its page concludes. -/
class BandCalls where
  /-- `accumulate`, place by place: it adds `f X` at the places `a × b` and keeps the others. -/
  accumulate : {m n p q : ℕ} → BallMat .complex m n → (Fin p → Fin m) → (Fin q → Fin n) → BallMat .complex p q → ℝ →
    Prog (BallMat .complex m n × Bool)
  accumulate_ok : ∀ {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat .complex p q) (f : ℝ) (out : BallMat .complex m n × Bool), out ∈ accumulate T a b X f →
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ i j (x t : ℂ), (X i j).Encloses x → (T (a i) (b j)).Encloses t → (out.1 (a i) (b j)).Encloses (t + (f : ℂ) * x)
  /-- `hm`: the result encloses `A* B`. -/
  hm : {m p q : ℕ} → BallMat .complex m p → BallMat .complex m q → Prog (BallMat .complex p q × Bool)
  hm_ok : ∀ {m p q : ℕ} (A : BallMat .complex m p) (B : BallMat .complex m q) (out : BallMat .complex p q × Bool),
    out ∈ hm A B → out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y)
  /-- `scale` with an exact number `c`. -/
  scale : {m n : ℕ} → ℂ → BallMat .complex m n → Prog (BallMat .complex m n × Bool)
  scale_ok : ∀ {m n : ℕ} (c : ℂ) (A : BallMat .complex m n) (out : BallMat .complex m n × Bool), out ∈ scale c A →
    out.2 = false → ∀ X, EnclosesMat A X → EnclosesMat out.1 (c • X)
  /-- `mm` for two factors of one type: enclosure, and what a finite radius says (conclusions 1 and 3 of its page). -/
  mm : {k : Kind} → {m l n : ℕ} → BallMat k m l → BallMat k l n → Prog (BallMat k m n × Bool)
  mm_ok : ∀ {k : Kind} {m l n : ℕ} (A : BallMat k m l) (B : BallMat k l n) (out : BallMat k m n × Bool),
    out ∈ mm A B → out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y) ∧
      ((∀ i j, (out.1 i j).rad.IsFin) →
        (0 < n → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (0 < m → n ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin))
  /-- `evaluate` of a difference `A - B` with a real `B`. -/
  evaluate_sub : {k : Kind} → {m n : ℕ} → BallMat k m n → BallMat .real m n → Prog (BallMat k m n)
  evaluate_sub_ok : ∀ {k : Kind} {m n : ℕ} (A : BallMat k m n) (B : BallMat .real m n) (D : BallMat k m n),
    D ∈ evaluate_sub A B → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat D (X - Y) ∧
      ∀ i j, (D i j).rad.IsFin → (A i j).rad.IsFin ∧ (B i j).rad.IsFin

/-- Each call has a run with the mark off. Used only for the `exists_result` theorems. -/
class BandCalls.Total [BandCalls] : Prop where
  accumulate : ∀ {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat .complex p q) (f : ℝ), ∃ T', (T', false) ∈ BandCalls.accumulate T a b X f
  hm : ∀ {m p q : ℕ} (A : BallMat .complex m p) (B : BallMat .complex m q), ∃ P, (P, false) ∈ BandCalls.hm A B
  scale : ∀ {m n : ℕ} (c : ℂ) (A : BallMat .complex m n), ∃ P, (P, false) ∈ BandCalls.scale c A
  mm : ∀ {k : Kind} {m l n : ℕ} (A : BallMat k m l) (B : BallMat k l n), ∃ P, (P, false) ∈ BandCalls.mm A B
  evaluate_sub : ∀ {k : Kind} {m n : ℕ} (A : BallMat k m n) (B : BallMat .real m n),
    ∃ D, D ∈ BandCalls.evaluate_sub A B

/-- Every result that the pages allow. -/
@[reducible] def BandCalls.anyResult : BandCalls where
  accumulate T a b X f := Prog.any fun out => out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ i j (x t : ℂ), (X i j).Encloses x → (T (a i) (b j)).Encloses t → (out.1 (a i) (b j)).Encloses (t + (f : ℂ) * x)
  accumulate_ok _ _ _ _ _ _ h := h
  hm A B := Prog.any fun out => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y)
  hm_ok _ _ _ h := h
  scale c A := Prog.any fun out => out.2 = false → ∀ X, EnclosesMat A X → EnclosesMat out.1 (c • X)
  scale_ok _ _ _ h := h
  mm {_ m _ n} A B := Prog.any fun out => out.2 = false →
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y) ∧
      ((∀ i j, (out.1 i j).rad.IsFin) →
        (0 < n → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (0 < m → n ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin))
  mm_ok _ _ _ h := h
  evaluate_sub A B := Prog.any fun D => ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat D (X - Y) ∧
    ∀ i j, (D i j).rad.IsFin → (A i j).rad.IsFin ∧ (B i j).rad.IsFin
  evaluate_sub_ok _ _ _ h := h

/-- The assumption of the `exists_result` theorems can be met. -/
theorem BandCalls.anyResult_total : @BandCalls.Total BandCalls.anyResult := by
  letI := BandCalls.anyResult
  constructor
  · intro m n p q T a b X f
    classical
    refine ⟨fun i j => if i ∈ Set.range a ∧ j ∈ Set.range b then .unknown .complex else T i j, fun _ _ _ => ?_⟩
    refine ⟨fun i j h => if_neg fun c => h.elim (fun h => h c.1) (fun h => h c.2), fun i j x t _ _ => ?_⟩
    have e : a i ∈ Set.range a ∧ b j ∈ Set.range b := ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    simp only [if_pos e]
    exact BallOf.unknown_encloses .complex fun h => by cases h
  · exact fun A B => ⟨fun _ _ => .unknown .complex, fun _ _ _ _ _ _ _ =>
      BallOf.unknown_encloses .complex fun h => by cases h⟩
  · exact fun c A => ⟨fun _ _ => .unknown .complex, fun _ _ _ _ _ =>
      BallOf.unknown_encloses .complex fun h => by cases h⟩
  · exact fun {k _ _ _} A B => ⟨fun _ _ => .unknown k, fun _ _ _ hA hB => ⟨fun i j =>
      BallOf.unknown_encloses k fun hk => by
        rw [Matrix.mul_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun s _ => by
          rw [Complex.mul_im, (hA i s).im_eq_zero hk, (hB s j).im_eq_zero hk, mul_zero, zero_mul, add_zero],
      fun h => ⟨fun hn i _ => absurd (h i ⟨0, hn⟩) (BallOf.not_isFin_unknown k),
        fun hm _ _ j => absurd (h ⟨0, hm⟩ j) (BallOf.not_isFin_unknown k)⟩⟩⟩
  · exact fun {k _ _} A B => ⟨fun _ _ => .unknown k, fun _ _ hA hB => ⟨fun i j => BallOf.unknown_encloses k fun hk => by
      rw [Matrix.sub_apply, Complex.sub_im, (hA i j).im_eq_zero hk, (hB i j).im_eq_zero rfl, sub_zero],
      fun _ _ h => absurd h (BallOf.not_isFin_unknown k)⟩⟩

/-! #### The backend object -/

/-- `ar.mm` for two factors of one type. -/
noncomputable def backendMM (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) :
    {k : Kind} → {m l n : ℕ} → BallMat k m l → BallMat k l n → Prog (BallMat k m n × Bool)
  | .real, _, _, _, A, B => BallBackend.mm M S dispatch smw (k₁ := .real) (k₂ := .real) A B
  | .complex, _, _, _, A, B => BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) A B

/-- `ar.evaluate` of `A - B` with a real `B`. -/
def backendSub (M : ArithModel) : {k : Kind} → {m n : ℕ} → BallMat k m n → BallMat .real m n → Prog (BallMat k m n)
  | .real, _, _, A, B => BallBackend.evaluate M true (k₁ := .real) (k₂ := .real) A B
  | .complex, _, _, A, B => BallBackend.evaluate M true (k₁ := .complex) (k₂ := .real) A B

private theorem mm_props (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m l n : ℕ}
    (A : BallMat k₁ m l) (B : BallMat k₂ l n) (out : BallMat (Kind.join k₁ k₂) m n × Bool)
    (h : out ∈ BallBackend.mm M S dispatch smw A B) (no_report : out.2 = false) (X : Matrix (Fin m) (Fin l) ℂ)
    (Y : Matrix (Fin l) (Fin n) ℂ) (hX : EnclosesMat A X) (hY : EnclosesMat B Y) :
    EnclosesMat out.1 (X * Y) ∧ ((∀ i j, (out.1 i j).rad.IsFin) →
      (0 < n → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
      (0 < m → n ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin)) := by
  obtain ⟨e, radii, -⟩ := BallBackend.mm.contract M S fits dispatch smw A B h no_report X Y hX hY
  exact ⟨e, fun fin => ⟨fun hn i s => (radii i ⟨0, hn⟩ (fin i ⟨0, hn⟩)).1 s,
    fun hm small s j => (radii ⟨0, hm⟩ j (fin ⟨0, hm⟩ j)).2 (Or.inr small) s⟩⟩

/-- The calls as `arith/backends.py` makes them, with one backend object `S`, `dispatch`, `smw` and the switch
`keepLow` of `accumulate`. A factor of `accumulate` or `scale` that is not a fraction (no caller passes one: the
program passes `Fraction`s) falls back to every allowed result. -/
@[reducible] noncomputable def BandCalls.backend (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) : BandCalls := by
  classical
  exact {
    accumulate := fun T a b X f =>
      if h : ∃ q : ℚ, (q : ℝ) = f then BallBackend.accumulate M keepLow T a b X h.choose
      else BandCalls.anyResult.accumulate T a b X f
    accumulate_ok := by
      intro m n p q T a b X f out ran no_report inj_a inj_b
      split_ifs at ran with h
      · obtain ⟨keep, -, place, -⟩ :=
          BallBackend.accumulate.contract_place M keepLow T a b X h.choose ran no_report inj_a inj_b
        refine ⟨keep, fun i j x t hx ht => ?_⟩
        have e := (place i j x hx).1 t ht
        have c : ((h.choose : ℚ) : ℂ) = (f : ℂ) := by
          rw [← Complex.ofReal_ratCast, h.choose_spec]
        rw [c] at e
        exact e
      · exact BandCalls.anyResult.accumulate_ok T a b X f out ran no_report inj_a inj_b
    hm := fun A B => BallBackend.hm M S dispatch smw (k₁ := .complex) (k₂ := .complex) A B
    hm_ok := fun A B out ran no_report X Y hX hY =>
      (BallBackend.hm.contract M S fits dispatch smw A B ran no_report X Y hX hY).1
    scale := fun c A =>
      if h : ∃ r : ℚ × ℚ, c = ⟨(r.1 : ℝ), (r.2 : ℝ)⟩ then
        BallBackend.scaleC M h.choose.1 h.choose.2 A >>= fun B => pure (B, false)
      else BandCalls.anyResult.scale c A
    scale_ok := by
      intro m n c A out ran no_report X hX
      split_ifs at ran with h
      · obtain ⟨B, hB, e⟩ := Prog.mem_bind.1 ran
        rw [Prog.mem_pure] at e
        subst e
        have r := (BallBackend.scale.contract M A).2 _ _ B hB X hX
        rw [← h.choose_spec] at r
        exact r
      · exact BandCalls.anyResult.scale_ok c A out ran no_report X hX
    mm := fun A B => backendMM M S dispatch smw A B
    mm_ok := by
      intro k m l n A B out ran no_report X Y hX hY
      cases k
      · exact mm_props M S fits dispatch smw (k₁ := .real) (k₂ := .real) A B out ran no_report X Y hX hY
      · exact mm_props M S fits dispatch smw (k₁ := .complex) (k₂ := .complex) A B out ran no_report X Y hX hY
    evaluate_sub := fun A B => backendSub M A B
    evaluate_sub_ok := by
      intro k m n A B D ran X Y hX hY
      cases k
      · obtain ⟨e, r⟩ := BallBackend.evaluate.contract M true (k₁ := .real) (k₂ := .real) ran
        exact ⟨e X Y hX hY, fun i j f => ⟨(r i j f).1, (r i j f).2.1⟩⟩
      · obtain ⟨e, r⟩ := BallBackend.evaluate.contract M true (k₁ := .complex) (k₂ := .real) ran
        exact ⟨e X Y hX hY, fun i j f => ⟨(r i j f).1, (r i j f).2.1⟩⟩ }

variable [BandCalls]

namespace calls

/-! The calls, and their results as functions: `h fault ...` for `h : out ∈ calls.mm A B`. -/

def accumulate {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat .complex p q) (f : ℝ) : Prog (BallMat .complex m n × Bool) := BandCalls.accumulate T a b X f

def hm {m p q : ℕ} (A : BallMat .complex m p) (B : BallMat .complex m q) : Prog (BallMat .complex p q × Bool) :=
  BandCalls.hm A B

def scale {m n : ℕ} (c : ℂ) (A : BallMat .complex m n) : Prog (BallMat .complex m n × Bool) := BandCalls.scale c A

def mm {k : Kind} {m l n : ℕ} (A : BallMat k m l) (B : BallMat k l n) : Prog (BallMat k m n × Bool) :=
  BandCalls.mm A B

def evaluate_sub {k : Kind} {m n : ℕ} (A : BallMat k m n) (B : BallMat .real m n) : Prog (BallMat k m n) :=
  BandCalls.evaluate_sub A B

instance {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat .complex p q) (f : ℝ) (out : BallMat .complex m n × Bool) :
    CoeFun (out ∈ accumulate T a b X f) (fun _ => out.2 = false → Function.Injective a → Function.Injective b →
      (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ i j (x t : ℂ), (X i j).Encloses x → (T (a i) (b j)).Encloses t →
        (out.1 (a i) (b j)).Encloses (t + (f : ℂ) * x)) :=
  ⟨fun h => BandCalls.accumulate_ok T a b X f out h⟩

instance {m p q : ℕ} (A : BallMat .complex m p) (B : BallMat .complex m q) (out : BallMat .complex p q × Bool) :
    CoeFun (out ∈ hm A B) (fun _ => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y →
      EnclosesMat out.1 (Xᴴ * Y)) :=
  ⟨fun h => BandCalls.hm_ok A B out h⟩

instance {m n : ℕ} (c : ℂ) (A : BallMat .complex m n) (out : BallMat .complex m n × Bool) :
    CoeFun (out ∈ scale c A) (fun _ => out.2 = false → ∀ X, EnclosesMat A X → EnclosesMat out.1 (c • X)) :=
  ⟨fun h => BandCalls.scale_ok c A out h⟩

instance {k : Kind} {m l n : ℕ} (A : BallMat k m l) (B : BallMat k l n) (out : BallMat k m n × Bool) :
    CoeFun (out ∈ mm A B) (fun _ => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y →
      EnclosesMat out.1 (X * Y) ∧ ((∀ i j, (out.1 i j).rad.IsFin) →
        (0 < n → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (0 < m → n ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin))) :=
  ⟨fun h => BandCalls.mm_ok A B out h⟩

instance {k : Kind} {m n : ℕ} (A : BallMat k m n) (B : BallMat .real m n) (D : BallMat k m n) :
    CoeFun (D ∈ evaluate_sub A B) (fun _ => ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat D (X - Y) ∧
      ∀ i j, (D i j).rad.IsFin → (A i j).rad.IsFin ∧ (B i j).rad.IsFin) :=
  ⟨fun h => BandCalls.evaluate_sub_ok A B D h⟩

end calls

/-! ### `closing_factor_lazy` -/

/-- `closing_factor_lazy`, lines 55-65, with ball arithmetic. It makes no test. -/
noncomputable def closing_factor_lazy (M : ArithModel) {k : Kind} {n : ℕ} (G : BallMat k n n) :
    Prog (BallMat k n n × Float64Val × Bool) := do
  let g := BallBackend.mid G
  let C ← torch.cholesky g
  let L ← torch.solve_triangular C
  let L := BallBackend.data L
  let (Q, fault₁) ← calls.mm G (BallBackend.adjoint L)
  let (P, fault₂) ← calls.mm L Q
  let E ← calls.evaluate_sub P (BallBackend.data (eye n))
  let r ← _largest_line_sum M E
  return (L, M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ))), fault₁ || fault₂)

def closing_factor_lazy.Contract (M : ArithModel) : Prop :=
  ∀ {k : Kind} {n : ℕ} {G : BallMat k n n} {X : Matrix (Fin n) (Fin n) ℂ},
    EnclosesMat G X → ((∀ i j, (G i j).hi.IsFin) → X.IsHermitian) → n ≤ 2 ^ 20 →
    ∀ {L : BallMat k n n} {eps : Float64Val} {fault : Bool}, (L, eps, fault) ∈ closing_factor_lazy M G →
      fault = false →
      L = BallBackend.data (BallBackend.mid L) ∧ NonNegOrInf eps ∧
      (eps.IsFin → (∀ i j, (BallBackend.mid L i j).IsFin) ∧
        ∀ i j, (G i j).hi.IsFin ∧ (G i j).lo.IsFin ∧ (G i j).rad.IsFin) ∧
      (eps.IsFin → eps.val < 1 → X.PosDef ∧ ∀ z : Fin n → ℂ, (star z ⬝ᵥ X⁻¹ *ᵥ z).re ≤
        (∑ i, ‖((BallBackend.mid L).exact *ᵥ z) i‖ ^ 2) / (1 - eps.val))

private lemma lazy_eps (M : ArithModel) {r : Float64Val} (r0 : NonNegOrInf r) :
    NonNegOrInf (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))) ∧
    ((M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).IsFin → r.IsFin ∧
      (2 ^ (-1022 : ℤ) ≤ r.val → (1 + 2 ^ (-32 : ℤ)) * r.val ≤ (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val) ∧
      r.val ≤ (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val) := by
  obtain ⟨f30, v30⟩ := lit_val M (x := 1 + 2 ^ (-30 : ℤ)) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  rw [rn_of_isFloat64 M isFloat64_sumFactor] at v30
  have p1 : (1 : ℝ) ≤ (lit M (1 + 2 ^ (-30 : ℤ))).val := by rw [v30]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨nonNegOrInf_mul_rn M r0 (nonNegOrInf_of_fin f30 (le_trans zero_le_one p1)), fun hf => ?_⟩
  have fr := (mul_rn_isFin_args M hf).1
  have r00 := r0.2 fr
  refine ⟨fr, fun large => ?_, ?_⟩
  · rw [mul_rn_val M hf, v30]
    refine le_trans ?_ (rn_ge_of_normal M (le_trans large
      (le_mul_of_one_le_right r00 (le_add_of_nonneg_right (by positivity)))))
    have : (1 : ℝ) + 2 ^ (-32 : ℤ) ≤ (1 - u) * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
    calc _ ≤ ((1 - u) * (1 + 2 ^ (-30 : ℤ))) * r.val := mul_le_mul_of_nonneg_right this r00
      _ = _ := by ring
  · rw [mul_rn_val M hf]
    exact le_rn_of_le M (isFloat64Unbounded_val fr) (le_mul_of_one_le_right r00 p1)

theorem closing_factor_lazy.contract (M : ArithModel) : closing_factor_lazy.Contract M := by
  intro k n G X G_encloses X_hermitian order L eps fault out no_fault
  unfold closing_factor_lazy at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at out
  obtain ⟨-, -, a, -, ⟨Q, f₁⟩, hQ, ⟨P, f₂⟩, hP, E, hE, r, hr, rfl, rfl, rfl⟩ := out
  obtain ⟨rfl, rfl⟩ : f₁ = false ∧ f₂ = false := by simpa using no_fault
  obtain ⟨d1, d2, -⟩ := BallBackend.data.contract a
  obtain ⟨a1, -⟩ := BallBackend.adjoint.contract (BallBackend.data a)
  obtain ⟨g1, g2⟩ := hQ rfl _ _ G_encloses (a1 _ d2)
  obtain ⟨p1, p2⟩ := hP rfl _ _ d2 g1
  obtain ⟨E_encloses, e2⟩ := hE _ _ p1 (BallBackend.data.contract (eye n)).2.1
  have hmid : BallBackend.mid (BallBackend.data a) = a := by
    funext i j; rw [BallBackend.mid.contract, d1, BallOf.hi_point]
  obtain ⟨r0, r1, r2⟩ := _largest_line_sum.contract M E_encloses order hr
  obtain ⟨e0, efin⟩ := lazy_eps M r0
  have fins : (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).IsFin →
      (∀ i j, (a i j).IsFin) ∧ (∀ i j, (G i j).hi.IsFin ∧ (G i j).rad.IsFin) := by
    intro he
    obtain ⟨fE, -⟩ := r1 (efin he).1
    obtain ⟨left, right⟩ := p2 fun i j => (e2 i j (fE i j).2).1
    refine ⟨fun i j => ?_, fun i j =>
      (g2 fun s t => (right s.pos (le_trans order (by norm_num)) s t).2).1 i.pos i j⟩
    have := (left i.pos i j).1
    rwa [d1, BallOf.hi_point] at this
  rw [hmid]
  refine ⟨rfl, e0, fun he => ⟨(fins he).1, fun i j => ?_⟩, fun he lt1 => ?_⟩
  · have fG := (fins he).2 i j
    exact ⟨fG.1, (G_encloses i j).lo_isFin fG.1 fG.2, fG.2⟩
  · have rows : ∀ i, ∑ j, ‖(Arr.exact a * X * (Arr.exact a)ᴴ - 1) i j‖ ≤
        (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val := fun i => by
      rw [Matrix.mul_assoc, ← eye_exact n]
      obtain ⟨fr, big, small⟩ := efin he
      obtain ⟨-, sums⟩ := r1 fr
      rcases le_or_gt (2 ^ (-1022 : ℤ)) r.val with h | h
      · exact (sums.1 i).trans (big h)
      · exact ((r2 fr h).1 i).trans small
    exact inverse_bound_of_line_sum n X (Arr.exact a) _ (X_hermitian fun i j => ((fins he).2 i j).1) rows
      (e0.2 he) lt1

/-! ### Shared helpers -/

/-- The point ball 0. -/
noncomputable def zeroBall : BallOf .complex := .point (float64Zero, float64Zero)

lemma zeroBall_encloses : zeroBall.Encloses 0 := by
  have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
  have e : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
  rwa [e] at h

/-- The assumptions of `closing_factor_lazy.contract` can hold together, and a call without a fault exists
(order 1, `G` the point 0). -/
theorem closing_factor_lazy.exists_result [BandCalls.Total] (M : ArithModel) :
    ∃ (G L : BallMat .complex 1 1) (X : Matrix (Fin 1) (Fin 1) ℂ) (eps : Float64Val),
      EnclosesMat G X ∧ X.IsHermitian ∧ (L, eps, false) ∈ closing_factor_lazy M G := by
  obtain ⟨C, hC⟩ := torch.exists_cholesky (BallBackend.mid (fun _ _ => zeroBall : BallMat .complex 1 1))
  obtain ⟨a, ha⟩ : ∃ a, a ∈ torch.solve_triangular C := ⟨C, trivial⟩
  obtain ⟨Q, hQ⟩ := BandCalls.Total.mm (fun _ _ => zeroBall : BallMat .complex 1 1)
    (BallBackend.adjoint (BallBackend.data a))
  obtain ⟨P, hP⟩ := BandCalls.Total.mm (BallBackend.data a) Q
  obtain ⟨E, hE⟩ := BandCalls.Total.evaluate_sub P (BallBackend.data (eye 1))
  obtain ⟨r, hr⟩ := _largest_line_sum.exists_result M one_pos E
  refine ⟨fun _ _ => zeroBall, BallBackend.data a, 0, M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ))),
    fun _ _ => zeroBall_encloses, Matrix.isHermitian_zero, ?_⟩
  unfold closing_factor_lazy
  simp only [Prog.mem_bind, Prog.mem_pure]
  exact ⟨C, hC, a, ha, (Q, false), hQ, (P, false), hP, E, hE, r, hr, rfl⟩

/-- The backend object has a run of `closing_factor_lazy` with the mark off (order 1, `G` the point 0), for every
object `S`, `dispatch`, `smw`. -/
theorem closing_factor_lazy.exists_backend (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) :
    ∃ (G L : BallMat .complex 1 1) (X : Matrix (Fin 1) (Fin 1) ℂ) (eps : Float64Val),
      EnclosesMat G X ∧ X.IsHermitian ∧
      (L, eps, false) ∈ @closing_factor_lazy (BandCalls.backend M S fits dispatch smw keepLow) M .complex 1 G := by
  letI := BandCalls.backend M S fits dispatch smw keepLow
  have run : ∀ A B : BallMat .complex 1 1, ∃ P, (P, false) ∈ calls.mm A B := fun A B =>
    arith.MatrixCalls.exists_mm M dispatch smw (BallBackend.product_nt M S A (fun i j => B j i)) A B
      (Or.inl (by simp [arith.MatrixCalls.isC])) (fun h => absurd h (by omega))
  obtain ⟨C, hC⟩ := torch.exists_cholesky (BallBackend.mid (fun _ _ => zeroBall : BallMat .complex 1 1))
  obtain ⟨a, ha⟩ : ∃ a, a ∈ torch.solve_triangular C := ⟨C, trivial⟩
  obtain ⟨Q, hQ⟩ := run (fun _ _ => zeroBall) (BallBackend.adjoint (BallBackend.data a))
  obtain ⟨P, hP⟩ := run (BallBackend.data a) Q
  obtain ⟨E, hE⟩ : ∃ E, E ∈ calls.evaluate_sub P (BallBackend.data (eye 1)) :=
    BallBackend.evaluate.has_result M true (k₁ := .complex) (k₂ := .real) P (BallBackend.data (eye 1))
  obtain ⟨r, hr⟩ := _largest_line_sum.exists_result M one_pos E
  refine ⟨fun _ _ => zeroBall, BallBackend.data a, 0, M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ))),
    fun _ _ => zeroBall_encloses, Matrix.isHermitian_zero, ?_⟩
  unfold closing_factor_lazy
  simp only [Prog.mem_bind, Prog.mem_pure]
  exact ⟨C, hC, a, ha, (Q, false), hQ, (P, false), hP, E, hE, r, hr, rfl⟩

/-- The fault word over a family of calls. -/
def anyFault {ι : Type} [Fintype ι] (f : ι → Bool) : Bool := decide (∃ i, f i = true)

lemma anyFault_false {ι : Type} [Fintype ι] {f : ι → Bool} : anyFault f = false ↔ ∀ i, f i = false := by
  simp [anyFault]

/-- Elementwise ball sum and difference (`evaluate` of `A + B`, `A - B`). -/
noncomputable def addBalls (M : ArithModel) {m n : ℕ} (A B : BallMat .complex m n) : BallMat .complex m n :=
  fun i j => BallOf.add M (A i j) (B i j)

noncomputable def subBalls (M : ArithModel) {m n : ℕ} (A B : BallMat .complex m n) : BallMat .complex m n :=
  fun i j => BallOf.add M (A i j) (BallOf.neg (B i j))

lemma addBalls_encloses (M : ArithModel) {m n : ℕ} {A B : BallMat .complex m n} {X Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : EnclosesMat A X) (hB : EnclosesMat B Y) : EnclosesMat (addBalls M A B) (X + Y) :=
  fun i j => BallOf.add_encloses M (hA i j) (hB i j)

lemma subBalls_encloses (M : ArithModel) {m n : ℕ} {A B : BallMat .complex m n} {X Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : EnclosesMat A X) (hB : EnclosesMat B Y) : EnclosesMat (subBalls M A B) (X - Y) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact BallOf.add_encloses M (hA i j) (BallOf.neg_encloses (hB i j))

/-- `cat` of blocks side by side, and on top of each other. -/
def joinCols {β : Type} {R len : ℕ} {w : Fin len → ℕ} (A : ∀ i, Fin R → Fin (w i) → β) :
    Fin R → Fin (∑ i, w i) → β :=
  fun r c => A (finSigmaFinEquiv.symm c).1 r (finSigmaFinEquiv.symm c).2

def joinRows {β : Type} {p len : ℕ} {w : Fin len → ℕ} (B : ∀ i, Fin (w i) → Fin p → β) :
    Fin (∑ i, w i) → Fin p → β :=
  fun c q => B (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2 q

lemma join_mul {R p len : ℕ} {w : Fin len → ℕ} (X : ∀ i, Matrix (Fin R) (Fin (w i)) ℂ)
    (Y : ∀ i, Matrix (Fin (w i)) (Fin p) ℂ) :
    (Matrix.of (joinCols X)) * (Matrix.of (joinRows Y)) = ∑ i, X i * Y i := by
  ext r q
  rw [Matrix.mul_apply, Matrix.sum_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  simp only [Matrix.of_apply, joinCols, joinRows, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (fun s : (i : Fin len) × Fin (w i) => X s.1 r s.2 * Y s.1 s.2 q)
    (finSigmaFinEquiv.symm_apply_apply ⟨i, y⟩)

lemma scatter_apply {p q m n : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ)
    (u : Fin m) (v : Fin n) :
    Cells.scatter a b X u v = ∑ j, ∑ i, (if a i = u then (1 : ℂ) else 0) * X i j * (if b j = v then 1 else 0) := by
  have h : ∀ i u, star (Cells.sel a i u) = if a i = u then (1 : ℂ) else 0 := fun i u => by
    simp only [Cells.sel, Matrix.submatrix_apply, Matrix.one_apply, id]
    split_ifs <;> simp
  unfold Cells.scatter
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h, Finset.sum_mul]
  simp only [Cells.sel, Matrix.submatrix_apply, Matrix.one_apply, id]

lemma scatter_in {p q m n : ℕ} {a : Fin p → Fin m} {b : Fin q → Fin n} (ha : Function.Injective a)
    (hb : Function.Injective b) (X : Matrix (Fin p) (Fin q) ℂ) (i0 : Fin p) (j0 : Fin q) :
    Cells.scatter a b X (a i0) (b j0) = X i0 j0 := by
  rw [scatter_apply, Finset.sum_eq_single j0, Finset.sum_eq_single i0]
  · simp
  · intro i _ hi; simp [ha.eq_iff, hi]
  · simp
  · intro j _ hj; simp [hb.eq_iff, hj]
  · simp

lemma scatter_out {p q m n : ℕ} {a : Fin p → Fin m} {b : Fin q → Fin n} (X : Matrix (Fin p) (Fin q) ℂ)
    {u : Fin m} {v : Fin n} (h : u ∉ Set.range a ∨ v ∉ Set.range b) : Cells.scatter a b X u v = 0 := by
  rw [scatter_apply]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  rcases h with h | h
  · rw [if_neg (fun e => h ⟨i, e⟩), zero_mul, zero_mul]
  · rw [if_neg (fun e => h ⟨j, e⟩), mul_zero]

lemma scatter_smul {p q m n : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n) (c : ℂ) (X : Matrix (Fin p) (Fin q) ℂ) :
    Cells.scatter a b (c • X) = c • Cells.scatter a b X := by
  unfold Cells.scatter
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma scatter_no_columns {c n : ℕ} (a : Fin c → Fin n) (X : Matrix (Fin c) (Fin c) ℂ) (h : c = 0) :
    Cells.scatter a a X = 0 := by
  subst h
  ext i j
  unfold Cells.scatter
  rw [Matrix.mul_apply]
  simp

/-- A call of `accumulate` without a report, when the whole target encloses a matrix. -/
lemma acc_encloses {m n p q : ℕ} {T : BallMat .complex m n} {a : Fin p → Fin m} {b : Fin q → Fin n}
    {X : BallMat .complex p q} {f : ℝ} {out : BallMat .complex m n × Bool}
    (h : out ∈ calls.accumulate T a b X f) (hf : out.2 = false) (ha : Function.Injective a)
    (hb : Function.Injective b) {T0 : Matrix (Fin m) (Fin n) ℂ} {X0 : Matrix (Fin p) (Fin q) ℂ}
    (hT : EnclosesMat T T0) (hX : EnclosesMat X X0) :
    EnclosesMat out.1 (T0 + Cells.scatter a b ((f : ℂ) • X0)) := by
  obtain ⟨h1, h2⟩ := h hf ha hb
  intro u v
  rw [Matrix.add_apply]
  by_cases hc : u ∈ Set.range a ∧ v ∈ Set.range b
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hc
    rw [scatter_in ha hb, Matrix.smul_apply, smul_eq_mul]
    exact h2 i j _ _ (hX i j) (hT _ _)
  · rw [h1 u v (not_and_or.1 hc), scatter_out _ (not_and_or.1 hc), add_zero]
    exact hT u v

lemma accumulate_exists [BandCalls.Total] {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat .complex p q) (f : ℝ) : ∃ T', (T', false) ∈ calls.accumulate T a b X f :=
  BandCalls.Total.accumulate T a b X f

/-! ### `Closings.ports_times` -/

/-- The modes of batch `t`. -/
def portsBatch {m : ℕ} (step t : ℕ) : Fin (min step (m - t * step)) → Fin m :=
  fun i => ⟨t * step + i.val, by have := i.isLt; omega⟩

/-- The port data of a mode, or zeros (line 542). -/
noncomputable def portBlock {m p : ℕ} {w : Fin m → ℕ} (W : ∀ a, Option (BallMat .complex (w a) p)) (a : Fin m) :
    BallMat .complex (w a) p := (W a).getD fun _ _ => zeroBall

noncomputable def portsStep (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ)
    (A : ∀ a, BallMat .complex R (w a)) (W : ∀ a, Option (BallMat .complex (w a) p))
    (s : Option (BallMat .complex R p) × Bool) (t : ℕ) : Prog (Option (BallMat .complex R p) × Bool) :=
  calls.mm (k := .complex) (joinCols fun i => A (portsBatch step t i))
      (joinRows fun i => portBlock W (portsBatch step t i)) >>= fun x =>
    pure (some (match s.1 with
      | none => x.1
      | some P => addBalls M P x.1), s.2 || x.2)

/-- `ports_times`, lines 532-546. `A a` are the columns of `A` of the mode `a`, of which there are `w a`. -/
noncomputable def Closings.ports_times (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ)
    (A : ∀ a, BallMat .complex R (w a)) (W : ∀ a, Option (BallMat .complex (w a) p)) :
    Prog (Option (BallMat .complex R p) × Bool) :=
  (List.range ((m + step - 1) / step)).foldlM (portsStep M step A W) (none, false)

def Closings.ports_times.Contract (M : ArithModel) : Prop :=
  ∀ {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ) (A : ∀ a, BallMat .complex R (w a))
    (W : ∀ a, Option (BallMat .complex (w a) p)) (X : ∀ a, Matrix (Fin R) (Fin (w a)) ℂ)
    (Y : ∀ a, Matrix (Fin (w a)) (Fin p) ℂ),
    0 < step → (∀ a, EnclosesMat (A a) (X a)) → (∀ a B, W a = some B → EnclosesMat B (Y a)) →
    (∀ a, W a = none → Y a = 0) →
    ∀ out ∈ Closings.ports_times M step A W, out.2 = false →
      (0 < m → ∃ P, out.1 = some P) ∧ (∀ P, out.1 = some P → EnclosesMat P (∑ a, X a * Y a)) ∧
      (m = 0 → out.1 = none)

private lemma range_split {N x : ℕ} {l₁ l₂ : List ℕ} (h : List.range N = l₁ ++ x :: l₂) :
    x = l₁.length ∧ l₁.length < N ∧ x ∉ l₁ := by
  have len := congrArg List.length h
  simp only [List.length_range, List.length_append, List.length_cons] at len
  have lt : l₁.length < N := by omega
  have e := congrArg (fun l => l[l₁.length]?) h
  simp only [List.getElem?_range lt, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq] at e
  have nd : (l₁ ++ x :: l₂).Nodup := h ▸ List.nodup_range
  exact ⟨e.symm, lt, fun hx => List.disjoint_of_nodup_append nd hx List.mem_cons_self⟩

theorem Closings.ports_times.contract (M : ArithModel) : Closings.ports_times.Contract M := by
  intro R p m w step A W X Y hstep hA hW h0 out hout hf
  have portEnc : ∀ a, EnclosesMat (portBlock W a) (Y a) := by
    intro a i j
    unfold portBlock
    cases h : W a with
    | none => rw [h0 a h]; exact zeroBall_encloses
    | some B => exact hW a B h i j
  let F : ℕ → Matrix (Fin R) (Fin p) ℂ := fun a => if h : a < m then X ⟨a, h⟩ * Y ⟨a, h⟩ else 0
  have key : out.2 = false →
      ((List.range ((m + step - 1) / step)).length = 0 → out.1 = none) ∧
      (0 < (List.range ((m + step - 1) / step)).length → ∃ P, out.1 = some P ∧ EnclosesMat P
        (∑ a ∈ Finset.range (min ((List.range ((m + step - 1) / step)).length * step) m), F a)) := by
    refine Prog.foldlM_inv (fun l (s : Option (BallMat .complex R p) × Bool) => s.2 = false →
      (l.length = 0 → s.1 = none) ∧ (0 < l.length → ∃ P, s.1 = some P ∧
        EnclosesMat P (∑ a ∈ Finset.range (min (l.length * step) m), F a)))
      _ _ _ (fun l₁ x l₂ t t' hl inv ht' hf' => ?_) (fun _ => ⟨fun _ => rfl, fun h => by simp at h⟩) hout
    obtain ⟨rfl, lt, -⟩ := range_split hl
    obtain ⟨⟨Q, b⟩, hQ, ht'⟩ := ht'
    rw [Prog.mem_pure] at ht'
    subst ht'
    obtain ⟨ft, fb⟩ := Bool.or_eq_false_iff.1 hf'
    subst fb
    have small : l₁.length * step < m := by
      have h1 := (Nat.le_div_iff_mul_le hstep).1 (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h1
      omega
    have hb : EnclosesMat Q (∑ i, X (portsBatch step l₁.length i) * Y (portsBatch step l₁.length i)) := by
      rw [← join_mul]
      exact (hQ rfl _ _ (fun r c => hA _ r _) (fun c q => portEnc _ _ q)).1
    have batch : (∑ i, X (portsBatch (m := m) step l₁.length i) * Y (portsBatch step l₁.length i)) =
        ∑ i ∈ Finset.range (min step (m - l₁.length * step)), F (l₁.length * step + i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : l₁.length * step + i.val < m := by have := i.isLt; omega
      exact (show F (l₁.length * step + i.val) = X ⟨_, hi⟩ * Y ⟨_, hi⟩ from dif_pos hi).symm
    have total : (∑ a ∈ Finset.range (min ((l₁.length + 1) * step) m), F a) =
        (∑ a ∈ Finset.range (l₁.length * step), F a) +
          ∑ i ∈ Finset.range (min step (m - l₁.length * step)), F (l₁.length * step + i) := by
      rw [← Finset.sum_range_add]
      congr 2
      rw [Nat.succ_mul]
      omega
    have len : (l₁ ++ [l₁.length]).length = l₁.length + 1 := by simp
    refine ⟨fun h => by rw [len] at h; omega, fun _ => ⟨_, rfl, ?_⟩⟩
    rw [len, total, ← batch]
    rcases Nat.eq_zero_or_pos l₁.length with hz | hz
    · have tn := (inv ft).1 hz
      simp only [tn]
      rw [show Finset.range (l₁.length * step) = ∅ by rw [hz]; simp, Finset.sum_empty, zero_add]
      exact hb
    · obtain ⟨P, tp, hP⟩ := (inv ft).2 hz
      simp only [tp]
      rw [min_eq_left small.le] at hP
      exact addBalls_encloses M hP hb
  obtain ⟨k0, k1⟩ := key hf
  rw [List.length_range] at k0 k1
  have nb : 0 < m → 0 < (m + step - 1) / step := fun hm => Nat.div_pos (by omega) hstep
  have all : m ≤ (m + step - 1) / step * step := by
    have := Nat.lt_div_mul_add (a := m + step - 1) hstep
    omega
  have zero : m = 0 → out.1 = none := fun hm => k0 (Nat.div_eq_of_lt (by omega))
  refine ⟨fun hm => ?_, fun P hP => ?_, zero⟩
  · obtain ⟨P, hP, -⟩ := k1 (nb hm); exact ⟨P, hP⟩
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [zero hm] at hP; cases hP
    · obtain ⟨Q, hQ, enc⟩ := k1 (nb hm)
      rw [hQ] at hP
      cases hP
      have e : (∑ a, X a * Y a) = ∑ a ∈ Finset.range (min ((m + step - 1) / step * step) m), F a := by
        rw [min_eq_right all, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun a _ => (show F a.val = X a * Y a from dif_pos a.isLt).symm
      rw [e]; exact enc

private lemma exists_fold {σ α : Type} {f : σ × Bool → α → Prog (σ × Bool)}
    (h : ∀ s x, s.2 = false → ∃ s', s' ∈ f s x ∧ s'.2 = false) :
    ∀ (l : List α) (s : σ × Bool), s.2 = false → ∃ r, r ∈ l.foldlM f s ∧ r.2 = false := by
  intro l
  induction l with
  | nil => exact fun s hs => ⟨s, rfl, hs⟩
  | cons x l ih =>
    intro s hs
    obtain ⟨s', h1, h2⟩ := h s x hs
    obtain ⟨r, h3, h4⟩ := ih s' h2
    refine ⟨r, ?_, h4⟩
    rw [List.foldlM_cons]
    exact ⟨s', h1, h3⟩

theorem Closings.ports_times.exists_result [BandCalls.Total] (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ)
    (A : ∀ a, BallMat .complex R (w a)) (W : ∀ a, Option (BallMat .complex (w a) p)) :
    ∃ out, out ∈ Closings.ports_times M step A W ∧ out.2 = false := by
  refine exists_fold (fun s t hs => ?_) _ _ rfl
  obtain ⟨P, hP⟩ := BandCalls.Total.mm (k := .complex) (joinCols fun i => A (portsBatch step t i))
    (joinRows fun i => portBlock W (portsBatch step t i))
  exact ⟨_, ⟨(P, false), hP, rfl⟩, by simp [hs]⟩

/-- The assumptions of `ports_times.contract` hold together: one mode of width 1 without port data. -/
example : ∃ (A : Fin 1 → BallMat .complex 1 1) (W : Fin 1 → Option (BallMat .complex 1 1))
    (X Y : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ), 0 < 1 ∧ (∀ a, EnclosesMat (A a) (X a)) ∧
    (∀ a B, W a = some B → EnclosesMat B (Y a)) ∧ (∀ a, W a = none → Y a = 0) :=
  ⟨fun _ _ _ => zeroBall, fun _ => none, fun _ => 0, fun _ => 0, one_pos, fun _ _ _ => zeroBall_encloses,
    fun _ _ h => (by cases h), fun _ _ => rfl⟩

/-! ### `BandTerms._band_port_terms` -/

open Classical in
/-- `_band_port_terms`, lines 199-272. The lines after the test of line 209 are not modelled: `rest` is any call. -/
noncomputable def BandTerms._band_port_terms {n : ℕ} (port_band : ℕ) (any_port : Prop)
    (rest : BallMat .complex n n → Prog (BallMat .complex n n × Bool)) (F : BallMat .complex n n) :
    Prog (BallMat .complex n n × Bool) :=
  if port_band ≠ 0 ∧ any_port then rest F else pure (F, false)

def BandTerms._band_port_terms.Contract : Prop :=
  ∀ {n : ℕ} (any_port : Prop) (rest : BallMat .complex n n → Prog (BallMat .complex n n × Bool))
    (F : BallMat .complex n n), ∀ out ∈ BandTerms._band_port_terms 0 any_port rest F, out = (F, false)

theorem BandTerms._band_port_terms.contract : BandTerms._band_port_terms.Contract := by
  intro n any_port rest F out h
  unfold BandTerms._band_port_terms at h
  rw [if_neg (fun c => c.1 rfl)] at h
  exact h

/-! ### `BandTerms.band_terms`: the pieces -/

/-- The type of `subtract_square` and `leak` as used here: rows `C`, their places, the factor, the form. -/
abbrev SquareCall := ∀ R c n : ℕ, BallMat .complex R c → (Fin c → Fin n) → ℚ → BallMat .complex n n →
  Prog (BallMat .complex n n × Bool)

/-- What `subtract_square` and `leak` (`cells/cell_form.py`) are taken to do: without a fault, and with different
places, `f C* C` is subtracted at these places. -/
def SubtractsSquare (call : SquareCall) : Prop :=
  ∀ (R c n : ℕ) (C : BallMat .complex R c) (places : Fin c → Fin n) (f : ℚ) (F : BallMat .complex n n),
    ∀ out ∈ call R c n C places f F, out.2 = false → Function.Injective places → 0 < f →
    ∀ (F0 : Matrix (Fin n) (Fin n) ℂ) (C0 : Matrix (Fin R) (Fin c) ℂ), EnclosesMat F F0 → EnclosesMat C C0 →
      EnclosesMat out.1 (F0 - Cells.scatter places places ((f : ℂ) • (C0ᴴ * C0)))

/-- Such calls exist. -/
example : ∃ call : SquareCall, SubtractsSquare call :=
  ⟨fun _ _ _ C places f F => Prog.any fun out => out.2 = false → Function.Injective places → 0 < f →
      ∀ F0 C0, EnclosesMat F F0 → EnclosesMat C C0 →
        EnclosesMat out.1 (F0 - Cells.scatter places places ((f : ℂ) • (C0ᴴ * C0))),
    fun _ _ _ _ _ _ _ _ h => h⟩

section Curl
variable {n c : ℕ}

/-- Lines 94-97: `reshape(3, -1)`, the product with `curl_T`, `reshape(9 n, -1)`. -/
def reshape3 {β : Type} (X : Fin (3 * n) → Fin c → β) : Fin 3 → Fin (n * c) → β :=
  fun a t => X (finProdFinEquiv (a, (finProdFinEquiv.symm t).1)) (finProdFinEquiv.symm t).2

def unshape9 {β : Type} (Y : Fin 9 → Fin (n * c) → β) : Fin (9 * n) → Fin c → β :=
  fun i q => Y (finProdFinEquiv.symm i).1 (finProdFinEquiv ((finProdFinEquiv.symm i).2, q))

noncomputable def curl_t (CT : BallMat .complex 9 3) (X : BallMat .complex (3 * n) c) :
    Prog (BallMat .complex (9 * n) c × Bool) :=
  calls.mm (k := .complex) CT (reshape3 X) >>= fun p => pure (unshape9 p.1, p.2)

/-- `C^T` acting on the components. -/
noncomputable def curlT (Ct : Matrix (Fin 9) (Fin 3) ℂ) (X : Matrix (Fin (3 * n)) (Fin c) ℂ) :
    Matrix (Fin (9 * n)) (Fin c) ℂ :=
  fun i q => ∑ a, Ct (finProdFinEquiv.symm i).1 a * X (finProdFinEquiv (a, (finProdFinEquiv.symm i).2)) q

lemma curl_t_spec {CT : BallMat .complex 9 3} {X : BallMat .complex (3 * n) c}
    {out : BallMat .complex (9 * n) c × Bool} (h : out ∈ curl_t CT X) (hf : out.2 = false)
    {Ct : Matrix (Fin 9) (Fin 3) ℂ} {X0 : Matrix (Fin (3 * n)) (Fin c) ℂ} (hC : EnclosesMat CT Ct)
    (hX : EnclosesMat X X0) : EnclosesMat out.1 (curlT Ct X0) := by
  obtain ⟨⟨Y, b⟩, hY, h⟩ := h
  rw [Prog.mem_pure] at h
  subst h
  have e := (hY hf Ct (Matrix.of (reshape3 X0)) hC fun a t => hX _ _).1
  intro i q
  have := e (finProdFinEquiv.symm i).1 (finProdFinEquiv ((finProdFinEquiv.symm i).2, q))
  simp only [Matrix.mul_apply, Matrix.of_apply, reshape3, Equiv.symm_apply_apply] at this
  exact this

/-- `1 / (1 - k^2)`, line 103. -/
noncomputable def fk (k : ℤ) : ℂ := 1 / (1 - (k : ℂ) ^ 2)

noncomputable def nineBlocks {β : Type} (B1 B4 B7 Z : Fin n → Fin c → β) : Fin (9 * n) → Fin c → β :=
  fun i q =>
    if (finProdFinEquiv.symm i).1 = 1 then B1 (finProdFinEquiv.symm i).2 q
    else if (finProdFinEquiv.symm i).1 = 4 then B4 (finProdFinEquiv.symm i).2 q
    else if (finProdFinEquiv.symm i).1 = 7 then B7 (finProdFinEquiv.symm i).2 q
    else Z (finProdFinEquiv.symm i).2 q

/-- Lines 99-108. -/
noncomputable def j_star (M : ArithModel) (k : ℤ) (X : BallMat .complex (3 * n) c) :
    Prog (BallMat .complex (9 * n) c × Bool) :=
  let x : Fin 3 → BallMat .complex n c := fun g p q => X (finProdFinEquiv (g, p)) q
  calls.scale (-(Complex.I * k) * fk k) (x 0) >>= fun a =>
  calls.scale (fk k) (x 1) >>= fun b =>
  calls.scale (fk k) (x 0) >>= fun c' =>
  calls.scale (Complex.I * k * fk k) (x 1) >>= fun d =>
  calls.scale (Complex.I / k) (x 2) >>= fun e =>
  pure (nineBlocks (subBalls M a.1 b.1) (subBalls M c'.1 d.1) e.1 (fun _ _ => zeroBall),
    a.2 || b.2 || c'.2 || d.2 || e.2)

/-- The exact result: blocks 1, 4, 7 of nine are the rows of `(N_k^-1)*` applied to the three parts. -/
noncomputable def jstar (k : ℤ) (X : Matrix (Fin (3 * n)) (Fin c) ℂ) : Matrix (Fin (9 * n)) (Fin c) ℂ :=
  fun i q =>
    let x := fun g : Fin 3 => X (finProdFinEquiv (g, (finProdFinEquiv.symm i).2)) q
    if (finProdFinEquiv.symm i).1 = 1 then -(Complex.I * k) * fk k * x 0 - fk k * x 1
    else if (finProdFinEquiv.symm i).1 = 4 then fk k * x 0 - Complex.I * k * fk k * x 1
    else if (finProdFinEquiv.symm i).1 = 7 then Complex.I / k * x 2
    else 0

lemma j_star_spec (M : ArithModel) {k : ℤ} {X : BallMat .complex (3 * n) c}
    {out : BallMat .complex (9 * n) c × Bool} (h : out ∈ j_star M k X) (hf : out.2 = false)
    {X0 : Matrix (Fin (3 * n)) (Fin c) ℂ} (hX : EnclosesMat X X0) : EnclosesMat out.1 (jstar k X0) := by
  unfold j_star at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨a, fa⟩, ha, ⟨b, fb⟩, hb, ⟨c', fc⟩, hc, ⟨d, fd⟩, hd, ⟨e, fe⟩, he, h⟩ := h
  subst h
  simp only [Bool.or_eq_false_iff] at hf
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
  have x : ∀ g : Fin 3, EnclosesMat (k := .complex) (fun p q => X (finProdFinEquiv (g, p)) q)
      (Matrix.of fun p q => X0 (finProdFinEquiv (g, p)) q) := fun g p q => hX _ _
  have A := ha rfl _ (x 0)
  have B := hb rfl _ (x 1)
  have C := hc rfl _ (x 0)
  have D := hd rfl _ (x 1)
  have E := he rfl _ (x 2)
  intro i q
  unfold nineBlocks jstar
  dsimp only
  split_ifs
  · exact subBalls_encloses M A B _ q
  · exact subBalls_encloses M C D _ q
  · exact E _ q
  · exact zeroBall_encloses

end Curl

/-- `jstar` is `J*` of the page: its three rows are `(N_k^-1)*`, for `N_k` with the rows
`(ik, -1, 0)`, `(1, ik, 0)`, `(0, 0, ik)`. -/
theorem jstar_rows_are_inverse_adjoint (k : ℤ) (hk : k ≠ 0) (h2 : k ^ 2 ≠ 1) :
    (!![Complex.I * k, -1, 0; 1, Complex.I * k, 0; 0, 0, Complex.I * k])ᴴ *
      !![-(Complex.I * k) * fk k, -(fk k), 0; fk k, -(Complex.I * k) * fk k, 0; 0, 0, Complex.I / k] = 1 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h2' : 1 - (k : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h2))
  have hf : fk k * (1 - (k : ℂ) ^ 2) = 1 := one_div_mul_cancel h2'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  all_goals first
    | ring1
    | linear_combination ((k : ℂ) ^ 2 * fk k) * Complex.I_sq + hf
    | linear_combination hf
    | (field_simp; done)
    | (field_simp; rw [Complex.I_sq]; ring1)
    | (field_simp; linear_combination (-1 : ℂ) * Complex.I_sq)

/-! ### `BandTerms.band_terms` -/

section Band
variable {J I mz nr pv pw ps t9 t3 n : ℕ} {d z : Fin J → ℕ} {ρ : Fin I → ℕ}

/-- The stored tables for one band mode. `j` runs over the own sources, `i` over the own rows that see the mode.
`LGlow j` is the table `LG_low[a]` of the harmonic `a` of the source `j`, and so on. -/
structure BandTables (J I mz nr pv pw ps : ℕ) (d z : Fin J → ℕ) (ρ : Fin I → ℕ) where
  CT : BallMat .complex 9 3
  LGlow : Fin J → BallMat .complex (9 * mz) pv
  V : ∀ j, BallMat .complex pv (d j + z j)
  Smult : Fin J → BallMat .complex (3 * mz) pw
  Omega : ∀ j, BallMat .complex pw (d j + z j)
  LGr : Fin J → BallMat .complex (3 * mz) ps
  LGv : Fin J → BallMat .complex (3 * mz) ps
  S : ∀ j, BallMat .complex ps (d j + z j)
  rowW : ∀ i, BallMat .complex (3 * nr) (ρ i)
  rowOr : ∀ i, BallMat .complex (3 * nr) (ρ i)
  rowO : ∀ i, BallMat .complex (3 * nr) (ρ i)

/-- The exact matrices. -/
structure BandExact (J I mz nr pv pw ps : ℕ) (d z : Fin J → ℕ) (ρ : Fin I → ℕ) where
  CT : Matrix (Fin 9) (Fin 3) ℂ
  LGlow : Fin J → Matrix (Fin (9 * mz)) (Fin pv) ℂ
  V : ∀ j, Matrix (Fin pv) (Fin (d j + z j)) ℂ
  Smult : Fin J → Matrix (Fin (3 * mz)) (Fin pw) ℂ
  Omega : ∀ j, Matrix (Fin pw) (Fin (d j + z j)) ℂ
  LGr : Fin J → Matrix (Fin (3 * mz)) (Fin ps) ℂ
  LGv : Fin J → Matrix (Fin (3 * mz)) (Fin ps) ℂ
  S : ∀ j, Matrix (Fin ps) (Fin (d j + z j)) ℂ
  rowW : ∀ i, Matrix (Fin (3 * nr)) (Fin (ρ i)) ℂ
  rowOr : ∀ i, Matrix (Fin (3 * nr)) (Fin (ρ i)) ℂ
  rowO : ∀ i, Matrix (Fin (3 * nr)) (Fin (ρ i)) ℂ

structure BandTables.Encloses (T : BandTables J I mz nr pv pw ps d z ρ)
    (E : BandExact J I mz nr pv pw ps d z ρ) : Prop where
  CT : EnclosesMat T.CT E.CT
  LGlow : ∀ j, EnclosesMat (T.LGlow j) (E.LGlow j)
  V : ∀ j, EnclosesMat (T.V j) (E.V j)
  Smult : ∀ j, EnclosesMat (T.Smult j) (E.Smult j)
  Omega : ∀ j, EnclosesMat (T.Omega j) (E.Omega j)
  LGr : ∀ j, EnclosesMat (T.LGr j) (E.LGr j)
  LGv : ∀ j, EnclosesMat (T.LGv j) (E.LGv j)
  S : ∀ j, EnclosesMat (T.S j) (E.S j)
  rowW : ∀ i, EnclosesMat (T.rowW i) (E.rowW i)
  rowOr : ∀ i, EnclosesMat (T.rowOr i) (E.rowOr i)
  rowO : ∀ i, EnclosesMat (T.rowO i) (E.rowO i)

/-- Lines 124-127. -/
noncomputable def sourceY0 (M : ArithModel) (k : ℤ) (T : BandTables J I mz nr pv pw ps d z ρ) (j : Fin J) :
    Prog (BallMat .complex (9 * mz) (d j + z j) × Bool) :=
  calls.mm (k := .complex) (T.LGlow j) (T.V j) >>= fun a =>
  calls.mm (k := .complex) (T.Smult j) (T.Omega j) >>= fun b =>
  curl_t T.CT b.1 >>= fun c =>
  calls.mm (k := .complex) (T.LGr j) (T.S j) >>= fun e =>
  j_star M k e.1 >>= fun g =>
  calls.scale (1 / 2) a.1 >>= fun h =>
  calls.scale (1 / 2) g.1 >>= fun h' =>
  pure (addBalls M (subBalls M h.1 c.1) h'.1, a.2 || b.2 || c.2 || e.2 || g.2 || h.2 || h'.2)

noncomputable def exactY0 (E : BandExact J I mz nr pv pw ps d z ρ) (k : ℤ) (j : Fin J) :
    Matrix (Fin (9 * mz)) (Fin (d j + z j)) ℂ :=
  (1 / 2 : ℂ) • (E.LGlow j * E.V j) - curlT E.CT (E.Smult j * E.Omega j) +
    (1 / 2 : ℂ) • jstar k (E.LGr j * E.S j)

lemma sourceY0_spec (M : ArithModel) {k : ℤ} {T : BandTables J I mz nr pv pw ps d z ρ} {j : Fin J}
    {E : BandExact J I mz nr pv pw ps d z ρ} (hT : T.Encloses E)
    {out : BallMat .complex (9 * mz) (d j + z j) × Bool} (h : out ∈ sourceY0 M k T j) (hf : out.2 = false) :
    EnclosesMat out.1 (exactY0 E k j) := by
  unfold sourceY0 at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨a, fa⟩, ha, ⟨b, fb⟩, hb, ⟨c, fc⟩, hc, ⟨e, fe⟩, he, ⟨g, fg⟩, hg, ⟨h1, f1⟩, m1, ⟨h2, f2⟩, m2, h⟩ := h
  subst h
  simp only [Bool.or_eq_false_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
  have A := (ha rfl _ _ (hT.LGlow j) (hT.V j)).1
  have B := (hb rfl _ _ (hT.Smult j) (hT.Omega j)).1
  have C := curl_t_spec hc rfl hT.CT B
  have D := (he rfl _ _ (hT.LGr j) (hT.S j)).1
  have G := j_star_spec M hg rfl D
  exact addBalls_encloses M (subBalls_encloses M (m1 rfl _ A) C) (m2 rfl _ G)

/-- Lines 130-131. -/
noncomputable def rowX0 (M : ArithModel) (k : ℤ) (T : BandTables J I mz nr pv pw ps d z ρ) (i : Fin I) :
    Prog (BallMat .complex (9 * nr) (ρ i) × Bool) :=
  curl_t T.CT (T.rowW i) >>= fun a => j_star M k (T.rowOr i) >>= fun b =>
  pure (addBalls M a.1 b.1, a.2 || b.2)

noncomputable def exactX0 (E : BandExact J I mz nr pv pw ps d z ρ) (k : ℤ) (i : Fin I) :
    Matrix (Fin (9 * nr)) (Fin (ρ i)) ℂ := curlT E.CT (E.rowW i) + jstar k (E.rowOr i)

lemma rowX0_spec (M : ArithModel) {k : ℤ} {T : BandTables J I mz nr pv pw ps d z ρ} {i : Fin I}
    {E : BandExact J I mz nr pv pw ps d z ρ} (hT : T.Encloses E)
    {out : BallMat .complex (9 * nr) (ρ i) × Bool} (h : out ∈ rowX0 M k T i) (hf : out.2 = false) :
    EnclosesMat out.1 (exactX0 E k i) := by
  unfold rowX0 at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨a, fa⟩, ha, ⟨b, fb⟩, hb, h⟩ := h
  subst h
  obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.1 hf
  exact addBalls_encloses M (curl_t_spec ha rfl hT.CT (hT.rowW i)) (j_star_spec M hb rfl (hT.rowOr i))

/-- Lines 140-142. -/
noncomputable def sourceY1 (M : ArithModel) (T : BandTables J I mz nr pv pw ps d z ρ) (j : Fin J) :
    Prog (BallMat .complex (9 * mz) (d j + z j) × Bool) :=
  calls.mm (k := .complex) (T.LGlow j) (T.V j) >>= fun a =>
  calls.mm (k := .complex) (T.Smult j) (T.Omega j) >>= fun b =>
  curl_t T.CT b.1 >>= fun c =>
  calls.scale (1 / 2) a.1 >>= fun h =>
  pure (subBalls M h.1 c.1, a.2 || b.2 || c.2 || h.2)

noncomputable def exactY1 (E : BandExact J I mz nr pv pw ps d z ρ) (j : Fin J) :
    Matrix (Fin (9 * mz)) (Fin (d j + z j)) ℂ :=
  (1 / 2 : ℂ) • (E.LGlow j * E.V j) - curlT E.CT (E.Smult j * E.Omega j)

lemma sourceY1_spec (M : ArithModel) {T : BandTables J I mz nr pv pw ps d z ρ} {j : Fin J}
    {E : BandExact J I mz nr pv pw ps d z ρ} (hT : T.Encloses E)
    {out : BallMat .complex (9 * mz) (d j + z j) × Bool} (h : out ∈ sourceY1 M T j) (hf : out.2 = false) :
    EnclosesMat out.1 (exactY1 E j) := by
  unfold sourceY1 at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨a, fa⟩, ha, ⟨b, fb⟩, hb, ⟨c, fc⟩, hc, ⟨h1, f1⟩, m1, h⟩ := h
  subst h
  simp only [Bool.or_eq_false_iff] at hf
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hf
  have A := (ha rfl _ _ (hT.LGlow j) (hT.V j)).1
  have B := (hb rfl _ _ (hT.Smult j) (hT.Omega j)).1
  exact subBalls_encloses M (m1 rfl _ A) (curl_t_spec hc rfl hT.CT B)

/-- Line 145. -/
noncomputable def sourceY2 (T : BandTables J I mz nr pv pw ps d z ρ) (j : Fin J) :
    Prog (BallMat .complex (3 * mz) (d j + z j) × Bool) :=
  calls.mm (k := .complex) (T.LGv j) (T.S j) >>= fun a =>
  calls.scale (1 / 2) a.1 >>= fun h => pure (h.1, a.2 || h.2)

lemma sourceY2_spec {T : BandTables J I mz nr pv pw ps d z ρ} {j : Fin J}
    {E : BandExact J I mz nr pv pw ps d z ρ} (hT : T.Encloses E)
    {out : BallMat .complex (3 * mz) (d j + z j) × Bool} (h : out ∈ sourceY2 T j) (hf : out.2 = false) :
    EnclosesMat out.1 ((1 / 2 : ℂ) • (E.LGv j * E.S j)) := by
  unfold sourceY2 at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨a, fa⟩, ha, ⟨h1, f1⟩, m1, h⟩ := h
  subst h
  obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.1 hf
  exact m1 rfl _ (ha rfl _ _ (hT.LGv j) (hT.S j)).1

/-- The columns of the square: the `(xi, x)` columns of the own sources, then the multipliers of the own rows. -/
def squareC {β : Type} {R : ℕ} (Y : ∀ j, Fin R → Fin (d j + z j) → β) (X : ∀ i, Fin R → Fin (ρ i) → β)
    (r : Fin R) : Fin ((∑ j, z j) + ∑ i, ρ i) → β :=
  Fin.addCases
    (fun c => Y (finSigmaFinEquiv.symm c).1 r (Fin.natAdd _ (finSigmaFinEquiv.symm c).2))
    (fun c => joinCols X r c)

def rowPlaces (u : ∀ i, Fin (ρ i) → Fin n) : Fin (∑ i, ρ i) → Fin n :=
  fun c => u (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2

def squarePlaces (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n) :
    Fin ((∑ j, z j) + ∑ i, ρ i) → Fin n :=
  Fin.addCases (fun c => xi (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) (rowPlaces u)

/-- Lines 159-197 for one summand, with `port_band = 0`. -/
noncomputable def summand (square leak : SquareCall) (alpha thetaB Lam : ℚ) {R T : ℕ}
    (Y : ∀ j, BallMat .complex R (d j + z j)) (Xlow : ∀ i, BallMat .complex R (ρ i))
    (Xtail : ∀ i, BallMat .complex T (ρ i)) (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n)
    (F : BallMat .complex n n) : Prog (BallMat .complex n n × Bool) :=
  if alpha = 0 then Prog.require (J = 0 ∧ I = 0) >>= fun _ => pure (F, false)
  else if J = 0 ∧ I = 0 then pure (F, false)
  else square R _ n (squareC Y Xlow) (squarePlaces xi u) (1 / (Lam * alpha)) F >>= fun a =>
    if I = 0 then pure a
    else leak T _ n (joinCols Xtail) (rowPlaces u) (1 / (Lam * alpha * (1 - thetaB))) a.1 >>= fun b =>
      pure (b.1, a.2 || b.2)

/-- What one summand subtracts: `f1 C1* C1 + f2 C2* C2` at the places. -/
noncomputable def term (alpha thetaB Lam : ℚ) {R T : ℕ} (Y : ∀ j, Matrix (Fin R) (Fin (d j + z j)) ℂ)
    (Xlow : ∀ i, Matrix (Fin R) (Fin (ρ i)) ℂ) (Xtail : ∀ i, Matrix (Fin T) (Fin (ρ i)) ℂ)
    (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Cells.scatter (squarePlaces xi u) (squarePlaces xi u) (((1 / (Lam * alpha) : ℚ) : ℂ) •
      ((Matrix.of (squareC Y Xlow))ᴴ * Matrix.of (squareC Y Xlow))) +
    Cells.scatter (rowPlaces u) (rowPlaces u) (((1 / (Lam * alpha * (1 - thetaB)) : ℚ) : ℂ) •
      ((Matrix.of (joinCols Xtail))ᴴ * Matrix.of (joinCols Xtail)))

lemma term_hermitian (alpha thetaB Lam : ℚ) {R T : ℕ} (Y : ∀ j, Matrix (Fin R) (Fin (d j + z j)) ℂ)
    (Xlow : ∀ i, Matrix (Fin R) (Fin (ρ i)) ℂ) (Xtail : ∀ i, Matrix (Fin T) (Fin (ρ i)) ℂ)
    (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n) :
    (term alpha thetaB Lam Y Xlow Xtail xi u).IsHermitian := by
  have h : ∀ {r c : ℕ} (a : Fin c → Fin n) (f : ℚ) (C : Matrix (Fin r) (Fin c) ℂ),
      (Cells.scatter a a ((f : ℂ) • (Cᴴ * C))).IsHermitian := by
    intro r c a f C
    refine Matrix.isHermitian_conjTranspose_mul_mul _ ?_
    have s : star (f : ℂ) = (f : ℂ) := by simp
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, s, (Matrix.isHermitian_conjTranspose_mul_self C).eq]
  exact (h _ _ _).add (h _ _ _)

lemma summand_spec {square leak : SquareCall} (hs : SubtractsSquare square) (hl : SubtractsSquare leak)
    {alpha thetaB Lam : ℚ} (hLam : 0 < Lam) (hal : 0 ≤ alpha) (hθ : thetaB < 1) {R T : ℕ}
    {Y : ∀ j, BallMat .complex R (d j + z j)} {Xlow : ∀ i, BallMat .complex R (ρ i)}
    {Xtail : ∀ i, BallMat .complex T (ρ i)} {xi : ∀ j, Fin (z j) → Fin n} {u : ∀ i, Fin (ρ i) → Fin n}
    {F : BallMat .complex n n} (inj : Function.Injective (squarePlaces xi u))
    {out : BallMat .complex n n × Bool} (h : out ∈ summand square leak alpha thetaB Lam Y Xlow Xtail xi u F)
    (hf : out.2 = false) {F0 : Matrix (Fin n) (Fin n) ℂ} {Y0 : ∀ j, Matrix (Fin R) (Fin (d j + z j)) ℂ}
    {Xl0 : ∀ i, Matrix (Fin R) (Fin (ρ i)) ℂ} {Xt0 : ∀ i, Matrix (Fin T) (Fin (ρ i)) ℂ} (hF : EnclosesMat F F0)
    (hY : ∀ j, EnclosesMat (Y j) (Y0 j)) (hX : ∀ i, EnclosesMat (Xlow i) (Xl0 i))
    (hXt : ∀ i, EnclosesMat (Xtail i) (Xt0 i)) :
    (alpha = 0 → J = 0 ∧ I = 0) ∧ EnclosesMat out.1 (F0 - term alpha thetaB Lam Y0 Xl0 Xt0 xi u) := by
  have noRows : I = 0 → (∑ i, ρ i) = 0 := fun h => by subst h; simp
  have noCols : J = 0 ∧ I = 0 → term alpha thetaB Lam Y0 Xl0 Xt0 xi u = 0 := fun ⟨hJ, hI⟩ => by
    have e1 : (∑ j, z j) + (∑ i, ρ i) = 0 := by rw [noRows hI]; subst hJ; simp
    unfold term
    rw [scatter_no_columns _ _ e1, scatter_no_columns _ _ (noRows hI), add_zero]
  have C1 : EnclosesMat (squareC Y Xlow) (Matrix.of (squareC Y0 Xl0)) := fun r c => by
    refine Fin.addCases (motive := fun c => (squareC Y Xlow r c).Encloses (Matrix.of (squareC Y0 Xl0) r c))
      (fun a => ?_) (fun b => ?_) c
    · simp only [squareC, Matrix.of_apply, Fin.addCases_left]; exact hY _ _ _
    · simp only [squareC, Matrix.of_apply, Fin.addCases_right]; exact hX _ _ _
  have upl : Function.Injective (rowPlaces (n := n) u) := by
    intro x y e
    have : squarePlaces xi u (Fin.natAdd _ x) = squarePlaces xi u (Fin.natAdd _ y) := by
      simp only [squarePlaces, Fin.addCases_right]; exact e
    exact Fin.natAdd_injective _ _ (inj this)
  unfold summand at h
  split_ifs at h with h0 hJI hI
  · obtain ⟨_, req, h⟩ := h
    rw [Prog.mem_pure] at h
    subst h
    exact ⟨fun _ => req, by rw [noCols req, sub_zero]; exact hF⟩
  · rw [Prog.mem_pure] at h
    subst h
    exact ⟨fun _ => hJI, by rw [noCols hJI, sub_zero]; exact hF⟩
  · obtain ⟨a, ha, h⟩ := h
    have apos : 0 < alpha := lt_of_le_of_ne hal (Ne.symm h0)
    have p1 : 0 < 1 / (Lam * alpha) := one_div_pos.2 (mul_pos hLam apos)
    have p2 : 0 < 1 / (Lam * alpha * (1 - thetaB)) := one_div_pos.2 (mul_pos (mul_pos hLam apos) (sub_pos.2 hθ))
    change out ∈ pure a at h
    rw [Prog.mem_pure] at h
    subst h
    refine ⟨fun c => absurd c h0, ?_⟩
    have e := hs _ _ _ _ _ _ _ _ ha hf inj p1 F0 _ hF C1
    unfold term
    rw [scatter_no_columns (rowPlaces u) _ (noRows hI), add_zero]
    exact e
  · obtain ⟨a, ha, h⟩ := h
    have apos : 0 < alpha := lt_of_le_of_ne hal (Ne.symm h0)
    have p1 : 0 < 1 / (Lam * alpha) := one_div_pos.2 (mul_pos hLam apos)
    have p2 : 0 < 1 / (Lam * alpha * (1 - thetaB)) := one_div_pos.2 (mul_pos (mul_pos hLam apos) (sub_pos.2 hθ))
    obtain ⟨b, hb, h⟩ := h
    rw [Prog.mem_pure] at h
    subst h
    obtain ⟨fa, fb⟩ := Bool.or_eq_false_iff.1 hf
    refine ⟨fun c => absurd c h0, ?_⟩
    have e := hs _ _ _ _ _ _ _ _ ha fa inj p1 F0 _ hF C1
    have C2 : EnclosesMat (joinCols Xtail) (Matrix.of (joinCols Xt0)) := fun r c => hXt _ _ _
    have e' := hl _ _ _ _ _ _ _ _ hb fb upl p2 _ _ e C2
    unfold term
    rw [← sub_sub]
    exact e'

/-- Lines 169-171 and 189-190: with share 0, or with no own source and no own row, a summand changes nothing. -/
lemma summand_same {square leak : SquareCall} {alpha thetaB Lam : ℚ} {R T : ℕ}
    {Y : ∀ j, BallMat .complex R (d j + z j)} {Xlow : ∀ i, BallMat .complex R (ρ i)}
    {Xtail : ∀ i, BallMat .complex T (ρ i)} {xi : ∀ j, Fin (z j) → Fin n} {u : ∀ i, Fin (ρ i) → Fin n}
    {F : BallMat .complex n n} {out : BallMat .complex n n × Bool}
    (h : out ∈ summand square leak alpha thetaB Lam Y Xlow Xtail xi u F) (c : alpha = 0 ∨ (J = 0 ∧ I = 0)) :
    out.1 = F := by
  unfold summand at h
  split_ifs at h with h0 hJI hI
  · obtain ⟨_, -, h⟩ := h
    rw [Prog.mem_pure] at h
    rw [h]
  · rw [Prog.mem_pure] at h
    rw [h]
  · exact absurd c (not_or.2 ⟨h0, hJI⟩)
  · exact absurd c (not_or.2 ⟨h0, hJI⟩)

/-- `band_terms`, lines 73-197, with `port_band = 0`. -/
noncomputable def BandTerms.band_terms (M : ArithModel) (square leak : SquareCall) (has_part_A : Bool) (k : ℤ)
    (r_low Lam_s : ℚ) (Lam_v : Option ℚ) (alpha thetaB : ℚ) (T : BandTables J I mz nr pv pw ps d z ρ)
    (lo9 : Fin (9 * mz) → Fin (9 * nr)) (hi9 : Fin t9 → Fin (9 * nr)) (lo3 : Fin (3 * mz) → Fin (3 * nr))
    (hi3 : Fin t3 → Fin (3 * nr)) (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n) (any_port : Prop)
    (rest : BallMat .complex n n → Prog (BallMat .complex n n × Bool)) (F : BallMat .complex n n) :
    Prog (BallMat .complex n n × Bool) :=
  if has_part_A then
    match Lam_v with
    | none =>
      Prog.require (¬(J = 0 ∧ I = 0) → k ≠ 0 ∧ k ^ 2 ≠ 1) >>= fun _ =>
      Prog.each (fun j => sourceY0 M k T j) >>= fun Y =>
      Prog.each (fun i => rowX0 M k T i) >>= fun X =>
      summand square leak alpha thetaB (r_low * Lam_s) (fun j => (Y j).1) (fun i => Cells.pick (X i).1 lo9 id)
        (fun i => Cells.pick (X i).1 hi9 id) xi u F >>= fun o =>
      pure (o.1, anyFault (fun j => (Y j).2) || anyFault (fun i => (X i).2) || o.2)
    | some Lv =>
      Prog.each (fun i => curl_t T.CT (T.rowW i)) >>= fun X =>
      Prog.each (fun j => sourceY1 M T j) >>= fun Y =>
      Prog.each (fun j => sourceY2 T j) >>= fun Z =>
      summand square leak alpha thetaB (r_low * Lam_s) (fun j => (Y j).1) (fun i => Cells.pick (X i).1 lo9 id)
        (fun i => Cells.pick (X i).1 hi9 id) xi u F >>= fun o1 =>
      summand square leak alpha thetaB (r_low * Lv) (fun j => (Z j).1) (fun i => Cells.pick (T.rowO i) lo3 id)
        (fun i => Cells.pick (T.rowO i) hi3 id) xi u o1.1 >>= fun o2 =>
      pure (o2.1, anyFault (fun i => (X i).2) || anyFault (fun j => (Y j).2) || anyFault (fun j => (Z j).2)
        || o1.2 || o2.2)
  else BandTerms._band_port_terms 0 any_port rest F

/-- What conclusion 1 of the page subtracts. -/
noncomputable def bandDelta (E : BandExact J I mz nr pv pw ps d z ρ) (k : ℤ) (r_low Lam_s : ℚ) (Lam_v : Option ℚ)
    (alpha thetaB : ℚ) (lo9 : Fin (9 * mz) → Fin (9 * nr)) (hi9 : Fin t9 → Fin (9 * nr))
    (lo3 : Fin (3 * mz) → Fin (3 * nr)) (hi3 : Fin t3 → Fin (3 * nr)) (xi : ∀ j, Fin (z j) → Fin n)
    (u : ∀ i, Fin (ρ i) → Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  match Lam_v with
  | none => term alpha thetaB (r_low * Lam_s) (fun j => exactY0 E k j)
      (fun i => (exactX0 E k i).submatrix lo9 id) (fun i => (exactX0 E k i).submatrix hi9 id) xi u
  | some Lv =>
      term alpha thetaB (r_low * Lam_s) (fun j => exactY1 E j)
        (fun i => (curlT E.CT (E.rowW i)).submatrix lo9 id) (fun i => (curlT E.CT (E.rowW i)).submatrix hi9 id) xi u
      + term alpha thetaB (r_low * Lv) (fun j => (1 / 2 : ℂ) • (E.LGv j * E.S j))
        (fun i => (E.rowO i).submatrix lo3 id) (fun i => (E.rowO i).submatrix hi3 id) xi u

end Band

/-- Conclusion 3 of the page is the first part: without part A nothing changes. The second part is the form with part
A: conclusion 1, then conclusion 2 (`out.1 = F`). Outside Lean: the test of lines 90-91, the store of `memoized` (a
stored product belongs to its key), and that `Fy`, `Hyy`, `y_touch` are not touched. -/
def BandTerms.band_terms.Contract (M : ArithModel) : Prop :=
  (∀ (square leak : SquareCall) (J I mz nr pv pw ps t9 t3 n : ℕ) (d z : Fin J → ℕ) (ρ : Fin I → ℕ)
    (T : BandTables J I mz nr pv pw ps d z ρ) (k : ℤ) (r_low Lam_s alpha thetaB : ℚ) (Lam_v : Option ℚ)
    (lo9 : Fin (9 * mz) → Fin (9 * nr)) (hi9 : Fin t9 → Fin (9 * nr)) (lo3 : Fin (3 * mz) → Fin (3 * nr))
    (hi3 : Fin t3 → Fin (3 * nr)) (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n) (any_port : Prop)
    (rest : BallMat .complex n n → Prog (BallMat .complex n n × Bool)) (F : BallMat .complex n n),
    ∀ out ∈ BandTerms.band_terms M square leak false k r_low Lam_s Lam_v alpha thetaB T lo9 hi9 lo3 hi3 xi u
      any_port rest F, out = (F, false)) ∧
  ∀ (square leak : SquareCall) (J I mz nr pv pw ps t9 t3 n : ℕ) (d z : Fin J → ℕ) (ρ : Fin I → ℕ)
    (T : BandTables J I mz nr pv pw ps d z ρ) (E : BandExact J I mz nr pv pw ps d z ρ) (k : ℤ)
    (r_low Lam_s alpha thetaB : ℚ) (Lam_v : Option ℚ) (lo9 : Fin (9 * mz) → Fin (9 * nr))
    (hi9 : Fin t9 → Fin (9 * nr)) (lo3 : Fin (3 * mz) → Fin (3 * nr)) (hi3 : Fin t3 → Fin (3 * nr))
    (xi : ∀ j, Fin (z j) → Fin n) (u : ∀ i, Fin (ρ i) → Fin n) (any_port : Prop)
    (rest : BallMat .complex n n → Prog (BallMat .complex n n × Bool)) (F : BallMat .complex n n)
    (F0 : Matrix (Fin n) (Fin n) ℂ),
    SubtractsSquare square → SubtractsSquare leak → T.Encloses E → EnclosesMat F F0 → F0.IsHermitian →
    0 < r_low → 0 < Lam_s → (∀ Lv, Lam_v = some Lv → 0 < Lv) → 0 ≤ alpha → thetaB < 1 →
    Function.Injective (squarePlaces xi u) →
    ∀ out ∈ BandTerms.band_terms M square leak true k r_low Lam_s Lam_v alpha thetaB T lo9 hi9 lo3 hi3 xi u
      any_port rest F, out.2 = false →
      (alpha = 0 → J = 0 ∧ I = 0) ∧
      EnclosesMat out.1 (F0 - bandDelta E k r_low Lam_s Lam_v alpha thetaB lo9 hi9 lo3 hi3 xi u) ∧
      (F0 - bandDelta E k r_low Lam_s Lam_v alpha thetaB lo9 hi9 lo3 hi3 xi u).IsHermitian ∧
      (0 < alpha → 0 < 1 / (r_low * Lam_s * alpha) ∧ 0 < 1 / (r_low * Lam_s * alpha * (1 - thetaB))) ∧
      (0 < alpha → ∀ Lv, Lam_v = some Lv →
        0 < 1 / (r_low * Lv * alpha) ∧ 0 < 1 / (r_low * Lv * alpha * (1 - thetaB))) ∧
      ((alpha = 0 ∨ (J = 0 ∧ I = 0)) → out.1 = F)

theorem BandTerms.band_terms.contract (M : ArithModel) : BandTerms.band_terms.Contract M := by
  refine ⟨?_, ?_⟩
  · intro square leak J I mz nr pv pw ps t9 t3 n d z ρ T k r_low Lam_s alpha thetaB Lam_v lo9 hi9 lo3 hi3 xi u
      any_port rest F out h
    have h' : out ∈ BandTerms._band_port_terms 0 any_port rest F := h
    exact BandTerms._band_port_terms.contract any_port rest F out h'
  intro square leak J I mz nr pv pw ps t9 t3 n d z ρ T E k r_low Lam_s alpha thetaB Lam_v lo9 hi9 lo3 hi3 xi u
    any_port rest F F0 hs hl hT hF hherm hr hLs hLv hal hθ inj out hout hfault
  have pos : 0 < alpha → 0 < 1 / (r_low * Lam_s * alpha) ∧ 0 < 1 / (r_low * Lam_s * alpha * (1 - thetaB)) :=
    fun a => ⟨one_div_pos.2 (mul_pos (mul_pos hr hLs) a),
      one_div_pos.2 (mul_pos (mul_pos (mul_pos hr hLs) a) (sub_pos.2 hθ))⟩
  have main : (alpha = 0 → J = 0 ∧ I = 0) ∧
      EnclosesMat out.1 (F0 - bandDelta E k r_low Lam_s Lam_v alpha thetaB lo9 hi9 lo3 hi3 xi u) ∧
      (bandDelta E k r_low Lam_s Lam_v alpha thetaB lo9 hi9 lo3 hi3 xi u).IsHermitian := by
    unfold BandTerms.band_terms at hout
    rw [if_pos rfl] at hout
    cases Lam_v with
    | none =>
      obtain ⟨_, -, Y, hY, X, hX, o, ho, h⟩ := hout
      rw [Prog.mem_pure] at h
      subst h
      simp only [Bool.or_eq_false_iff, anyFault_false] at hfault
      obtain ⟨⟨fY, fX⟩, fo⟩ := hfault
      have X' := fun i => rowX0_spec M hT (hX i) (fX i)
      obtain ⟨c0, enc⟩ := summand_spec hs hl (mul_pos hr hLs) hal hθ inj ho fo hF
        (fun j => sourceY0_spec M hT (hY j) (fY j)) (fun i => Cells.pick_encloses (X' i) lo9 id)
        (fun i => Cells.pick_encloses (X' i) hi9 id)
      exact ⟨c0, enc, term_hermitian _ _ _ _ _ _ _ _⟩
    | some Lv =>
      obtain ⟨X, hX, Y, hY, Z, hZ, o1, h1, o2, h2, h⟩ := hout
      rw [Prog.mem_pure] at h
      subst h
      simp only [Bool.or_eq_false_iff, anyFault_false] at hfault
      obtain ⟨⟨⟨⟨fX, fY⟩, fZ⟩, f1⟩, f2⟩ := hfault
      have X' := fun i => curl_t_spec (hX i) (fX i) hT.CT (hT.rowW i)
      obtain ⟨c0, enc1⟩ := summand_spec hs hl (mul_pos hr hLs) hal hθ inj h1 f1 hF
        (fun j => sourceY1_spec M hT (hY j) (fY j)) (fun i => Cells.pick_encloses (X' i) lo9 id)
        (fun i => Cells.pick_encloses (X' i) hi9 id)
      obtain ⟨-, enc2⟩ := summand_spec hs hl (mul_pos hr (hLv Lv rfl)) hal hθ inj h2 f2 enc1
        (fun j => sourceY2_spec hT (hZ j) (fZ j)) (fun i => Cells.pick_encloses (hT.rowO i) lo3 id)
        (fun i => Cells.pick_encloses (hT.rowO i) hi3 id)
      refine ⟨c0, ?_, (term_hermitian _ _ _ _ _ _ _ _).add (term_hermitian _ _ _ _ _ _ _ _)⟩
      unfold bandDelta
      rw [← sub_sub]
      exact enc2
  have posv : 0 < alpha → ∀ Lv, Lam_v = some Lv →
      0 < 1 / (r_low * Lv * alpha) ∧ 0 < 1 / (r_low * Lv * alpha * (1 - thetaB)) :=
    fun a Lv e => ⟨one_div_pos.2 (mul_pos (mul_pos hr (hLv Lv e)) a),
      one_div_pos.2 (mul_pos (mul_pos (mul_pos hr (hLv Lv e)) a) (sub_pos.2 hθ))⟩
  have same : (alpha = 0 ∨ (J = 0 ∧ I = 0)) → out.1 = F := by
    intro c
    unfold BandTerms.band_terms at hout
    rw [if_pos rfl] at hout
    cases Lam_v with
    | none =>
      obtain ⟨_, -, Y, -, X, -, o, ho, h⟩ := hout
      rw [Prog.mem_pure] at h
      subst h
      exact summand_same (out := o) ho c
    | some Lv =>
      obtain ⟨X, -, Y, -, Z, -, o1, h1, o2, h2, h⟩ := hout
      rw [Prog.mem_pure] at h
      subst h
      exact (summand_same h2 c).trans (summand_same h1 c)
  exact ⟨main.1, main.2.1, hherm.sub main.2.2, pos, posv, same⟩

/-- The assumptions of `band_terms.contract` can hold together (one source, no row, all tables 0). -/
example : ∃ (T : BandTables 1 0 1 1 1 1 1 (fun _ => 0) (fun _ => 1) (fun _ => 1))
    (E : BandExact 1 0 1 1 1 1 1 (fun _ => 0) (fun _ => 1) (fun _ => 1)),
    T.Encloses E ∧ Function.Injective (squarePlaces (n := 1) (z := fun _ : Fin 1 => 1) (ρ := fun _ : Fin 0 => 1)
      (fun _ _ => 0) (fun _ _ => 0)) := by
  have zz : ∀ {a b : ℕ}, EnclosesMat (k := .complex) (fun _ _ => zeroBall) (0 : Matrix (Fin a) (Fin b) ℂ) :=
    fun _ _ => zeroBall_encloses
  refine ⟨⟨fun _ _ => zeroBall, fun _ _ _ => zeroBall, fun _ _ _ => zeroBall, fun _ _ _ => zeroBall,
      fun _ _ _ => zeroBall, fun _ _ _ => zeroBall, fun _ _ _ => zeroBall, fun _ _ _ => zeroBall,
      fun _ _ _ => zeroBall, fun _ _ _ => zeroBall, fun _ _ _ => zeroBall⟩,
    ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => 0, fun _ => 0⟩,
    ⟨zz, fun _ => zz, fun _ => zz, fun _ => zz, fun _ => zz, fun _ => zz, fun _ => zz, fun _ => zz,
      fun _ => zz, fun _ => zz, fun _ => zz⟩, fun a b _ => Fin.ext ?_⟩
  have ha := a.isLt
  have hb := b.isLt
  simp at ha hb
  omega

/-! ### `Closings.close_sources` -/

/-- One entry of the list, lines 456-486: own sources `src`, `m` rows, the two column blocks of `B` for each source
(those of `y`, and those of `(xi, x)`), the port terms (positions, matrix; the factor is -1) and `eps`. -/
structure ClosingEntry (J N : ℕ) (d z : Fin J → ℕ) where
  ns : ℕ
  m : ℕ
  src : Fin ns → Fin J
  By : ∀ i, BallMat .complex m (d (src i))
  Bx : ∀ i, BallMat .complex m (z (src i))
  ports : List ((q : ℕ) × (Fin q → Fin N) × BallMat .complex m q)
  eps : Float64Val

/-- The exact matrices of an entry. -/
structure ClosingExact {J N : ℕ} {d z : Fin J → ℕ} (e : ClosingEntry J N d z) where
  By : ∀ i, Matrix (Fin e.m) (Fin (d (e.src i))) ℂ
  Bx : ∀ i, Matrix (Fin e.m) (Fin (z (e.src i))) ℂ
  P : ∀ p : (q : ℕ) × (Fin q → Fin N) × BallMat .complex e.m q, Matrix (Fin e.m) (Fin p.1) ℂ

/-- The balls enclose the exact matrices, and no port position occurs twice in one term. -/
structure ClosingExact.Holds {J N : ℕ} {d z : Fin J → ℕ} {e : ClosingEntry J N d z} (X : ClosingExact e) :
    Prop where
  By : ∀ i, EnclosesMat (e.By i) (X.By i)
  Bx : ∀ i, EnclosesMat (e.Bx i) (X.Bx i)
  P : ∀ p ∈ e.ports, EnclosesMat p.2.2 (X.P p)
  pos : ∀ p ∈ e.ports, Function.Injective p.2.1

open Classical in
/-- Lines 471, 474: copy the `(xi, x)` columns to their places. -/
noncomputable def copyX {β : Type} (o : β) {J N ns m : ℕ} {z : Fin J → ℕ} (x : ∀ j, Fin (z j) → Fin N)
    (src : Fin ns → Fin J) (B : ∀ i, Fin m → Fin (z (src i)) → β) (r : Fin m) (c : Fin N) : β :=
  if h : ∃ s : (i : Fin ns) × Fin (z (src i)), x (src s.1) s.2 = c then B h.choose.1 r h.choose.2 else o

open Classical in
/-- Lines 470, 475: the `y` columns of the mode `j`. -/
noncomputable def copyY {β : Type} (o : β) {J ns m : ℕ} {d : Fin J → ℕ} (src : Fin ns → Fin J)
    (B : ∀ i, Fin m → Fin (d (src i)) → β) (j : Fin J) (r : Fin m) (c : Fin (d j)) : β :=
  if h : ∃ i, src i = j then B h.choose r (Fin.cast (by rw [h.choose_spec]) c) else o

lemma copyX_encloses {J N ns m : ℕ} {z : Fin J → ℕ} (x : ∀ j, Fin (z j) → Fin N) (src : Fin ns → Fin J)
    {B : ∀ i, BallMat .complex m (z (src i))} {Bx : ∀ i, Matrix (Fin m) (Fin (z (src i))) ℂ}
    (h : ∀ i, EnclosesMat (B i) (Bx i)) (r : Fin m) (c : Fin N) :
    (copyX zeroBall x src B r c).Encloses (copyX 0 x src Bx r c) := by
  unfold copyX
  split_ifs
  · exact h _ _ _
  · exact zeroBall_encloses

lemma copyY_encloses {J ns m : ℕ} {d : Fin J → ℕ} (src : Fin ns → Fin J)
    {B : ∀ i, BallMat .complex m (d (src i))} {By : ∀ i, Matrix (Fin m) (Fin (d (src i))) ℂ}
    (h : ∀ i, EnclosesMat (B i) (By i)) (j : Fin J) (r : Fin m) (c : Fin (d j)) :
    (copyY zeroBall src B j r c).Encloses (copyY 0 src By j r c) := by
  unfold copyY
  split_ifs
  · exact h _ _ _
  · exact zeroBall_encloses

/-- With different places the copy puts each block where it belongs. -/
lemma copyX_hit {β : Type} (o : β) {J N ns m : ℕ} {z : Fin J → ℕ} {x : ∀ j, Fin (z j) → Fin N}
    (hx : Function.Injective fun s : (j : Fin J) × Fin (z j) => x s.1 s.2) {src : Fin ns → Fin J}
    (hs : Function.Injective src) (B : ∀ i, Fin m → Fin (z (src i)) → β) (r : Fin m) (i : Fin ns)
    (k : Fin (z (src i))) : copyX o x src B r (x (src i) k) = B i r k := by
  have h : ∃ s : (i : Fin ns) × Fin (z (src i)), x (src s.1) s.2 = x (src i) k := ⟨⟨i, k⟩, rfl⟩
  have inj : Function.Injective fun s : (i : Fin ns) × Fin (z (src i)) => x (src s.1) s.2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h'
    have e := @hx ⟨src a, b⟩ ⟨src c, d⟩ h'
    obtain ⟨e1, e2⟩ := Sigma.mk.inj e
    have ac : a = c := hs e1
    subst ac
    exact congrArg _ (eq_of_heq e2)
  have e : h.choose = ⟨i, k⟩ := inj h.choose_spec
  unfold copyX
  rw [dif_pos h, e]

lemma copyY_hit {β : Type} (o : β) {J ns m : ℕ} {d : Fin J → ℕ} {src : Fin ns → Fin J}
    (hs : Function.Injective src) (B : ∀ i, Fin m → Fin (d (src i)) → β) (i : Fin ns) (r : Fin m)
    (c : Fin (d (src i))) : copyY o src B (src i) r c = B i r c := by
  have h : ∃ i', src i' = src i := ⟨i, rfl⟩
  have key : ∀ i', i' = i → ∀ p : d (src i) = d (src i'), B i' r (Fin.cast p c) = B i r c := by
    intro i' e p
    subst e
    rfl
  unfold copyY
  rw [dif_pos h]
  exact key _ (hs h.choose_spec) _

section Closing
variable {J N n ne : ℕ} {d z : Fin J → ℕ} (E : Fin ne → ClosingEntry J N d z)

/-- The place of row `i` of entry `e` (line 461: the entries get disjoint ranges of rows, in order). -/
def rowOf (e : Fin ne) (i : Fin (E e).m) : Fin (∑ e, (E e).m) := finSigmaFinEquiv ⟨e, i⟩

/-- The entry and the row in it. -/
def entryRow (r : Fin (∑ e, (E e).m)) : (e : Fin ne) × Fin (E e).m := finSigmaFinEquiv.symm r

def allPorts : List ((e : Fin ne) × ((q : ℕ) × (Fin q → Fin N) × BallMat .complex (E e).m q)) :=
  (List.finRange ne).flatMap fun e => (E e).ports.map fun p => ⟨e, p⟩

lemma mem_allPorts {t} (h : t ∈ allPorts E) : t.2 ∈ (E t.1).ports := by
  unfold allPorts at h
  obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact hp

/-- Lines 451-475: `C` before the port terms. -/
noncomputable def C0 (x : ∀ j, Fin (z j) → Fin N) : BallMat .complex (∑ e, (E e).m) N := fun r c =>
  copyX zeroBall x (E (entryRow E r).1).src (E (entryRow E r).1).Bx (entryRow E r).2 c

/-- `Y`, the columns of the mode `j`. -/
noncomputable def Yb (j : Fin J) : BallMat .complex (∑ e, (E e).m) (d j) := fun r c =>
  copyY zeroBall (E (entryRow E r).1).src (E (entryRow E r).1).By j (entryRow E r).2 c

/-- Lines 476-478. -/
noncomputable def portStep (s : BallMat .complex (∑ e, (E e).m) N × Bool)
    (t : (e : Fin ne) × ((q : ℕ) × (Fin q → Fin N) × BallMat .complex (E e).m q)) :
    Prog (BallMat .complex (∑ e, (E e).m) N × Bool) :=
  calls.accumulate s.1 (rowOf E t.1) t.2.2.1 t.2.2.2 (-1) >>= fun a => pure (a.1, s.2 || a.2)

/-- The exact matrix `C`. -/
noncomputable def exactC (x : ∀ j, Fin (z j) → Fin N) (X : ∀ e, ClosingExact (E e)) :
    Matrix (Fin (∑ e, (E e).m)) (Fin N) ℂ :=
  Matrix.of (fun r c => copyX 0 x (E (entryRow E r).1).src (X (entryRow E r).1).Bx (entryRow E r).2 c) +
    ((allPorts E).map fun t =>
      Cells.scatter (rowOf E t.1) t.2.2.1 (((-1 : ℝ) : ℂ) • (X t.1).P t.2)).sum

/-- The exact matrix `Y_j`. -/
noncomputable def exactY (X : ∀ e, ClosingExact (E e)) (j : Fin J) :
    Matrix (Fin (∑ e, (E e).m)) (Fin (d j)) ℂ :=
  Matrix.of fun r c => copyY 0 (E (entryRow E r).1).src (X (entryRow E r).1).By j (entryRow E r).2 c

lemma rowOf_injective (e : Fin ne) : Function.Injective (rowOf E e) := fun a b h => by
  have t : (⟨e, a⟩ : (e : Fin ne) × Fin (E e).m) = ⟨e, b⟩ := finSigmaFinEquiv.injective h
  exact eq_of_heq (Sigma.mk.inj t).2

lemma ports_fold (X : ∀ e, ClosingExact (E e)) :
    ∀ (l : List ((e : Fin ne) × ((q : ℕ) × (Fin q → Fin N) × BallMat .complex (E e).m q)))
      (T : BallMat .complex (∑ e, (E e).m) N) (b : Bool) out, out ∈ l.foldlM (portStep E) (T, b) →
      out.2 = false →
      (∀ t ∈ l, EnclosesMat t.2.2.2 ((X t.1).P t.2) ∧ Function.Injective t.2.2.1) →
      b = false ∧ ∀ T0, EnclosesMat T T0 → EnclosesMat out.1 (T0 +
        (l.map fun t => Cells.scatter (rowOf E t.1) t.2.2.1 (((-1 : ℝ) : ℂ) • (X t.1).P t.2)).sum) := by
  intro l
  induction l with
  | nil =>
    intro T b out h hf _
    rw [List.foldlM_nil, Prog.mem_pure] at h
    subst h
    exact ⟨hf, fun T0 hT => by simpa using hT⟩
  | cons t l ih =>
    intro T b out h hf hl
    rw [List.foldlM_cons] at h
    obtain ⟨s, ⟨⟨A, fa⟩, ha, hs⟩, h⟩ := h
    rw [Prog.mem_pure] at hs
    subst hs
    obtain ⟨hb, hA⟩ := ih A (b || fa) out h hf fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')
    obtain ⟨b0, fa0⟩ := Bool.or_eq_false_iff.1 hb
    refine ⟨b0, fun T0 hT => ?_⟩
    obtain ⟨enc, inj⟩ := hl t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact hA _ (acc_encloses ha fa0 (rowOf_injective E t.1) inj hT enc)

end Closing

/-! #### The weights -/

open Classical in
/-- `clamp(min=1e-300)`. -/
noncomputable def clampMin (M : ArithModel) (S : Float64Val) : Float64Val :=
  if S.lt (lit M (1 / 10 ^ 300)) then lit M (1 / 10 ^ 300) else S

/-- Line 484: `1 / (nu / S * (1 - 2^-20) + 2^-40)`. -/
noncomputable def weight (M : ArithModel) (S ν : Float64Val) : Float64Val :=
  M.div_rn float64One (M.add_rn (M.mul_rn (M.div_rn ν (clampMin M S)) (lit M (1 - 2 ^ (-20 : ℤ))))
    (lit M (2 ^ (-40 : ℤ))))

open Classical in
/-- Line 494: `torch.where(W > 0, 1 / W, 0.)`. -/
noncomputable def share (M : ArithModel) (w : Float64Val) : Float64Val :=
  if float64Zero.lt w then M.div_rn float64One w else float64Zero

private lemma tree_ge (M : ArithModel) (T : SumTree) (hl : ∀ v ∈ T.leafVals, NonNegOrInf v) :
    NonNegOrInf (T.evalRN M) ∧
      ((T.evalRN M).IsFin → ∀ v ∈ T.leafVals, v.IsFin ∧ v.val ≤ (T.evalRN M).val) := by
  induction T with
  | leaf v =>
    refine ⟨hl v (by simp [SumTree.leafVals]), fun hf w hw => ?_⟩
    simp only [SumTree.leafVals, List.mem_singleton] at hw
    subst hw
    exact ⟨hf, le_rfl⟩
  | add t1 t2 ih1 ih2 =>
    obtain ⟨a1, b1⟩ := ih1 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    obtain ⟨a2, b2⟩ := ih2 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    have e : SumTree.evalRN M (t1.add t2) = M.add_rn (t1.evalRN M) (t2.evalRN M) := rfl
    rw [e]
    refine ⟨nonNegOrInf_add_rn M a1 a2, fun hf v hv => ?_⟩
    have hab := add_rn_isFin_args M hf
    have n1 := a1.2 hab.1
    have n2 := a2.2 hab.2
    have g1 : (t1.evalRN M).val ≤ (M.add_rn (t1.evalRN M) (t2.evalRN M)).val := by
      rw [add_rn_val M hf]
      exact le_rn_of_le M (isFloat64Unbounded_val hab.1) (le_add_of_nonneg_right n2)
    have g2 : (t2.evalRN M).val ≤ (M.add_rn (t1.evalRN M) (t2.evalRN M)).val := by
      rw [add_rn_val M hf]
      exact le_rn_of_le M (isFloat64Unbounded_val hab.2) (le_add_of_nonneg_left n1)
    simp only [SumTree.leafVals, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ⟨(b1 hab.1 v hv).1, (b1 hab.1 v hv).2.trans g1⟩
    · exact ⟨(b2 hab.2 v hv).1, (b2 hab.2 v hv).2.trans g2⟩

/-- A finite sum of terms `≥ 0` is not below any of them. -/
private lemma sum_ge (M : ArithModel) {J : ℕ} {x : Fin J → Float64Val} {S : Float64Val} (h : S ∈ torch.sum M x)
    (hx : ∀ i, NonNegOrInf (x i)) (hf : S.IsFin) (j : Fin J) : (x j).IsFin ∧ (x j).val ≤ S.val := by
  rcases h with h | ⟨h0, -⟩
  · obtain ⟨T, hp, rfl⟩ := h
    refine (tree_ge M T fun v hv => ?_).2 hf _ (hp.mem_iff.2 (List.mem_ofFn.2 ⟨j, rfl⟩))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv)
    exact hx i
  · subst h0; exact j.elim0

private lemma round_in (M : ArithModel) {lo x hi : ℝ} (hlo : IsFloat64Unbounded lo) (hhi : IsFloat64Unbounded hi)
    (lo0 : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (hiO : hi ≤ omegaMax) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ lo ≤ (roundRNVal M.rn M.rn_mem x).val ∧
      (roundRNVal M.rn M.rn_mem x).val ≤ hi := by
  have a := le_rn_of_le M hlo h1
  have b := rn_le_of_le M hhi h2
  have f : (roundRNVal M.rn M.rn_mem x).IsFin :=
    (roundRNVal_isFin_iff M).2 (by rw [abs_of_nonneg (lo0.trans a)]; exact b.trans hiO)
  rw [roundRNVal_val M f]
  exact ⟨f, a, b⟩

private lemma weight_nan (M : ArithModel) (c1 c2 : Float64Val) :
    M.div_rn float64One (M.add_rn (M.mul_rn .nan c1) c2) = .nan := by
  have h1 : M.mul_rn .nan c1 = .nan := by rw [M.mul_rn_eq]; cases c1 <;> rfl
  have h2 : M.add_rn .nan c2 = .nan := by rw [M.add_rn_eq]; cases c2 <;> rfl
  rw [h1, h2, M.div_rn_nan_right]

/-- A finite weight lies between 1 and 2^40. -/
private lemma weight_bounds (M : ArithModel) {S ν : Float64Val} (hν : NonNegOrInf ν) (hS : NonNegOrInf S)
    (hle : S.IsFin → ν.IsFin ∧ ν.val ≤ S.val) (hfin : (weight M S ν).IsFin) :
    1 ≤ (weight M S ν).val ∧ (weight M S ν).val ≤ 2 ^ 40 := by
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
    rw [zpow_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
    rw [this, show (1022 : ℤ) = ((10 * 100 + 22 : ℕ) : ℤ) from rfl, zpow_natCast, pow_add, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by norm_num) _).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have tinyO : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) (le_trans one_le_two two_le_omegaMax)
  obtain ⟨cf, cv⟩ := lit_val M tinyO
  have cpos : 0 < (lit M (1 / 10 ^ 300)).val := by
    rw [cv]
    exact lt_of_lt_of_le (zpow_pos two_pos _) (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) tiny)
  have quot : (M.div_rn ν (clampMin M S)).IsFin ∧ 0 ≤ (M.div_rn ν (clampMin M S)).val ∧
      (M.div_rn ν (clampMin M S)).val ≤ 1 := by
    by_cases hSf : S.IsFin
    · obtain ⟨νf, νle⟩ := hle hSf
      have ν0 := hν.2 νf
      have big : (clampMin M S).IsFin ∧ 0 < (clampMin M S).val ∧ ν.val ≤ (clampMin M S).val := by
        unfold clampMin
        obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin hSf
        obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cf
        split_ifs with h
        · refine ⟨cf, cpos, νle.trans ?_⟩
          rw [ea, eb] at h ⊢
          exact le_of_lt (show a < b from h)
        · rw [ea, eb] at h
          rw [eb] at cpos
          have ba : b ≤ a := not_lt.1 (show ¬ a < b from h)
          refine ⟨hSf, ?_, νle⟩
          rw [ea]
          exact lt_of_lt_of_le cpos ba
      obtain ⟨bf, bpos, ble⟩ := big
      have q01 : ν.val / (clampMin M S).val ≤ 1 := (div_le_one bpos).2 ble
      have q00 : 0 ≤ ν.val / (clampMin M S).val := div_nonneg ν0 bpos.le
      rw [div_rn_finite M νf bf bpos.ne']
      exact round_in M isFloat64Unbounded_zero isFloat64Unbounded_one le_rfl q00 q01
        (le_trans one_le_two two_le_omegaMax)
    · have nanCase : M.div_rn ν (clampMin M S) = .nan → False := fun e => by
        unfold weight at hfin
        rw [e, weight_nan] at hfin
        exact hfin.elim
      rcases S with ⟨a, ha⟩ | _ | _ | _
      · exact absurd trivial hSf
      · have cl : clampMin M .posInf = .posInf := by
          unfold clampMin
          rw [if_neg]
          obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cf
          rw [eb]
          exact fun h => h
        rcases ν with ⟨b, hb⟩ | _ | _ | _
        · rw [cl, M.div_rn_fin_posInf]
          exact ⟨trivial, le_rfl, zero_le_one⟩
        · exact (nanCase (by rw [cl, M.div_rn_posInf_posInf])).elim
        · exact absurd rfl hν.1
        · exact (nanCase (by rw [M.div_rn_nan_left])).elim
      · exact absurd rfl hS.1
      · have cl : clampMin M .nan = .nan := by
          unfold clampMin
          rw [if_neg]
          obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cf
          rw [eb]
          exact fun h => h
        exact (nanCase (by rw [cl, M.div_rn_nan_right])).elim
  obtain ⟨qf, q0, q1⟩ := quot
  have c1O : |(1 : ℝ) - 2 ^ (-20 : ℤ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) two_le_omegaMax
  obtain ⟨c1f, c1v⟩ := lit_val M c1O
  have c1lo : 0 ≤ (lit M (1 - 2 ^ (-20 : ℤ))).val := by rw [c1v]; exact rn_nonneg M (by norm_num)
  have mid : IsFloat64Unbounded (1 - (2 : ℝ) ^ (-21 : ℤ)) :=
    ⟨2 ^ 21 - 1, -21, by norm_num, by norm_num, by norm_num [zpow_neg]⟩
  have c1hi : (lit M (1 - 2 ^ (-20 : ℤ))).val ≤ 1 - 2 ^ (-21 : ℤ) := by
    rw [c1v]; exact rn_le_of_le M mid (by norm_num)
  have c2O : |(2 : ℝ) ^ (-40 : ℤ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) two_le_omegaMax
  obtain ⟨c2f, c2v⟩ := lit_val M c2O
  rw [rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))] at c2v
  unfold weight at hfin ⊢
  have prod : (M.mul_rn (M.div_rn ν (clampMin M S)) (lit M (1 - 2 ^ (-20 : ℤ)))).IsFin ∧
      0 ≤ (M.mul_rn (M.div_rn ν (clampMin M S)) (lit M (1 - 2 ^ (-20 : ℤ)))).val ∧
      (M.mul_rn (M.div_rn ν (clampMin M S)) (lit M (1 - 2 ^ (-20 : ℤ)))).val ≤ 1 - 2 ^ (-21 : ℤ) := by
    rw [mul_rn_finite M qf c1f]
    have h := round_in M (x := (M.div_rn ν (clampMin M S)).val * (lit M (1 - 2 ^ (-20 : ℤ))).val)
      isFloat64Unbounded_zero (isFloat64Unbounded_val c1f) le_rfl (mul_nonneg q0 c1lo)
      (mul_le_of_le_one_left c1lo q1) ((le_abs_self _).trans (abs_val_le_omegaMax c1f))
    exact ⟨h.1, h.2.1, h.2.2.trans c1hi⟩
  obtain ⟨pf, p0, p1⟩ := prod
  set m := M.mul_rn (M.div_rn ν (clampMin M S)) (lit M (1 - 2 ^ (-20 : ℤ))) with hm
  have sum : (M.add_rn m (lit M (2 ^ (-40 : ℤ)))).IsFin ∧
      (2 : ℝ) ^ (-40 : ℤ) ≤ (M.add_rn m (lit M (2 ^ (-40 : ℤ)))).val ∧
      (M.add_rn m (lit M (2 ^ (-40 : ℤ)))).val ≤ 1 := by
    rw [add_rn_finite M pf c2f, c2v]
    refine round_in M (isFloat64Unbounded_zpow (by norm_num)) isFloat64Unbounded_one (by positivity)
      (le_add_of_nonneg_left p0) ?_ (le_trans one_le_two two_le_omegaMax)
    have : (2 : ℝ) ^ (-40 : ℤ) ≤ 2 ^ (-21 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    linarith only [p1, this]
  obtain ⟨sf, s0, s1⟩ := sum
  set s := M.add_rn m (lit M (2 ^ (-40 : ℤ))) with hs
  have spos : 0 < s.val := lt_of_lt_of_le (zpow_pos two_pos _) s0
  have one_v : float64One.val = 1 := rfl
  rw [div_rn_finite M (show float64One.IsFin from trivial) sf spos.ne', one_v]
  have lo : 1 ≤ 1 / s.val := (le_div_iff₀ spos).2 (by rwa [one_mul])
  have hi : 1 / s.val ≤ 2 ^ (40 : ℤ) := by
    rw [div_le_iff₀ spos]
    have := mul_le_mul_of_nonneg_left s0 (show (0 : ℝ) ≤ 2 ^ (40 : ℤ) by positivity)
    rwa [← zpow_add₀ two_ne_zero, show (40 : ℤ) + -40 = 0 from rfl, zpow_zero] at this
  have h := round_in M (x := 1 / s.val) isFloat64Unbounded_one (isFloat64Unbounded_zpow (e := 40) (by norm_num))
    zero_le_one lo hi (two_zpow_le_omegaMax (by norm_num))
  refine ⟨h.2.1, h.2.2.trans (le_of_eq ?_)⟩
  norm_num

/-- The test of line 494 gives `sum 1 / w < 1` over the sources of a row. -/
private lemma shares_below (M : ArithModel) {J : ℕ} (hJ : J < 1024) (w : Fin J → Float64Val) (P : Finset (Fin J))
    (hP : ∀ j ∈ P, (w j).IsFin ∧ 1 ≤ (w j).val ∧ (w j).val ≤ 2 ^ 40) (hout : ∀ j ∉ P, w j = float64Zero)
    {T : Float64Val} (hT : T ∈ torch.sum M fun j => share M (w j))
    (test : T.le (lit M (1 - 2 ^ (-30 : ℤ)))) : ∑ j ∈ P, 1 / (w j).val < 1 := by
  rcases Nat.eq_zero_or_pos J with h0 | hJ0
  · subst h0
    rw [Finset.eq_empty_of_isEmpty P, Finset.sum_empty]
    exact one_pos
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have key : ∀ j ∈ P, (share M (w j)).IsFin ∧ (1 - u) * (1 / (w j).val) ≤ (share M (w j)).val := by
    intro j hj
    obtain ⟨wf, w1, w40⟩ := hP j hj
    have wpos : 0 < (w j).val := lt_of_lt_of_le one_pos w1
    have gt : float64Zero.lt (w j) := by
      obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin wf
      rw [ea] at wpos ⊢
      exact wpos
    have lo : (2 : ℝ) ^ (-40 : ℤ) ≤ 1 / (w j).val := by
      rw [zpow_neg, ← one_div]
      exact one_div_le_one_div_of_le wpos (by exact_mod_cast w40)
    have hi : 1 / (w j).val ≤ 1 := (div_le_one wpos).2 w1
    have r := round_in M (x := 1 / (w j).val) (isFloat64Unbounded_zpow (e := -40) (by norm_num))
      isFloat64Unbounded_one (by positivity) lo hi (le_trans one_le_two two_le_omegaMax)
    have one_v : float64One.val = 1 := rfl
    have e : share M (w j) = roundRNVal M.rn M.rn_mem (1 / (w j).val) := by
      unfold share
      rw [if_pos gt, div_rn_finite M (show float64One.IsFin from trivial) wf wpos.ne', one_v]
    refine ⟨by rw [e]; exact r.1, ?_⟩
    rw [e, roundRNVal_val M r.1]
    exact rn_ge_of_normal M ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans lo)
  have other : ∀ j ∉ P, share M (w j) = float64Zero := fun j hj => by
    unfold share
    rw [hout j hj, if_neg]
    exact fun h => lt_irrefl (0 : ℝ) h
  have nn : ∀ j, NonNegOrInf (share M (w j)) := fun j => by
    by_cases hj : j ∈ P
    · obtain ⟨sf, sv⟩ := key j hj
      obtain ⟨-, w1, -⟩ := hP j hj
      exact nonNegOrInf_of_fin sf (le_trans (mul_nonneg v0 (one_div_nonneg.2 (zero_le_one.trans w1))) sv)
    · rw [other j hj]; exact nonNegOrInf_zero
  obtain ⟨T0, low⟩ := torch.sum_lower M hT nn
  have cO : |(1 : ℝ) - 2 ^ (-30 : ℤ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) two_le_omegaMax
  obtain ⟨cf, cv⟩ := lit_val M cO
  have cfl : IsFloat64Unbounded (1 - (2 : ℝ) ^ (-30 : ℤ)) :=
    ⟨2 ^ 30 - 1, -30, by norm_num, by norm_num, by norm_num [zpow_neg]⟩
  rw [rn_of_unbounded M cfl] at cv
  have Tle : T.IsFin ∧ T.val ≤ 1 - 2 ^ (-30 : ℤ) := by
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cf
    rw [eb] at test cv
    change b = _ at cv
    rcases T with ⟨a, ha⟩ | _ | _ | _
    · exact ⟨trivial, le_trans (show a ≤ b from test) cv.le⟩
    · exact (test : False).elim
    · exact absurd rfl T0.1
    · exact (test : False).elim
  have sumS : (1 - u) * ∑ j ∈ P, 1 / (w j).val ≤ ∑ j, (share M (w j)).val := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j hj => (key j hj).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun j _ _ => (nn j).2 ((low Tle.1).1 j))
  have main : (1 - u) ^ J * ∑ j ∈ P, 1 / (w j).val ≤ 1 - 2 ^ (-30 : ℤ) := by
    have e : (1 - u) ^ J = (1 - u) ^ (J - 1) * (1 - u) := by
      rw [← pow_succ]; congr 1; omega
    rw [e, mul_assoc]
    exact (mul_le_mul_of_nonneg_left sumS (pow_nonneg v0 _)).trans ((low Tle.1).2.trans Tle.2)
  have big : 1 - 2 ^ (-30 : ℤ) < (1 - u) ^ J := by
    refine lt_of_lt_of_le ?_ (bernoulli_one_sub_u J)
    have h1 : (J : ℝ) ≤ 1023 := by exact_mod_cast Nat.le_of_lt_succ hJ
    have h2 := mul_le_mul_of_nonneg_right h1 u0
    have h3 : (1023 : ℝ) * u < 2 ^ (-30 : ℤ) := by rw [u_eq]; norm_num
    linarith only [h2, h3]
  by_contra hge
  have := mul_le_mul_of_nonneg_left (not_lt.1 hge) (pow_nonneg v0 J)
  rw [mul_one] at this
  exact absurd (this.trans main) (not_le.2 big)

/-! #### The products -/

def shiftCol (N a : ℕ) : Fin (N - a) → Fin N := fun c => ⟨a + c.val, by have := c.isLt; omega⟩

/-- Lines 502-505: one strip of columns. -/
noncomputable def stripStep {R N n : ℕ} (C : BallMat .complex R N) (col : Fin N → Fin n) (strip : ℕ) (f : ℝ)
    (s : BallMat .complex n n × Bool) (t : ℕ) : Prog (BallMat .complex n n × Bool) :=
  calls.hm (fun r c => C r (shiftCol N (t * strip) c))
      (fun r (c : Fin (min strip (N - t * strip))) => C r (shiftCol N (t * strip) (Fin.castLE (min_le_right _ _) c)))
    >>= fun P =>
  calls.accumulate s.1 (fun c => col (shiftCol N (t * strip) c))
      (fun c => col (shiftCol N (t * strip) (Fin.castLE (min_le_right _ _) c))) P.1 (-f)
    >>= fun a => pure (a.1, s.2 || P.2 || a.2)

private lemma strip_spec {R N n : ℕ} {C : BallMat .complex R N} {col : Fin N → Fin n} (hc : Function.Injective col)
    {strip : ℕ} {f : ℝ} {s out : BallMat .complex n n × Bool} {t : ℕ} (h : out ∈ stripStep C col strip f s t)
    (hf : out.2 = false) {Z : Matrix (Fin R) (Fin N) ℂ} (hZ : EnclosesMat C Z) :
    s.2 = false ∧
    (∀ u v, (∀ p q : Fin N, col p = u → col q = v → t * strip ≤ p.val → t * strip ≤ q.val →
        q.val < t * strip + strip → False) → out.1 u v = s.1 u v) ∧
    ∀ p q : Fin N, t * strip ≤ p.val → t * strip ≤ q.val → q.val < t * strip + strip →
      ∀ y, (s.1 (col p) (col q)).Encloses y →
        (out.1 (col p) (col q)).Encloses (y + ((-f : ℝ) : ℂ) * (Zᴴ * Z) p q) := by
  obtain ⟨⟨P, fp⟩, hP, ⟨A, fa⟩, hA, h⟩ := h
  rw [Prog.mem_pure] at h
  subst h
  simp only [Bool.or_eq_false_iff] at hf
  obtain ⟨⟨fs, rfl⟩, rfl⟩ := hf
  have enc := hP rfl (Z.submatrix id (shiftCol N (t * strip)))
    (Z.submatrix id fun c : Fin (min strip (N - t * strip)) =>
      shiftCol N (t * strip) (Fin.castLE (min_le_right _ _) c))
    (fun r c => hZ _ _) (fun r c => hZ _ _)
  have sinj : Function.Injective (shiftCol N (t * strip)) := fun a b e => by
    have := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel this)
  obtain ⟨keep, add⟩ := hA rfl (hc.comp sinj)
    (hc.comp (sinj.comp (Fin.castLE_injective (min_le_right _ _))))
  refine ⟨fs, fun u v hu => ?_, fun p q hp hq1 hq2 y hy => ?_⟩
  · refine keep u v ?_
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨⟨a, ea⟩, ⟨b, eb⟩⟩ := hcon
    have hb := b.isLt
    exact hu _ _ ea eb (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (lt_of_lt_of_le hb (min_le_left _ _)) _)
  · have pN := p.isLt
    have qN := q.isLt
    let a : Fin (N - t * strip) := ⟨p.val - t * strip, by omega⟩
    let b : Fin (min strip (N - t * strip)) := ⟨q.val - t * strip, by omega⟩
    have ea : shiftCol N (t * strip) a = p := Fin.ext (by change t * strip + (p.val - t * strip) = p.val; omega)
    have eb : shiftCol N (t * strip) (Fin.castLE (min_le_right _ _) b) = q :=
      Fin.ext (by change t * strip + (q.val - t * strip) = q.val; omega)
    have h := add a b ((Zᴴ * Z) p q) y
    simp only [ea, eb] at h
    refine h ?_ hy
    have := enc a b
    rw [Matrix.mul_apply] at this ⊢
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, ea, eb] at this ⊢
    exact this

private lemma strips_spec {R N n : ℕ} {C : BallMat .complex R N} {col : Fin N → Fin n} (hc : Function.Injective col)
    {strip : ℕ} (hw : 0 < strip) {f : ℝ} {F : BallMat .complex n n} {out : BallMat .complex n n × Bool}
    (h : out ∈ (List.range ((N + strip - 1) / strip)).foldlM (stripStep C col strip f) (F, false))
    (hf : out.2 = false) {Z : Matrix (Fin R) (Fin N) ℂ} (hZ : EnclosesMat C Z) :
    (∀ u v, (∀ p q : Fin N, col p = u → col q = v → q.val / strip * strip ≤ p.val → False) →
      out.1 u v = F u v) ∧
    ∀ p q : Fin N, q.val / strip * strip ≤ p.val → ∀ y, (F (col p) (col q)).Encloses y →
      (out.1 (col p) (col q)).Encloses (y + ((-f : ℝ) : ℂ) * (Zᴴ * Z) p q) := by
  have inv := Prog.foldlM_inv (f := stripStep C col strip f) (fun l (s : BallMat .complex n n × Bool) =>
    s.2 = false →
      (∀ u v, (∀ p q : Fin N, col p = u → col q = v → q.val / strip ∈ l → q.val / strip * strip ≤ p.val → False) →
        s.1 u v = F u v) ∧
      ∀ p q : Fin N, q.val / strip ∈ l → q.val / strip * strip ≤ p.val → ∀ y, (F (col p) (col q)).Encloses y →
        (s.1 (col p) (col q)).Encloses (y + ((-f : ℝ) : ℂ) * (Zᴴ * Z) p q))
    (List.range ((N + strip - 1) / strip)) (F, false) out
    (fun l₁ x l₂ t t' hl ih ht' hf' => by
      obtain ⟨-, -, nx⟩ := range_split hl
      obtain ⟨ft, keep, add⟩ := strip_spec hc ht' hf' hZ
      obtain ⟨old1, old2⟩ := ih ft
      -- the strip `x` touches the column `q` only if `x = q / strip`
      have only : ∀ q : Fin N, x * strip ≤ q.val → q.val < x * strip + strip → q.val / strip = x := fun q a b =>
        Nat.div_eq_of_lt_le a (by linarith only [b])
      refine ⟨fun u v hu => ?_, fun p q hq hp y hy => ?_⟩
      · rw [keep u v fun p q ep eq hp hq1 hq2 => ?_]
        · exact old1 u v fun p q ep eq hm hp => hu p q ep eq (List.mem_append_left _ hm) hp
        · have e := only q hq1 hq2
          exact hu p q ep eq (by rw [e]; simp) (by rw [e]; exact hp)
      · by_cases hx : q.val / strip = x
        · have e : t.1 (col p) (col q) = F (col p) (col q) := by
            refine old1 _ _ fun p' q' _ eq hm _ => ?_
            rw [hc eq, hx] at hm
            exact nx hm
          have h1 := Nat.div_mul_le_self q.val strip
          have h2 := Nat.lt_div_mul_add (a := q.val) hw
          rw [hx] at h1 h2 hp
          exact add p q hp h1 h2 y (by rw [e]; exact hy)
        · have hm : q.val / strip ∈ l₁ := by
            rcases List.mem_append.1 hq with h | h
            · exact h
            · exact absurd (List.mem_singleton.1 h) hx
          rw [keep _ _ fun p' q' _ eq _ hq1 hq2 => hx (by rw [← hc eq]; exact only q' hq1 hq2)]
          exact old2 p q hm hp y hy)
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ h => by simp at h⟩) h hf
  have all : ∀ q : Fin N, q.val / strip ∈ List.range ((N + strip - 1) / strip) := fun q => by
    rw [List.mem_range]
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hw).2 ?_)
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self q.val strip
    have := q.isLt
    omega
  exact ⟨fun u v hu => inv.1 u v fun p q ep eq _ hp => hu p q ep eq hp, fun p q hp => inv.2 p q (all q) hp⟩

/-! Lines 506-520: the products for `F_y`. The modes are cut into groups; for each group one product is formed, and
the rows of each mode of the group are cut out of it. -/

/-- Lines 515-516: the columns of `Y` of the modes of a group, side by side (the slice of `Y` of line 516). -/
def groupY {J R : ℕ} {d : Fin J → ℕ} (Y : ∀ j, BallMat .complex R (d j)) (g : List (Fin J)) :
    BallMat .complex R (∑ i : Fin g.length, d (g.get i)) :=
  joinCols fun i => Y (g.get i)

/-- Lines 517, 520: the rows of the `i`-th mode, cut out of the product of a group. -/
def cutRows {β : Type} {N len : ℕ} {w : Fin len → ℕ} (P : Fin (∑ i, w i) → Fin N → β) (i : Fin len) :
    Fin (w i) → Fin N → β := fun c q => P (finSigmaFinEquiv ⟨i, c⟩) q

/-- Lines 519-520: the rows of one mode of the group, added to its `F_y` with the factor `-f`. -/
noncomputable def fyAdd {J N n : ℕ} {d : Fin J → ℕ} (col : Fin N → Fin n) (f : ℝ) (g : List (Fin J))
    (P : BallMat .complex (∑ i : Fin g.length, d (g.get i)) N) (s : (∀ j, BallMat .complex (d j) n) × Bool)
    (i : Fin g.length) : Prog ((∀ j, BallMat .complex (d j) n) × Bool) :=
  calls.accumulate (s.1 (g.get i)) id col (cutRows P i) (-f) >>= fun a =>
    pure (Function.update s.1 (g.get i) a.1, s.2 || a.2)

/-- Lines 511-520: one group `g`: one product `Y_g* C`, then the rows of each mode of the group. -/
noncomputable def fyGroup {J R N n : ℕ} {d : Fin J → ℕ} (Y : ∀ j, BallMat .complex R (d j)) (C : BallMat .complex R N)
    (col : Fin N → Fin n) (f : ℝ) (s : (∀ j, BallMat .complex (d j) n) × Bool) (g : List (Fin J)) :
    Prog ((∀ j, BallMat .complex (d j) n) × Bool) :=
  calls.hm (groupY Y g) C >>= fun P =>
    (List.finRange g.length).foldlM (fyAdd col f g P.1) (s.1, s.2 || P.2)

/-- The cut of an enclosure of the product of the group encloses the product of the mode. -/
private lemma cut_encloses {J R N : ℕ} {d : Fin J → ℕ} {g : List (Fin J)}
    {P : BallMat .complex (∑ i : Fin g.length, d (g.get i)) N} {Y0 : ∀ j, Matrix (Fin R) (Fin (d j)) ℂ}
    {C' : Matrix (Fin R) (Fin N) ℂ}
    (h : EnclosesMat P ((Matrix.of (joinCols fun i : Fin g.length => Y0 (g.get i)))ᴴ * C')) (i : Fin g.length) :
    EnclosesMat (cutRows P i) ((Y0 (g.get i))ᴴ * C') := by
  intro c q
  have e : ((Matrix.of (joinCols fun i : Fin g.length => Y0 (g.get i)))ᴴ * C') (finSigmaFinEquiv ⟨i, c⟩) q =
      ((Y0 (g.get i))ᴴ * C') c q := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have col : joinCols (fun i : Fin g.length => Y0 (g.get i)) r (finSigmaFinEquiv ⟨i, c⟩) = Y0 (g.get i) r c := by
      unfold joinCols
      exact congrArg (fun s : (i : Fin g.length) × Fin (d (g.get i)) => Y0 (g.get s.1) r s.2)
        (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩)
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, col]
  change (P (finSigmaFinEquiv ⟨i, c⟩) q).Encloses _
  rw [← e]
  exact h _ _

/-- What the step of one group does, if no mark is set. -/
private lemma fyGroup_spec {J R N n : ℕ} {d : Fin J → ℕ} {Y : ∀ j, BallMat .complex R (d j)}
    {C : BallMat .complex R N} {col : Fin N → Fin n} (hc : Function.Injective col) {f : ℝ}
    {Y0 : ∀ j, Matrix (Fin R) (Fin (d j)) ℂ} {C' : Matrix (Fin R) (Fin N) ℂ} (hY : ∀ j, EnclosesMat (Y j) (Y0 j))
    (hC : EnclosesMat C C') (s : (∀ j, BallMat .complex (d j) n) × Bool) (g : List (Fin J))
    (t : (∀ j, BallMat .complex (d j) n) × Bool) (nd : g.Nodup) (h : t ∈ fyGroup Y C col f s g) (hf : t.2 = false) :
    s.2 = false ∧ (∀ j, j ∉ g → t.1 j = s.1 j) ∧ ∀ j ∈ g, ∀ Fy0 : Matrix (Fin (d j)) (Fin n) ℂ,
      EnclosesMat (s.1 j) Fy0 → EnclosesMat (t.1 j) (Fy0 - (f : ℂ) • Cells.scatter id col ((Y0 j)ᴴ * C')) := by
  obtain ⟨P, hP, h⟩ := Prog.mem_bind.1 h
  have keys : (List.finRange g.length).map g.get = g := List.map_get_finRange g
  obtain ⟨sf, keep, each⟩ := foldlM_update (V := fun j => BallMat .complex (d j) n) g.get
    (fun i x => calls.accumulate x id col (cutRows P.1 i) (-f)) (List.finRange g.length) (by rw [keys]; exact nd)
    (s.1, s.2 || P.2) t h hf
  obtain ⟨s0, p0⟩ := Bool.or_eq_false_iff.1 sf
  rw [keys] at keep
  refine ⟨s0, keep, fun j hj Fy0 hFy => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hj
  obtain ⟨a, ha, a0, ea⟩ := each i (List.mem_finRange _)
  have product : EnclosesMat P.1 ((Matrix.of (joinCols fun i : Fin g.length => Y0 (g.get i)))ᴴ * C') :=
    BandCalls.hm_ok _ _ _ hP p0 _ _ (fun r c => hY _ _ _) hC
  have e := acc_encloses ha a0 Function.injective_id hc hFy (cut_encloses product i)
  rw [scatter_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at e
  rw [ea]
  exact e

/-- All groups: if the groups, one after the other, are the list of the modes, each `F_y` gets its product once. -/
private lemma fyGroups_spec {J R N n : ℕ} {d : Fin J → ℕ} {Y : ∀ j, BallMat .complex R (d j)}
    {C : BallMat .complex R N} {col : Fin N → Fin n} (hc : Function.Injective col) {f : ℝ}
    {groups : List (List (Fin J))} (hg : groups.flatten = List.finRange J)
    {Fy : ∀ j, BallMat .complex (d j) n} {out : (∀ j, BallMat .complex (d j) n) × Bool}
    (h : out ∈ groups.foldlM (fyGroup Y C col f) (Fy, false)) (hf : out.2 = false)
    {Y0 : ∀ j, Matrix (Fin R) (Fin (d j)) ℂ} {C' : Matrix (Fin R) (Fin N) ℂ}
    {Fy0 : ∀ j, Matrix (Fin (d j)) (Fin n) ℂ} (hY : ∀ j, EnclosesMat (Y j) (Y0 j)) (hC : EnclosesMat C C')
    (hFy : ∀ j, EnclosesMat (Fy j) (Fy0 j)) (j : Fin J) :
    EnclosesMat (out.1 j) (Fy0 j - (f : ℂ) • Cells.scatter id col ((Y0 j)ᴴ * C')) := by
  obtain ⟨-, -, each⟩ := foldlM_groups (V := fun j => BallMat .complex (d j) n) (fyGroup Y C col f)
    (fun j before after => ∀ X : Matrix (Fin (d j)) (Fin n) ℂ, EnclosesMat before X →
      EnclosesMat after (X - (f : ℂ) • Cells.scatter id col ((Y0 j)ᴴ * C')))
    (fun s g t nd ht tf => fyGroup_spec hc hY hC s g t nd ht tf) groups (by rw [hg]; exact List.nodup_finRange J)
    (Fy, false) out h hf
  exact each j (by rw [hg]; exact List.mem_finRange j) (Fy0 j) (hFy j)

/-- Lines 522-530: `H_j - f Y_j* W_j Y_j` over the rows that have `j` as a source. -/
noncomputable def hStep (M : ArithModel) {R m : ℕ} (Y : BallMat .complex R m) (w : Fin R → Float64Val)
    (rows : Finset (Fin R)) (f : ℝ) (H : BallMat .complex m m) : Prog (BallMat .complex m m × Bool) :=
  if rows.card = 0 then pure (H, false)
  else calls.hm (fun r c => Y (rows.orderEmbOfFin rfl r) c)
      (fun r c => BallOf.mul M (Y (rows.orderEmbOfFin rfl r) c)
        (BallOf.point (k := .real) (w (rows.orderEmbOfFin rfl r)))) >>= fun P =>
    calls.scale (f : ℂ) P.1 >>= fun s => pure (subBalls M H s.1, P.2 || s.2)

private lemma h_spec (M : ArithModel) {R m : ℕ} {Y : BallMat .complex R m} {w : Fin R → Float64Val}
    {rows : Finset (Fin R)} {f : ℝ} {H : BallMat .complex m m} {out : BallMat .complex m m × Bool}
    (h : out ∈ hStep M Y w rows f H) (hf : out.2 = false) {Y0 : Matrix (Fin R) (Fin m) ℂ}
    {H0 : Matrix (Fin m) (Fin m) ℂ} (hY : EnclosesMat Y Y0) (hH : EnclosesMat H H0)
    (zero : ∀ r ∉ rows, ∀ c, Y0 r c = 0) :
    EnclosesMat out.1 (H0 - (f : ℂ) • (Y0ᴴ * Matrix.diagonal (fun r => ((w r).val : ℂ)) * Y0)) := by
  have rhs : ∀ a b, (Y0ᴴ * Matrix.diagonal (fun r => ((w r).val : ℂ)) * Y0) a b =
      ∑ r, star (Y0 r a) * (Y0 r b * ((w r).val : ℂ)) := fun a b => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ring
  unfold hStep at h
  split_ifs at h with hc
  · rw [Prog.mem_pure] at h
    subst h
    have z : Y0ᴴ * Matrix.diagonal (fun r => ((w r).val : ℂ)) * Y0 = 0 := by
      ext a b
      rw [rhs]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [zero r (by rw [Finset.card_eq_zero.1 hc]; simp) b, zero_mul, mul_zero]
    rw [z, smul_zero, sub_zero]
    exact hH
  · obtain ⟨⟨P, fp⟩, hP, ⟨s, fs⟩, hs, h⟩ := h
    rw [Prog.mem_pure] at h
    subst h
    obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.1 hf
    have e := BandCalls.hm_ok _ _ _ hP rfl (Y0.submatrix (rows.orderEmbOfFin rfl) id)
      (Matrix.of fun r c => Y0 (rows.orderEmbOfFin rfl r) c * ((w (rows.orderEmbOfFin rfl r)).val : ℂ))
      (fun r c => hY _ _)
      (fun r c => BallOf.mul_encloses M (hY _ _) (BallOf.point_encloses (k := .real) _))
    have z : (Y0.submatrix (rows.orderEmbOfFin rfl) id)ᴴ *
          (Matrix.of fun r c => Y0 (rows.orderEmbOfFin rfl r) c * ((w (rows.orderEmbOfFin rfl r)).val : ℂ)) =
        Y0ᴴ * Matrix.diagonal (fun r => ((w r).val : ℂ)) * Y0 := by
      ext a b
      rw [rhs, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.of_apply]
      rw [← Finset.sum_subset (Finset.subset_univ rows) fun r _ hr => by rw [zero r hr b, zero_mul, mul_zero]]
      have t := Finset.sum_map Finset.univ (rows.orderEmbOfFin rfl).toEmbedding
        (fun r => star (Y0 r a) * (Y0 r b * ((w r).val : ℂ)))
      rw [Finset.map_orderEmbOfFin_univ] at t
      exact t.symm
    rw [z] at e
    exact subBalls_encloses M hH (hs rfl _ e)

/-! #### The function -/

structure ClosingOut (J n R : ℕ) (d : Fin J → ℕ) where
  F : BallMat .complex n n
  Fy : ∀ j, BallMat .complex (d j) n
  H : ∀ j, BallMat .complex (d j) (d j)
  eps : Float64Val
  w : Fin R → Fin J → Float64Val
  fault : Bool

section Closing
variable {J N n ne : ℕ} {d z : Fin J → ℕ} (E : Fin ne → ClosingEntry J N d z)

/-- Lines 480-484: the weight of the source `j` in the row `r`; 0 if `j` is no source there. -/
noncomputable def weights (M : ArithModel) (ν : Fin ne → Fin J → Float64Val) (S : Fin ne → Float64Val)
    (r : Fin (∑ e, (E e).m)) (j : Fin J) : Float64Val :=
  if ∃ i, (E (entryRow E r).1).src i = j then weight M (S (entryRow E r).1) (ν (entryRow E r).1 j)
  else float64Zero

/-- The rows that have `j` as a source. -/
def rowsOf (j : Fin J) : Finset (Fin (∑ e, (E e).m)) :=
  Finset.univ.filter fun r => ∃ i, (E (entryRow E r).1).src i = j

/-- `close_sources`, lines 433-530. `col` lists the places in `F` of the columns of `C`; `x j` the columns of
`(xi_j, x_j)`; the norms `nu` of line 481 are proposals. `groups` are the groups of modes of lines 512-515, one
product for `F_y` each; the program's are `pieces (strip / 340) (List.finRange J)`. The sets `y_touch` are not
modelled. -/
noncomputable def Closings.close_sources (M : ArithModel) (strip : ℕ) (groups : List (List (Fin J)))
    (x : ∀ j, Fin (z j) → Fin N) (col : Fin N → Fin n) (F : BallMat .complex n n) (Fy : ∀ j, BallMat .complex (d j) n)
    (H : ∀ j, BallMat .complex (d j) (d j)) : Prog (ClosingOut J n (∑ e, (E e).m) d) :=
  Prog.require (∀ e, Function.Injective (E e).src) >>= fun _ =>
  (allPorts E).foldlM (portStep E) (C0 E x, false) >>= fun C =>
  (Prog.any fun ν : Fin ne → Fin J → Float64Val => ∀ e j, NonNegOrInf (ν e j)) >>= fun ν =>
  Prog.each (fun e => torch.sum M (ν e)) >>= fun S =>
  torch.max (fun e => (E e).eps) >>= fun eps =>
  Prog.each (fun r => torch.sum M fun j => share M (weights E M ν S r j)) >>= fun T =>
  Prog.require (float64Zero.le eps ∧ eps.lt (lit M (1 / 10 ^ 6)) ∧ J < 1024 ∧
    (∀ r, (T r).le (lit M (1 - 2 ^ (-30 : ℤ)))) ∧ ∀ r j, (weights E M ν S r j).IsFin) >>= fun _ =>
  (List.range ((N + strip - 1) / strip)).foldlM (stripStep C.1 col strip (1 / (1 - eps.val))) (F, false)
    >>= fun Fo =>
  groups.foldlM (fyGroup (Yb E) C.1 col (1 / (1 - eps.val))) (Fy, false) >>= fun Fyo =>
  Prog.each (fun j => hStep M (Yb E j) (fun r => weights E M ν S r j) (rowsOf E j) (1 / (1 - eps.val)) (H j))
    >>= fun Ho =>
  pure ⟨Fo.1, Fyo.1, fun j => (Ho j).1, eps, weights E M ν S, C.2 || Fo.2 || Fyo.2 || anyFault (fun j => (Ho j).2)⟩

end Closing

def Closings.close_sources.Contract (M : ArithModel) : Prop :=
  ∀ (J N n ne strip : ℕ) (groups : List (List (Fin J))) (d z : Fin J → ℕ) (E : Fin ne → ClosingEntry J N d z) (X : ∀ e, ClosingExact (E e))
    (x : ∀ j, Fin (z j) → Fin N) (col : Fin N → Fin n) (F : BallMat .complex n n)
    (Fy : ∀ j, BallMat .complex (d j) n) (H : ∀ j, BallMat .complex (d j) (d j))
    (F0 : Matrix (Fin n) (Fin n) ℂ) (Fy0 : ∀ j, Matrix (Fin (d j)) (Fin n) ℂ)
    (H0 : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ),
    0 < strip → groups.flatten = List.finRange J → (∀ e, (X e).Holds) → (∀ e, NonNegOrInf (E e).eps) → StrictMono col →
    (Function.Injective fun s : (j : Fin J) × Fin (z j) => x s.1 s.2) →
    (∀ i j, j ≤ i → (F i j).Encloses (F0 i j)) → (∀ j, EnclosesMat (Fy j) (Fy0 j)) →
    (∀ j, EnclosesMat (H j) (H0 j)) →
    ∀ out ∈ Closings.close_sources E M strip groups x col F Fy H, out.fault = false →
      -- conclusion 1
      (out.eps.IsFin ∧ out.eps.val < 1 / 10 ^ 6 ∧
        (∀ e, (E e).eps.IsFin ∧ 0 ≤ (E e).eps.val ∧ (E e).eps.val ≤ out.eps.val) ∧
        ∃ e, (E e).eps = out.eps) ∧
      -- conclusion 2
      (∀ i j, j ≤ i → (out.F i j).Encloses
        (F0 i j - ((1 / (1 - out.eps.val) : ℝ) : ℂ) *
          Cells.scatter col col ((exactC E x X)ᴴ * exactC E x X) i j)) ∧
      (∀ i j, i < j → out.F i j = F i j ∨ ∀ y, (F i j).Encloses y → (out.F i j).Encloses
        (y - ((1 / (1 - out.eps.val) : ℝ) : ℂ) *
          Cells.scatter col col ((exactC E x X)ᴴ * exactC E x X) i j)) ∧
      -- conclusion 3
      (∀ j, EnclosesMat (out.Fy j) (Fy0 j - ((1 / (1 - out.eps.val) : ℝ) : ℂ) •
        Cells.scatter id col ((exactY E X j)ᴴ * exactC E x X))) ∧
      -- conclusion 4
      (∀ j, EnclosesMat (out.H j) (H0 j - ((1 / (1 - out.eps.val) : ℝ) : ℂ) •
        ((exactY E X j)ᴴ * Matrix.diagonal (fun r => ((out.w r j).val : ℂ)) * exactY E X j))) ∧
      (∀ r, (∀ i, 1 ≤ (out.w r ((E (entryRow E r).1).src i)).val ∧
          (out.w r ((E (entryRow E r).1).src i)).val ≤ 2 ^ 40) ∧
        ∑ i, 1 / (out.w r ((E (entryRow E r).1).src i)).val < 1) ∧
      -- `C` and `Y` hold the blocks of `B` at their places
      (∀ e i k r, copyX 0 x (E e).src (X e).Bx r (x ((E e).src i) k) = (X e).Bx i r k) ∧
      (∀ e i r c, copyY 0 (E e).src (X e).By ((E e).src i) r c = (X e).By i r c) ∧
      -- conclusion 5: the drop of the form is `f` times the last sum
      (∀ (v : Fin N → ℂ) (y : ∀ j, Fin (d j) → ℂ),
        ∑ r, Complex.normSq ((exactC E x X *ᵥ v) r + ∑ j, (exactY E X j *ᵥ y j) r) /
            (1 - (E (entryRow E r).1).eps.val) ≤
          1 / (1 - out.eps.val) * ∑ r, (Complex.normSq ((exactC E x X *ᵥ v) r) +
            2 * (∑ j, star ((exactY E X j *ᵥ y j) r) * (exactC E x X *ᵥ v) r).re +
            ∑ j, (out.w r j).val * Complex.normSq ((exactY E X j *ᵥ y j) r))) ∧
      -- conclusion 5, the fall of the form: the matrices of conclusions 2 to 4 have a value that is at most the old
      -- value less the cost of the closed rows, and they are Hermitian where the old ones are
      (let old : Cells.Form n J d := ⟨F0, Fy0, H0⟩
       let new : Cells.Form n J d := closedForm old (exactC E x X) (exactY E X) (fun r j => (out.w r j).val) col
          (1 / (1 - out.eps.val))
       (∀ (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ), new.value v y ≤ old.value v y -
          ∑ r, Complex.normSq ((exactC E x X *ᵥ (v ∘ col)) r + ∑ j, (exactY E X j *ᵥ y j) r) /
            (1 - (E (entryRow E r).1).eps.val)) ∧
        (F0.IsHermitian → new.F.IsHermitian) ∧ ∀ j, (H0 j).IsHermitian → (new.H j).IsHermitian)

private lemma row_ineq {J : ℕ} (c : ℂ) (a : Fin J → ℂ) (w : Fin J → ℝ) (S : Finset (Fin J))
    (h0 : ∀ j ∉ S, a j = 0) (hw : ∀ j ∈ S, 1 ≤ w j) (hs : ∑ j ∈ S, 1 / w j < 1) :
    Complex.normSq (c + ∑ j, a j) ≤
      Complex.normSq c + 2 * (∑ j, star (a j) * c).re + ∑ j, w j * Complex.normSq (a j) := by
  have e1 : ∑ j, a j = ∑ j ∈ S, a j := (Finset.sum_subset (Finset.subset_univ S) fun j _ h => h0 j h).symm
  have e2 : ∑ j, star (a j) * c = star (∑ j ∈ S, a j) * c := by
    rw [← e1, star_sum, Finset.sum_mul]
  have e3 : ∑ j, w j * Complex.normSq (a j) = ∑ j ∈ S, w j * Complex.normSq (a j) :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ h => by rw [h0 j h]; simp).symm
  have cs : Complex.normSq (∑ j ∈ S, a j) ≤ ∑ j ∈ S, w j * Complex.normSq (a j) := by
    have pos : ∀ j ∈ S, 0 < w j := fun j hj => lt_of_lt_of_le one_pos (hw j hj)
    have n1 : ‖∑ j ∈ S, a j‖ ≤ ∑ j ∈ S, ‖a j‖ := norm_sum_le _ _
    have n2 : (∑ j ∈ S, ‖a j‖) ^ 2 ≤ (∑ j ∈ S, 1 / w j) * ∑ j ∈ S, w j * ‖a j‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (1 / w j)) (fun j => Real.sqrt (w j) * ‖a j‖)
      have e4 : ∀ j ∈ S, Real.sqrt (1 / w j) * (Real.sqrt (w j) * ‖a j‖) = ‖a j‖ := fun j hj => by
        rw [← mul_assoc, ← Real.sqrt_mul (one_div_nonneg.2 (pos j hj).le), one_div_mul_cancel (pos j hj).ne',
          Real.sqrt_one, one_mul]
      have e5 : ∀ j ∈ S, Real.sqrt (1 / w j) ^ 2 = 1 / w j := fun j hj =>
        Real.sq_sqrt (one_div_nonneg.2 (pos j hj).le)
      have e6 : ∀ j ∈ S, (Real.sqrt (w j) * ‖a j‖) ^ 2 = w j * ‖a j‖ ^ 2 := fun j hj => by
        rw [mul_pow, Real.sq_sqrt (pos j hj).le]
      rwa [Finset.sum_congr rfl e4, Finset.sum_congr rfl e5, Finset.sum_congr rfl e6] at h
    have nn : 0 ≤ ∑ j ∈ S, w j * ‖a j‖ ^ 2 :=
      Finset.sum_nonneg fun j hj => mul_nonneg (pos j hj).le (sq_nonneg _)
    simp only [← Complex.sq_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans (n2.trans (mul_le_of_le_one_left nn hs.le))
  rw [e1, e2, e3, Complex.normSq_add]
  have e7 : (c * (starRingEnd ℂ) (∑ j ∈ S, a j)).re = (star (∑ j ∈ S, a j) * c).re := by
    rw [mul_comm]; rfl
  rw [e7]
  linarith only [cs]

theorem Closings.close_sources.contract (M : ArithModel) : Closings.close_sources.Contract M := by
  intro J N n ne strip groups d z E X x col F Fy H F0 Fy0 H0 hstrip hgroups hX heps hcol hx hF hFy hH out hout hfault
  obtain ⟨_, hsrc, C, hC, ν, hν, S, hS, eps, hmax, T, hT, _, ⟨le0, lt6, hJ, hTle, hwf⟩, Fo, hFo, Fyo, hFyo, Ho,
    hHo, h⟩ := hout
  rw [Prog.mem_pure] at h
  subst h
  simp only [Bool.or_eq_false_iff, anyFault_false] at hfault
  obtain ⟨⟨⟨fC, fF⟩, fFy⟩, fH⟩ := hfault
  have cinj : Function.Injective col := hcol.injective
  -- `eps`
  have e6O : |(1 : ℝ) / 10 ^ 6| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax
  obtain ⟨f6, v6⟩ := lit_val M e6O
  have fin : eps.IsFin := by
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f6
    rw [ey] at lt6
    rcases eps with ⟨a, ha⟩ | _ | _ | _
    · trivial
    · exact (lt6 : False).elim
    · exact (le0 : False).elim
    · exact (le0 : False).elim
  have lt : eps.val < 1 / 10 ^ 6 := by
    by_contra hge
    have h1 := le_trans (rn_mono M (not_lt.1 hge)) (rn_of_unbounded M (isFloat64Unbounded_val fin)).le
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f6
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fin
    rw [ea, ey] at lt6
    rw [ey] at v6
    rw [ea] at h1
    change a < y at lt6
    change y = _ at v6
    change _ ≤ a at h1
    rw [← v6] at h1
    exact absurd lt6 (not_lt.2 h1)
  have each : ∀ e, (E e).eps.IsFin ∧ 0 ≤ (E e).eps.val ∧ (E e).eps.val ≤ eps.val := by
    intro e
    obtain ⟨⟨i, ei⟩, h⟩ := hmax
    have le : (E e).eps.le eps := by
      rcases h with h | h
      · rw [h] at fin; exact fin.elim
      · exact h e
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin fin
    have n := heps e
    rw [eb] at le ⊢
    rcases hE : (E e).eps with ⟨a, ha⟩ | _ | _ | _
    · rw [hE] at le n
      exact ⟨trivial, n.2 trivial, le⟩
    · rw [hE] at le; exact (le : False).elim
    · rw [hE] at n; exact absurd rfl n.1
    · rw [hE] at le; exact (le : False).elim
  -- `C` and `Y`
  have encC : EnclosesMat C.1 (exactC E x X) := by
    have h := ports_fold E X _ _ _ _ hC fC fun t ht => ⟨(hX t.1).P _ (mem_allPorts E ht), (hX t.1).pos _ (mem_allPorts E ht)⟩
    exact h.2 _ fun r c => copyX_encloses x _ (hX _).Bx _ c
  have encY : ∀ j, EnclosesMat (Yb E j) (exactY E X j) := fun j r c => copyY_encloses _ (hX _).By j _ c
  have Yzero : ∀ j r, r ∉ rowsOf E j → ∀ c, exactY E X j r c = 0 := fun j r hr c => by
    have : ¬ ∃ i, (E (entryRow E r).1).src i = j := fun h => hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    change copyY 0 _ _ j _ c = 0
    unfold copyY
    rw [dif_neg this]
  -- the weights
  have wts : ∀ r, (∀ i, 1 ≤ (weights E M ν S r ((E (entryRow E r).1).src i)).val ∧
        (weights E M ν S r ((E (entryRow E r).1).src i)).val ≤ 2 ^ 40) ∧
      ∑ i, 1 / (weights E M ν S r ((E (entryRow E r).1).src i)).val < 1 := by
    intro r
    set e := (entryRow E r).1 with he
    have inj : Function.Injective (E e).src := hsrc e
    have bounds : ∀ i, (weights E M ν S r ((E e).src i)).IsFin ∧ 1 ≤ (weights E M ν S r ((E e).src i)).val ∧
        (weights E M ν S r ((E e).src i)).val ≤ 2 ^ 40 := by
      intro i
      have eq : weights E M ν S r ((E e).src i) = weight M (S e) (ν e ((E e).src i)) := if_pos ⟨i, rfl⟩
      have f := hwf r ((E e).src i)
      rw [eq] at f ⊢
      exact ⟨f, weight_bounds M (hν e _) (torch.sum_lower M (hS e) (hν e)).1
        (fun sf => sum_ge M (hS e) (hν e) sf _) f⟩
    refine ⟨fun i => (bounds i).2, ?_⟩
    have key := shares_below M hJ (weights E M ν S r) (Finset.univ.image (E e).src)
      (fun j hj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        exact bounds i)
      (fun j hj => if_neg fun ⟨i, h⟩ => hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩))
      (hT r) (hTle r)
    rwa [Finset.sum_image fun a _ b _ h => inj h] at key
  have s := strips_spec cinj hstrip hFo fF encC
  have neg : ∀ (y g : ℂ), y + ((-(1 / (1 - eps.val)) : ℝ) : ℂ) * g = y - ((1 / (1 - eps.val) : ℝ) : ℂ) * g :=
    fun y g => by rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have untouched : ∀ i j, (∀ p q : Fin N, col p = i → col q = j → False) →
      Cells.scatter col col ((exactC E x X)ᴴ * exactC E x X) i j = 0 := fun i j h => by
    refine scatter_out _ ?_
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨⟨p, ep⟩, ⟨q, eq⟩⟩ := hcon
    exact h p q ep eq
  -- the fall of the rows
  have fall : ∀ (v : Fin N → ℂ) (y : ∀ j, Fin (d j) → ℂ),
      ∑ r, Complex.normSq ((exactC E x X *ᵥ v) r + ∑ j, (exactY E X j *ᵥ y j) r) /
          (1 - (E (entryRow E r).1).eps.val) ≤
        1 / (1 - eps.val) * ∑ r, (Complex.normSq ((exactC E x X *ᵥ v) r) +
          2 * (∑ j, star ((exactY E X j *ᵥ y j) r) * (exactC E x X *ᵥ v) r).re +
          ∑ j, (weights E M ν S r j).val * Complex.normSq ((exactY E X j *ᵥ y j) r)) := by
    intro v y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    set e := (entryRow E r).1 with he
    obtain ⟨ef, e0, ee⟩ := each e
    have lt1 : 0 < 1 - eps.val := by
      have : (1 : ℝ) / 10 ^ 6 < 1 := by norm_num
      linarith only [lt, this]
    have inj : Function.Injective (E e).src := hsrc e
    have D := row_ineq ((exactC E x X *ᵥ v) r) (fun j => (exactY E X j *ᵥ y j) r)
      (fun j => (weights E M ν S r j).val) (Finset.univ.image (E e).src)
      (fun j hj => by
        change (exactY E X j *ᵥ y j) r = 0
        unfold Matrix.mulVec dotProduct
        refine Finset.sum_eq_zero fun c _ => ?_
        have : r ∉ rowsOf E j := fun h => by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.1 h).2
          exact hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
        exact mul_eq_zero_of_left (Yzero j r this c) _)
      (fun j hj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        exact ((wts r).1 i).1)
      ((Finset.sum_image (f := fun j => 1 / (weights E M ν S r j).val) inj.injOn).trans_lt (wts r).2)
    have le : 1 - eps.val ≤ 1 - (E e).eps.val := by linarith only [ee]
    refine (div_le_div_of_nonneg_left (Complex.normSq_nonneg _) lt1 le).trans ?_
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left D (one_div_nonneg.2 lt1.le)
  refine ⟨⟨fin, lt, each, hmax.1.imp fun _ h => h.symm⟩, fun i j hij => ?_, fun i j hij => ?_, fun j => ?_, fun j => ?_, wts,
    fun e i k r => copyX_hit 0 hx (hsrc e) _ r i k, fun e i r c => copyY_hit 0 (hsrc e) _ i r c, fall,
    fun v y => ?_, closedForm_hermitian ⟨F0, Fy0, H0⟩ (exactC E x X) (exactY E X) _ _ _⟩
  · change (Fo.1 i j).Encloses _
    by_cases hr : ∃ p q : Fin N, col p = i ∧ col q = j
    · obtain ⟨p, q, ep, eq⟩ := hr
      have qp : q ≤ p := hcol.le_iff_le.1 (by rw [ep, eq]; exact hij)
      have h := s.2 p q (le_trans (Nat.div_mul_le_self _ _) qp) (F0 i j) (by rw [ep, eq]; exact hF i j hij)
      rw [neg, ep, eq] at h
      rw [← ep, ← eq, scatter_in cinj cinj, ep, eq]
      exact h
    · rw [s.1 i j fun p q ep eq _ => hr ⟨p, q, ep, eq⟩, untouched i j fun p q ep eq => hr ⟨p, q, ep, eq⟩,
        mul_zero, sub_zero]
      exact hF i j hij
  · change Fo.1 i j = F i j ∨ ∀ y, (F i j).Encloses y → (Fo.1 i j).Encloses _
    by_cases hr : ∃ p q : Fin N, col p = i ∧ col q = j ∧ q.val / strip * strip ≤ p.val
    · obtain ⟨p, q, ep, eq, hp⟩ := hr
      refine Or.inr fun y hy => ?_
      have h := s.2 p q hp y (by rw [ep, eq]; exact hy)
      rw [neg, ep, eq] at h
      rw [← ep, ← eq, scatter_in cinj cinj, ep, eq]
      exact h
    · exact Or.inl (s.1 i j fun p q ep eq hp => hr ⟨p, q, ep, eq, hp⟩)
  · exact fyGroups_spec cinj hgroups hFyo fFy encY encC hFy j
  · exact h_spec M (hHo j) (fH j) (encY j) (hH j) (Yzero j)
  · rw [closedForm_value]
    exact sub_le_sub_left (fall (v ∘ col) y) _

/-! #### The groups of the program -/

/-- Line 441: the width of a strip. -/
def stripWidth (n_all : ℕ) : ℕ := if n_all < 25000 then 4096 else 2048

/-- The groups of the program (line 506 and lines 512-515): pieces of `strip // 340` modes, that is 12 or 6. They
satisfy the two assumptions of `close_sources.contract` on `strip` and `groups`. -/
theorem Closings.close_sources.program_groups (J n_all : ℕ) :
    0 < stripWidth n_all ∧ (pieces (stripWidth n_all / 340) (List.finRange J)).flatten = List.finRange J ∧
      ∀ g ∈ pieces (stripWidth n_all / 340) (List.finRange J),
        0 < g.length ∧ g.length ≤ if n_all < 25000 then 12 else 6 := by
  have per : stripWidth n_all / 340 = if n_all < 25000 then 12 else 6 := by
    unfold stripWidth
    split_ifs <;> rfl
  have pos : 0 < stripWidth n_all / 340 := by
    rw [per]
    split_ifs <;> norm_num
  refine ⟨lt_of_lt_of_le pos (Nat.div_le_self _ _), pieces_flatten pos _, fun g hg => ?_⟩
  rw [← per]
  exact pieces_length pos _ g hg

/-- The assumptions of `close_sources.contract` can hold together: one mode, one entry of one row, all data 0. -/
example : ∃ (E : Fin 1 → ClosingEntry 1 1 (fun _ => 1) (fun _ => 1)) (X : ∀ e, ClosingExact (E e))
    (x : Fin 1 → Fin 1 → Fin 1), 0 < stripWidth 1 ∧
    (pieces (stripWidth 1 / 340) (List.finRange 1)).flatten = List.finRange 1 ∧ (∀ e, (X e).Holds) ∧
    (∀ e, NonNegOrInf (E e).eps) ∧
    StrictMono (id : Fin 1 → Fin 1) ∧ (Function.Injective fun s : (_ : Fin 1) × Fin 1 => x s.1 s.2) := by
  refine ⟨fun _ => ⟨1, 1, id, fun _ _ _ => zeroBall, fun _ _ _ => zeroBall, [], float64Zero⟩,
    fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, fun _ _ => 0,
    (Closings.close_sources.program_groups 1 1).1, (Closings.close_sources.program_groups 1 1).2.1, fun _ => ?_,
    fun _ => nonNegOrInf_zero, strictMono_id, fun a b _ => ?_⟩
  · exact ⟨fun _ _ _ => zeroBall_encloses, fun _ _ _ => zeroBall_encloses, fun _ h => (by cases h),
      fun _ h => (by cases h)⟩
  · obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain rfl : a1 = b1 := Subsingleton.elim _ _
    obtain rfl : a2 = b2 := Subsingleton.elim (α := Fin 1) _ _
    rfl

#print axioms cells.band_closing.Closings.close_sources.contract
#print axioms cells.band_closing.Closings.close_sources.program_groups

#print axioms cells.band_closing.closing_factor_lazy.contract
#print axioms cells.band_closing.closing_factor_lazy.exists_result
#print axioms cells.band_closing.closing_factor_lazy.exists_backend
#print axioms cells.band_closing.BandCalls.backend
#print axioms cells.band_closing.BandCalls.anyResult_total
#print axioms cells.band_closing.Closings.ports_times.contract
#print axioms cells.band_closing.Closings.ports_times.exists_result
#print axioms cells.band_closing.BandTerms._band_port_terms.contract
#print axioms cells.band_closing.jstar_rows_are_inverse_adjoint
#print axioms cells.band_closing.BandTerms.band_terms.contract

end cells.band_closing
