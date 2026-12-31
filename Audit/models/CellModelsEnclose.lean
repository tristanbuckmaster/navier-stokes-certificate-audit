import Audit.models.CellModelsEncloseStep
import Audit.models.CellModelsEncloseBound

/-!
# `models/cell_models.py`: `_primitive_bounds`, `majorants`, `enclose`

Page: `cell_models.md`. The definitions and statements are in `CellModelsEncloseStmt.lean`.

* `majorants.contract` (`CellModelsEncloseMajAll.lean`): the rounded entry (`majorants.rounding`) and the
  mathematics (`majorants.bound`).
* `enclose.contract` (`CellModelsEncloseStep.lean`): proved for the one step of `LEAN_SCOPE.md`, lines 618-619, 664,
  695-716 (also a kept label that is not stored in the mesh cell), 723-725 and 729-731. The rest of `enclose` has
  no Lean. `CellModelsEncloseLink.lean` joins its node statements to the theorems that supply their hypotheses.
* `_primitive_bounds.contract` and `_primitive_bounds.exists_result` (`CellModelsPrim.lean`).

The products of balls are not used by these three functions. This file also holds the lemmas that a result exists
for `majorants` and for each program of the step of `enclose`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-- What `_primitive_bounds.Contract` concludes is what `majorants.rounding` assumes of the 11 numbers. -/
lemma PrimConclusion.numbersOk {G : Mesh} {rc : ℝ} {box : Cells.Box} {p : Piece G} {a : Fin 2} {κ : ℝ}
    {N : Fin 11 → Float64Val} (h : PrimConclusion G rc box p a κ N) : NumbersOk p.starts N := by
  unfold PrimConclusion at h
  rcases h with h | ⟨fin, -, -, big1, big2, zero, big10⟩
  · refine ⟨fun i => ?_, fun af => ?_⟩
    · rw [h i]; exact ⟨by simp, fun f => f.elim⟩
    · have := af 0
      rw [h 0] at this
      exact this.elim
  · refine ⟨fun i => ⟨fun e => ?_, fun _ => ?_⟩, fun _ => ⟨big1, big2, big10⟩⟩
    · have := fin i; rw [e] at this; exact this
    · by_cases s : p.starts ∧ i = 7
      · rw [s.2, zero s.1]; exact le_refl _
      by_cases h4 : i.val < 4
      · exact le_trans zero_le_one (big1 i h4)
      by_cases h10 : i.val < 10
      · exact le_trans (by positivity) (big2 i (by omega) h10 s)
      have : i = 10 := by
        have := i.isLt
        exact Fin.ext (by change i.val = 10; omega)
      rw [this]; exact big10

/-! ### A result exists -/

lemma exists_card_dot (M : ArithModel) {n : ℕ} (a b : Fin n → Float64Val) : ∃ r, r ∈ card_dot M a b := by
  obtain ⟨r, h⟩ := exists_checkedSigned M a b
  exact ⟨r, Prog.mem_any.2 h⟩

lemma posInf_torch_pow (x : Float64Val) (k : ℕ) : Float64Val.posInf ∈ torch_pow x k :=
  Prog.mem_any.2 fun _ => ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩

lemma exists_torch_exp (x : Float64Val) : ∃ r, r ∈ torch_exp x := by
  have inf : ∀ y : Float64Val, y ≠ .nan → Float64Val.posInf ∈ torch_exp y := fun y hy =>
    Prog.mem_any.2 ⟨fun _ => ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩, fun _ => rfl, fun h => absurd h hy⟩
  by_cases h : x = .nan
  · subst h
    exact ⟨.nan, Prog.mem_any.2 ⟨fun f => f.elim, fun e => by simp at e, fun _ => rfl⟩⟩
  · exact ⟨_, inf x h⟩

lemma maj_entry_exists (M : ArithModel) (N0 N1 : Float64Val) (L : Fin 6 → Float64Val) {nt nx : ℕ}
    (ex : Fin 4 → Float64Val) (A : Fin nt → Fin nx → Float64Val) : ∃ out, out ∈ maj_entry M N0 N1 L ex A := by
  unfold maj_entry
  refine Prog.exists_bind (Prog.exists_each fun _ => ⟨_, posInf_torch_pow _ _⟩) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => ⟨_, posInf_torch_pow _ _⟩) fun _ _ => ?_
  refine Prog.exists_bind (exists_card_dot M _ _) fun _ _ => ?_
  refine Prog.exists_bind ⟨_, posInf_torch_pow _ _⟩ fun _ _ => ?_
  refine Prog.exists_bind ⟨_, posInf_torch_pow _ _⟩ fun _ _ => ?_
  exact Prog.exists_bind (exists_torch_exp _) fun _ _ => Prog.exists_pure _

lemma majorants_entry_exists (M : ArithModel) {H d : ℕ} (N : Fin 11 → Float64Val)
    (cell : Option (MajCell H)) (K : MajKept H d) (box : Cells.Box) (h : Fin H) (q : Fin 4) :
    ∃ out, out ∈ majorants_entry M N cell K box h q := by
  unfold majorants_entry
  refine Prog.exists_bind (exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind (exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind (exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind (exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind (exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind (exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind ?_ fun M0 _ => ?_
  · unfold maj_amp
    cases cell with
    | none => exact Prog.exists_pure _
    | some c =>
      dsimp only
      by_cases stored : ∃ k, c.idx k = h
      · rw [dif_pos stored]
        refine Prog.exists_bind (Prog.exists_each fun _ => maj_entry_exists M _ _ _ _ _) fun _ _ => ?_
        exact _frobenius_along.exists_result M _
      · rw [dif_neg stored]
        exact Prog.exists_pure _
  refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
  by_cases kept : ∃ j, K.lab j = h
  · rw [dif_pos kept]
    unfold maj_phase
    refine Prog.exists_bind (exists_torch_exp _) fun _ _ => ?_
    refine Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun _ _ => ?_
    refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    unfold maj_model
    refine Prog.exists_bind (Prog.exists_each fun _ => ⟨_, posInf_torch_pow _ _⟩) fun _ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => ⟨_, posInf_torch_pow _ _⟩) fun _ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
      Assume.cuda.exists_abs M _) fun _ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.torch.exists_sum M _)
      fun _ _ => ?_
    exact exists_card_dot M _ _
  · rw [dif_neg kept]
    exact Prog.exists_pure _

theorem majorants.exists_result (M : ArithModel) {H d : ℕ} {π : Type} (B : Fin 2 → Fin 6 → π → Fin 11 → Float64Val)
    (cell : π → Option (MajCell H)) (K : MajKept H d) (box : Cells.Box) :
    ∃ out, out ∈ majorants M B cell K box :=
  Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_each fun _ => majorants_entry_exists M _ _ K box _ _

/-! ### The programs of the step have results

Each program of the one step of `enclose` allows several results. Here each has one, so no statement of
`enclose.Contract` is true only because nothing can be returned. `enclose_piece` needs a node (`torch.max` of an
empty array stops the program). -/

lemma exists_card_expi (θ : Float64Val) : ∃ w, w ∈ card_expi θ := by
  by_cases hθ : θ.IsFin
  swap
  · exact ⟨(.posInf, .posInf), Prog.mem_any.2 fun h => absurd h hθ⟩
  have hu := u_nonneg
  have heta : etaMin ≤ u := by simpa using holds.covers.eta_le 0 (by norm_num)
  have one : (1 : ℝ) ≤ omegaMax / 2 := by
    have h : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    rw [zpow_one] at h
    linarith
  obtain ⟨c, hc⟩ := Lib.exists_approx (ok := True) (e := u) (a := etaMin) (y := Real.cos θ.val) le_rfl le_rfl
  obtain ⟨s, hs⟩ := Lib.exists_approx (ok := True) (e := u) (a := etaMin) (y := Real.sin θ.val) le_rfl le_rfl
  have c' := Prog.mem_any.1 hc trivial ((Real.abs_cos_le_one _).trans one)
  have s' := Prog.mem_any.1 hs trivial ((Real.abs_sin_le_one _).trans one)
  refine ⟨(c, s), Prog.mem_any.2 fun _ => ⟨⟨c'.1, s'.1⟩, ?_⟩⟩
  have re : (ComplexF.val (c, s) - Complex.exp ((θ.val : ℂ) * Complex.I)).re = c.val - Real.cos θ.val := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]
    try rfl
  have im : (ComplexF.val (c, s) - Complex.exp ((θ.val : ℂ) * Complex.I)).im = s.val - Real.sin θ.val := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
    try rfl
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [re, im]
  have h1 : u * |Real.cos θ.val| ≤ u := mul_le_of_le_one_right hu (Real.abs_cos_le_one _)
  have h2 : u * |Real.sin θ.val| ≤ u := mul_le_of_le_one_right hu (Real.abs_sin_le_one _)
  linarith [c'.2, s'.2]

lemma exists_card_cmul (a b : ComplexF) : ∃ w, w ∈ card_cmul a b :=
  ⟨(.posInf, .posInf), Prog.mem_any.2 fun _ _ h => h.1.elim⟩

lemma exists_card_norm (M : ArithModel) {n : ℕ} (X : Fin n → ComplexF) : ∃ r, r ∈ card_norm M X := by
  unfold card_norm
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
  exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

lemma exists_card_norm_real (M : ArithModel) {n : ℕ} (b : Fin n → Float64Val) : ∃ r, r ∈ card_norm_real M b := by
  unfold card_norm_real
  exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

theorem enclose.tail_exists (M : ArithModel) (n1 : ℕ) (e0 e1 : Float64Val) :
    ∃ out, out ∈ enclose_tail M n1 e0 e1 := by
  unfold enclose_tail
  refine Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun _ _ => ?_
  exact Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun _ _ => Prog.exists_pure _

theorem enclose.factor_exists (M : ArithModel) (n1 m1 n2 m2 : ℕ) :
    ∃ out, out ∈ enclose_factor M n1 m1 n2 m2 := by
  have half : ∀ n m, ∃ c, c ∈ _half_angle_cos M n m := fun _ _ => Lib.exists_rel (by linarith [u_nonneg])
  unfold enclose_factor
  refine Prog.exists_bind (half _ _) fun _ _ => ?_
  exact Prog.exists_bind (half _ _) fun _ _ => Prog.exists_pure _

theorem enclose.node_drop_exists (M : ArithModel) {n : ℕ} (X : Fin n → ComplexF) (allow : Fin n → Float64Val) :
    ∃ out, out ∈ enclose_node_drop M X allow := by
  unfold enclose_node_drop
  refine Prog.exists_bind (exists_card_norm M _) fun _ _ => ?_
  exact Prog.exists_bind (exists_card_norm_real M _) fun _ _ => Prog.exists_pure _

theorem enclose.node_kept_exists (M : ArithModel) {n : ℕ} (X V : Fin n → ComplexF) (allow : Fin n → Float64Val)
    (w phi r : Float64Val) : ∃ out, out ∈ enclose_node_kept M X V allow w phi r := by
  unfold enclose_node_kept
  refine Prog.exists_bind (exists_card_norm M _) fun _ _ => ?_
  refine Prog.exists_bind (exists_card_norm_real M _) fun _ _ => ?_
  refine Prog.exists_bind (exists_card_expi _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_card_cmul _ _) fun _ _ => ?_
  exact Prog.exists_bind (exists_card_norm M _) fun _ _ => Prog.exists_pure _

theorem enclose.node_model_exists (M : ArithModel) {n : ℕ} (V : Fin n → ComplexF) (r : Float64Val) :
    ∃ out, out ∈ enclose_node_model M V r := by
  unfold enclose_node_model
  exact Prog.exists_bind (exists_card_norm M _) fun _ _ => Prog.exists_pure _

theorem enclose.sums_exists (M : ArithModel) {H : ℕ} (x y w1 w2 : Fin H → Float64Val) :
    ∃ out, out ∈ enclose_sums M x y w1 w2 := by
  unfold enclose_sums
  refine Prog.exists_bind (exists_card_dot M _ _) fun _ _ => ?_
  exact Prog.exists_bind (exists_card_dot M _ _) fun _ _ => Prog.exists_pure _

theorem enclose.piece_exists (M : ArithModel) {n : ℕ} (hn : 0 < n) (prev F T : Float64Val) (V : Fin n → Float64Val) :
    ∃ out, out ∈ enclose_piece M prev F T V := by
  unfold enclose_piece
  exact Prog.exists_bind (Assume.torch.exists_max hn _) fun _ _ => Assume.torch.exists_maximum _ _

/-! ### The hypotheses can hold together -/

/-- `majorants.rounding`: one stored and kept label, all 11 numbers 1. -/
example : ∃ (starts : Prop) (N : Fin 11 → Float64Val) (cell : Option (MajCell 1)) (K : MajKept 1 0)
    (box : Cells.Box) (h : Fin 1) (pt ps : Fin 24 → ℤ) (pd nq : Fin 24 → ℕ),
    NumbersOk starts N ∧ all_fin N ∧
    (∀ c, cell = some c → Function.Injective c.idx ∧ c.nt ≤ 100 ∧ c.nx ≤ 100 ∧ 1 ≤ c.nt ∧ 1 ≤ c.nx ∧
      c.nt * c.nx ≤ 2500 ∧ ∀ k n k' l, NonNegOrInf (c.A k n k' l)) ∧
    Function.Injective K.lab ∧ Side box.r1 box.r2 ∧ Side box.z1 box.z2 ∧
    (∀ j, (K.wt (K.lab j)).IsFin) ∧ K.beta.IsFin ∧ (∃ j, K.lab j = h) ∧
    (∀ c k, cell = some c → c.idx k = h → ∀ n, ExOk (c.ex k n) (pt n) (ps n) (pd n) (nq n)) := by
  have side : Side float64Zero float64One :=
    ⟨trivial, trivial, by rw [val_float64One, val_float64Zero]; norm_num,
      by rw [val_float64One, val_float64Zero]; norm_num⟩
  refine ⟨False, fun _ => float64One,
    some ⟨1, 1, 1, id, fun _ _ _ => float64Zero, fun _ _ _ _ => float64Zero⟩,
    ⟨1, id, fun _ => float64Zero, float64Zero, fun _ _ _ _ _ => (float64Zero, float64Zero)⟩,
    ⟨float64Zero, float64One, float64Zero, float64One⟩, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  refine ⟨⟨fun _ => nonNegOrInf_one, fun _ => ⟨fun _ _ => le_of_eq val_float64One.symm, fun _ _ _ _ => ?_, ?_⟩⟩,
    fun _ => trivial, ?_, fun _ _ h => h, side, side, fun _ => trivial, trivial, ⟨0, rfl⟩, ?_⟩
  · rw [val_float64One]
    exact (ten_inv (Nat.zero_le 300)).trans (by norm_num)
  · rw [val_float64One]; norm_num
  · intro c e
    cases e
    exact ⟨fun _ _ h => h, (by decide : (1 : ℕ) ≤ 100), (by decide : (1 : ℕ) ≤ 100), le_refl 1, le_refl 1,
      (by decide : 1 * 1 ≤ 2500), fun _ _ _ _ => nonNegOrInf_zero⟩
  · intro c k e _ n
    cases e
    refine ⟨fun _ => trivial, ?_, ?_, ?_, ?_, ?_⟩
    · show float64Zero.val = ((0 : ℤ) : ℝ); simp [val_float64Zero]
    · show float64Zero.val = ((0 : ℤ) : ℝ); simp [val_float64Zero]
    · show float64Zero.val = ((0 : ℕ) : ℝ); simp [val_float64Zero]
    · show float64Zero.val = ((0 : ℕ) : ℝ) / 2; simp [val_float64Zero]
    · norm_num

/-- `majorants.bound`: every variable 0, every number 1, one component. -/
example : ∃ (coef : Fin 1 → Fin 1 → Fin 1 → ℂ) (A : Fin 1 → Fin 1 → Fin 1 → ℝ) (ν1 ν2 : Fin 1 → ℝ)
    (n : Fin 11 → ℝ) (ξ η urho uz t s Q dinv logW : ℂ),
    (∀ c k l, ‖coef c k l‖ ≤ A c k l) ∧ (∀ a, 0 ≤ ν1 a) ∧ (∀ b, 0 ≤ ν2 b) ∧
    halfAxes ξ ≤ n 0 ∧ halfAxes η ≤ n 1 ∧ halfAxes urho ≤ n 2 ∧ halfAxes uz ≤ n 3 ∧
    ‖t‖ ≤ n 4 ∧ ‖s‖ ≤ n 5 ∧ ‖Q‖ ≤ n 6 ∧ (∀ _c : Fin 1, (0 : ℤ) < 0 → ‖t⁻¹‖ ≤ n 7) ∧ ‖s⁻¹‖ ≤ n 8 ∧
    ‖dinv‖ ≤ n 9 ∧ |logW.im| / 2 ≤ n 10 := by
  have h : halfAxes 0 ≤ 1 := by
    unfold halfAxes
    norm_num
  exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    fun _ _ _ => by simp, fun _ => le_rfl, fun _ => le_rfl, h, h, h, h, by simp, by simp, by simp,
    fun _ _ => by simp, by simp, by simp, by simp⟩

/-- `enclose.tail`. -/
example : ∃ (n1 : ℕ) (e0 e1 : Float64Val), n1 ≤ 48 ∧ NonNegOrInf e0 ∧ NonNegOrInf e1 :=
  ⟨0, float64Zero, float64Zero, by norm_num, nonNegOrInf_zero, nonNegOrInf_zero⟩

/-- `enclose.factor`. -/
example : ∃ n1 n2 : ℕ, 2 ≤ n1 ∧ n1 ≤ 48 ∧ 2 ≤ n2 ∧ n2 ≤ 48 :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `enclose.node_drop`: a zero amplitude. -/
example : ∃ (X : Fin 1 → ComplexF) (allow : Fin 1 → Float64Val) (A : Fin 1 → ℂ),
    (∀ c, NonNegOrInf (allow c)) ∧ ((∀ c, (allow c).IsFin) → (∀ c, (X c).IsFin) → l2 (fun c => (X c).val - A c)
      ≤ 2 * Real.sqrt (∑ c, (allow c).val ^ 2) + u * l2 (fun c => (X c).val) + 1 / 10 ^ 320) := by
  have z : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
  refine ⟨fun _ => (float64Zero, float64Zero), fun _ => float64Zero, fun _ => 0, fun _ => nonNegOrInf_zero,
    fun _ => ?_⟩
  intro _
  have h : l2 (fun _ : Fin 1 => (0 : ℂ)) = 0 := by simp [l2]
  simp only [z, sub_zero, h, mul_zero]
  positivity

/-- `enclose.sums`. -/
example : ∃ (x y w1 w2 : Fin 1 → Float64Val), (∀ h, NonNegOrInf (x h)) ∧ (∀ h, NonNegOrInf (y h)) ∧
    (∀ h, (w1 h).IsFin ∧ ((w1 h).val = 0 ∨ (w1 h).val = 1 ∨ (w1 h).val = 2)) ∧
    (∀ h, (w2 h).IsFin ∧ ((w2 h).val = 0 ∨ (w2 h).val = 1 ∨ (w2 h).val = 2)) :=
  ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64One, fun _ => float64One,
    fun _ => nonNegOrInf_zero, fun _ => nonNegOrInf_zero, fun _ => ⟨trivial, Or.inr (Or.inl val_float64One)⟩,
    fun _ => ⟨trivial, Or.inr (Or.inl val_float64One)⟩⟩

/-- `enclose.piece`. -/
example : ∃ (prev F T : Float64Val) (V : Fin 1 → Float64Val), NonNegOrInf prev ∧ NonNegOrInf F ∧
    (F.IsFin → 1 ≤ F.val) ∧ NonNegOrInf T ∧ ∀ k, NonNegOrInf (V k) :=
  ⟨float64Zero, float64One, float64Zero, fun _ => float64Zero, nonNegOrInf_zero, nonNegOrInf_one,
    fun _ => le_of_eq val_float64One.symm, nonNegOrInf_zero, fun _ => nonNegOrInf_zero⟩

/-- `enclose.node_kept`: a zero amplitude. -/
example : ∃ (X V : Fin 1 → ComplexF) (allow : Fin 1 → Float64Val) (w phi r : Float64Val) (A P : Fin 1 → ℂ)
    (φ m : ℝ), (∀ c, NonNegOrInf (allow c)) ∧ NonNegOrInf r ∧
    ((∀ c, (allow c).IsFin) → (∀ c, (X c).IsFin) → l2 (fun c => (X c).val - A c)
      ≤ 2 * Real.sqrt (∑ c, (allow c).val ^ 2) + u * l2 (fun c => (X c).val) + 1 / 10 ^ 320) ∧
    (r.IsFin → (∀ c, ComplexF.IsFin (V c)) → l2 (fun c => (V c).val + P c) ≤ 2 * r.val - m + 1 / 10 ^ 140) ∧
    0 ≤ m ∧ w.IsFin ∧ |w.val| ≤ 200 ∧ phi.IsFin ∧ |phi.val| ≤ 400 ∧ |phi.val - φ| ≤ 4000 * u := by
  have z : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
  refine ⟨fun _ => (float64Zero, float64Zero), fun _ => (float64Zero, float64Zero), fun _ => float64Zero,
    float64Zero, float64Zero, float64Zero, fun _ => 0, fun _ => 0, 0, 0,
    fun _ => nonNegOrInf_zero, nonNegOrInf_zero, fun _ => ?_, fun _ _ => ?_, le_rfl, trivial, ?_, trivial, ?_, ?_⟩
  · intro _
    have h : l2 (fun _ : Fin 1 => (0 : ℂ)) = 0 := by simp [l2]
    simp only [z, sub_zero, h, mul_zero]
    positivity
  · have h : l2 (fun _ : Fin 1 => (0 : ℂ)) = 0 := by simp [l2]
    simp only [z, add_zero, h, val_float64Zero, mul_zero, sub_zero, zero_add]
    positivity
  · simp [val_float64Zero]
  · simp [val_float64Zero]
  · rw [val_float64Zero, sub_zero, abs_zero]
    linarith [u_nonneg]

/-- `enclose.node_model`: no model. -/
example : ∃ (V : Fin 1 → ComplexF) (r : Float64Val) (P : Fin 1 → ℂ) (m : ℝ), NonNegOrInf r ∧
    (r.IsFin → (∀ c, ComplexF.IsFin (V c)) → l2 (fun c => (V c).val + P c) ≤ 2 * r.val - m + 1 / 10 ^ 140) ∧
    0 ≤ m := by
  have z : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
  refine ⟨fun _ => (float64Zero, float64Zero), float64Zero, fun _ => 0, 0, nonNegOrInf_zero, fun _ _ => ?_, le_rfl⟩
  have h : l2 (fun _ : Fin 1 => (0 : ℂ)) = 0 := by simp [l2]
  simp only [z, add_zero, h, val_float64Zero, mul_zero, sub_zero, zero_add]
  positivity

/-- `_primitive_bounds.Contract`: one piece. This shows that its hypotheses before the test "no event" can hold
together. One disc of radius 20 covers all. -/
example (M : ArithModel) : ∃ (G : Mesh) (rc : Float64Val) (box : Cells.Box) (P : Unit → Piece G)
    (T1 T0 : Tables) (κ : Fin 6 → ℝ) (κP : ℝ), rc.IsFin ∧ 10 ≤ rc.val ∧ rc.val ≤ 200 ∧
    (∀ p, G.CellFacts (P p).i (P p).j) ∧ Side box.r1 box.r2 ∧ Side box.z1 box.z2 ∧ 0 ≤ box.r1.val ∧
    0 ≤ box.z1.val ∧ box.r2.val ≤ 10 ^ 12 ∧ box.z2.val ≤ 10 ^ 12 ∧
    (∀ p, holds.covers.param_map.Sizes (P p).row (P p).u0 (P p).u1) ∧
    (∀ e, 1 < κ e ∧ κ e ≤ 15) ∧ 1 < κP ∧ κP ≤ 15 ∧ TablesOk T1 T0 κ κP := by
  obtain ⟨G, i, j, facts⟩ := Mesh.exists_facts M
  have sizes : holds.covers.param_map.Sizes ⟨0, 0, 0, float64Zero, float64One, (0, float64Zero), (0, float64One)⟩
      float64Zero float64One := by
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_, Or.inl rfl,
      fun _ => ⟨Or.inl rfl, Or.inl rfl⟩, fun h => absurd h (show (0 : ℕ) ≠ 2 by decide)⟩
    simp only [val_float64Zero, val_float64One]
    norm_num
  have side : Side float64Zero float64One :=
    ⟨trivial, trivial, by rw [val_float64One, val_float64Zero]; norm_num,
      by rw [val_float64One, val_float64Zero]; norm_num⟩
  have twenty : (lit M 20).IsFin ∧ (lit M 20).val = 20 := by
    simpa using holds.fields.lit_nat M (k := 20) (by norm_num)
  set c0 : ComplexF := (float64Zero, float64Zero) with hc0
  have z : ComplexF.val c0 = 0 := by
    apply Complex.ext <;> simp [hc0, ComplexF.val, val_float64Zero]
  have zf : ComplexF.IsFin c0 := ⟨trivial, trivial⟩
  set T : TableEntry := ⟨c0, lit M 20, c0, lit M 20⟩ with hT
  have ok : T.Ok := by
    have h : T.r1.val = 20 ∧ T.r2.val = 20 := ⟨twenty.2, twenty.2⟩
    exact ⟨zf, twenty.1, by rw [h.1]; norm_num, by rw [h.1], by simp [hT, z], zf, twenty.1,
      by rw [h.2]; norm_num, by rw [h.2], by simp [hT, z]⟩
  set Tb : Tables := ⟨fun _ _ _ => 1, fun _ _ _ _ => T⟩ with hTb
  have seg : ∀ o ∈ segmentC, ‖o‖ ≤ 20 := by
    intro o ho
    have h := Complex.norm_le_abs_re_add_abs_im o
    rw [ho.1, abs_zero, add_zero] at h
    exact h.trans (ho.2.trans (by norm_num))
  have box2 : ∀ o : ℂ, (o.re / NSOrbit.bernsteinA 2) ^ 2 + (o.im / NSOrbit.bernsteinB 2) ^ 2 ≤ 1 → ‖o‖ ≤ 20 := by
    intro o ho
    have ea : NSOrbit.bernsteinA 2 = 5 / 4 := by unfold NSOrbit.bernsteinA; norm_num
    have eb : NSOrbit.bernsteinB 2 = 3 / 4 := by unfold NSOrbit.bernsteinB; norm_num
    rw [ea, eb] at ho
    have r : |o.re| ≤ 5 / 4 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      have := sq_nonneg (o.im / (3 / 4))
      have e : (o.re / (5 / 4)) ^ 2 = o.re ^ 2 / (5 / 4) ^ 2 := by ring
      have h : o.re ^ 2 / (5 / 4) ^ 2 ≤ 1 := by rw [← e]; linarith
      rwa [div_le_one (by norm_num)] at h
    have i : |o.im| ≤ 3 / 4 := by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      have := sq_nonneg (o.re / (5 / 4))
      have e : (o.im / (3 / 4)) ^ 2 = o.im ^ 2 / (3 / 4) ^ 2 := by ring
      have h : o.im ^ 2 / (3 / 4) ^ 2 ≤ 1 := by rw [← e]; linarith
      rwa [div_le_one (by norm_num)] at h
    exact (Complex.norm_le_abs_re_add_abs_im o).trans (by linarith)
  have cover : ∀ (a : Fin 2) (S O : Set ℂ), (∀ o ∈ S, ‖o‖ ≤ 20) → (∀ o ∈ O, ‖o‖ ≤ 20) →
      Covered a (fun _ : Fin 1 => T) S O := by
    intro a S O hS hO σ hσ _ o ho
    refine ⟨0, ?_⟩
    have h : T.r1.val = 20 ∧ T.r2.val = 20 := ⟨twenty.2, twenty.2⟩
    have c : ComplexF.val T.c1 = 0 ∧ ComplexF.val T.c2 = 0 := ⟨z, z⟩
    show ‖(at_var a σ o).1 - T.c1.val‖ ≤ T.r1.val ∧ ‖(at_var a σ o).2 - T.c2.val‖ ≤ T.r2.val
    simp only [h.1, h.2, c.1, c.2, sub_zero]
    unfold at_var
    split_ifs <;> first
      | exact ⟨hS σ hσ, hO o ho⟩
      | exact ⟨hO o ho, hS σ hσ⟩
  refine ⟨G, lit M 20, ⟨float64Zero, float64One, float64Zero, float64One⟩,
    fun _ => ⟨i, j, ⟨0, 0, 0, float64Zero, float64One, (0, float64Zero), (0, float64One)⟩, float64Zero, float64One⟩,
    Tb, Tb, fun _ => 2, 2,
    twenty.1, by rw [twenty.2]; norm_num, by rw [twenty.2]; norm_num, fun _ => facts, side, side,
    le_of_eq val_float64Zero.symm, le_of_eq val_float64Zero.symm, by rw [val_float64One]; norm_num,
    by rw [val_float64One]; norm_num, fun _ => sizes, fun _ => by norm_num, by norm_num, by norm_num,
    fun _ _ _ _ => ok, fun _ _ _ _ => ok, fun _ _ _ => Nat.one_pos, fun a e b => ?_, fun a e b => ?_⟩
  · refine cover a _ _ (fun o ho => box2 o ho) fun o ho => ?_
    split_ifs at ho
    · exact box2 o ho
    · exact seg o ho
  · refine cover a _ _ (fun o ho => box2 o (le_of_eq ho)) fun o ho => ?_
    split_ifs at ho
    · exact box2 o (le_of_eq ho)
    · exact seg o ho

#print axioms majorants.bound_proof
#print axioms enclose.contract
#print axioms PrimConclusion.numbersOk
#print axioms majorants.exists_result
#print axioms enclose.tail_exists
#print axioms enclose.node_kept_exists
#print axioms enclose.piece_exists

end models.cell_models
