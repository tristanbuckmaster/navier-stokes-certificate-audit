import Audit.Common.Lengths.Statements

/-!
# `RowsStatement` in three independent parts

Page `Common/Lengths.md`. **Proved here:** `rows_of_parts` (the parts give `RowsStatement`, hence
`LengthsSufficeStatement`), the sizes of the samples from `torus_size` (`samples_size`), and the rows `a` of the two
linear tables. The `Prop`s named `...Statement` are proved in the files `PartA...`, `PartB...`, `PartC...`:

* **A** (F rows): `FForceStatement`, `FSizeStatement`, `AnalyseStatement`, `FRowsStatement`;
* **B** (weights, `ζ`, cross, `R·curl`): `WeightStatement`, `ZetaStatement`, `SecondStatement`, `LinearZetaStatement`;
* **C** (`TorusData.lean`): `TorusStatement`, `EnclosedStatement` (below), `WitnessStatement`, `TorusWitness`.

A and B take from C only its `Prop`s `TorusStatement` and `EnclosedStatement`, as hypotheses.

**The numbers** (`s = 1 - a`, the cell `[a, b]` in `t`; `1 - t` is between `s/1.51` and `s` at every node). They are
checked by the `example`s at the end. The longest row is that of the cross products: at most `3.4·10^95`, limit `10^96`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

variable (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (kl : Bool) (C : Cell)

/-! ## Part C, one more statement: the amplitude balls enclose numbers -/

/-- `torus_size` asks that every amplitude ball encloses a number. The balls of the sets come from balls that enclose
the exact numbers by operations that keep this. -/
def EnclosedStatement : Prop :=
  ∀ (M : ArithModel) (kl : Bool) (C : Cell),
    (∀ (f : Fld) (e : ℕ) (i : Fin 3), ∀ x ∈ AmpSet M kl C f e i, ∃ z, EnclosesC x z) ∧
    ∀ (i : Fin 3), ∀ x ∈ ForceSet M kl C i, ∃ z, EnclosesC x z

/-! ## Shared: the sizes of the samples (proved) -/

lemma samples_of_size (torus : TorusStatement) {A : Set ComplexBall} (encl : ∀ x ∈ A, ∃ z, EnclosesC x z) {B : ℝ}
    (B0 : 0 ≤ B) (Bbig : B ≤ P400 / 2 ^ (20 : ℤ)) (sizes : ∀ x ∈ A, BoundC x B) :
    ∀ b ∈ Samples M A, BoundR b (4 * 10 ^ 6 * B + 2 ^ (-250 : ℤ) * (1 + B)) := by
  rintro b ⟨T, data, n, amps, mem, out, run, i, s, rfl⟩
  have ok := torus M T data
  choose X enc using fun i k => encl _ (mem i k)
  have finite : ∀ i k, (amps i k).rad.IsFin ∧ |(amps i k).rad.val| ≤ 2 ^ (400 : ℤ) := fun i k => by
    obtain ⟨-, -, -, -, f5, r0, hs⟩ := sizes _ (mem i k)
    refine ⟨f5, ?_⟩
    unfold sizeC at hs
    have small : P400 / 2 ^ (20 : ℤ) ≤ 2 ^ (400 : ℤ) := by
      unfold P400; exact div_le_self (by positivity) (one_le_zpow₀ (by norm_num) (by norm_num))
    rw [abs_of_nonneg r0]
    linarith [abs_nonneg (amps i k).hi.val, abs_nonneg (amps i k).ihi.val, abs_nonneg (amps i k).lo.val,
      abs_nonneg (amps i k).ilo.val]
  exact torus_size M data.kc data.keys (data.mc n) T.N1pos T.N2pos T.keys T.roots1 T.roots2 ok.h1 ok.h2 ok.small1
    ok.small2 ok.rad_roots amps X enc Bbig B0 (fun i k => sizes _ (mem i k))
    (fun E o ho hE => ok.above n amps E o finite ho hE) out run i s

/-- The bound of an amplitude field: `values_of_one_key_any_order` with `1 - t ≤ 1 - a`. -/
noncomputable def Fld.bound : Fld → ℝ
  | .vel => 3 * 10 ^ 26
  | .rcurl => 2 * 10 ^ 34
  | .slot => 10 ^ 62
  | .kslot => 10 ^ 29

lemma width_pos : 1 / 10 ^ 5 ≤ 1 - C.a ∧ 1 - C.a ≤ 1 := by
  have h := C.cell_facts
  have ab := C.cell_t.2.2.1
  have a0 : 0 ≤ C.a := (C.tested.range_grid C.a C.cell_t.1).1
  constructor
  · linarith [h.1]
  · linarith

lemma amp_size (f : Fld) {e : ℕ} (e2 : e ≤ 2) (i : Fin 3) :
    ∀ x ∈ AmpSet M kl C f e i, BoundC x (f.bound * (1 - C.a) ^ (1 + e)) := by
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  have f0 : 0 ≤ f.bound := by cases f <;> norm_num [Fld.bound]
  rintro x (rfl | ⟨it, ix, K, H, rfl, hx⟩)
  · exact Bnd.mono (k := .complex) zeroC_size (mul_nonneg f0 (pow_nonneg s0 _))
  have h := (Order.values_of_one_key_any_order M kl C it ix K H).2 i
  have sg : sig C it K.e ≤ (1 - C.a) ^ (1 + K.e) := by
    have t := C.cell_facts.2.2 it
    exact pow_le_pow_left₀ (le_trans (by norm_num) (C.t_facts it).2.1) (by linarith [t.1]) _
  have le := mul_le_mul_of_nonneg_left sg f0
  cases f
  · exact Bnd.mono (k := .complex) (h.1 _ hx) le
  · exact Bnd.mono (k := .complex) (h.2.1 _ hx) le
  · exact Bnd.mono (k := .complex) (h.2.2.1 _ hx) le
  · exact Bnd.mono (k := .complex) (h.2.2.2 _ hx) le

/-- The sizes of the samples of the four fields: `4·10^6` times the amplitudes, rounded up. -/
noncomputable def Fld.sample : Fld → ℝ
  | .vel => 13 * 10 ^ 32
  | .rcurl => 9 * 10 ^ 40
  | .slot => 5 * 10 ^ 68
  | .kslot => 5 * 10 ^ 35

theorem samples_size (torus : TorusStatement) (enclosed : EnclosedStatement) (f : Fld) {e : ℕ} (e2 : e ≤ 2)
    (i : Fin 3) : ∀ b ∈ Samples M (AmpSet M kl C f e i), BoundR b (f.sample * (1 - C.a) ^ (1 + e)) := by
  intro b hb
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  set σ := (1 - C.a) ^ (1 + e) with hσ
  have σ1 : σ ≤ 1 := pow_le_one₀ s0 s.2
  have σlo : 1 / 10 ^ 15 ≤ σ := by
    have h1 : (1 / 10 ^ 5 : ℝ) ^ 3 ≤ (1 - C.a) ^ 3 := pow_le_pow_left₀ (by norm_num) s.1 3
    have h2 : (1 - C.a) ^ 3 ≤ σ := pow_le_pow_of_le_one s0 s.2 (by omega)
    exact le_trans (by norm_num) (h1.trans h2)
  have f0 : 0 ≤ f.bound := by cases f <;> norm_num [Fld.bound]
  have f1 : f.bound ≤ 10 ^ 62 := by cases f <;> norm_num [Fld.bound]
  have B0 : 0 ≤ f.bound * σ := mul_nonneg f0 (le_trans (by norm_num) σlo)
  have B1 : f.bound * σ ≤ 10 ^ 62 := (mul_le_of_le_one_right f0 σ1).trans f1
  have big : (10 : ℝ) ^ 62 ≤ P400 / 2 ^ (20 : ℤ) := by
    have h : P400 / 2 ^ (20 : ℤ) = 2 ^ 380 := by
      unfold P400; rw [← zpow_sub₀ two_ne_zero]; norm_num
    rw [h]
    calc (10 : ℝ) ^ 62 ≤ (2 ^ 4) ^ 62 := pow_le_pow_left₀ (by norm_num) (by norm_num) 62
      _ = 2 ^ 248 := (pow_mul 2 4 62).symm
      _ ≤ 2 ^ 380 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h := samples_of_size M torus (fun x hx => (enclosed M kl C).1 f e i x hx) B0 (B1.trans big)
    (fun x hx => amp_size M kl C f e2 i x hx) b hb
  refine Bnd.mono (k := .real) h ?_
  have t : (2 : ℝ) ^ (-250 : ℤ) * (1 + f.bound * σ) ≤ 1 := by
    have h1 : (2 : ℝ) ^ (-250 : ℤ) * (1 + 10 ^ 62) ≤ 1 := by
      rw [zpow_neg]; norm_num
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h1
  have one : (1 : ℝ) ≤ 10 ^ 20 * σ := by
    have := mul_le_mul_of_nonneg_left σlo (show (0 : ℝ) ≤ 10 ^ 20 by positivity)
    exact le_trans (by norm_num) this
  have σ0 : 0 ≤ σ := le_trans (by norm_num) σlo
  cases f <;> simp only [Fld.bound, Fld.sample] at t ⊢ <;> linarith

/-! ## Part A: the rows of F -/

/-- A1, `forcing_mix` and its samples (`short_size` needs `SmallWords` of the value balls; then `torus_size`). The
amplitudes are at most `100·10·3·10^26·s^2`. -/
def FForceStatement : Prop :=
  TorusStatement → EnclosedStatement → ∀ (M : ArithModel) (kl : Bool) (C : Cell),
    ∀ x ∈ ForceSamples M kl C, BoundR x (13 * 10 ^ 35 * (1 - C.a) ^ 2)

/-- A2, the size of a ball of F from the sizes of the samples (given by `samples_size` and A1). -/
def FSizeStatement : Prop :=
  TorusStatement → EnclosedStatement → FForceStatement → ∀ (M : ArithModel) (kl : Bool) (C : Cell),
    ∀ x ∈ FSet M kl C, BoundR x (13 * 10 ^ 82)

/-- A3, `analyse_samples` upwards: entries of the matrix at most `102/100` (from the test `max(|low| + radius) < 2u`
of `test_field_analysis`, which holds when the error of the other side is finite), samples at most `B`. -/
def AnalyseStatement : Prop :=
  ∀ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ),
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    ∀ {R nS K : ℕ} (y : Fin R → Fin nS → RealBall) (D : Fin nS → Fin (K * 2) → Float64Val) (amp e) (B : ℝ),
      nS ≤ 2 * 10 ^ 8 → K ≤ 40401 → 1 ≤ B → B ≤ 10 ^ 90 → (∀ ν s, BoundR (y ν s) B) →
      (∀ s t, (D s t).IsFin ∧ |(D s t).val| ≤ 102 / 100) → (amp, e) ∈ analyse_samples M M0 lastError y D →
      (∀ ν t, (amp ν t).IsFin → |(amp ν t).val| ≤ 11 / 10 * B) ∧
      ∀ ν, NonNegOrInf (e ν) ∧ ((e ν).IsFin → (e ν).val ≤ (102 / 100 * B) ^ 2)

/-- A4, **the rows `a` of the tables `centre_tests` and `tangent_tests`.** -/
def FRowsStatement : Prop :=
  TorusStatement → EnclosedStatement → ∀ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ),
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    ∀ (kl : Bool) (C : Cell) (X : Call), FCall M M0 lastError kl C X →
      (∀ i, NonNegOrInf (X.err_a i)) ∧
      ∀ i j, (X.err_a i).IsFin → (X.err_c j).IsFin →
        l2 (fun l => (X.a i l).val) ≤ 10 ^ 88 ∧ (X.err_a i).val ≤ 10 ^ 88

/-! ## Part B: weights, `ζ`, cross products, `R·curl` -/

/-- B1, the size of a weight ball: `(b - a) L0^3 (1 - t)^-4 (1 + 7.2·10^10)`, by `interpolated_weights`
(`Weights.lean`) and `exactWeight`. -/
def WeightStatement : Prop :=
  ∀ (M : ArithModel) (C : Cell), ∀ w ∈ WeightSet M C, BoundR w (2 * 10 ^ 17 / (1 - C.a) ^ 3)

/-- B2, **the rows `c` of the tables `centre_tests` and `tangent_tests`** (`ζ`: size of an entry at most
`14·10^43`). -/
def ZetaStatement : Prop :=
  TorusStatement → WeightStatement → ∀ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (kl : Bool) (C : Cell)
    (X : Call), FCall M M0 lastError kl C X →
      (∀ j, NonNegOrInf (X.err_c j)) ∧
      ∀ i j, (X.err_a i).IsFin → (X.err_c j).IsFin →
        l2 (fun l => (X.c j l).val) ≤ 10 ^ 56 ∧ (X.err_c j).val ≤ 10 ^ 56

/-- B3, **both rows of `second_order_tests`.** Sizes: `R·curl` samples `9·10^40` (`samples_size`), cross balls
`21·10^90`. -/
def SecondStatement : Prop :=
  TorusStatement → EnclosedStatement → WeightStatement → ∀ (M : ArithModel) (kl : Bool) (C : Cell) (X : Call),
    SecondCall M kl C X → Short X (10 ^ 48) (10 ^ 96)

/-- B4, **the rows `c` of the tables `linear_tests` and `kappa_tests`** (`ζ` by keys). -/
def LinearZetaStatement : Prop :=
  WeightStatement → ∀ (M : ArithModel) (kl : Bool) (C : Cell) (A : Set ComplexBall) (X : Call),
    LinearCall M kl C A X →
      (∀ j, NonNegOrInf (X.err_c j)) ∧
      ∀ j, (X.err_c j).IsFin → l2 (fun l => (X.c j l).val) ≤ 10 ^ 56 ∧ (X.err_c j).val ≤ 10 ^ 56

/-! ## The rows `a` of the two linear tables (proved) -/

private lemma root_nni (M : ArithModel) (v : Float64Val) : NonNegOrInf (M.sqrt_rn v) := by
  refine ⟨fun h => ?_, fun h => by rw [sqrt_rn_val M h]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
  rw [M.sqrt_rn_eq] at h
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3
      split at h
      · cases h
      rename_i h4
      have h5 : Real.sqrt x = 0 := le_antisymm (not_lt.1 h4) (Real.sqrt_nonneg _)
      exact h3 (by rw [h5, rn_zero, abs_zero]; exact omegaMax_nonneg)
    · cases h
  all_goals cases h

private lemma cell_linear_err {N : ℕ} {b : Fin N → ComplexBall} {z err} (h : (z, err) ∈ cell_linear M b) :
    NonNegOrInf err := by
  rw [cell_linear_def] at h
  simp only [Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at h
  obtain ⟨-, -, s, -, -, rfl⟩ := h
  exact root_nni M (s 0)

private lemma vel_bound : ∀ x ∈ VelSet M kl C, BoundC x (3 * 10 ^ 26) := by
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  rintro x ⟨i, h | h⟩
  · exact Bnd.mono (k := .complex) (amp_size M kl C .vel (by norm_num) i x h)
      (mul_le_of_le_one_right (by norm_num [Fld.bound]) (pow_le_one₀ s0 s.2))
  · exact Bnd.mono (k := .complex) (amp_size M kl C .vel (by norm_num) i x h)
      (mul_le_of_le_one_right (by norm_num [Fld.bound]) (pow_le_one₀ s0 s.2))

private lemma kappa_bound : ∀ x ∈ KappaSet M kl C, BoundC x (32 * 10 ^ 27) := by
  rintro x (rfl | ⟨it, ix, K, H, -, i, v, hv, r, hr, rfl⟩)
  · exact Bnd.mono (k := .complex) zeroC_size (by norm_num)
  have h := ((Order.values_of_one_key_any_order M kl C it ix K H).2 i).1 v hv
  exact kappaRow_size M kl K H.j1 H.j2
    (Bnd.mono (k := .complex) h (mul_le_of_le_one_right (by norm_num) (sig_range C it H.e).2)) hr

lemma linear_a {X : Call} :
    (LinearCall M kl C (VelSet M kl C) X →
      (∀ i, NonNegOrInf (X.err_a i)) ∧ ∀ i, (X.err_a i).IsFin →
        l2 (fun l => (X.a i l).val) ≤ RowKind.velocity.limit ∧ (X.err_a i).val ≤ RowKind.velocity.limit) ∧
    (LinearCall M kl C (KappaSet M kl C) X →
      (∀ i, NonNegOrInf (X.err_a i)) ∧ ∀ i, (X.err_a i).IsFin →
        l2 (fun l => (X.a i l).val) ≤ RowKind.velocityW.limit ∧ (X.err_a i).val ≤ RowKind.velocityW.limit) := by
  constructor
  · rintro ⟨R, J, N, a, ea, c, ec, rfl, small, ha, -⟩
    refine ⟨fun i => ?_, fun i f => ?_⟩
    · obtain ⟨b, -, z, run, -⟩ := ha i
      exact cell_linear_err M run
    · obtain ⟨b, mem, z, run, e⟩ := ha i
      have h := velocity_rows_of_size M small b (fun p => vel_bound M kl C _ (mem p)) run
      dsimp only at f ⊢
      rw [e]
      exact ⟨h.1, h.2 f⟩
  · rintro ⟨R, J, N, a, ea, c, ec, rfl, small, ha, -⟩
    refine ⟨fun i => ?_, fun i f => ?_⟩
    · obtain ⟨b, -, z, run, -⟩ := ha i
      exact cell_linear_err M run
    · obtain ⟨b, mem, z, run, e⟩ := ha i
      have h := velocityW_rows_of_size M small b (fun p => kappa_bound M kl C _ (mem p)) run
      dsimp only at f ⊢
      rw [e]
      exact ⟨h.1, h.2 f⟩

/-! ## The parts give the two theorems (proved) -/

theorem rows_of_parts (torus : TorusStatement) (enclosed : EnclosedStatement) (weight : WeightStatement)
    (fRows : FRowsStatement) (zeta : ZetaStatement) (second : SecondStatement) (linear : LinearZetaStatement) :
    RowsStatement := by
  intro M M0 lastError last_reported kept kl C t X h
  have F : FCall M M0 lastError kl C X → Short X (10 ^ 88) (10 ^ 56) := by
    intro f
    have a := fRows torus enclosed M M0 lastError last_reported kept kl C X f
    have c := zeta torus weight M M0 lastError kl C X f
    exact ⟨a.1, c.1, fun i j fa fc => ⟨a.2 i j fa fc, c.2 i j fa fc⟩⟩
  cases t
  · exact F h.1
  · exact F h
  · exact second torus enclosed weight M kl C X h
  · have a := (linear_a M kl C).1 h
    have c := linear weight M kl C _ X h
    exact ⟨a.1, c.1, fun i j fa fc => ⟨a.2 i fa, c.2 j fc⟩⟩
  · have a := (linear_a M kl C).2 h
    have c := linear weight M kl C _ X h
    exact ⟨a.1, c.1, fun i j fa fc => ⟨a.2 i fa, c.2 j fc⟩⟩

theorem lengths_suffice_of_parts (torus : TorusStatement) (enclosed : EnclosedStatement) (weight : WeightStatement)
    (fRows : FRowsStatement) (zeta : ZetaStatement) (second : SecondStatement) (linear : LinearZetaStatement) :
    LengthsSufficeStatement :=
  lengths_suffice_of_rows (rows_of_parts torus enclosed weight fRows zeta second linear)

/-! ## The numbers

A row of at most `2·10^8` numbers of size `A` has length at most `14143 A` (`length_le`), an error length made of them
at most `16000 A + 1`. -/

/-- A2: `N` is a sum of at most 4 products `w u`, times `q ≤ 105/100` and `r⁻¹ ≤ 2.7·10^7 s`; F is at most 8 such
terms. -/
example : (8 : ℝ) * (27 * 10 ^ 6 * (4 * (105 / 100 * (9 * 10 ^ 40 * (13 * 10 ^ 32))))) * (11 / 10) ≤ 13 * 10 ^ 82 := by
  norm_num
/-- A4: `amp ≤ 11/10 · 13·10^82`, and its error length. -/
example : (14143 : ℝ) * (11 / 10 * (13 * 10 ^ 82)) ≤ 10 ^ 88 ∧ (14143 : ℝ) * (102 / 100 * (13 * 10 ^ 82)) ≤ 10 ^ 88 := by
  norm_num
/-- B2, B4: `ζ` entries: amplitude `3·10^26 s^3`, times 2, times `q`, times the weight. -/
example : (3 * 10 ^ 26 : ℝ) * 2 * (105 / 100) * (2 * 10 ^ 17) * (101 / 100) ≤ 14 * 10 ^ 43 ∧
    (16000 : ℝ) * (14 * 10 ^ 43) + 1 ≤ 10 ^ 56 := by norm_num
/-- B3, `R·curl`. -/
example : (16000 : ℝ) * (2 * (9 * 10 ^ 40)) + 1 ≤ 10 ^ 48 := by norm_num
/-- B3, cross: `q · r⁻¹ · weight · (1/ns) · (u z + u z)`, with `(2.7·10^7 s)(2·10^17 s^-3)(13·10^32 s)(13·10^32 s^3)`. -/
example : (105 / 100 : ℝ) * (27 * 10 ^ 6) * (2 * 10 ^ 17) * (101 / 100) * (2 * (13 * 10 ^ 32 * (13 * 10 ^ 32)))
      * (101 / 100) ≤ 21 * 10 ^ 90 ∧ (16000 : ℝ) * (21 * 10 ^ 90) + 1 ≤ 10 ^ 96 := by norm_num

end Common.Lengths
