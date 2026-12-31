import Audit.holds.EnclosuresCellBounds
import Audit.holds.EnclosuresCellTree
import Audit.holds.EnclosuresFormUpper

/-!
# `holds/enclosures.py`, `HoldErrors._majorants`: the model and the rounding bound

Helper file of `enclosures.lean`. Page: `holds/enclosures.md`, section `_majorants`. `form` enters only through
`HoldErrors.form.Upper` (`EnclosuresFormUpper.lean`). The bound of the true field on the ellipse by `M°`
(conclusion 2 of the page) is not here.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.HoldErrors.form (Args Jets Entry Upper)
open holds.enclosures.celltree

namespace holds.enclosures

/-- `s ** gamma` on a tensor (`form`, line 361). The figure of the page is `5 u`. The relative bound is asked only if
the true power is 0 or not below `2^-1022`: a smaller power is stored as a subnormal number or as 0. -/
def torch_pow_gamma (s : Float64Val) (gam : ℕ) : Prog Float64Val := Prog.any fun f =>
  NonNegOrInf s → NonNegOrInf f ∧ (f.IsFin → (gam ≠ 0 → s.IsFin) ∧
    (s.val ^ gam = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val ^ gam → |f.val - s.val ^ gam| ≤ 5 * u * s.val ^ gam))

variable {d p J : ℕ}

/-- The rows that are not finite are set to 1 (line 491). -/
noncomputable def heldB (A : MajorantArgs d p J) : Fin 12 → Float64Val :=
  open Classical in if ∀ q, (A.B q).IsFin then A.B else fun _ => float64One

/-- `jets_at[a, b][f]`: `jet n` is the derivative order of the column `n`; `zero` where there is no column. -/
noncomputable def jetsAt {α : Type} (jet : Fin J → Fin 3 × Fin 3) (zero : α) (v : Fin J → Fin 2 → α) : Jets α :=
  open Classical in fun a b f => if h : ∃ n, jet n = (a, b) then v h.choose f else zero

/-- The arguments of the call of `form` (lines 520-522). -/
noncomputable def uArgs (M : ArithModel) (A : MajorantArgs d p J) (sg : Float64Val) (gamma : ℕ) : Args Float64Val :=
  ⟨heldB A 4, heldB A 5, heldB A 6, heldB A 7, heldB A 8, heldB A 9, heldB A 10, sg, A.w_phase.abs, A.k_theta.abs,
    A.beta, lit M gamma⟩

/-- The entry `D[i][j]`, row by row. -/
def D_entry (k : Fin (3 * 3)) : Entry := .inr (finProdFinEquiv.symm k)

/-- The intermediate numbers of one call. -/
structure MajorantRun (d p J : ℕ) where
  mono_rz : Fin ((d + 1) * (d + 1)) → Float64Val
  spline : Fin 2 → Float64Val
  mono_tx : Fin ((p + 2) * (p + 2)) → Float64Val
  jets : Fin J → Fin 2 → Float64Val
  sg : Float64Val
  form : Entry → Float64Val
  M : Fin 2 → Float64Val

open Classical in
/-- `_majorants`, lines 489-528, for one piece, one of the twelve ellipses, one mode. `hasD`: `form` returns `D`
(family b). -/
noncomputable def HoldErrors._majorants (M : ArithModel) (F : Upper M) (A : MajorantArgs d p J)
    (jet : Fin J → Fin 3 × Fin 3) (hasD : Bool) (gamma : ℕ) : Prog (MajorantRun d p J) := do
  let mono_rz ← monomials M (d + 1) (heldB A 2) (heldB A 3)
  let spline ← Prog.each fun c => Prog.any fun r => CheckedSigned mono_rz (A.Sa c) r
  let mono_tx ← monomials M (p + 2) (heldB A 0) (heldB A 1)
  let jets ← Prog.each fun n => Prog.each fun f => Prog.any fun r => CheckedSigned mono_tx (A.A n f) r
  let sg ← torch_pow_gamma (heldB A 5) gamma
  let out := F.run A.mean (uArgs M A sg gamma) (jetsAt jet float64Zero jets)
  let rad := clamp_floor (M.add_rn (heldB A 6) (heldB A 7)) float64One
  let amp ← torch_exp (M.mul_rn (M.mul_rn A.w_phase.abs A.beta.abs) (heldB A 11))
  let term : Fin 2 → Float64Val := fun c =>
    if c = 0 then M.mul_rn (M.mul_rn (root_of_squares M fun i => out (.inl i)) rad) amp
    else M.mul_rn (M.mul_rn (M.mul_rn (root_of_squares M fun k => out (D_entry k)) rad) rad) amp
  let maj : Fin 2 → Float64Val := fun c =>
    if A.true_field = true ∧ (c = 0 ∨ hasD = true) then M.add_rn (spline c) (term c) else spline c
  pure ⟨mono_rz, spline, mono_tx, jets, sg, out,
    fun c => if ∀ q, (A.B q).IsFin then M.mul_rn (maj c) (M.add_rn float64One (lit M (1 / 10 ^ 9))) else .posInf⟩

/-! ## The statement -/

/-- The held numbers as real arguments of the exact formula. -/
noncomputable def heldArgs (A : MajorantArgs d p J) (gamma : ℕ) : Args ℝ :=
  ⟨(A.B 4).val, (A.B 5).val, (A.B 6).val, (A.B 7).val, (A.B 8).val, (A.B 9).val, (A.B 10).val,
    (A.B 5).val ^ gamma, |A.w_phase.val|, |A.k_theta.val|, A.beta.val, gamma⟩

/-- The exact jets on the ellipse, as arguments of the exact formula. -/
noncomputable def jetsRef (A : MajorantArgs d p J) (jet : Fin J → Fin 3 × Fin 3) : Jets ℝ :=
  jetsAt jet 0 (jetsExact A)

/-- The exact number `M°` of the page: `majorantExact` with the exact formula of `form` at the exact jets. The last
argument of `majorantExact` is not read by these two functions. -/
noncomputable def majorantJet {M : ArithModel} (F : Upper M) (A : MajorantArgs d p J) (jet : Fin J → Fin 3 × Fin 3)
    (gamma : ℕ) (c : Fin 2) : ℝ :=
  majorantExact A (fun _ i => F.FU A.mean (heldArgs A gamma) (jetsRef A jet) (.inl i))
    (fun _ (k : Fin (3 * 3)) => F.FU A.mean (heldArgs A gamma) (jetsRef A jet) (D_entry k))
    (⟨fun _ _ => float64Zero, fun _ => float64Zero, float64Zero, float64Zero, true⟩ : FormArgs J) c

/-- The assumptions. `ellipse`: the four ellipse numbers of a finite row are at least 1 (`_bounds`). `d_le`,
`p_le`, `beta`, `k`, `gamma_le` are (D2). -/
structure MajorantFacts (A : MajorantArgs d p J) (gamma : ℕ) : Prop where
  d_le : d ≤ 12
  p_le : p + 2 ≤ 49
  B_nonneg : ∀ q, NonNegOrInf (A.B q)
  ellipse : (∀ q, (A.B q).IsFin) → 1 ≤ (A.B 0).val ∧ 1 ≤ (A.B 1).val ∧ 1 ≤ (A.B 2).val ∧ 1 ≤ (A.B 3).val
  Sa : ∀ c k, (A.Sa c k).IsFin ∧ 0 ≤ (A.Sa c k).val
  A_nonneg : ∀ n f k, NonNegOrInf (A.A n f k)
  beta : A.beta.IsFin ∧ 0 ≤ A.beta.val ∧ A.w_phase.IsFin ∧ |A.w_phase.val| * |A.beta.val| / 2 ≤ 1000
  k : A.mean = false → A.k_theta.IsFin ∧ 1 ≤ |A.k_theta.val| ∧ |A.k_theta.val| ≤ 4000
  gamma_le : gamma ≤ 100

/-- The entries that `form` computes: `U` always, `D` only for the family b (`hasD`). -/
def Computed (hasD : Bool) (o : Entry) : Prop := o.isRight = true → hasD = true

/-- "No event" of the range monitor. From `form` on it speaks only of what the program computes: `form` is called
only for the true field (ring `i < last` and an active mode), and `D` only for the family b. -/
structure MajorantQuiet (M : ArithModel) (F : Upper M) (A : MajorantArgs d p J) (jet : Fin J → Fin 3 × Fin 3)
    (hasD : Bool) (gamma : ℕ) (R : MajorantRun d p J) : Prop where
  rz : ∀ c k, (R.mono_rz k).val * (A.Sa c k).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(R.mono_rz k).val * (A.Sa c k).val|
  tx : ∀ n f k, (R.mono_tx k).val * (A.A n f k).val = 0 ∨
    (2 : ℝ) ^ (-1003 : ℤ) ≤ |(R.mono_tx k).val * (A.A n f k).val|
  form : A.true_field = true → ∀ o, Computed hasD o →
    F.quiet A.mean (uArgs M A R.sg gamma) (jetsAt jet float64Zero R.jets) o
  squares : A.true_field = true → ∀ o, Computed hasD o →
    (R.form o).val = 0 ∨ (2 : ℝ) ^ (-501 : ℤ) ≤ (R.form o).val
  phase : A.true_field = true →
    A.w_phase.abs.val * A.beta.abs.val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |A.w_phase.abs.val * A.beta.abs.val|
  phase' : A.true_field = true → (M.mul_rn A.w_phase.abs A.beta.abs).val * (heldB A 11).val = 0 ∨
    (2 : ℝ) ^ (-1003 : ℤ) ≤ |(M.mul_rn A.w_phase.abs A.beta.abs).val * (heldB A 11).val|
  gam : A.true_field = true → (heldB A 5).val ^ gamma = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (heldB A 5).val ^ gamma

/-- **`HoldErrors._majorants`**, the rounding conclusions of the page. `M` is `+infinity` where a bound of the row is
not finite. If `M` is finite, the finite jets of line 516 are at least `1 - 10^4 u` times the exact ones, and `M` is at
least `(1 + 0.99 10^-9) M°`, with `M°` in exact arithmetic from the held bounds, `Sa`, the EXACT jets and the exact
formula of `form`. Not in this statement: that `M°` bounds the length of `D_h` (conclusion 2 of the page), and the
last point of the page (`M` is at least `10^9` times the part of the sample error that comes from `V`, and it bounds
the intermediate sums of `form` at real points). That no `M` is below 0 is `_majorants.nonneg`. -/
def HoldErrors._majorants.Contract : Prop :=
  ∀ (M : ArithModel) (F : Upper M) (d p J : ℕ) (A : MajorantArgs d p J) (jet : Fin J → Fin 3 × Fin 3) (hasD : Bool)
    (gamma : ℕ), MajorantFacts A gamma → ∀ R ∈ HoldErrors._majorants M F A jet hasD gamma,
    MajorantQuiet M F A jet hasD gamma R →
      (¬(∀ q, (A.B q).IsFin) → ∀ c, R.M c = .posInf) ∧
      ∀ c, (R.M c).IsFin → (c = 0 ∨ hasD = true) →
        (∀ n f, (R.jets n f).IsFin → (1 - 10 ^ 4 * u) * jetsExact A n f ≤ (R.jets n f).val) ∧
        (1 + 99 / 10 ^ 11) * majorantJet F A jet gamma c ≤ (R.M c).val

/-! ## The proof: single steps -/

lemma bern (n : ℕ) : 1 - n * u ≤ (1 - u) ^ n := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have := one_add_mul_le_pow (a := -u) (by linarith) n
  simpa [sub_eq_add_neg, mul_neg] using this

lemma pow_low {a f : Float64Val} {e : ℕ} (h : f ∈ torch_pow a e) (na : NonNegOrInf a) (a1 : 1 ≤ a.val)
    (ff : f.IsFin) : (1 - 51 / 10 * u) * a.val ^ e ≤ f.val ∧ 1 / 2 ≤ f.val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have err := ((h na).2 ff).2 a1
  have one : 1 ≤ a.val ^ e := one_le_pow₀ a1
  rw [abs_le] at err
  have low : (1 - 51 / 10 * u) * a.val ^ e ≤ f.val := by linarith [err.1]
  refine ⟨low, le_trans ?_ low⟩
  have := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - 51 / 10 * u by linarith) one zero_le_one (by linarith)
  simpa using this

lemma mono_low (M : ArithModel) {n : ℕ} {a b : Float64Val} {m : Fin (n * n) → Float64Val}
    (h : m ∈ monomials M n a b) (na : NonNegOrInf a) (nb : NonNegOrInf b) (k : Fin (n * n)) :
    NonNegOrInf (m k) ∧ (1 ≤ a.val → 1 ≤ b.val → (m k).IsFin →
      (1 - u) * (1 - 51 / 10 * u) ^ 2 * (a.val ^ flat_left k * b.val ^ flat_right k) ≤ (m k).val) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨x, hx, h1⟩ := Prog.mem_bind.1 (Prog.mem_each.1 h k)
  obtain ⟨y, hy, h2⟩ := Prog.mem_bind.1 h1
  rw [Prog.mem_pure] at h2
  rw [h2]
  refine ⟨nonNegOrInf_mul_rn M (hx na).1 (hy nb).1, fun a1 b1 fin => ?_⟩
  have args := mul_rn_isFin_args M fin
  obtain ⟨lx, hx2⟩ := pow_low hx na a1 args.1
  obtain ⟨ly, hy2⟩ := pow_low hy nb b1 args.2
  have big : (1 / 4 : ℝ) ≤ x.val * y.val := by
    have := mul_le_mul hx2 hy2 (by norm_num) (le_trans (by norm_num) hx2)
    linarith
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ x.val * y.val :=
    le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -2)) (by norm_num)) big
  have e := rn_rel_err_pos M normal
  rw [abs_le] at e
  have low : (1 - u) * (x.val * y.val) ≤ (M.mul_rn x y).val := by
    rw [mul_rn_val M fin]; linarith [e.1]
  refine le_trans ?_ low
  have q : (0 : ℝ) ≤ 1 - 51 / 10 * u := by linarith
  have pa : (0 : ℝ) ≤ a.val ^ flat_left k := pow_nonneg (by linarith) _
  have pb : (0 : ℝ) ≤ b.val ^ flat_right k := pow_nonneg (by linarith) _
  have m := mul_le_mul lx ly (mul_nonneg q pb) (le_trans (by norm_num) hx2)
  have m' := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 1 - u by linarith)
  refine le_trans (le_of_eq ?_) m'
  ring

/-- One entry of a product of two matrices whose first factor is at least `lam` times a reference. -/
lemma mm_low (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val} (h : CheckedSigned a b r)
    (len : N ≤ 2 ^ 17)
    (a0 : ∀ i, NonNegOrInf (a i)) (b0 : ∀ i, NonNegOrInf (b i))
    (q : ∀ i, (a i).val * (b i).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a i).val * (b i).val|) (rf : r.IsFin)
    {lam : ℝ} {α : Fin N → ℝ} (la : ∀ i, (a i).IsFin → lam * α i ≤ (a i).val) :
    (1 - u) ^ (N + 1) * (lam * ∑ i, α i * (b i).val) ≤ r.val ∧ (r.val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ r.val) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨fin, lo, _, z⟩ := mm_quiet M h len (fun i => val_nonneg (a0 i)) (fun i => val_nonneg (b0 i)) q rf
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)) lo, z⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (la i (fin i).1) (val_nonneg (b0 i))

/-- A rounded sum of two numbers that are 0 or at least a representable `τ`. -/
lemma add_step (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) {τ : ℝ} (rep : IsFloat64Unbounded τ)
    (τ0 : 0 < τ) (za : a.val = 0 ∨ τ ≤ a.val) (zb : b.val = 0 ∨ τ ≤ b.val) :
    (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧ ((M.add_rn a b).val = 0 ∨ τ ≤ (M.add_rn a b).val) := by
  have a0 : 0 ≤ a.val := za.elim (fun e => e.ge) fun e => τ0.le.trans e
  have b0 : 0 ≤ b.val := zb.elim (fun e => e.ge) fun e => τ0.le.trans e
  have rel := add_rn_rel_err M h
  rw [abs_of_nonneg (add_nonneg a0 b0), abs_le] at rel
  refine ⟨by linarith [rel.1], ?_⟩
  rw [add_rn_val M h]
  have big : τ ≤ a.val + b.val → τ ≤ M.rn (a.val + b.val) := fun w => le_rn_of_le M rep w
  rcases za with x | x
  · rcases zb with y | y
    · exact Or.inl (by rw [x, y, add_zero, rn_zero])
    · exact Or.inr (big (by linarith))
  · exact Or.inr (big (by linarith))

/-- A rounded product of a number that is 0 or at least `α` and a number at least `β`. -/
lemma mul_step (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn a b).IsFin) {α β la lb : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (za : a.val = 0 ∨ α ≤ a.val) (zb : β ≤ b.val) (big : (2 : ℝ) ^ (-1022 : ℤ) ≤ α * β)
    (la0 : 0 ≤ la) (lb0 : 0 ≤ lb) (ha : la ≤ a.val) (hb : lb ≤ b.val) :
    (1 - u) * (la * lb) ≤ (M.mul_rn a b).val ∧ ((M.mul_rn a b).val = 0 ∨ α * β / 2 ≤ (M.mul_rn a b).val) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have q : (0 : ℝ) ≤ 1 - u := by linarith
  have a0 : 0 ≤ a.val := la0.trans ha
  have mono : la * lb ≤ a.val * b.val := mul_le_mul ha hb lb0 a0
  rw [mul_rn_val M h]
  rcases za with z | z
  · have : la * lb ≤ 0 := by rwa [z, zero_mul] at mono
    rw [z, zero_mul, rn_zero]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos q this, Or.inl rfl⟩
  · have ab : α * β ≤ a.val * b.val := mul_le_mul z zb hβ.le a0
    have e := rn_rel_err_pos M (big.trans ab)
    rw [abs_le] at e
    have low : (1 - u) * (a.val * b.val) ≤ M.rn (a.val * b.val) := by linarith [e.1]
    refine ⟨(mul_le_mul_of_nonneg_left mono q).trans low, Or.inr (le_trans ?_ low)⟩
    have h1 := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - u by linarith) ab (mul_pos hα hβ).le q
    linarith

/-! ## The root of the sum of squares -/

lemma fold_fin (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : ∀ (l : List (Fin n)) (s0 : Float64Val),
    (List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) s0 l).IsFin → s0.IsFin := by
  intro l
  induction l with
  | nil => intro s0 h; simpa only [List.foldl_nil] using h
  | cons a tl ih =>
    intro s0 h
    simp only [List.foldl_cons] at h
    exact (add_rn_isFin_args M (ih _ h)).1

lemma fold_low (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val)
    (big : ∀ i, (x i).val = 0 ∨ (2 : ℝ) ^ (-501 : ℤ) ≤ (x i).val) :
    ∀ (l : List (Fin n)) (s0 : Float64Val), (s0.val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ s0.val) →
      (List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) s0 l).IsFin →
      (∀ i ∈ l, (x i).IsFin) ∧
      (1 - u) ^ (2 * l.length) * (s0.val + (l.map fun i => (x i).val ^ 2).sum)
        ≤ (List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) s0 l).val ∧
      ((List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) s0 l).val = 0 ∨
        (2 : ℝ) ^ (-1004 : ℤ) ≤ (List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) s0 l).val) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have q : (0 : ℝ) ≤ 1 - u := by linarith
  have T : (0 : ℝ) < 2 ^ (-1004 : ℤ) := zpow_pos two_pos _
  have rep : IsFloat64Unbounded ((2 : ℝ) ^ (-1004 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  intro l
  induction l with
  | nil =>
    intro s0 z h
    simp only [List.foldl_nil] at h ⊢
    exact ⟨by simp, by simp, z⟩
  | cons a tl ih =>
    intro s0 z h
    simp only [List.foldl_cons] at h ⊢
    have s1f : (M.add_rn s0 (M.mul_rn (x a) (x a))).IsFin := fold_fin M x tl _ h
    have args := add_rn_isFin_args M s1f
    have xa := mul_rn_isFin_args M args.2
    have mv : (M.mul_rn (x a) (x a)).val = M.rn ((x a).val * (x a).val) := mul_rn_val M args.2
    have mlow : (1 - u) * (x a).val ^ 2 ≤ (M.mul_rn (x a) (x a)).val ∧
        ((M.mul_rn (x a) (x a)).val = 0 ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ (M.mul_rn (x a) (x a)).val) := by
      rw [mv, ← sq]
      rcases big a with w | w
      · rw [w]
        have z2 : ((0 : ℝ)) ^ 2 = 0 := by norm_num
        rw [z2, rn_zero, mul_zero]
        exact ⟨le_rfl, Or.inl rfl⟩
      · have sq1 : (2 : ℝ) ^ (-1002 : ℤ) ≤ (x a).val ^ 2 := by
          have h2 := mul_le_mul w w (zpow_nonneg zero_le_two _) (le_trans (zpow_nonneg zero_le_two _) w)
          rw [← zpow_add₀ two_ne_zero, ← sq] at h2
          exact h2
        have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (x a).val ^ 2 :=
          (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans sq1
        have e := rn_rel_err_pos M normal
        rw [abs_le] at e
        refine ⟨by linarith [e.1], Or.inr ?_⟩
        refine le_rn_of_le M rep (le_trans ?_ sq1)
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    obtain ⟨stepLow, stepZ⟩ := add_step M s1f rep T z mlow.2
    have s0nn : 0 ≤ s0.val := z.elim (fun e => e.ge) fun e => T.le.trans e
    obtain ⟨fin, low, z'⟩ := ih _ stepZ h
    refine ⟨fun i hi => ?_, ?_, z'⟩
    · rcases List.mem_cons.1 hi with e | e
      · rw [e]; exact xa.1
      · exact fin i e
    refine le_trans ?_ low
    have S0 : 0 ≤ (tl.map fun i => (x i).val ^ 2).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
      exact sq_nonneg _
    rw [List.length_cons, List.map_cons, List.sum_cons,
      show 2 * (tl.length + 1) = 2 * tl.length + 2 by ring, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg q _)
    set s1 := (M.add_rn s0 (M.mul_rn (x a) (x a))).val with hs1
    set m := (M.mul_rn (x a) (x a)).val with hm
    set S := (tl.map fun i => (x i).val ^ 2).sum with hS
    have q2 : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ q (by linarith)
    have h1 : (1 - u) ^ 2 * (s0.val + (x a).val ^ 2) ≤ s1 := by
      refine le_trans ?_ stepLow
      rw [sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ q
      have h2 := mul_le_of_le_one_left s0nn (show 1 - u ≤ 1 by linarith)
      rw [mul_add]
      linarith [mlow.1]
    have h3 := mul_le_of_le_one_left S0 q2
    have e1 : (1 - u) ^ 2 * (s0.val + ((x a).val ^ 2 + S))
        = (1 - u) ^ 2 * (s0.val + (x a).val ^ 2) + (1 - u) ^ 2 * S := by ring
    rw [e1]
    exact add_le_add h1 h3

/-- `sum(a * a for a in x).sqrt()` for at most nine numbers that are 0 or not tiny. -/
lemma root_low (M : ArithModel) {n : ℕ} (hn : n ≤ 9) (x : Fin n → Float64Val) (nn : ∀ i, NonNegOrInf (x i))
    (big : ∀ i, (x i).val = 0 ∨ (2 : ℝ) ^ (-501 : ℤ) ≤ (x i).val) (h : (root_of_squares M x).IsFin) :
    (∀ i, (x i).IsFin) ∧ (1 - 10 * u) * Real.sqrt (∑ i, (x i).val ^ 2) ≤ (root_of_squares M x).val ∧
      ((root_of_squares M x).val = 0 ∨ (2 : ℝ) ^ (-503 : ℤ) ≤ (root_of_squares M x).val) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have q : (0 : ℝ) ≤ 1 - u := by linarith
  set s := List.foldl (fun s c => M.add_rn s (M.mul_rn (x c) (x c))) float64Zero (List.finRange n) with hs
  have r : root_of_squares M x = M.sqrt_rn s := rfl
  rw [r] at h ⊢
  -- the sum is finite and `≥ 0`, else the root is not finite
  have sfin : s.IsFin ∧ 0 ≤ s.val := by
    rw [M.sqrt_rn_eq] at h
    cases hc : s with
    | finite v hv =>
      rw [hc] at h
      refine ⟨trivial, ?_⟩
      change 0 ≤ v
      by_contra neg
      simp only [if_neg neg] at h
      exact h
    | posInf => rw [hc] at h; exact h.elim
    | negInf => rw [hc] at h; exact h.elim
    | nan => rw [hc] at h; exact h.elim
  obtain ⟨sf, s0⟩ := sfin
  have sv : M.sqrt_rn s = roundRNVal M.rn M.rn_mem (Real.sqrt s.val) := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin sf
    have v0 : 0 ≤ v := by rw [e] at s0; exact s0
    rw [M.sqrt_rn_eq, e]
    simp only [if_pos v0]
    rfl
  rw [sv] at h ⊢
  have val := roundRNVal_val M h
  have f := fold_low M x big (List.finRange n) float64Zero (Or.inl val_float64Zero) sf
  obtain ⟨fin, low, z⟩ := f
  rw [← hs] at low z
  rw [val_float64Zero, zero_add, List.length_finRange, ← Fin.sum_univ_def] at low
  refine ⟨fun i => fin i (List.mem_finRange i), ?_⟩
  set S := ∑ i, (x i).val ^ 2 with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the root of the computed sum
  have rootLow : (1 - u) ^ n * Real.sqrt S ≤ Real.sqrt s.val := by
    have e : Real.sqrt ((1 - u) ^ (2 * n) * S) = (1 - u) ^ n * Real.sqrt S := by
      rw [show 2 * n = n * 2 by ring, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg q _)]
    rw [← e]
    exact Real.sqrt_le_sqrt low
  have normal : Real.sqrt s.val = 0 ∨ (2 : ℝ) ^ (-502 : ℤ) ≤ Real.sqrt s.val := by
    rcases z with w | w
    · exact Or.inl (by rw [w, Real.sqrt_zero])
    · refine Or.inr ?_
      have e : (2 : ℝ) ^ (-1004 : ℤ) = ((2 : ℝ) ^ (-502 : ℤ)) ^ 2 := by
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      have := Real.sqrt_le_sqrt w
      rwa [e, Real.sqrt_sq (zpow_nonneg zero_le_two _)] at this
  have rnLow : (1 - u) * Real.sqrt s.val ≤ M.rn (Real.sqrt s.val) ∧
      (M.rn (Real.sqrt s.val) = 0 ∨ (2 : ℝ) ^ (-503 : ℤ) ≤ M.rn (Real.sqrt s.val)) := by
    rcases normal with w | w
    · rw [w, rn_zero, mul_zero]
      exact ⟨le_rfl, Or.inl rfl⟩
    · have e := rn_rel_err_pos M ((zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -502)).trans w)
      rw [abs_le] at e
      have l : (1 - u) * Real.sqrt s.val ≤ M.rn (Real.sqrt s.val) := by linarith [e.1]
      refine ⟨l, Or.inr (le_trans ?_ l)⟩
      have half : (2 : ℝ) ^ (-503 : ℤ) = 1 / 2 * 2 ^ (-502 : ℤ) := by
        rw [show (-503 : ℤ) = -1 + -502 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [half]
      exact mul_le_mul (by linarith) w (zpow_nonneg zero_le_two _) q
  rw [val]
  refine ⟨?_, rnLow.2⟩
  have b : 1 - 10 * u ≤ (1 - u) ^ (n + 1) := by
    refine le_trans ?_ (bern (n + 1))
    have : ((n + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (by omega : n + 1 ≤ 10)
    have := mul_le_mul_of_nonneg_right this hu0
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)) (le_trans ?_ rnLow.1)
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left rootLow q

/-! ## `rad` and `amp` -/

lemma rad_low (M : ArithModel) {a b : Float64Val} (na : NonNegOrInf a) (nb : NonNegOrInf b)
    (h : (clamp_floor (M.add_rn a b) float64One).IsFin) :
    (1 - u) * max 1 (a.val + b.val) ≤ (clamp_floor (M.add_rn a b) float64One).val ∧
      1 ≤ (clamp_floor (M.add_rn a b) float64One).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have a0 := val_nonneg na
  have b0 := val_nonneg nb
  have n := nonNegOrInf_add_rn M na nb
  unfold clamp_floor at h ⊢
  by_cases c : Float64Val.lt (M.add_rn a b) float64One
  · rw [if_pos c, val_float64One]
    refine ⟨?_, le_rfl⟩
    have af : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val < 1 := by
      cases hc : M.add_rn a b with
      | finite v hv => rw [hc] at c; exact ⟨trivial, c⟩
      | posInf => rw [hc] at c; exact c.elim
      | negInf => exact absurd hc n.1
      | nan => rw [hc] at c; exact c.elim
    have rel := add_rn_rel_err M af.1
    rw [abs_of_nonneg (add_nonneg a0 b0), abs_le] at rel
    have : (1 - u) * (a.val + b.val) ≤ 1 := by linarith [rel.1, af.2]
    rcases le_total (a.val + b.val) 1 with w | w
    · rw [max_eq_left w, mul_one]; linarith
    · rwa [max_eq_right w]
  · rw [if_neg c] at h ⊢
    have one : 1 ≤ (M.add_rn a b).val := by
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin h
      rw [e] at c ⊢
      exact not_lt.1 c
    have rel := add_rn_rel_err M h
    rw [abs_of_nonneg (add_nonneg a0 b0), abs_le] at rel
    refine ⟨?_, one⟩
    rcases le_total (a.val + b.val) 1 with w | w
    · rw [max_eq_left w, mul_one]; linarith
    · rw [max_eq_right w]; linarith [rel.1]

/-- `exp(|omega| |beta| phase)` with the two rounded products. -/
lemma amp_low (M : ArithModel) {w b ph amp : Float64Val}
    (h : amp ∈ torch_exp (M.mul_rn (M.mul_rn w b) ph)) (nw : NonNegOrInf w) (nb : NonNegOrInf b)
    (nph : NonNegOrInf ph) (cap : w.val * b.val ≤ 2000)
    (q1 : w.val * b.val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |w.val * b.val|)
    (q2 : (M.mul_rn w b).val * ph.val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(M.mul_rn w b).val * ph.val|)
    (af : amp.IsFin) :
    NonNegOrInf amp ∧ (1 - 1600 * u) * Real.exp (w.val * b.val * ph.val) ≤ amp.val ∧ 1 / 2 ≤ amp.val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have q : (0 : ℝ) ≤ 1 - u := by linarith
  have narg : NonNegOrInf (M.mul_rn (M.mul_rn w b) ph) := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M nw nb) nph
  obtain ⟨namp, rest⟩ := h narg
  obtain ⟨argf, err⟩ := rest af
  refine ⟨namp, ?_⟩
  have args := mul_rn_isFin_args M argf
  have w0 := val_nonneg nw
  have b0 := val_nonneg nb
  have p0 := val_nonneg nph
  -- a rounded product of numbers `>= 0` that is 0 or not tiny
  have low : ∀ x : ℝ, 0 ≤ x → (x = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |x|) → (1 - u) * x ≤ M.rn x := by
    intro x x0 hx
    rcases hx with e | e
    · rw [e, mul_zero, rn_zero]
    · rw [abs_of_nonneg x0] at e
      have r := rn_rel_err_pos M ((zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1003)).trans e)
      rw [abs_le] at r
      linarith [r.1]
  have l1 : (1 - u) * (w.val * b.val) ≤ (M.mul_rn w b).val := by
    rw [mul_rn_val M args.1]; exact low _ (mul_nonneg w0 b0) q1
  have qp0 : 0 ≤ (M.mul_rn w b).val := le_trans (mul_nonneg q (mul_nonneg w0 b0)) l1
  have l2 : (1 - u) * ((M.mul_rn w b).val * ph.val) ≤ (M.mul_rn (M.mul_rn w b) ph).val := by
    rw [mul_rn_val M argf]; exact low _ (mul_nonneg qp0 p0) q2
  set E := w.val * b.val * ph.val with hE
  set arg := (M.mul_rn (M.mul_rn w b) ph).val with harg
  have E0 : 0 ≤ E := mul_nonneg (mul_nonneg w0 b0) p0
  have argE : (1 - u) ^ 2 * E ≤ arg := by
    refine le_trans ?_ l2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 p0) q
    refine le_trans (le_of_eq ?_) this
    rw [hE]; ring
  have amp_le : amp.val < 2 ^ 1024 := by
    refine lt_of_le_of_lt ((le_abs_self _).trans (abs_val_le_omegaMax af)) ?_
    exact_mod_cast omegaMax_lt_two_zpow
  rw [abs_le] at err
  have expLow : (1 - 31 / 10 * u) * Real.exp arg ≤ amp.val := by linarith [err.1]
  have expUp : Real.exp arg ≤ 2 ^ 1025 := by
    have h1 : (1 / 2 : ℝ) * Real.exp arg ≤ amp.val :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) expLow
    have h2 : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [pow_succ']
    rw [h2]; linarith
  have argUp : arg ≤ 711 := by
    have h1 := Real.log_le_log (Real.exp_pos _) expUp
    rw [Real.log_exp, Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    push_cast at h1
    linarith
  have E720 : E ≤ 720 := by
    have h1 : (99 / 100 : ℝ) ≤ (1 - u) ^ 2 := by
      have : (1 : ℝ) - 1 / 10 ^ 15 ≤ 1 - u := by linarith
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this 2)
    have := mul_le_mul_of_nonneg_right h1 E0
    linarith
  have argLow : E - 1440 * u ≤ arg := by
    refine le_trans ?_ argE
    have h1 : 1 - 2 * u ≤ (1 - u) ^ 2 := by
      have := bern 2; simpa using this
    have h2 := mul_le_mul_of_nonneg_right h1 E0
    have h3 := mul_le_mul_of_nonneg_right E720 (show 0 ≤ 2 * u by linarith)
    linarith
  have e1 : (1 - 1440 * u) * Real.exp E ≤ Real.exp arg := by
    have h1 : 1 - 1440 * u ≤ Real.exp (-(1440 * u)) := by
      have := Real.add_one_le_exp (-(1440 * u)); linarith
    refine le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have main : (1 - 1600 * u) * Real.exp E ≤ amp.val := by
    have k : (1 : ℝ) - 1600 * u ≤ (1 - 31 / 10 * u) * (1 - 1440 * u) := by unfold u; norm_num
    refine le_trans (mul_le_mul_of_nonneg_right k (Real.exp_pos _).le) (le_trans ?_ expLow)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e1 (by linarith)
  refine ⟨main, le_trans ?_ main⟩
  have := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - 1600 * u by linarith) (Real.one_le_exp E0) zero_le_one (by linarith)
  simpa using this

end holds.enclosures
