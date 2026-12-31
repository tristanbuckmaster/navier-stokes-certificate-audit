import Audit.arith.residue_product
import Audit.arith.balls

/-!
# `arith/residue_product.py`: the factors of the products, and their conclusions as `arith/balls.py` uses them

Beside `residue_product.lean` (page `residue_product.md`), where `crt_tile.contract` and
`product_of_integers.contract` are. Here: `to_integers.factor` gives their assumptions on a factor from
`to_integers.contract`; then `arith/balls.lean` states what its products assume about
`product_of_integers` and `error_bound` as `MiddleFits` (the product of the middles) and `SecondFits` (the second
product of `ball_product_sharp`). Both are proved here from `product_of_integers.contract` and `error_bound.product`. At the end: a run on factors of
zeros gives no report, so the assumptions hold together.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Int

namespace arith.residue_product

open arith.balls arith.kernels.residue_product


/-! ### The factors that `to_integers` makes -/

/-- The assumptions of `to_integers.contract` on one call of `to_integers`, together. -/
structure ToIntegersRun (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (basis : ModPlan) (root : ℕ → ℕ) (bits : ℕ)
    (beforeR : RowArrays) (beforeN : Norms) (beforeQ : Rests) (aN : Norms) (aR : RowArrays) (aQ : Rests) : Prop where
  bits_range : 24 ≤ bits ∧ bits ≤ 124
  words : basis.n_words = to_integers.n_words bits
  padded : 128 ∣ g.inner_padded
  length : g.n_inner ≤ g.inner_padded
  layout : ((g.n_inner * parts cx : ℕ) : ℤ) ≤ g.ld
  exps : ∀ a < (g.rows cx beforeR).n_vals, |(g.rows cx beforeR).e a| ≤ 500
  tables : g.no_channels = false → EmitTables cx basis.n_words basis root
  channel_stride : (4 : ℤ) ∣ g.chan_stride ∧ (g.n_rows : ℤ) * g.inner_padded ≤ g.chan_stride
  channels_apart : ∀ m < basis.n_mod, ∀ m' < basis.n_mod, m ≠ m' →
    basis.chan0 m + n_channels cx (basis.kind m) ≤ basis.chan0 m' ∨
    basis.chan0 m' + n_channels cx (basis.kind m') ≤ basis.chan0 m
  normsRun : (∃ blocks, g.n_rows ≤ blocks * 4 ∧
      row_norms_by_warp M (g.rows cx beforeR) g.n_rows blocks bits beforeN = aN) ∨
    aN ∈ row_norms_by_block M (g.rows cx beforeR) g.n_rows bits beforeN
  integersRun : aR ∈ row_integers M cx basis.n_words g basis ((g.n_rows + 3) / 4) ((g.inner_padded + 511) / 512) beforeR
  restsRun : row_rests M aR.partial_ ((g.inner_padded + 511) / 512) g.n_rows ((g.n_rows + 127) / 128) aN.norm
    g.row_exp bits beforeQ = aQ
  same_exp : ∀ e, aN.row_exp = some e → ∀ i < g.n_rows, g.row_exp i = e i
  no_report : ¬aN.fault ∧ ¬aQ.fault

/-- The factor as the products read it: `A.residues` (channels `rows_padded * inner_padded = chan_stride` apart),
`A.row_exp` and `A.int_norm`. -/
def to_integers.factor_of (g : RowIntegerArgs) (aR : RowArrays) (aQ : Rests) : Factor :=
  ⟨fun ch i k => aR.out ((ch : ℤ) * g.chan_stride + i * g.inner_padded + k), g.row_exp, aQ.int_norm⟩

/-- The stored integers, position by position. -/
noncomputable def to_integers.ints (cx : Bool) (g : RowIntegerArgs) (D : Rows) : ℕ → ℕ → ℤ := fun i p =>
  stored_integer cx g D (g.row_exp i) i (p / parts cx) (p % parts cx)

/-- The inner exponent of entry `k`. -/
def to_integers.inner (g : RowIntegerArgs) : ℕ → ℤ := fun k => inner_e 0 g.inner_exp g.inner_sign k

/-- The entries of the rows that `to_integers` was given, `h + l`, conjugated with `conj`; 0 past the length. -/
noncomputable def to_integers.entries (cx : Bool) (g : RowIntegerArgs) (D : Rows) : ℕ → ℕ → ℂ := fun i k =>
  if k < g.n_inner then
    cval cx fun c => (if c = 1 ∧ g.conj = true then -1 else 1) * D.x i (k * parts cx + c)
  else 0

/-- What `error_bound` needs of a factor of `n_rows` rows with the padded length `K`: the sizes of `norm` and `rest`,
and the two norms of a row of true entries `x`, with the weights `2^(p_k)`. -/
structure FactorNear (cx : Bool) (K n_rows : ℕ) (F : Factor) (N : ℕ → ℕ → ℤ) (norm rest : ℕ → Float64Val)
    (p : ℕ → ℤ) (x : ℕ → ℕ → ℂ) : Prop where
  size : ∀ i < n_rows, RowSize (norm i) (rest i)
  zero : ∀ i < n_rows, (norm i).val = 0 → (rest i).val = 0
  x_norm : ∀ i < n_rows, ∑ k ∈ Finset.range K, (‖x i k‖ * (2 : ℝ) ^ p k) ^ 2 ≤ (norm i).val ^ 2
  x_rest : ∀ i < n_rows,
    ∑ k ∈ Finset.range K, (‖x i k - grid cx N F.row_exp p i k‖ * (2 : ℝ) ^ p k) ^ 2 ≤ (rest i).val ^ 2

/-- A sum over the positions of a row, entry by entry. -/
private lemma sum_parts (cx : Bool) (f : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n * parts cx), f a =
      ∑ k ∈ Finset.range n, ∑ c ∈ Finset.range (parts cx), f (k * parts cx + c) := by
  cases cx
  · simp [parts]
  · simp only [parts, if_true]
    rw [sum_range_pairs]
    exact Finset.sum_congr rfl fun k _ => by simp [Finset.sum_range_succ, Nat.mul_comm 2]

private lemma norm_cval_sq (cx : Bool) (f : ℕ → ℝ) : ‖cval cx f‖ ^ 2 = ∑ c ∈ Finset.range (parts cx), f c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases cx <;> simp [cval, parts, Finset.sum_range_succ, pow_two]

/-- Page, `crt_tile`, "both factors have no report": what a call of `to_integers` without report gives to the products
and to `error_bound`. From `to_integers.contract`. Also: all entries of the input are finite, and the exponents that the
function made are in `bits - 349 .. bits + 340`. -/
theorem to_integers.factor (M : ArithModel) {cx : Bool} {g : RowIntegerArgs} {basis : ModPlan} {root : ℕ → ℕ}
    {bits : ℕ} {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests} {aN : Norms} {aR : RowArrays} {aQ : Rests}
    (h : ToIntegersRun M cx g basis root bits beforeR beforeN beforeQ aN aR aQ) (channels : g.no_channels = false) :
    let D := g.rows cx beforeR
    let F := to_integers.factor_of g aR aQ
    FactorOk cx basis root g.inner_padded g.n_rows bits F (to_integers.ints cx g D) ∧
    FactorNear cx g.inner_padded g.n_rows F (to_integers.ints cx g D) aN.norm aQ.rest (to_integers.inner g)
      (to_integers.entries cx g D) ∧
    ∀ i < g.n_rows, (∀ a < D.n_vals, D.finite i a) ∧
      (aN.row_exp.isSome → (bits : ℤ) - 349 ≤ g.row_exp i ∧ g.row_exp i ≤ bits + 340) := by
  intro D F
  have rows := (to_integers.contract M h.bits_range h.words h.padded h.length h.layout h.exps h.tables
    h.channel_stride h.channels_apart h.normsRun h.integersRun h.restsRun h.same_exp h.no_report).2
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  have nv : D.n_vals = g.n_inner * parts cx := rfl
  have pos : ∀ k c, c < parts cx → (k * parts cx + c) / parts cx = k ∧ (k * parts cx + c) % parts cx = c := by
    intro k c hc
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div P0, Nat.div_eq_of_lt hc, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have at_ : ∀ i k c, c < parts cx →
      to_integers.ints cx g D i (k * parts cx + c) = stored_integer cx g D (g.row_exp i) i k c := by
    intro i k c hc
    unfold to_integers.ints
    rw [(pos k c hc).1, (pos k c hc).2]
  have expo : ∀ k c, c < parts cx → D.e (k * parts cx + c) = to_integers.inner g k := by
    intro k c hc
    have h1 : (k * parts cx + c) >>> (if cx then 1 else 0) = k >>> 0 := by
      cases cx
      · have : c = 0 := by simp [parts] at hc; omega
        simp [parts, this]
      · have : c < 2 := by simpa [parts] using hc
        simp [parts, Nat.shiftRight_eq_div_pow]; omega
    change inner_e (if cx then 1 else 0) g.inner_exp g.inner_sign (k * parts cx + c) =
      inner_e 0 g.inner_exp g.inner_sign k
    unfold inner_e
    cases g.inner_exp with
    | none => rfl
    | some q => simp only; rw [h1]
  -- the stored integer of a part is the rounded one, up to the sign of `conj`
  have signed : ∀ i k c, k < g.n_inner → c < parts cx →
      ((stored_integer cx g D (g.row_exp i) i k c : ℤ) : ℝ) =
        (if c = 1 ∧ g.conj = true then -1 else 1) * (D.integer (g.row_exp i) i (k * parts cx + c) : ℝ) := by
    intro i k c hk hc
    unfold stored_integer
    rw [if_pos ⟨hk, hc⟩]
    split_ifs <;> simp
  have sign_sq : ∀ c : ℕ, ((if c = 1 ∧ g.conj = true then -1 else 1 : ℝ)) ^ 2 = 1 := fun c => by
    split_ifs <;> norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi k hk m hm c hc
    have byte := ((rows i hi).2.2.2.2.2.2 channels k hk m hm c hc).2.2
    refine byte.trans (int_modEq_of_eq ?_)
    have e0 := at_ i k 0 P0
    rw [add_zero] at e0
    cases cx with
    | false =>
      simp only [residue_target]
      exact e0.symm
    | true => rw [e0, at_ i k 1 (by simp [parts])]
  · intro i hi
    obtain ⟨-, -, -, restOk, -⟩ := rows i hi
    obtain ⟨-, -, -, -, squares, -, -, -⟩ := restOk
    have len : g.n_inner * parts cx ≤ g.inner_padded * parts cx := Nat.mul_le_mul_right _ h.length
    rw [← Finset.sum_subset (Finset.range_mono len)]
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_)) squares
      have ha := Finset.mem_range.1 ha
      have hk : a / parts cx < g.n_inner := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hc : a % parts cx < parts cx := Nat.mod_lt _ P0
      unfold to_integers.ints
      rw [signed i _ _ hk hc, mul_pow, sign_sq, one_mul, Nat.div_add_mod' a]
    · intro a _ ha
      have : g.n_inner ≤ a / parts cx := by
        rw [Nat.le_div_iff_mul_le P0]; simpa using ha
      unfold to_integers.ints stored_integer
      rw [if_neg (by omega)]
      simp
  · intro i hi
    obtain ⟨-, -, -, restOk, -⟩ := rows i hi
    obtain ⟨⟨-, -, nf, i0⟩, -, -, -, -, top, -, -⟩ := restOk
    refine ⟨nf, i0, ?_⟩
    have t := (abs_le_of_sq_le_sq' top (by positivity)).2
    rwa [zpow_natCast] at t
  · intro i hi
    exact (rows i hi).2.2.2.2.1.1
  · exact fun i hi => (rows i hi).1
  · exact fun i hi => (rows i hi).2.1
  · intro i hi
    have norm := (rows i hi).2.2.1.1
    have entry : ∀ k < g.n_inner, (‖to_integers.entries cx g D i k‖ * (2 : ℝ) ^ to_integers.inner g k) ^ 2 =
        ∑ c ∈ Finset.range (parts cx), (D.x i (k * parts cx + c) * (2 : ℝ) ^ D.e (k * parts cx + c)) ^ 2 := by
      intro k hk
      unfold to_integers.entries
      rw [if_pos hk, mul_pow, norm_cval_sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [expo k c (Finset.mem_range.1 hc), mul_pow, sign_sq, one_mul, mul_pow]
    rw [← Finset.sum_subset (Finset.range_mono h.length)]
    · rw [Finset.sum_congr rfl fun k hk => entry k (Finset.mem_range.1 hk),
        ← sum_parts cx (fun a => (D.x i a * (2 : ℝ) ^ D.e a) ^ 2), ← nv]
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) norm
      change _ ≤ ((|D.h i a| + |D.l i a|) * (2 : ℝ) ^ D.e a) ^ 2
      refine sq_le_sq.2 ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg (D.h i a)) (abs_nonneg (D.l i a)))]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    · intro k _ hk
      unfold to_integers.entries
      rw [if_neg (by simpa using hk)]
      simp
  · intro i hi
    obtain ⟨-, -, -, restOk, -⟩ := rows i hi
    obtain ⟨-, -, rest, -, -, -, -, -⟩ := restOk
    have entry : ∀ k < g.n_inner, (‖to_integers.entries cx g D i k -
          grid cx (to_integers.ints cx g D) F.row_exp (to_integers.inner g) i k‖ *
            (2 : ℝ) ^ to_integers.inner g k) ^ 2 =
        ∑ c ∈ Finset.range (parts cx), ((D.x i (k * parts cx + c) - D.integer (g.row_exp i) i (k * parts cx + c) *
          (2 : ℝ) ^ (-g.row_exp i - D.e (k * parts cx + c))) * (2 : ℝ) ^ D.e (k * parts cx + c)) ^ 2 := by
      intro k hk
      have diff : to_integers.entries cx g D i k -
          grid cx (to_integers.ints cx g D) F.row_exp (to_integers.inner g) i k =
          cval cx fun c => (if c = 1 ∧ g.conj = true then -1 else 1) *
            (D.x i (k * parts cx + c) - D.integer (g.row_exp i) i (k * parts cx + c) *
              (2 : ℝ) ^ (-g.row_exp i - to_integers.inner g k)) := by
        unfold to_integers.entries grid
        rw [if_pos hk]
        change _ - _ * (((2 : ℝ) ^ (-g.row_exp i - to_integers.inner g k) : ℝ) : ℂ) = _
        have v : ∀ c < parts cx, ((to_integers.ints cx g D i (k * parts cx + c) : ℤ) : ℝ) =
            (if c = 1 ∧ g.conj = true then -1 else 1) * (D.integer (g.row_exp i) i (k * parts cx + c) : ℝ) :=
          fun c hc => by rw [at_ i k c hc, signed i k c hk hc]
        have v0 := v 0 P0
        cases cx with
        | false =>
          apply Complex.ext <;> simp only [cval, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Bool.false_eq_true, if_false, v0] <;> ring
        | true =>
          have v1 := v 1 (by simp [parts])
          apply Complex.ext <;> simp only [cval, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, if_true, v0, v1] <;> ring
      rw [diff, mul_pow, norm_cval_sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [expo k c (Finset.mem_range.1 hc), mul_pow, sign_sq, one_mul, mul_pow]
    rw [← Finset.sum_subset (Finset.range_mono h.length)]
    · rw [Finset.sum_congr rfl fun k hk => entry k (Finset.mem_range.1 hk),
        ← sum_parts cx (fun a => ((D.x i a - D.integer (g.row_exp i) i a * (2 : ℝ) ^ (-g.row_exp i - D.e a)) *
          (2 : ℝ) ^ D.e a) ^ 2), ← nv]
      exact rest
    · intro k _ hk
      have hk' : ¬k < g.n_inner := by simpa using hk
      have zero : grid cx (to_integers.ints cx g D) F.row_exp (to_integers.inner g) i k = 0 := by
        have z : ∀ c < parts cx, to_integers.ints cx g D i (k * parts cx + c) = 0 := fun c hc => by
          rw [at_ i k c hc]; unfold stored_integer; rw [if_neg (fun h => hk' h.1)]
        have c0 : (cval cx fun c => (to_integers.ints cx g D i (k * parts cx + c) : ℝ)) = 0 := by
          have z0 := z 0 P0
          cases cx with
          | false => apply Complex.ext <;> simp only [cval, z0] <;> simp
          | true =>
            have z1 := z 1 (by simp [parts])
            apply Complex.ext <;> simp only [cval, z0, z1] <;> simp
        unfold grid
        rw [c0, zero_mul]
      unfold to_integers.entries
      rw [if_neg hk', zero]
      simp
  · intro i hi
    obtain ⟨-, -, -, restOk, made, -⟩ := rows i hi
    obtain ⟨-, fits, -⟩ := restOk
    exact ⟨fun a ha => (fits a ha).1, fun s => ⟨(made.2 s).1, (made.2 s).2.1⟩⟩

/-- Complex or not, for the type of the entries. -/
def complexKind : Kind → Bool
  | .real => false
  | .complex => true

/-- The entry `(i, j)` of a matrix of words as a stored number of its type. -/
def readEntry : (k : Kind) → (ℤ → Float64Val) → ℤ → ℕ → ℕ → NumOf k
  | .real, f, ld, i, j => (f (place false ld i j 0) : Float64Val)
  | .complex, f, ld, i, j => ((f (place true ld i j 0), f (place true ld i j 1)) : ComplexF)

private lemma readEntry_val (k : Kind) (f : ℤ → Float64Val) (ld : ℤ) (i j : ℕ) :
    (readEntry k f ld i j).val = cval (complexKind k) fun c => (f (place (complexKind k) ld i j c)).val := by
  cases k <;> rfl

private lemma readEntry_fin (k : Kind) (f : ℤ → Float64Val) (ld : ℤ) (i j : ℕ) (fin : (readEntry k f ld i j).IsFin) :
    ∀ c < parts (complexKind k), (f (place (complexKind k) ld i j c)).IsFin := by
  intro c hc
  cases k with
  | real =>
    obtain rfl : c = 0 := by simpa [complexKind, parts] using hc
    exact fin
  | complex =>
    have : c = 0 ∨ c = 1 := by simp [complexKind, parts] at hc; omega
    rcases this with rfl | rfl
    · exact fin.1
    · exact fin.2

private lemma readEntry_size (k : Kind) (f : ℤ → Float64Val) (ld : ℤ) (i j : ℕ) :
    ‖(readEntry k f ld i j).val‖ ≤ (readEntry k f ld i j).size := by
  cases k with
  | real => exact le_of_eq (Complex.norm_real _)
  | complex => exact Complex.norm_le_abs_re_add_abs_im _

/-- A row of length `L`, padded with zeros to length `K`. -/
private lemma sum_padded {L K : ℕ} (le : L ≤ K) (f : ℕ → ℂ) (zero : ∀ k, L ≤ k → f k = 0) :
    ∑ k ∈ Finset.range K, f k = ∑ t : Fin L, f t := by
  rw [Fin.sum_univ_eq_sum_range f L]
  exact (Finset.sum_subset (Finset.range_mono le) fun k _ h => zero k (by simpa using h)).symm

/-- Page, `error_bound`, "Together with `product_of_integers`": the product of the middles of two ball matrices is what
`ball_product`, `ball_product_sharp` (`arith/balls.lean`) assume of it.

Assumes what `product_of_integers.contract` assumes (`alpha = 1`, no `C`, `Ol` given, not `lower`, as the two ball
products call it), and for both factors `FactorNear`, the second with the opposite inner exponents (supplier:
`to_integers.factor`); the rows that `to_integers` read are the middles of the balls (`IntegerOperand`, glue). -/
theorem product_of_integers.middleFits (M : ArithModel) {ka kb k : Kind} {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ}
    {chan_mod : ℕ → ℕ} (plan : PlanOk (complexKind k) basis root B chan_mod) {K L n_a n_b bits_a bits_b : ℕ}
    {Fa Fb : Factor} {Na Nb : ℕ → ℕ → ℤ}
    (fa : FactorOk (complexKind k) basis root K n_a bits_a Fa Na)
    (fb : FactorOk (complexKind k) basis root K n_b bits_b Fb Nb) (bits : bits_a + bits_b ≤ B)
    (length : 128 ∣ K ∧ 0 < K) {norm_a rest_a norm_b rest_b : ℕ → Float64Val} {p : ℕ → ℤ} {xa xb : ℕ → ℕ → ℂ}
    (near_a : FactorNear (complexKind k) K n_a Fa Na norm_a rest_a p xa)
    (near_b : FactorNear (complexKind k) K n_b Fb Nb norm_b rest_b (fun t => -p t) xb)
    {a : Fin n_a → Fin L → BallOf ka} {b : Fin n_b → Fin L → BallOf kb} (padded : L ≤ K)
    (mid_a : ∀ (i : Fin n_a) k, xa i k = if h : k < L then midpoint (a i ⟨k, h⟩) else 0)
    (mid_b : ∀ (j : Fin n_b) k, xb j k = if h : k < L then midpoint (b j ⟨k, h⟩) else 0)
    {ld_c ld_o : ℤ} {has_o_3 : Bool} {junk : Tile → ℕ → ℕ → ℕ → ℕ}
    (layout : ((n_b * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o) {before after : CrtArrays}
    (run : after ∈ product_of_integers M (complexKind k) basis chan_mod K Fa Fb n_a n_b float64One none none ld_c true
      has_o_3 ld_o false junk before)
    (no_report : ¬after.fault) :
    let E := error_bound M (fun i : Fin n_a => norm_a i) (fun i => rest_a i) (fun j : Fin n_b => norm_b j)
      (fun j => rest_b j) float64One
    MiddleFits (k := k) (fun i j => readEntry k after.o_hi ld_o i j) (fun i j => readEntry k after.o_lo ld_o i j)
      E.row1 E.row2 E.col1 E.col2 (fun i j => ∑ t, midpoint (a i t) * midpoint (b j t)) := by
  intro E
  have one : float64One.IsFin ∧ |float64One.val| = (2 : ℝ) ^ (0 : ℤ) := ⟨trivial, by simp [float64One, Float64Val.val]⟩
  have one_val : float64One.val = 1 := by simp [float64One, Float64Val.val]
  have nonneg : ∀ {norm rest : Float64Val}, RowSize norm rest → NonNegOrInf norm ∧ NonNegOrInf rest := fun s =>
    ⟨nonNegOrInf_of_fin s.finite.1 s.norm_range.1, nonNegOrInf_of_fin s.finite.2 s.rest_range.1⟩
  have a_nonneg : ∀ i : Fin n_a, NonNegOrInf (norm_a i) ∧ NonNegOrInf (rest_a i) := fun i =>
    nonneg (near_a.size i i.isLt)
  have b_nonneg : ∀ j : Fin n_b, NonNegOrInf (norm_b j) ∧ NonNegOrInf (rest_b j) := fun j =>
    nonneg (near_b.size j j.isLt)
  have bound := error_bound.contract M (m := n_a) (n := n_b) (alpha := float64One) (g := 0) ⟨by norm_num, by norm_num⟩
    one a_nonneg b_nonneg
  have done := (product_of_integers.contract M plan fa fb bits length layout run no_report).1
  have entry : ∀ (i : Fin n_a) (j : Fin n_b), _ := fun i j =>
    (done i i.isLt j j.isLt (fun h => Bool.noConfusion h))
  have c_zero : ∀ i j : ℕ, (cval (complexKind k) fun c => (word none (place (complexKind k) ld_c i j c)).val) = 0 := by
    intro i j
    cases k <;> apply Complex.ext <;> simp [cval, word, complexKind, val_float64Zero]
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, fun i j fin => ?_⟩
  · obtain ⟨f1, f2, -⟩ := bound.2.2.1 i (near_a.size i i.isLt)
    exact ⟨⟨f1, (bound.1 i).1.2 f1⟩, ⟨f2, (bound.1 i).2.2 f2⟩⟩
  · obtain ⟨f1, f2, -⟩ := bound.2.2.2.1 j (near_b.size j j.isLt)
    exact ⟨⟨f1, (bound.2.1 j).1.2 f1⟩, ⟨f2, (bound.2.1 j).2.2 f2⟩⟩
  · have low : ∀ c < parts (complexKind k), LowWord u (after.o_hi (place (complexKind k) ld_o i j c))
        (after.o_lo (place (complexKind k) ld_o i j c)) := by
      intro c hc fin
      obtain ⟨out, eh, el, -, ok, -⟩ := (entry i j).1 c hc
      rw [eh] at fin ⊢
      rw [el rfl]
      obtain ⟨-, -, f, -, -, lo, -⟩ := ok fin
      exact ⟨f, lo⟩
    cases k with
    | real => exact low 0 (by simp [complexKind, parts])
    | complex => exact ⟨low 0 (by simp [complexKind, parts]), low 1 (by simp [complexKind, parts])⟩
  · obtain ⟨d, grid_eq⟩ := entry i j
    obtain ⟨lo, elo, -, -, err⟩ := d.moduli (readEntry_fin k _ _ _ _ fin)
    have ea : (readEntry k after.o_lo ld_o i j).val = lo := by rw [readEntry_val]; exact (elo rfl).symm
    have eh := readEntry_val k after.o_hi ld_o i j
    rw [ea]
    rw [← eh, c_zero, grid_eq p] at err
    set hi := (readEntry k after.o_hi ld_o i j).val with hhi
    have w_pos : ∀ t ∈ Finset.range K, (0 : ℝ) < 2 ^ p t := fun t _ => zpow_pos two_pos _
    have y_weight : ∀ (z : ℂ) (t : ℕ), ‖z‖ / (2 : ℝ) ^ p t = ‖z‖ * 2 ^ (-p t) := fun z t => by
      rw [zpow_neg, div_eq_mul_inv]
    have product := error_bound.product M (m := n_a) (n := n_b) (alpha := float64One) (g := 0)
      (norm_a := fun i => norm_a i) (rest_a := fun i => rest_a i) (norm_b := fun j => norm_b j)
      (rest_b := fun j => rest_b j) ⟨by norm_num, by norm_num⟩ one a_nonneg b_nonneg i j (near_a.size i i.isLt)
      (near_b.size j j.isLt) (Finset.range K) (fun t => (2 : ℝ) ^ p t) w_pos (xa i) (xb j)
      (grid (complexKind k) Na Fa.row_exp p i) (grid (complexKind k) Nb Fb.row_exp (fun t => -p t) j)
      (near_a.x_norm i i.isLt) (near_a.x_rest i i.isLt)
      (by simp only [y_weight]; exact near_b.x_norm j j.isLt)
      (by simp only [y_weight]; exact near_b.x_rest j j.isLt)
      (out := hi) (lo := lo) (c_hi := 0) (c_lo := 0) (by simp) (by simpa using err)
    simp only [add_zero, zero_add, norm_zero, mul_zero, one_val, Complex.ofReal_one, one_mul] at product
    have sum : ∑ t ∈ Finset.range K, xa i t * xb j t = ∑ t : Fin L, midpoint (a i t) * midpoint (b j t) := by
      rw [sum_padded padded _ (fun t h => by rw [mid_a i t, dif_neg (by omega), zero_mul])]
      exact Finset.sum_congr rfl fun t _ => by rw [mid_a i t, mid_b j t, dif_pos t.isLt, dif_pos t.isLt]
    rw [sum] at product
    refine product.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact readEntry_size k _ _ _ _

/-- Page, `error_bound`, for the second product of `ball_product_sharp` (lines 873-879): what `SecondFits` of
`arith/balls.lean` states. The matrices are real; a row of `X`, `Y` has `L + L` entries, padded to `K`. No inner
exponents. `after.o_lo` is not written (`Ol` is not given): the low word is the one that was dropped.

Assumes what `product_of_integers.contract` assumes (`alpha = 1`, no `C`), `FactorNear` for both factors with the
entries of `X`, `Y` (`to_integers.factor`), finite entries (same), `bits - 349 ≤ s` (same), and `s_i + t_j ≤ 899`
(point 4 of `to_integers`: `s ≤ bits + 340`, with `bits = 40` here). -/
theorem product_of_integers.secondFits (M : ArithModel) {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ} {chan_mod : ℕ → ℕ}
    (plan : PlanOk false basis root B chan_mod) {K L n_a n_b bits_a bits_b : ℕ} {Fa Fb : Factor}
    {Na Nb : ℕ → ℕ → ℤ} (fa : FactorOk false basis root K n_a bits_a Fa Na)
    (fb : FactorOk false basis root K n_b bits_b Fb Nb) (bits : bits_a + bits_b ≤ B) (length : 128 ∣ K ∧ 0 < K)
    {norm_a rest_a norm_b rest_b : ℕ → Float64Val} {xa xb : ℕ → ℕ → ℂ}
    (near_a : FactorNear false K n_a Fa Na norm_a rest_a (fun _ => 0) xa)
    (near_b : FactorNear false K n_b Fb Nb norm_b rest_b (fun _ => 0) xb)
    (exps_a : ∀ i < n_a, (bits_a : ℤ) - 349 ≤ Fa.row_exp i) (exps_b : ∀ j < n_b, (bits_b : ℤ) - 349 ≤ Fb.row_exp j)
    (exps_sum : ∀ i < n_a, ∀ j < n_b, Fa.row_exp i + Fb.row_exp j ≤ 899)
    {X : Fin n_a → Fin L ⊕ Fin L → Float64Val} {Y : Fin n_b → Fin L ⊕ Fin L → Float64Val} (padded : L + L ≤ K)
    (finite : (∀ i t, (X i t).IsFin) ∧ ∀ j t, (Y j t).IsFin)
    (row_a : ∀ (i : Fin n_a) k, xa i k = if h : k < L + L then ((X i (finSumFinEquiv.symm ⟨k, h⟩)).val : ℂ) else 0)
    (row_b : ∀ (j : Fin n_b) k, xb j k = if h : k < L + L then ((Y j (finSumFinEquiv.symm ⟨k, h⟩)).val : ℂ) else 0)
    {ld_c ld_o : ℤ} {has_o_3 : Bool} {junk : Tile → ℕ → ℕ → ℕ → ℕ}
    (layout : ((n_b * parts false : ℕ) : ℤ) ≤ ld_o) {before after : CrtArrays}
    (run : after ∈ product_of_integers M false basis chan_mod K Fa Fb n_a n_b float64One none none ld_c false
      has_o_3 ld_o false junk before)
    (no_report : ¬after.fault) :
    let F := error_bound M (fun i : Fin n_a => norm_a i) (fun i => rest_a i) (fun j : Fin n_b => norm_b j)
      (fun j => rest_b j) float64One
    ∃ r0lo : Fin n_a → Fin n_b → ℝ, SecondFits X Y (fun i j => after.o_hi (place false ld_o i j 0)) r0lo
      F.row1 F.row2 F.col1 F.col2 := by
  intro F
  have one : float64One.IsFin ∧ |float64One.val| = (2 : ℝ) ^ (0 : ℤ) := ⟨trivial, by simp [float64One, Float64Val.val]⟩
  have one_val : float64One.val = 1 := by simp [float64One, Float64Val.val]
  have nonneg : ∀ {norm rest : Float64Val}, RowSize norm rest → NonNegOrInf norm ∧ NonNegOrInf rest := fun s =>
    ⟨nonNegOrInf_of_fin s.finite.1 s.norm_range.1, nonNegOrInf_of_fin s.finite.2 s.rest_range.1⟩
  have a_nonneg : ∀ i : Fin n_a, NonNegOrInf (norm_a i) ∧ NonNegOrInf (rest_a i) := fun i =>
    nonneg (near_a.size i i.isLt)
  have b_nonneg : ∀ j : Fin n_b, NonNegOrInf (norm_b j) ∧ NonNegOrInf (rest_b j) := fun j =>
    nonneg (near_b.size j j.isLt)
  have bound := error_bound.contract M (m := n_a) (n := n_b) (alpha := float64One) (g := 0) ⟨by norm_num, by norm_num⟩
    one a_nonneg b_nonneg
  have done := (product_of_integers.contract M plan fa fb bits length layout run no_report).1
  -- every entry: the word, its finiteness, and the low word that was dropped
  have entry : ∀ (i : Fin n_a) (j : Fin n_b), ∃ lo : ℝ,
      (after.o_hi (place false ld_o i j 0)).IsFin ∧
      ((after.o_hi (place false ld_o i j 0)).val = 0 ∨
        (2 : ℝ) ^ (-900 : ℤ) ≤ |(after.o_hi (place false ld_o i j 0)).val|) ∧
      |lo| ≤ u * |(after.o_hi (place false ld_o i j 0)).val| ∧
      |(after.o_hi (place false ld_o i j 0)).val + lo - ∑ t, (X i t).val * (Y j t).val| ≤
        (F.row1 i).val * (F.col1 j).val + (F.row2 i).val * (F.col2 j).val +
          2 ^ (-105 : ℤ) * |(after.o_hi (place false ld_o i j 0)).val| := by
    intro i j
    obtain ⟨d, grid_eq⟩ := done i i.isLt j j.isLt (fun h => Bool.noConfusion h)
    have P0 : 0 < parts false := by simp [parts]
    obtain ⟨out, eh, -, -, ok, finite_out, zero_out⟩ := d 0 P0
    have big : |(float64Zero).val| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
      rw [val_float64Zero, abs_zero]; positivity
    have fin : out.out_hi.IsFin := finite_out ⟨exps_a i i.isLt, exps_b j j.isLt⟩ isFin_float64Zero
      isFin_float64Zero big big
    obtain ⟨-, -, lof, -, err, low, -⟩ := ok fin
    simp only [word, Option.elim_none, val_float64Zero, add_zero, zero_add, abs_zero] at err
    set Z := term false K float64One Fa Fb Na Nb i j 0 with hZ
    refine ⟨out.out_lo.val, eh ▸ fin, ?_, eh ▸ low, ?_⟩
    · rw [eh]
      by_cases z : Z = 0
      · exact Or.inl (zero_out fin z val_float64Zero val_float64Zero).1
      right
      have Zbig : (2 : ℝ) ^ (-899 : ℤ) ≤ |Z| := by
        have N0 : product_part false K (Na i) (Nb j) 0 ≠ 0 := fun h => z (by rw [hZ]; unfold term; rw [h]; simp)
        have N1 : (1 : ℝ) ≤ |(product_part false K (Na i) (Nb j) 0 : ℝ)| := by
          exact_mod_cast Int.one_le_abs N0
        have s := exps_sum i i.isLt j j.isLt
        rw [hZ]
        unfold term
        rw [one_val, one_mul, abs_mul, abs_of_pos (zpow_pos two_pos _)]
        refine le_trans ?_ (le_mul_of_one_le_right (zpow_nonneg (by norm_num) _) N1)
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have half : |Z| / 2 ≤ |out.out_hi.val| := by
        have t1 : |Z| - |out.out_hi.val + out.out_lo.val| ≤ |out.out_hi.val + out.out_lo.val - Z| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have t2 := abs_add_le out.out_hi.val out.out_lo.val
        have k1 : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100) ≤ 1 / 4 := by norm_num
        have k2 : 1 + u + 6 / 5 * u ^ 2 ≤ 3 / 2 := by unfold u; norm_num
        have k1' := mul_le_mul_of_nonneg_right k1 (abs_nonneg Z)
        have k2' := mul_le_mul_of_nonneg_right k2 (abs_nonneg out.out_hi.val)
        nlinarith [t1, t2, err, low, k1', k2']
      refine le_trans ?_ half
      rw [le_div_iff₀ two_pos, show (-900 : ℤ) = -899 - 1 by norm_num, zpow_sub_one₀ two_ne_zero]
      linarith
    · have re : ∀ x : ℝ, (cval false fun _ => x) = (x : ℂ) := fun x => by
        apply Complex.ext <;> simp [cval]
      have er : (cval false (term false K float64One Fa Fb Na Nb i j)) = (Z : ℂ) := by
        apply Complex.ext <;> simp [cval, hZ]
      have grid0 := grid_eq (fun _ => 0)
      rw [er] at grid0
      have crt : ‖(out.out_hi.val : ℂ) + (out.out_lo.val : ℂ) - ((float64One.val : ℂ) *
            ∑ t ∈ Finset.range K, grid false Na Fa.row_exp (fun _ => 0) i t *
              grid false Nb Fb.row_exp (fun t => -(0 : ℤ)) j t + (0 + 0))‖ ≤
          6 / 5 * u ^ 2 * ‖(out.out_hi.val : ℂ)‖ + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * ‖(float64One.val : ℂ) *
            ∑ t ∈ Finset.range K, grid false Na Fa.row_exp (fun _ => 0) i t *
              grid false Nb Fb.row_exp (fun t => -(0 : ℤ)) j t‖ + ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖) := by
        rw [← grid0]
        simp only [add_zero, norm_zero]
        rw [← Complex.ofReal_add, ← Complex.ofReal_sub]
        simpa only [Complex.norm_real, Real.norm_eq_abs] using err
      have product := error_bound.product M (m := n_a) (n := n_b) (alpha := float64One) (g := 0)
        (norm_a := fun i => norm_a i) (rest_a := fun i => rest_a i) (norm_b := fun j => norm_b j)
        (rest_b := fun j => rest_b j) ⟨by norm_num, by norm_num⟩ one a_nonneg b_nonneg i j (near_a.size i i.isLt)
        (near_b.size j j.isLt) (Finset.range K) (fun _ => (1 : ℝ)) (fun _ _ => one_pos) (xa i) (xb j)
        (grid false Na Fa.row_exp (fun _ => 0) i) (grid false Nb Fb.row_exp (fun _ => -(0 : ℤ)) j)
        (by simpa using near_a.x_norm i i.isLt) (by simpa using near_a.x_rest i i.isLt)
        (by simpa using near_b.x_norm j j.isLt) (by simpa using near_b.x_rest j j.isLt)
        (out := (out.out_hi.val : ℂ)) (lo := (out.out_lo.val : ℂ)) (c_hi := 0) (c_lo := 0) (by simp) crt
      simp only [add_zero, zero_add, norm_zero, mul_zero, one_val, Complex.ofReal_one, one_mul] at product
      have sum : ∑ t ∈ Finset.range K, xa i t * xb j t = ((∑ t, (X i t).val * (Y j t).val : ℝ) : ℂ) := by
        rw [sum_padded padded _ (fun t h => by rw [row_a i t, dif_neg (by omega), zero_mul]),
          Complex.ofReal_sum, ← Equiv.sum_comp finSumFinEquiv.symm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [row_a i t, row_b j t, dif_pos t.isLt, dif_pos t.isLt, Complex.ofReal_mul]
      rw [sum, ← Complex.ofReal_add, ← Complex.ofReal_sub] at product
      simp only [Complex.norm_real, Real.norm_eq_abs] at product
      rw [eh]
      exact product
  choose r0lo facts using entry
  refine ⟨r0lo, ⟨finite, fun i => ?_, fun j => ?_, fun i j => ⟨(facts i j).1, (facts i j).2.1⟩,
    fun i j => (facts i j).2.2.1, fun i j => (facts i j).2.2.2⟩⟩
  · have s := near_a.size i i.isLt
    obtain ⟨f1, f2, lo1, lo2, hi1, -⟩ := bound.2.2.1 i s
    simp only [one_val, abs_one, one_mul] at lo1 lo2 hi1
    have n0 := s.norm_range.1
    have r0 := s.rest_range.1
    have nn1 : 0 ≤ (F.row1 i).val := (bound.1 i).1.2 f1
    have nn2 : 0 ≤ (F.row2 i).val := (bound.1 i).2.2 f2
    rcases s.norm_range.2.2 with z | big
    · have rz := near_a.zero i i.isLt z
      have hz : (norm_a i).val + (rest_a i).val = 0 := by rw [z, rz, add_zero]
      have e1 : (F.row1 i).val = 0 := le_antisymm (hi1.trans (by rw [hz, mul_zero])) nn1
      have e2 : (F.row2 i).val = 0 := by
        have h := (bound.2.2.1 i s).2.2.2.2.2
        rw [one_val, abs_one, one_mul, hz, mul_zero] at h
        exact le_antisymm h nn2
      exact ⟨⟨f1, Or.inl e1⟩, ⟨f2, Or.inl e2⟩⟩
    · have low : (2 : ℝ) ^ (-704 : ℤ) ≤ 2 ^ (-145 : ℤ) * 2 ^ (-537 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine ⟨⟨f1, Or.inr ?_⟩, ⟨f2, Or.inr ?_⟩⟩
      · refine low.trans (le_trans ?_ lo1)
        refine le_trans ?_ (le_add_of_nonneg_left r0)
        exact mul_le_mul_of_nonneg_left (le_trans big (le_add_of_nonneg_right r0)) (by positivity)
      · refine le_trans ?_ (le_trans (le_add_of_nonneg_right r0) lo2)
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big
  · obtain ⟨f1, f2, -⟩ := bound.2.2.2.1 j (near_b.size j j.isLt)
    exact ⟨⟨f1, (bound.2.1 j).1.2 f1⟩, ⟨f2, (bound.2.1 j).2.2 f2⟩⟩

/-! ### The assumptions can hold together, with a run without report -/

private lemma zero_of {x : Float64Val} (fin : x.IsFin) (val : x.val = 0) : x = float64Zero :=
  eq_of_isFin_val fin isFin_float64Zero (by rw [val, val_float64Zero])

/-- With zero factors no thread of the kernel reports: every digit, the quotient and the leading sum are 0. -/
private lemma zero_no_report (M : ArithModel) {g : CrtArgs} {i j0 v : ℕ}
    (bytes : ∀ m < 2, entry_byte g.res (i * g.cols_padded + j0) g.chan_stride examplePlan2 m 0 v = 0)
    (hv : v < 4) (na : g.int_norm_a i = float64Zero) (nb : g.int_norm_b (j0 + v) = float64Zero) :
    ¬(crt_entry M 2 false g examplePlan2 i j0 v 0).fail := by
  have zz : (0 : ℝ) = 0 := rfl
  have r0 : roundRNVal M.rn M.rn_mem 0 = float64Zero := by rw [roundRNVal_eq_self M isFloat64_zero]; rfl
  have fma : ∀ b : Float64Val, b.IsFin → M.fma_rn float64Zero b float64Zero = float64Zero := by
    intro b hb
    rw [fma_rn_finite M isFin_float64Zero hb isFin_float64Zero, val_float64Zero, zero_mul, zero_add, r0]
  have mul : ∀ b : Float64Val, b.IsFin → M.mul_rn float64Zero b = float64Zero := by
    intro b hb
    rw [mul_rn_finite M isFin_float64Zero hb, val_float64Zero, zero_mul, r0]
  have add : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [add_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero, r0]
  have sub : M.sub_rn float64Zero float64Zero = float64Zero := by
    rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero, r0]
  have neg : float64Zero.neg = float64Zero :=
    zero_of (isFin_neg_iff.2 isFin_float64Zero) (by rw [val_neg, val_float64Zero, neg_zero])
  have rint0 : rint float64Zero = float64Zero := by
    have e : float64Zero = .finite 0 isFloat64_zero := rfl
    rw [e, rint_finite]
    have z : rintZ 0 = 0 := by simpa using rintZ_intCast 0
    simp only [z, Int.cast_zero]
  have sum : arith.kernels.exact_arith.sum_exact M float64Zero float64Zero = (float64Zero, float64Zero) := by
    rw [arith.kernels.exact_arith.sum_exact_def]
    simp only [add, sub]
  have push : push_triple M float64Zero float64Zero float64Zero float64Zero =
      (float64Zero, float64Zero, float64Zero) := by
    unfold push_triple
    simp only [sum, add]
  -- the digits are 0
  set d := accumulate_digits M 2 false 4 (fun _ _ _ => float64Zero) g.res (i * g.cols_padded + j0) g.chan_stride
    examplePlan2 with hd
  have coef : ∀ m < 2, (coefficient false g.res (i * g.cols_padded + j0) g.chan_stride examplePlan2 m v 0).toNat = 0 := by
    intro m hm
    rw [coefficient_real, if_pos hv]
    exact bytes m hm
  have digit : ∀ l < 2, d v 0 l = float64Zero := by
    intro l hl
    obtain ⟨-, fin, val⟩ := accumulate_digits_exact M (L := 2) (V := 4) (res := g.res)
      (p := i * g.cols_padded + j0) (chan_stride := g.chan_stride) (digits := fun _ _ _ => float64Zero)
      examplePlan2_tables (fun _ _ _ => rfl) hv (show 0 < parts false by simp [parts])
      (fun m hm c' hc' => by
        obtain rfl : c' = 0 := by simpa [n_channels] using hc'
        have h := bytes m hm
        have pm : 0 < examplePlan2.modulus m := examplePlan2_tables.positive m hm
        have : entry_byte g.res (i * g.cols_padded + j0) g.chan_stride examplePlan2 m 0 v = 0 := h
        omega)
      (w := fun m => if m = 0 then 513 else 256) (fun m _ l _ => rfl) hl
    refine zero_of fin ?_
    rw [val]
    have z : ∑ m ∈ Finset.range examplePlan2.n_mod,
        (coefficient false g.res (i * g.cols_padded + j0) g.chan_stride examplePlan2 m v 0).toNat *
          digit38 (if m = 0 then 513 else 256) l = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [coef m (Finset.mem_range.1 hm), zero_mul]
    rw [z, Nat.cast_zero]
  have q1 : examplePlan2.quot1 = float64Zero := rfl
  have q2 : examplePlan2.quot2 = float64Zero := rfl
  have q : crt_q M 2 (fun l => d v 0 l) examplePlan2 = float64Zero := by
    unfold crt_q
    simp only [show ¬(2 < 2) by norm_num, if_false, q1, q2, show 2 - 1 = 1 by norm_num, show 2 - 2 = 0 by norm_num,
      digit 0 (by norm_num), digit 1 (by norm_num), fma _ isFin_float64Zero, rint0]
  have prod : ∀ l < 2, (examplePlan2.prod_digits l).IsFin := by
    intro l _
    have small : digit38 768 l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
    have f : IsFloat64 (digit38 768 l : ℝ) := isFloat64_natCast (by omega)
    change (exactly (digit38 768 l : ℝ)).IsFin
    unfold exactly; rw [dif_pos f]; trivial
  have b : ∀ l < 2, crt_digits M 2 (fun l => d v 0 l) examplePlan2 l = float64Zero := by
    intro l hl
    unfold crt_digits
    simp only [q, neg, show 2 - 1 = 1 by norm_num, List.range_one, List.foldl_cons, List.foldl_nil]
    set a' : ℕ → Float64Val := fun l => if l < 2 then M.fma_rn float64Zero (examplePlan2.prod_digits l) (d v 0 l)
      else d v 0 l with ha'
    have z : ∀ l < 2, a' l = float64Zero := fun l hl => by
      simp only [ha', if_pos hl, digit l hl, fma _ (prod l hl)]
    obtain ⟨p38, -⟩ := arith.kernels.residue_product.pow2i_val (e := -38) (by norm_num) (by norm_num)
    obtain ⟨P38, -⟩ := arith.kernels.residue_product.pow2i_val (e := 38) (by norm_num) (by norm_num)
    have carry : ∀ l < 2, crt_carry M a' 0 l = float64Zero := by
      intro l hl
      unfold crt_carry
      simp only [z 0 (by norm_num), z 1 (by norm_num), mul _ p38, rint0, neg, fma _ P38, add, zero_add]
      have : l = 0 ∨ l = 1 := by omega
      rcases this with rfl | rfl
      · rw [Function.update_of_ne (by norm_num), Function.update_self]
      · rw [Function.update_self]
    exact carry l hl
  have lead : crt_leading M 2 (crt_digits M 2 (fun l => d v 0 l) examplePlan2) =
      (float64Zero, float64Zero, float64Zero) := by
    obtain ⟨p0, -⟩ := arith.kernels.residue_product.pow2i_val (e := 38 * ((0 : ℕ) : ℤ)) (by norm_num) (by norm_num)
    obtain ⟨p1, -⟩ := arith.kernels.residue_product.pow2i_val (e := 38 * ((1 : ℕ) : ℤ)) (by norm_num) (by norm_num)
    unfold crt_leading
    simp only [show 2 - 1 = 1 by norm_num, List.range_one, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, b 0 (by norm_num), b 1 (by norm_num)]
    rw [mul _ p0, mul _ p1, push]
  have bound : M.mul_ru (M.mul_ru (g.int_norm_a i) (g.int_norm_b (j0 + v))) (exactly (1 + (2 : ℝ) ^ (-40 : ℤ)))
      = float64Zero := by
    have r : roundRUVal M.ru M.ru_mem 0 = float64Zero := by rw [roundRUVal_eq_self M isFloat64_zero]; rfl
    have f : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
      have e : (1 + (2 : ℝ) ^ (-40 : ℤ)) = ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by push_cast; norm_num
      rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
    have k : (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).IsFin := by unfold exactly; rw [dif_pos f]; trivial
    rw [na, nb, mul_ru_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, zero_mul, r,
      mul_ru_finite M isFin_float64Zero k, val_float64Zero, zero_mul, r]
  unfold crt_entry
  dsimp only
  change ¬(crt_finish M 2 (fun l => d v 0 l) examplePlan2 _ _ _ _ _).fail
  rw [crt_finish_def, bound]
  simp only [q, lead]
  rw [not_or, not_not, not_not]
  refine ⟨?_, ?_⟩
  · have z : float64Zero.abs = float64Zero :=
      zero_of (isFin_abs_iff.2 isFin_float64Zero) (by rw [val_abs, val_float64Zero, abs_zero])
    obtain ⟨p15, v15⟩ := arith.kernels.residue_product.pow2i_val (e := 15) (by norm_num) (by norm_num)
    rw [z]
    revert p15 v15
    cases pow2i 15 with
    | finite t ht =>
      intro _ v15
      change (0 : ℝ) < t
      change t = 2 ^ (15 : ℤ) at v15
      rw [v15]; positivity
    | posInf => exact fun f => f.elim
    | negInf => exact fun f => f.elim
    | nan => exact fun f => f.elim
  · have z : float64Zero.abs = float64Zero :=
      zero_of (isFin_abs_iff.2 isFin_float64Zero) (by rw [val_abs, val_float64Zero, abs_zero])
    rw [z]
    exact le_refl (0 : ℝ)

/-- All assumptions of `product_of_integers.contract` (and so of `crt_tile.contract`) hold together: two factors of one
row of zeros, `alpha = 1`, no `C`. A run exists, and it gives no report. -/
theorem product_of_integers.example_run (M : ArithModel) :
    ∃ after, after ∈ product_of_integers M false examplePlan2 (fun ch => if ch = 0 then 256 else 3) 128 zeroFactor
        zeroFactor 1 1 float64One none none 0 true false 1 false (fun _ _ _ _ => 0)
        ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, False⟩ ∧ ¬after.fault := by
  have test : float64One.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |float64One.val| = (2 : ℝ) ^ e :=
    ⟨trivial, 0, by norm_num, by norm_num, by simp [float64One, Float64Val.val]⟩
  obtain ⟨after, run⟩ := product_of_integers.exists_result M false examplePlan2 (fun ch => if ch = 0 then 256 else 3)
    128 zeroFactor zeroFactor 1 1 test none none 0 true false 1 false (fun _ _ _ _ => 0)
    ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, False⟩
  refine ⟨after, run, ?_⟩
  have one : product_of_integers.tiles false 1 1 false = [⟨0, 1, 0, 1, none⟩] := rfl
  unfold product_of_integers at run
  rw [one, List.foldlM_cons] at run
  obtain ⟨s, call, last⟩ := Prog.mem_bind.1 run
  obtain rfl : after = s := Prog.mem_pure.1 last
  unfold crt_tile at call
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at call
  obtain ⟨-, -, tile, kernel, rfl⟩ := call
  rw [crt_entries_def] at kernel
  obtain ⟨-, -, -, fault⟩ := kernel
  rintro (h | h)
  · exact h
  obtain ⟨t, mem, fail⟩ := fault.1 h
  obtain ⟨k, -, mem⟩ := List.mem_flatMap.1 mem
  -- the only entry is `(0, 0)`
  have g1 : groups false 1 = 1 := rfl
  unfold thread_entries at mem
  dsimp only at mem
  split_ifs at mem with c1
  · simp at mem
  obtain ⟨v, hv, mem⟩ := List.mem_flatMap.1 mem
  split_ifs at mem with c2
  · simp at mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mem
  have c0 : c = 0 := by simpa [parts] using List.mem_range.1 hc
  have n1 : (1 : ℕ) - 0 = 1 := rfl
  have p4 : per false = 4 := rfl
  dsimp only [crt_tile.args] at c1 c2 fail
  simp only [n1, g1, p4, Nat.div_one, Nat.mod_one, zero_mul, zero_add] at c1 c2 fail
  have kz : k = 0 := by
    have : ¬(1 ≤ k) := fun h => c1 (Or.inl h)
    omega
  have vz : v = 0 := by
    have : ¬(1 ≤ v) := fun h => c2 (Or.inl h)
    omega
  subst c0 vz kz
  refine zero_no_report M (fun m hm => ?_) (by norm_num) rfl rfl fail
  have spec := tile_buffer.spec (chan_mod := fun ch => if ch = 0 then 256 else 3) examplePlanOk zeroFactor zeroFactor
    (fun _ _ _ => 0) 0 0 128 1 1 none (by norm_num) m hm 0 (by simp [n_channels]) 0 (by norm_num) 0 (by norm_num)
    (fun _ h => by cases h)
  have value := modular_tile.contract (p := examplePlan2.modulus m) (examplePlanOk.range m hm)
    (a := fun i k => (zeroFactor.byte (examplePlan2.chan0 m + 0) i k).toInt)
    (b := fun i k => (zeroFactor.byte (examplePlan2.chan0 m + 0) i k).toInt) (buf := fun _ _ => 0) (i0 := 0) (j0 := 0)
    (K := 128) (n_m := 1) (n_n := 1) (diag := 0) (LOWER := false) (by norm_num)
    (fun _ _ => by simp [zeroFactor]) (fun _ _ => by simp [zeroFactor]) 0 0 (by norm_num) (by norm_num)
    (fun h => Bool.noConfusion h)
  dsimp only at spec value
  obtain ⟨below, cong⟩ := value
  have m0 := cong.trans (int_modEq_of_eq (show _ = (0 : ℤ) from
    Finset.sum_eq_zero fun k _ => by simp [zeroFactor]))
  have zero := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 (Int.modEq_zero_iff_dvd.1 m0)) below
  simp only [Option.getD_none, Option.isSome_none] at spec
  unfold entry_byte
  have at0 : (((0 : ℕ) : ℤ) * ((1 * 256 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) +
      ((examplePlan2.chan0 m + 0 : ℕ) : ℤ) * ((1 * 128 * (1 * 256) : ℕ) : ℤ) + ((0 : ℕ) : ℤ) =
      (((examplePlan2.chan0 m + 0) * (1 * 128 * (1 * 256)) + 0 * (1 * 256) + 0 : ℕ) : ℤ) := by
    push_cast; ring
  exact (congrArg (fun x => (tile_buffer (fun ch => if ch = 0 then 256 else 3) zeroFactor zeroFactor
    (fun _ _ _ => 0) 0 0 128 1 1 none x).toNat) at0).trans (spec.trans zero)

/-- The two factors of zeros are near the rows of zeros. -/
theorem zeroFactorNear :
    FactorNear false 128 1 zeroFactor (fun _ _ => 0) (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => 0)
      (fun _ _ => 0) := by
  have z : RowSize float64Zero float64Zero :=
    ⟨⟨trivial, trivial⟩, ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩,
      ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩⟩
  have g0 : ∀ i k, grid false (fun _ _ => 0) zeroFactor.row_exp (fun _ => 0) i k = 0 := by
    intro i k
    have c0 : (cval false fun _ => ((0 : ℤ) : ℝ)) = 0 := by apply Complex.ext <;> simp [cval]
    unfold grid
    rw [c0, zero_mul]
  refine ⟨fun _ _ => z, fun _ _ _ => val_float64Zero, fun _ _ => by simp [val_float64Zero],
    fun _ _ => by simp [g0, val_float64Zero]⟩

/-- All assumptions of `middleFits` hold together, with a run without report: balls of zeros. -/
example (M : ArithModel) : True := by
  obtain ⟨after, run, quiet⟩ := product_of_integers.example_run M
  have := product_of_integers.middleFits M (k := .real) (ka := .real) (kb := .real) (L := 1) examplePlanOk zeroFactorOk
    zeroFactorOk le_rfl (by norm_num) zeroFactorNear (p := fun _ => 0) (by simpa [complexKind] using zeroFactorNear)
    (a := fun _ _ => BallOf.point (k := .real) float64Zero) (b := fun _ _ => BallOf.point (k := .real) float64Zero)
    (by norm_num)
    (fun _ k => by
      split_ifs
      · change (0 : ℂ) = NumOf.val (k := .real) float64Zero + NumOf.val (k := .real) float64Zero
        simp [NumOf.val, val_float64Zero]
      · rfl)
    (fun _ k => by
      split_ifs
      · change (0 : ℂ) = NumOf.val (k := .real) float64Zero + NumOf.val (k := .real) float64Zero
        simp [NumOf.val, val_float64Zero]
      · rfl)
    (by simp [complexKind, parts]) run quiet
  trivial

end arith.residue_product

#print axioms arith.residue_product.to_integers.factor
#print axioms arith.residue_product.product_of_integers.example_run
#print axioms arith.residue_product.product_of_integers.middleFits
#print axioms arith.residue_product.product_of_integers.secondFits
