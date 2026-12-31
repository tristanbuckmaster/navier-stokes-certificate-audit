import Audit.cells.elimination
import Audit.arith.residue_product
import Audit.arith.front
import Audit.arith.kernels.front_kernels

/-!
# `row_norms`, `to_integers` with `quantise` and `add_to_diagonal` in `FrequencyForm.block`, lines 481-488

Each model lays the arrays out in memory, runs the kernels of the program and reads the result. The theorem says what
`block` uses. For `add_to_diagonal` the memory holds only the diagonal words, one after the other, where the program
passes the whole arrays with the step `n + 1`; the kernel touches no other word (by reading).
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls arith.kernels.residue_product arith.residue_product
open arith.kernels.front_kernels (diag_add_kernel diag_add_kernel.contract diag_add_kernel.exists_result)
open scoped BigOperators

namespace cells.elimination.FrequencyForm.calls

private lemma div_place {i a n : ℕ} (h : a < n) : (i * n + a) / n = i ∧ (i * n + a) % n = a := by
  have pos : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-! ### `row_norms` of the radii, line 481 -/

/-- The radii of `K`, row-major. -/
noncomputable def radWord {n nu : ℕ} (K : BallMat .complex n nu) (z : ℤ) : Float64Val :=
  if h : z.toNat / nu < n ∧ z.toNat % nu < nu then (K ⟨z.toNat / nu, h.1⟩ ⟨z.toNat % nu, h.2⟩).rad else float64Zero

noncomputable def radRows {n nu : ℕ} (K : BallMat .complex n nu) : Rows :=
  { hi := radWord K, lo := none, ld := nu, n_vals := nu, shift := 0, inner_exp := none, inner_sign := 1 }

private lemma radRows_high {n nu : ℕ} (K : BallMat .complex n nu) (i : Fin n) (a : Fin nu) :
    (radRows K).high i.1 a.1 = (K i a).rad := by
  have e : ((i.1 : ℤ) * (nu : ℤ) + (a.1 : ℤ)).toNat = i.1 * nu + a.1 := by
    rw [← Int.toNat_natCast (i.1 * nu + a.1)]; push_cast; rfl
  obtain ⟨d, r⟩ := div_place (i := i.1) a.2
  change radWord K ((i.1 : ℤ) * (nu : ℤ) + (a.1 : ℤ)) = _
  unfold radWord
  simp only [e, d, r, i.2, a.2, and_self, dif_pos]

/-- The start of `rp_row_norms`: the kernel by warps if `small`, else the kernel by blocks. -/
noncomputable def normsStart (M : ArithModel) (D : Rows) (n : ℕ) (small : Prop) [Decidable small] (bits : ℤ)
    (before : Norms) : Prog Norms :=
  if small then pure (row_norms_by_warp M D n ((n + 3) / 4) bits before) else row_norms_by_block M D n bits before

private lemma normsStart_mem {M : ArithModel} {D : Rows} {n : ℕ} {small : Prop} [Decidable small] {bits : ℤ}
    {before aN : Norms} (h : aN ∈ normsStart M D n small bits before) :
    (∃ blocks, n ≤ blocks * 4 ∧ row_norms_by_warp M D n blocks bits before = aN) ∨
      aN ∈ row_norms_by_block M D n bits before := by
  unfold normsStart at h
  split_ifs at h
  · rw [Prog.mem_pure] at h
    exact Or.inl ⟨(n + 3) / 4, by omega, h.symm⟩
  · exact Or.inr h

private lemma normsStart_exists (M : ArithModel) (D : Rows) (n : ℕ) (small : Prop) [Decidable small] (bits : ℤ)
    (before : Norms) : ∃ aN, aN ∈ normsStart M D n small bits before := by
  unfold normsStart
  split_ifs
  · exact Prog.exists_pure _
  · exact row_norms_by_block.exists_result _ _ _ _ _

/-- `rp_row_norms` without `range_check`: by warps up to 2048 numbers in a row, else by blocks. -/
noncomputable def row_norms (M : ArithModel) {n nu : ℕ} (K : BallMat .complex n nu) : Prog (Fin n → Float64Val) := do
  let aN ← normsStart M (radRows K) n (nu ≤ 2048) 0 ⟨fun _ => .nan, none, False⟩
  pure fun i => aN.norm i

theorem row_norms.contract (M : ArithModel) {n nu : ℕ} {K : BallMat .complex n nu} {e : Fin n → Float64Val}
    (h : e ∈ row_norms M K) (i : Fin n) (fin : (e i).IsFin) :
    (∀ a, (K i a).rad.IsFin) ∧ Real.sqrt (∑ a, (K i a).rad.val ^ 2) ≤ (e i).val := by
  unfold row_norms at h
  obtain ⟨aN, run, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  have exps : ∀ a < (radRows K).n_vals, |(radRows K).e a| ≤ 1022 := by
    intro a _; simp [Rows.e, inner_e, radRows]
  have ok : NormsOk M (radRows K) n 0 ⟨fun _ => .nan, none, False⟩ aN := by
    rcases normsStart_mem run with ⟨blocks, cover, r⟩ | r
    · exact row_norms_by_warp.contract M exps cover r
    · exact row_norms_by_block.contract M exps r
  obtain ⟨s, rn, -⟩ := ok.1 i.1 i.2
  obtain ⟨all, le, -⟩ := rn.2.1 fin
  have n0 : 0 ≤ (aN.norm i.1).val := rn.1.2 fin
  have word : ∀ a : Fin nu, (radRows K).weighted i.1 a.1 = (K i a).rad.val ^ 2 := by
    intro a
    have z : (radRows K).low i.1 = none := rfl
    change ((|((radRows K).high i.1 a.1).val| + |low_val ((radRows K).low i.1) a.1|) * (2 : ℝ) ^ (0 : ℤ)) ^ 2 = _
    rw [z, radRows_high]
    simp [low_val]
  refine ⟨fun a => ?_, (Real.sqrt_le_left n0).2 ?_⟩
  · have f := (all a.1 a.2).1
    rwa [radRows_high] at f
  · rw [Finset.sum_congr rfl fun a _ => (word a).symm, Fin.sum_univ_eq_sum_range fun a => (radRows K).weighted i.1 a]
    exact le

theorem row_norms.exists_result (M : ArithModel) {n nu : ℕ} (K : BallMat .complex n nu) :
    ∃ e, e ∈ row_norms M K := by
  unfold row_norms
  exact Prog.exists_bind (normsStart_exists _ _ _ _ _ _) fun _ _ => Prog.exists_pure _

/-! ### `to_integers(hi, lo, 71, moduli_plan(144, 1), quantise=True, no_channels=True)`, line 482 -/

/-- One of the two arrays of a complex pair matrix in memory: row-major, the real part of an entry before the imaginary
part. -/
noncomputable def pairWord {n nu : ℕ} (comp : PairOf .complex → ComplexF) (P : PairMat .complex n nu) (z : ℤ) :
    Float64Val :=
  if h : z.toNat / (2 * nu) < n ∧ z.toNat % (2 * nu) / 2 < nu then
    (if z.toNat % 2 = 0 then (comp (P ⟨_, h.1⟩ ⟨_, h.2⟩)).1 else (comp (P ⟨_, h.1⟩ ⟨_, h.2⟩)).2)
  else float64Zero

private lemma pairWord_at {n nu : ℕ} (comp : PairOf .complex → ComplexF) (P : PairMat .complex n nu) (i : Fin n)
    (k : Fin nu) (c : ℕ) (hc : c < 2) :
    pairWord comp P ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ)) =
      if c = 0 then (comp (P i k)).1 else (comp (P i k)).2 := by
  have e : ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ)).toNat = i.1 * (2 * nu) + (k.1 * 2 + c) := by
    rw [← Int.toNat_natCast (i.1 * (2 * nu) + (k.1 * 2 + c))]; push_cast; rfl
  have lt : k.1 * 2 + c < 2 * nu := by have := k.2; omega
  obtain ⟨d, r⟩ := div_place (i := i.1) lt
  have half : (k.1 * 2 + c) / 2 = k.1 := by omega
  have par : (i.1 * (2 * nu) + (k.1 * 2 + c)) % 2 = c := by
    rw [show i.1 * (2 * nu) + (k.1 * 2 + c) = c + 2 * (i.1 * nu + k.1) by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hc]
  unfold pairWord
  simp only [e, d, r, par, half, i.2, k.2, and_self, dif_pos, Fin.eta]

/-- With `no_channels` the kernels read nothing of the plan but the number of words, 3 for 71 bits. -/
def noPlan : ModPlan :=
  { n_mod := 0, n_chan := 0, n_digits := 0, n_words := 3, modulus := fun _ => 0, magic := fun _ => 0,
    kind := fun _ => 0, chan0 := fun _ => 0, byte_w := fun _ _ => 0, byte_w_j := fun _ _ => 0, off_re := fun _ => 0,
    off_plus := fun _ => 0, off_minus := fun _ => 0, crt_re := fun _ _ => float64Zero,
    crt_im := fun _ _ => float64Zero, prod_digits := fun _ => float64Zero, quot1 := float64Zero, quot2 := float64Zero,
    quot3 := float64Zero }

/-- The arguments of `rp_residues` in this call. -/
def quantArgs (n nu : ℕ) (row_exp : ℕ → ℤ) : RowIntegerArgs :=
  { ld := ((2 * nu : ℕ) : ℤ), n_rows := n, n_inner := nu, inner_padded := (nu + 127) / 128 * 128, row_exp := row_exp,
    inner_exp := none, inner_sign := 1, conj := false, quantise := true,
    chan_stride := (((n + 255) / 256 * 256 * ((nu + 127) / 128 * 128) : ℕ) : ℤ), no_channels := true, has_lo := true }

noncomputable def quantMemory {n nu : ℕ} (P : PairMat .complex n nu) : RowArrays :=
  { hi := pairWord (fun p => (p.hi : ComplexF)) P, lo := pairWord (fun p => (p.lo : ComplexF)) P, out := fun _ => 0,
    partial_ := fun _ => float64Zero }

def quantNorms : Norms := ⟨fun _ => .nan, some fun _ => 0, False⟩

open Classical in
/-- The new pair, for each row the number `rest_before_quant`, and the mark of the fault word. -/
noncomputable def to_integers_quantise (M : ArithModel) {n nu : ℕ} (P : PairMat .complex n nu) :
    Prog (PairMat .complex n nu × (Fin n → Float64Val) × Bool) := do
  let g0 := quantArgs n nu fun _ => 0
  let aN ← normsStart M (g0.rows true (quantMemory P)) n (nu * 2 ≤ 2048) 71 quantNorms
  let g := quantArgs n nu (aN.row_exp.getD fun _ => 0)
  let aR ← row_integers M true 3 g noPlan ((n + 3) / 4) ((g.inner_padded + 511) / 512) (quantMemory P)
  let aQ := row_rests M aR.partial_ ((g.inner_padded + 511) / 512) n ((n + 127) / 128) aN.norm g.row_exp 71
    ⟨fun _ => .nan, fun _ => .nan, False⟩
  let at_ : Fin n → Fin nu → ℕ → ℤ := fun i k c => (i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ)
  pure (fun i k => ⟨(aR.hi (at_ i k 0), aR.hi (at_ i k 1)), (aR.lo (at_ i k 0), aR.lo (at_ i k 1))⟩,
    fun i => aQ.rest i.1, decide (aN.fault ∨ aQ.fault))

private lemma sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Finset.range (n * 2), f p = ∑ k ∈ Finset.range n, (f (k * 2 + 0) + f (k * 2 + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ (n := n), ← ih, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    rfl

open Classical in
/-- What `block` uses: without a report all words of the input are finite, and a finite `rest` bounds the length of the
change of its row. -/
theorem to_integers_quantise.contract (M : ArithModel) {n nu : ℕ} {P : PairMat .complex n nu}
    {out : PairMat .complex n nu × (Fin n → Float64Val) × Bool} (h : out ∈ to_integers_quantise M P)
    (clean : out.2.2 = false) : (∀ i a, (P i a).IsFin) ∧
    ∀ i, (out.2.1 i).IsFin → Real.sqrt (∑ a, ‖(P i a).val - (out.1 i a).val‖ ^ 2) ≤ (out.2.1 i).val := by
  unfold to_integers_quantise at h
  obtain ⟨aN, normsRun, h⟩ := Prog.mem_bind.1 h
  obtain ⟨aR, integersRun, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  set g := quantArgs n nu (aN.row_exp.getD fun _ => 0) with hg
  set D := g.rows true (quantMemory P) with hD
  have run : (∃ blocks, g.n_rows ≤ blocks * 4 ∧ row_norms_by_warp M D g.n_rows blocks (71 : ℕ) quantNorms = aN) ∨
      aN ∈ row_norms_by_block M D g.n_rows (71 : ℕ) quantNorms := normsStart_mem normsRun
  have report := of_decide_eq_false clean
  have c := to_integers.contract M (cx := true) (g := g) (basis := noPlan) (root := fun _ => 0) (bits := 71)
    ⟨by norm_num, by norm_num⟩ (by decide) (beforeR := quantMemory P) (beforeN := quantNorms)
    (beforeQ := ⟨fun _ => .nan, fun _ => .nan, False⟩) (dvd_mul_left _ _)
    (by change nu ≤ (nu + 127) / 128 * 128; omega)
    (by change (((nu * 2 : ℕ)) : ℤ) ≤ ((2 * nu : ℕ) : ℤ); rw [Nat.mul_comm])
    (fun a _ => by simp [Rows.e, inner_e, RowIntegerArgs.rows, hg, quantArgs])
    (fun h => by simp [hg, quantArgs] at h)
    ⟨by
        change (4 : ℤ) ∣ (((n + 255) / 256 * 256 * ((nu + 127) / 128 * 128) : ℕ) : ℤ)
        exact_mod_cast Dvd.dvd.mul_left (Dvd.dvd.mul_left (by norm_num : 4 ∣ 128) _) _,
      by change (n : ℤ) * (((nu + 127) / 128 * 128 : ℕ) : ℤ) ≤
           (((n + 255) / 256 * 256 * ((nu + 127) / 128 * 128) : ℕ) : ℤ)
         exact_mod_cast Nat.mul_le_mul_right _ (show n ≤ (n + 255) / 256 * 256 by omega)⟩
    (fun m hm => absurd hm (Nat.not_lt_zero m))
    (aN := aN) run (aR := aR) integersRun (aQ := _) rfl
    (fun e he i _ => by
      change (aN.row_exp.getD fun _ => 0) i = e i
      rw [he]; rfl)
    ⟨fun f => report (Or.inl f), fun f => report (Or.inr f)⟩
  have some_exp : aN.row_exp.isSome = true := by
    have s : ∀ blocks, (row_norms_by_warp M D g.n_rows blocks (71 : ℕ) quantNorms).row_exp.isSome = true := by
      intro blocks
      rw [row_norms_by_warp_def]; rfl
    rcases run with ⟨blocks, -, r⟩ | r
    · rw [← r]; exact s blocks
    · rw [row_norms_by_block_def] at r
      obtain ⟨sq, -, r⟩ := Prog.mem_bind.1 r
      rw [Prog.mem_pure] at r
      rw [r]; rfl
  have row : ∀ i : Fin n, ∀ k : Fin nu, ∀ c < 2, D.high i.1 (k.1 * 2 + c) =
        (if c = 0 then ((P i k).hi : ComplexF).1 else ((P i k).hi : ComplexF).2) ∧
      D.low i.1 = some (fun a : ℕ => pairWord (fun p => (p.lo : ComplexF)) P ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + (a : ℤ))) ∧
      pairWord (fun p => (p.lo : ComplexF)) P ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ)) =
        (if c = 0 then ((P i k).lo : ComplexF).1 else ((P i k).lo : ComplexF).2) :=
    fun i k c hc => ⟨pairWord_at _ P i k c hc, rfl, pairWord_at _ P i k c hc⟩
  have pos : ∀ k : Fin nu, ∀ c < 2, k.1 * 2 + c < D.n_vals := by
    intro k c hc
    change k.1 * 2 + c < nu * 2
    have := k.2; omega
  have fin : ∀ (i : Fin n) (k : Fin nu), (P i k).IsFin := by
    intro i k
    have fits := (c.2 i.1 i.2).2.2.2.1.2.1
    have one : ∀ c < 2, (if c = 0 then ((P i k).hi : ComplexF).1 else ((P i k).hi : ComplexF).2).IsFin ∧
        (if c = 0 then ((P i k).lo : ComplexF).1 else ((P i k).lo : ComplexF).2).IsFin := by
      intro c hc
      obtain ⟨r1, r2, r3⟩ := row i k c hc
      have f := (fits _ (pos k c hc)).1
      refine ⟨r1 ▸ f.1, ?_⟩
      have l := f.2 _ r2
      rwa [r3] at l
    exact ⟨⟨(one 0 (by norm_num)).1, (one 1 (by norm_num)).1⟩, ⟨(one 0 (by norm_num)).2, (one 1 (by norm_num)).2⟩⟩
  refine ⟨fin, fun i rfin => ?_⟩
  obtain ⟨-, -, -, ⟨⟨_, r0, -, -⟩, -, sq, -⟩, -, quant, -⟩ := c.2 i.1 i.2
  have new := (quant rfl (Or.inl some_exp)).1
  refine (Real.sqrt_le_left r0).2 (le_trans (le_of_eq ?_) sq)
  change _ = ∑ p ∈ Finset.range (nu * 2), _
  rw [sum_pairs, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have part : ∀ c < 2, ((D.x i.1 (k.1 * 2 + c) -
        D.integer (g.row_exp i.1) i.1 (k.1 * 2 + c) * (2 : ℝ) ^ (-g.row_exp i.1 - D.e (k.1 * 2 + c))) *
        (2 : ℝ) ^ D.e (k.1 * 2 + c)) =
      ((if c = 0 then ((P i k).hi : ComplexF).1 else ((P i k).hi : ComplexF).2).val +
        (if c = 0 then ((P i k).lo : ComplexF).1 else ((P i k).lo : ComplexF).2).val) -
      ((aR.hi ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ))).val +
        (aR.lo ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ))).val) := by
    intro c hc
    have e0 : D.e (k.1 * 2 + c) = 0 := by simp [Rows.e, inner_e, hD, RowIntegerArgs.rows, hg, quantArgs]
    obtain ⟨r1, r2, r3⟩ := row i k c hc
    have old : D.x i.1 (k.1 * 2 + c) =
        (if c = 0 then ((P i k).hi : ComplexF).1 else ((P i k).hi : ComplexF).2).val +
          (if c = 0 then ((P i k).lo : ComplexF).1 else ((P i k).lo : ComplexF).2).val := by
      unfold Rows.x Rows.h Rows.l
      rw [r1, r2]
      change _ + (pairWord (fun p => (p.lo : ComplexF)) P
        ((i.1 : ℤ) * ((2 * nu : ℕ) : ℤ) + ((k.1 * 2 + c : ℕ) : ℤ))).val = _
      rw [r3]
    have now := (new _ (pos k c hc)).2
    rw [e0, sub_zero] at now ⊢
    rw [zpow_zero, mul_one, old, ← now]
    rfl
  rw [part 0 (by norm_num), part 1 (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp only [PairOf.val, NumOf.val, ComplexF.val, if_pos, one_ne_zero, if_false, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem to_integers_quantise.exists_result (M : ArithModel) {n nu : ℕ} (P : PairMat .complex n nu) :
    ∃ out, out ∈ to_integers_quantise M P := by
  unfold to_integers_quantise
  exact Prog.exists_bind (normsStart_exists _ _ _ _ _ _) fun _ _ =>
    Prog.exists_bind (row_integers.exists_result _ _ _ _ _ _ _ _) fun _ _ => Prog.exists_pure _

/-! ### `add_to_diagonal(hi, lo, loss, -1.)`, line 488 -/

/-- The real words of the diagonal of `G` at `0` and at `n`, and the list `loss` at `2 n`. -/
noncomputable def diagMemory {n : ℕ} (G : PairMat .complex n n) (loss : Fin n → Float64Val) : Memory := fun a =>
  if h : a.toNat < n then ((G ⟨a.toNat, h⟩ ⟨a.toNat, h⟩).hi : ComplexF).1
  else if h : a.toNat - n < n then ((G ⟨a.toNat - n, h⟩ ⟨a.toNat - n, h⟩).lo : ComplexF).1
  else if h : a.toNat - 2 * n < n then loss ⟨a.toNat - 2 * n, h⟩
  else float64Zero

noncomputable def add_to_diagonal (M : ArithModel) {n : ℕ} (G : PairMat .complex n n) (loss : Fin n → Float64Val) :
    Prog (PairMat .complex n n) := do
  let after ← diag_add_kernel M 0 (n : ℤ) 1 n (some (2 * (n : ℤ))) float64Zero float64One.neg ((n + 127) / 128)
    (diagMemory G loss)
  pure fun i j => if i = j then
      ⟨(after (i.1 : ℤ), ((G i i).hi : ComplexF).2), (after ((n : ℤ) + i.1), ((G i i).lo : ComplexF).2)⟩
    else G i j

/-- What `block` uses: if the lower triangle of the result is finite, then so is that of `G`, the entries below the
diagonal are those of `G`, and each diagonal entry went down by `loss` at least. -/
theorem add_to_diagonal.contract (M : ArithModel) {n : ℕ} {G P : PairMat .complex n n} {loss : Fin n → Float64Val}
    (h : P ∈ add_to_diagonal M G loss) (fin : P.LowerFin) :
    G.LowerFin ∧ (∀ i j, j < i → (P i j).val = (G i j).val) ∧
      ∀ i, (loss i).IsFin ∧ (P i i).val.re ≤ (G i i).val.re - (loss i).val := by
  unfold add_to_diagonal at h
  obtain ⟨after, run, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  have off : ∀ i j : Fin n, i ≠ j → P i j = G i j := fun i j ne => by rw [h]; exact if_neg ne
  have con := (diag_add_kernel.contract M 0 (n : ℤ) 1 n (some (2 * (n : ℤ))) float64Zero float64One.neg
    ((n + 127) / 128) (diagMemory G loss) after (by omega) (fun i _ j _ e => by omega) (fun i hi j hj => by omega)
    (fun p hp i hi j hj => by
      have e : p = 2 * (n : ℤ) := (Option.some.inj hp).symm
      omega) (Or.inr rfl) run).2
  have diag : ∀ i : Fin n, (G i i).IsFin ∧ (loss i).IsFin ∧ (P i i).val.re ≤ (G i i).val.re - (loss i).val := by
    intro i
    have i2 := i.2
    have Pii : P i i = ⟨(after (i.1 : ℤ), ((G i i).hi : ComplexF).2),
        (after ((n : ℤ) + i.1), ((G i i).lo : ComplexF).2)⟩ := by
      rw [h]; exact if_pos rfl
    have f := fin i i le_rfl
    rw [Pii] at f
    have eh : diagMemory G loss (0 + (i.1 : ℤ) * 1) = ((G i i).hi : ComplexF).1 := by
      have a : (0 + (i.1 : ℤ) * 1).toNat = i.1 := by omega
      unfold diagMemory
      simp only [a, i2, dif_pos, Fin.eta]
    have el : diagMemory G loss ((n : ℤ) + (i.1 : ℤ) * 1) = ((G i i).lo : ComplexF).1 := by
      have a : ((n : ℤ) + (i.1 : ℤ) * 1).toNat = n + i.1 := by omega
      have b : ¬ n + i.1 < n := by omega
      have c : n + i.1 - n = i.1 := by omega
      unfold diagMemory
      simp only [a, b, c, i2, dif_neg, dif_pos, not_false_eq_true, Fin.eta]
    have ev : diagMemory G loss (2 * (n : ℤ) + (i.1 : ℤ)) = loss i := by
      have a : (2 * (n : ℤ) + (i.1 : ℤ)).toNat = 2 * n + i.1 := by omega
      have b : ¬ 2 * n + i.1 < n := by omega
      have c : ¬ 2 * n + i.1 - n < n := by omega
      have d : 2 * n + i.1 - 2 * n = i.1 := by omega
      unfold diagMemory
      simp only [a, b, c, d, i2, dif_neg, dif_pos, not_false_eq_true, Fin.eta]
    have lf : (after ((n : ℤ) + (i.1 : ℤ) * 1)).IsFin := by
      rw [mul_one]; exact f.2.1
    obtain ⟨a, b, v, -, -, le, -⟩ := (con i.1 i2).1 lf
    simp only [Option.elim_some] at v le
    rw [ev] at v le
    rw [eh] at a le
    rw [el] at b le
    have one : (float64One.neg).val = -1 := by simp [float64One, Float64Val.neg, Float64Val.val]
    simp only [one, zero_add, mul_one] at le
    refine ⟨⟨⟨a, f.1.2⟩, ⟨b, f.2.2⟩⟩, v, ?_⟩
    rw [Pii]
    simp only [PairOf.val, NumOf.val, ComplexF.val, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    linarith
  refine ⟨fun i j hji => ?_, fun i j hji => by rw [off i j (ne_of_gt hji)], fun i => (diag i).2⟩
  by_cases e : i = j
  · rw [← e]; exact (diag i).1
  · rw [← off i j e]; exact fin i j hji

theorem add_to_diagonal.exists_result (M : ArithModel) {n : ℕ} (G : PairMat .complex n n)
    (loss : Fin n → Float64Val) : ∃ P, P ∈ add_to_diagonal M G loss :=
  Prog.exists_bind (diag_add_kernel.exists_result _ _ _ _ _ _ _ _ _ _) fun _ _ => Prog.exists_pure _

end cells.elimination.FrequencyForm.calls

#print axioms cells.elimination.FrequencyForm.calls.row_norms.contract
#print axioms cells.elimination.FrequencyForm.calls.to_integers_quantise.contract
#print axioms cells.elimination.FrequencyForm.calls.add_to_diagonal.contract
