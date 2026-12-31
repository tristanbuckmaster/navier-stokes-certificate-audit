import Audit.Common.GapSubPlan
import Audit.Common.SweepLink

/-!
# One subtraction of the sweep from `crt_tile` (`factor.py`, `_Sweep.update`)

The sweep of `Audit/Common/SweepLink.lean` sees a subtraction as an abstract call `sub : C -> PairOf k -> Prog _` and
asks `SubParts` (and so `OneSub`) and `OneSubReal` of it. Here:
1. `crtSub`: the call, defined by what one entry of a `crt_tile` run without report leaves (`EntryDone`, the
   conclusion of `crt_tile.contract`). For a real matrix it has results only for a real number (`k = real -> Z.im = 0`);
   for a number with `Z.im != 0` no sub that keeps real pairs can meet `OneSub`.
2. `crtSub_parts : SubParts`, `crtSub_oneSub : OneSub`, `crtSub_real : OneSubReal`. No hypothesis.
3. `update_entries`: each wanted entry of a `crt_tile` run without report of the program (the plan of 180 bits, both
   factors on the grid with 90 bits, `alpha = -1`, the signs put into the second factor by `negate_columns`) is a result
   of `crtSub` for `Z = sum_c F_ic s_c conj(G_jc)`, and `|Z| <= 1`.
4. `update_call`: the same from the two calls of `residues_of` of `_Sweep.update` (lines 217 and 222).
5. `tile_entries`, `residual_entries`: the same for a call without low output (`diagonal` and `panel`, lines 265 and
   292, and the model's use of `sub` there).

Not proved here: that the slices `update` hands over are the entries meant (the layout: `F` is what the array `M[0] +
M[1]` holds, `G` what `D` holds, `C` is read from the same storage as the output), read off the program; that the
columns negated are those of the negative pivots. `negate_columns` is modelled here from lines 155-163.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate

namespace Common.GapSub

open arith.residue_product arith.kernels.residue_product arith.MatrixCalls arith.MatrixCallsLong arith.MatrixCallsLow
open elimination.factor (Sub1 OneSub OneSubReal ImZero update_Z)
open Common.SweepLink (dim toD fromD toD_fromD SubParts)

lemma parts_complexKind (k : Kind) : parts (complexKind k) = dim k := by cases k <;> rfl

/-- What one entry of a run of `crt_tile` without report leaves. `V`: the pair of `C` at the entry, `W`: the pair
written, `-Z`: the exact term `alpha N 2^(-s_i - t_j)`. -/
def CrtEntry (M : ArithModel) (k : Kind) (Z : ℂ) (V W : PairOf k) : Prop :=
  (k = .real → Z.im = 0) ∧
  ∃ (after : CrtArrays) (ld_o : ℤ) (i j : ℕ) (c_hi c_lo : ℕ → Float64Val) (sure : Prop), sure ∧
    EntryDone M (complexKind k) true false ld_o after i j (fun c => if c = 0 then -Z.re else -Z.im) c_hi c_lo sure ∧
    (∀ c : Fin (dim k), toD V c = (c_hi c.val, c_lo c.val)) ∧
    ∀ c : Fin (dim k), toD W c =
      (after.o_hi (place (complexKind k) ld_o i j c.val), after.o_lo (place (complexKind k) ld_o i j c.val))

/-- The subtraction of the sweep: one entry of `crt_tile`. -/
def crtSub (M : ArithModel) (k : Kind) : ℂ → PairOf k → Prog (PairOf k) := fun Z V => Prog.any (CrtEntry M k Z V)

/-- Each part of an entry is one subtraction of the packed model. -/
lemma CrtEntry.sub1 {M : ArithModel} {k : Kind} {Z : ℂ} {V W : PairOf k} (h : CrtEntry M k Z V W) (c : Fin (dim k)) :
    Sub1 (elimination.factor.part c Z) (toD V c) (toD W c) := by
  obtain ⟨-, after, ld_o, i, j, c_hi, c_lo, sure, s, done, hV, hW⟩ := h
  have hc : c.val < parts (complexKind k) := by rw [parts_complexKind]; exact c.isLt
  obtain ⟨out, eh, el, -, ok, finite, zero⟩ := done c.val hc
  have term : (if c.val = 0 then -Z.re else -Z.im) = -elimination.factor.part c Z := by
    unfold elimination.factor.part; split_ifs <;> rfl
  beta_reduce at ok zero
  rw [term] at ok zero
  rw [hV c, hW c, eh, el rfl]
  refine ⟨fun f => ?_, fun z0 v0 => ?_⟩
  · obtain ⟨f1, f2, f3, -, err, low, -⟩ := ok f
    rw [abs_neg, ← sub_eq_add_neg] at err
    exact ⟨f1, f2, f3, err, low⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj v0
    have v1 : (c_hi c.val).val = 0 := by rw [e1, val_float64Zero]
    have v2 : (c_lo c.val).val = 0 := by rw [e2, val_float64Zero]
    have f : out.out_hi.IsFin := finite s (by rw [e1]; exact isFin_float64Zero) (by rw [e2]; exact isFin_float64Zero)
      (by rw [v1, abs_zero]; positivity) (by rw [v2, abs_zero]; positivity)
    have fl : out.out_lo.IsFin := (ok f).2.2.1
    obtain ⟨a, b⟩ := zero f (by rw [z0, neg_zero]) v1 v2
    exact Prod.ext (eq_of_isFin_val f isFin_float64Zero (show out.out_hi.val = float64Zero.val by
      rw [a, val_float64Zero])) (eq_of_isFin_val fl isFin_float64Zero (show out.out_lo.val = float64Zero.val by
      rw [b, val_float64Zero]))

theorem crtSub_oneSub (M : ArithModel) (k : Kind) : OneSub (crtSub M k) := by
  intro Z V _ W hW
  have h : CrtEntry M k Z V W := hW
  have real := h.1
  cases k with
  | real =>
    have p := h.sub1 ⟨0, Nat.one_pos⟩
    obtain ⟨wh, wl⟩ := W
    obtain ⟨vh, vl⟩ := V
    change Sub1 Z.re (vh, vl) (wh, wl) at p
    refine ⟨fun f => ?_, fun f => ?_⟩
    · obtain ⟨-, -, fl, -, low⟩ := p.1 f
      exact ⟨fl, low⟩
    obtain ⟨f1, f2, -, err, -⟩ := p.1 f
    refine ⟨⟨f1, f2⟩, ?_⟩
    have im : Z.im = 0 := real rfl
    change |(((Float64Val.val wh : ℝ) : ℂ) + ((Float64Val.val wl : ℝ) : ℂ) -
          (((Float64Val.val vh : ℝ) : ℂ) + ((Float64Val.val vl : ℝ) : ℂ) - Z)).re| +
        |(((Float64Val.val wh : ℝ) : ℂ) + ((Float64Val.val wl : ℝ) : ℂ) -
          (((Float64Val.val vh : ℝ) : ℂ) + ((Float64Val.val vl : ℝ) : ℂ) - Z)).im| ≤
      6 / 5 * u ^ 2 * |Float64Val.val wh| +
        (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * (|Z.re| + |Z.im|) + |Float64Val.val vh| + |Float64Val.val vl|)
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, im, abs_zero, add_zero, sub_zero, sub_self]
    exact err
  | complex =>
    have p0 := h.sub1 ⟨0, by decide⟩
    have p1 := h.sub1 ⟨1, by decide⟩
    obtain ⟨⟨wr, wi⟩, ⟨xr, xi⟩⟩ := W
    obtain ⟨⟨vr, vi⟩, ⟨yr, yi⟩⟩ := V
    change Sub1 Z.re (vr, yr) (wr, xr) at p0
    change Sub1 Z.im (vi, yi) (wi, xi) at p1
    refine ⟨⟨fun f => ?_, fun f => ?_⟩, fun f => ?_⟩
    · obtain ⟨-, -, fl, -, low⟩ := p0.1 f
      exact ⟨fl, low⟩
    · obtain ⟨-, -, fl, -, low⟩ := p1.1 f
      exact ⟨fl, low⟩
    obtain ⟨f1, f2, -, e0, -⟩ := p0.1 f.1
    obtain ⟨g1, g2, -, e1, -⟩ := p1.1 f.2
    refine ⟨⟨⟨f1, g1⟩, ⟨f2, g2⟩⟩, ?_⟩
    change |wr.val + xr.val - (vr.val + yr.val - Z.re)| + |wi.val + xi.val - (vi.val + yi.val - Z.im)| ≤
      6 / 5 * u ^ 2 * (|wr.val| + |wi.val|) +
        (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * (|Z.re| + |Z.im|) + (|vr.val| + |vi.val|) + (|yr.val| + |yi.val|))
    exact (add_le_add e0 e1).trans_eq (by ring)

/-- **`SubParts` for the subtraction of `crt_tile`.** -/
theorem crtSub_parts (M : ArithModel) (k : Kind) : SubParts (crtSub M k) :=
  ⟨crtSub_oneSub M k, fun _ _ _ _ hW c => CrtEntry.sub1 hW c⟩

/-- A real number subtracted from a pair with imaginary words 0 leaves them 0. -/
theorem crtSub_real (M : ArithModel) (k : Kind) : OneSubReal (crtSub M k) := by
  intro Z V im zero W hW
  have h : CrtEntry M k Z V W := hW
  cases k with
  | real => trivial
  | complex =>
    have p := h.sub1 ⟨1, by decide⟩
    obtain ⟨⟨wr, wi⟩, ⟨xr, xi⟩⟩ := W
    obtain ⟨⟨vr, vi⟩, ⟨yr, yi⟩⟩ := V
    change Sub1 Z.im (vi, yi) (wi, xi) at p
    have v : (vi, yi) = (float64Zero, float64Zero) := Prod.ext zero.1 zero.2
    exact Prod.mk.inj (p.2 im v)

/-! ## The bytes of a factor -/

/-- The bytes of a factor are centred residues of the integer rows `N` (`K` entries of `parts cx` integers each). -/
def Residues (cx : Bool) (basis : ModPlan) (root : ℕ → ℕ) (K n : ℕ) (byte : ℕ → ℕ → ℕ → BitVec 8)
    (N : ℕ → ℕ → ℤ) : Prop :=
  ∀ i < n, ∀ k < K, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
    ResidueByte (basis.modulus m)
      (residue_target cx (basis.kind m) (root m) c (N i (k * parts cx)) (N i (k * parts cx + 1)))
      (byte (basis.chan0 m + c) i k)

/-- The bytes that `to_integers` leaves. -/
theorem IntegersCall.residues {M : ArithModel} {cx : Bool} {r : List (ℕ × ℕ)} {g : RowIntegerArgs}
    {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests} {aN : Norms} {aR : RowArrays} {aQ : Rests}
    (run : r ∈ choose_moduli 180 cx) (h : IntegersCall M cx r g beforeR beforeN beforeQ aN aR aQ) :
    Residues cx (basisOf M 180 cx r 2) (root90 cx r) g.inner_padded g.n_rows (to_integers.factor_of g aR aQ).byte
      (to_integers.ints cx g (g.rows cx beforeR)) := by
  have t := h.toRun run
  have rows := (to_integers.contract M t.bits_range t.words t.padded t.length t.layout t.exps t.tables
    t.channel_stride t.channels_apart t.normsRun t.integersRun t.restsRun t.same_exp t.no_report).2
  intro i hi k hk m hm c hc
  have b := (rows i hi).2.2.2.2.2.2 h.channels k hk m hm c hc
  have e : residue_target cx ((basisOf M 180 cx r 3).kind m) (root90 cx r m) c
        (to_integers.ints cx g (g.rows cx beforeR) i (k * parts cx))
        (to_integers.ints cx g (g.rows cx beforeR) i (k * parts cx + 1)) =
      residue_target cx ((basisOf M 180 cx r 3).kind m) (root90 cx r m) c
        (stored_integer cx g (g.rows cx beforeR) (g.row_exp i) i k 0)
        (stored_integer cx g (g.rows cx beforeR) (g.row_exp i) i k 1) := by
    cases cx
    · simp [residue_target, to_integers.ints, parts, Nat.mod_one]
    · have a : (k * 2) / 2 = k ∧ (k * 2) % 2 = 0 := by omega
      have b : (k * 2 + 1) / 2 = k ∧ (k * 2 + 1) % 2 = 1 := by omega
      simp only [to_integers.ints, parts, if_true, a.1, a.2, b.1, b.2]
  change ResidueByte ((basisOf M 180 cx r 3).modulus m)
    (residue_target cx ((basisOf M 180 cx r 3).kind m) (root90 cx r m) c _ _) _
  rw [e]
  exact b

/-! ## `negate_columns` -/

/-- `negate_columns` (`factor.py:155-163`): the bytes of the columns `k` with `sg k` change their sign, in all
channels; `-128` stays `-128`. -/
def negated (sg : ℕ → Bool) (B : Factor) : Factor :=
  ⟨fun ch i k => if sg k then -B.byte ch i k else B.byte ch i k, B.row_exp, B.int_norm⟩

/-- The sign of a column. -/
def sign (sg : ℕ → Bool) (k : ℕ) : ℂ := if sg k then -1 else 1

lemma norm_sign (sg : ℕ → Bool) (k : ℕ) : ‖sign sg k‖ = 1 := by
  unfold sign; split_ifs <;> simp

private lemma neg_byte (b : BitVec 8) : b.toInt = -128 ∨ (-b).toInt = -b.toInt := by
  have h : b.toNat < 256 := b.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, show (2 : ℕ) ^ 8 = 256 from rfl]
  split_ifs <;> omega

private lemma neg_least (b : BitVec 8) (e : b.toInt = -128) : (-b).toInt = -128 := by
  have h : b.toNat < 256 := b.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, show (2 : ℕ) ^ 8 = 256 from rfl] at e ⊢
  split_ifs at e ⊢ <;> omega

/-- The negative of a centred residue is congruent to the negative of the target, also for `-128` (modulus 256). -/
lemma ResidueByte.neg {p : ℕ} {t : ℤ} {b : BitVec 8} (h : ResidueByte p t b) (p_top : p ≤ 256) :
    (-b).toInt ≡ -t [ZMOD p] := by
  obtain ⟨low, -, cong⟩ := h
  rcases neg_byte b with e | e
  · have half : 128 ≤ p / 2 := by omega
    have p256 : p = 256 := by omega
    subst p256
    rw [neg_least b e]
    rw [e] at cong
    have c := cong.neg
    exact (show (-128 : ℤ) ≡ -(-128) [ZMOD (256 : ℕ)] by decide).trans c
  · rw [e]; exact cong.neg

lemma residue_target_neg (cx : Bool) (kind j c : ℕ) (N N' : ℤ) :
    residue_target cx kind j c (-N) (-N') = -residue_target cx kind j c N N' := by
  unfold residue_target; split_ifs <;> ring

/-- The integers of the factor after `negate_columns`. -/
def negInts (cx : Bool) (sg : ℕ → Bool) (N : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
  fun i p => if sg (p / parts cx) then -N i p else N i p

private lemma pos_div (cx : Bool) (k c : ℕ) (hc : c < parts cx) : (k * parts cx + c) / parts cx = k := by
  cases cx
  · simp [parts] at hc; simp [parts, hc]
  · simp [parts] at hc ⊢; omega

lemma negated_ok {cx : Bool} {basis : ModPlan} {root : ℕ → ℕ} {K n bits : ℕ} {B : Factor} {N : ℕ → ℕ → ℤ}
    (range : ∀ m < basis.n_mod, 2 ≤ basis.modulus m ∧ basis.modulus m ≤ 256)
    (ok : FactorOk cx basis root K n bits B N) (res : Residues cx basis root K n B.byte N) (sg : ℕ → Bool) :
    FactorOk cx basis root K n bits (negated sg B) (negInts cx sg N) := by
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  refine ⟨fun i hi k hk m hm c hc => ?_, fun i hi => ?_, ok.int_norm, ok.exps⟩
  · have r := res i hi k hk m hm c hc
    have e0 : (k * parts cx) / parts cx = k := by simpa using pos_div cx k 0 P0
    have target : residue_target cx (basis.kind m) (root m) c (negInts cx sg N i (k * parts cx))
          (negInts cx sg N i (k * parts cx + 1)) =
        if sg k then -residue_target cx (basis.kind m) (root m) c (N i (k * parts cx)) (N i (k * parts cx + 1))
        else residue_target cx (basis.kind m) (root m) c (N i (k * parts cx)) (N i (k * parts cx + 1)) := by
      cases cx with
      | false => simp [residue_target, negInts, parts]
      | true =>
        have e1 : (k * parts true + 1) / parts true = k := pos_div true k 1 (by simp [parts])
        unfold negInts
        rw [e0, e1]
        split_ifs with h
        · exact residue_target_neg ..
        · rfl
    rw [target]
    change (if sg k then -B.byte (basis.chan0 m + c) i k else B.byte (basis.chan0 m + c) i k).toInt ≡ _ [ZMOD _]
    split_ifs
    · exact ResidueByte.neg r (range m hm).2
    · exact r.2.2
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (ok.norm i hi)
    unfold negInts
    split_ifs <;> push_cast <;> ring

lemma negated_grid {cx : Bool} {K n : ℕ} {N : ℕ → ℕ → ℤ} {F : ℕ → ℕ → ℂ} (h : Grid90 cx K n N F)
    (sg : ℕ → Bool) : Grid90 cx K n (negInts cx sg N) (fun i k => sign sg k * F i k) := by
  intro i hi k hk
  beta_reduce
  have e : (cval cx fun c => ((negInts cx sg N i (k * parts cx + c) : ℤ) : ℝ)) =
      sign sg k * cval cx fun c => ((N i (k * parts cx + c) : ℤ) : ℝ) := by
    have one : ∀ c < parts cx, negInts cx sg N i (k * parts cx + c) =
        if sg k then -N i (k * parts cx + c) else N i (k * parts cx + c) := by
      intro c hc
      unfold negInts
      rw [pos_div cx k c hc]
    unfold sign
    cases cx with
    | false =>
      have h0 := one 0 (by simp [parts])
      split_ifs with s
      · rw [if_pos s] at h0
        apply Complex.ext <;> simp only [cval, h0] <;> simp
      · rw [if_neg s] at h0
        rw [one_mul]; apply Complex.ext <;> simp only [cval, h0] <;> simp
    | true =>
      have h0 := one 0 (by simp [parts])
      have h1 := one 1 (by simp [parts])
      split_ifs with s
      · rw [if_pos s] at h0 h1
        apply Complex.ext <;> simp only [cval, h0, h1] <;> simp
      · rw [if_neg s] at h0 h1
        rw [one_mul]; apply Complex.ext <;> simp only [cval, h0, h1] <;> simp
  rw [e, h i hi k hk, mul_assoc]

/-! ## A run of `crt_tile` of the program -/

/-- The pair of entry `(i, j)` of two arrays of words. -/
def readPair (k : Kind) (hi lo : ℤ → Float64Val) (ld : ℤ) (i j : ℕ) : PairOf k :=
  ⟨readEntry k hi ld i j, readEntry k lo ld i j⟩

lemma toD_readPair (k : Kind) (hi lo : ℤ → Float64Val) (ld : ℤ) (i j : ℕ) (c : Fin (dim k)) :
    toD (readPair k hi lo ld i j) c =
      (hi (place (complexKind k) ld i j c.val), lo (place (complexKind k) ld i j c.val)) := by
  obtain ⟨n, hn⟩ := c
  cases k
  · have h1 : n < 1 := hn
    obtain rfl : n = 0 := by omega
    rfl
  · have h2 : n < 2 := hn
    rcases n with _ | _ | n
    · rfl
    · rfl
    · omega

lemma fromD_toD : {k : Kind} → (W : PairOf k) → fromD (toD W) = W
  | .real, ⟨_, _⟩ => rfl
  | .complex, ⟨_, _⟩ => rfl

/-- Cauchy and Schwarz for rows of two matrices, with signs. -/
lemma norm_update_le {F G : ℕ → ℕ → ℂ} {s : ℕ → ℂ} {i j K : ℕ} (signs : ∀ c, ‖s c‖ ≤ 1)
    (hi : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1) (hj : ∑ c ∈ Finset.range K, ‖G j c‖ ^ 2 ≤ 1) :
    ‖update_Z F G s 0 K (i, j)‖ ≤ 1 := by
  have le : ∀ c, ‖F i c * s c * conj (G j c)‖ ≤ (‖F i c‖ ^ 2 + ‖G j c‖ ^ 2) / 2 := by
    intro c
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg (F i c)) (signs c))
      (norm_nonneg (G j c))
    nlinarith [sq_nonneg (‖F i c‖ - ‖G j c‖)]
  unfold update_Z
  dsimp only
  rw [← Finset.range_eq_Ico]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => le c).trans ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- **One run of `crt_tile` with `alpha = -1`**, with or without the low output (`has_o_lo`). `A`, `Na`: the factor of
the rows that are changed, with the rows `F`.
`B`, `Nb`: that of the columns, whose residues are those of the conjugates, with the rows `G` (so the grid statement is
for `conj G`). `sg`: the negative columns. The buffer is that of `modular_tile`. `C` is read from `C_hi`, `C_lo`.

Suppliers. `okA`, `okB`, `resB`, `gridA`, `gridB`, `rowsA`, `rowsB`: `residues_of` without report
(`ResiduesCall`, used in `update_call`). `length`: `to_integers` pads to a multiple of 128; the width is not 0
(`_Sweep.recurse`). `rows`, `cols`, `pad_m`, `pad_n`, `layout`: lines 225-235 and `modular_tile`. `no_report`: the
fault word (**Assumptions.md, section 8, N27 (e)**). -/
theorem tile_entries (M : ArithModel) {k : Kind} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 (complexKind k)) {K n_a n_b : ℕ} {A B : Factor} {Na Nb : ℕ → ℕ → ℤ}
    {F G : ℕ → ℕ → ℂ}
    (okA : FactorOk (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_a 90 A Na)
    (okB : FactorOk (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_b 90 B Nb)
    (resB : Residues (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_b B.byte Nb)
    (gridA : Grid90 (complexKind k) K n_a Na F) (gridB : Grid90 (complexKind k) K n_b Nb (fun j c => conj (G j c)))
    (rowsA : ∀ i < n_a, A.row_exp i = 90) (rowsB : ∀ j < n_b, B.row_exp j = 90)
    (sg : ℕ → Bool) (length : 128 ∣ K ∧ 0 < K)
    {i0 i1 j0 j1 n_m n_n : ℕ} {diag : Option ℤ} (rows : i1 ≤ n_a) (cols : j1 ≤ n_b)
    (pad_m : i1 - i0 ≤ n_m * 128) (pad_n : j1 - j0 ≤ n_n * 256) (junk : ℕ → ℕ → ℕ → ℕ)
    {C_hi C_lo : ℤ → Float64Val} {ld_c ld_o : ℤ} (layout : (((j1 - j0) * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o)
    {before after : CrtArrays} {has_o_lo : Bool}
    (call : after ∈ crt_tile M (complexKind k) (basisOf M 180 (complexKind k) r 2)
      (tile_buffer (chan90 r) A (negated sg B) junk i0 j0 K n_m n_n diag) (n_m * 128) (n_n * 256) A (negated sg B)
      i0 i1 j0 j1 float64One.neg (some C_hi) (some C_lo) ld_c has_o_lo false ld_o diag before)
    (no_report : ¬after.fault) :
    ∀ i j, Wanted i0 i1 j0 j1 diag i j →
      (∃ W : PairOf k, W.hi = readEntry k after.o_hi ld_o i j ∧
        (has_o_lo = true → W = readPair k after.o_hi after.o_lo ld_o i j) ∧
        W ∈ crtSub M k (update_Z F G (sign sg) 0 K (i, j)) (readPair k C_hi C_lo ld_c i j)) ∧
      ‖update_Z F G (sign sg) 0 K (i, j)‖ ≤ 1 := by
  intro i j w
  have plan := plan_ok2 M run
  obtain ⟨cx, hcx⟩ : ∃ cx, complexKind k = cx := ⟨_, rfl⟩
  rw [hcx] at plan okA okB resB gridA gridB layout call
  have okB' := negated_ok plan.range okB resB sg
  have con := crt_tile.contract M plan okA okB' (show 90 + 90 ≤ 180 by norm_num) length rows cols pad_m pad_n
    (tile_buffer.spec plan A (negated sg B) junk i0 j0 K n_m n_n diag length) layout call
  obtain ⟨-, -, -, entries⟩ := con
  have done := (entries no_report).2 i j w
  have hi_ : i < n_a := lt_of_lt_of_le w.2.1 rows
  have hj : j < n_b := lt_of_lt_of_le w.2.2.2.1 cols
  set Z := update_Z F G (sign sg) 0 K (i, j) with hZ
  -- the term of the entry is -Z
  have gridB' := negated_grid gridB sg
  have value : cval cx (term cx K float64One.neg A (negated sg B) Na (negInts cx sg Nb) i j) = -Z := by
    rw [product_of_integers.grid_sum cx K float64One.neg A (negated sg B) Na (negInts cx sg Nb) (fun _ => 0) i j]
    have a1 : float64One.neg.val = -1 := by rw [val_neg, val_float64One]
    have each : ∀ c ∈ Finset.range K, grid cx Na A.row_exp (fun _ => 0) i c *
          grid cx (negInts cx sg Nb) (negated sg B).row_exp (fun _ => -0) j c =
        F i c * sign sg c * conj (G j c) := by
      intro c hc
      have hc := Finset.mem_range.1 hc
      have eA : grid cx Na A.row_exp (fun _ => 0) i c = F i c := by
        rw [gridA i hi_ c hc]
        unfold grid
        change _ * (((2 : ℝ) ^ (-A.row_exp i - 0) : ℝ) : ℂ) = _
        rw [rowsA i hi_, sub_zero]
      have eB : grid cx (negInts cx sg Nb) (negated sg B).row_exp (fun _ => -0) j c =
          sign sg c * conj (G j c) := by
        have g' := gridB' j hj c hc
        beta_reduce at g'
        rw [g']
        unfold grid
        change _ * (((2 : ℝ) ^ (-B.row_exp j - -0) : ℝ) : ℂ) = _
        rw [rowsB j hj, neg_zero, sub_zero]
      rw [eA, eB, mul_assoc]
    rw [Finset.sum_congr rfl each, a1, hZ]
    unfold update_Z
    dsimp only
    rw [← Finset.range_eq_Ico]
    push_cast
    ring
  have at_ : ∀ c < parts cx, term cx K float64One.neg A (negated sg B) Na (negInts cx sg Nb) i j c =
      if c = 0 then -Z.re else -Z.im := by
    intro c hc
    split_ifs with h
    · have e := congrArg Complex.re value
      rw [h]
      exact e
    · have c1 : c = 1 ∧ cx = true := by
        rcases Bool.eq_false_or_eq_true cx with hx | hx
        · rw [hx] at hc; simp [parts] at hc; exact ⟨by omega, hx⟩
        · rw [hx] at hc; simp [parts] at hc; exact absurd hc h
      have e := congrArg Complex.im value
      rw [c1.1]
      unfold cval at e
      simp only [c1.2, if_true] at e
      rw [c1.2]
      exact e
  have real : k = .real → Z.im = 0 := by
    intro kr
    have cxf : cx = false := by rw [← hcx, kr]; rfl
    have e := congrArg Complex.im value
    unfold cval at e
    simp only [cxf, Bool.false_eq_true, if_false, Complex.neg_im] at e
    linarith
  have bound : ‖Z‖ ≤ 1 := by
    have a := (grid_norm okA gridA hi_).2
    have b := (grid_norm okB gridB hj).2
    simp only [RCLike.norm_conj] at b
    exact norm_update_le (fun c => (norm_sign sg c).le) a b
  refine ⟨?_, bound⟩
  subst hcx
  have outs : ∀ c, ∃ out : CrtOut, c < parts (complexKind k) →
      after.o_hi (place (complexKind k) ld_o i j c) = out.out_hi ∧
      (has_o_lo = true → after.o_lo (place (complexKind k) ld_o i j c) = out.out_lo) ∧
      EntryOk M (term (complexKind k) K float64One.neg A (negated sg B) Na (negInts (complexKind k) sg Nb) i j c)
        (C_hi (place (complexKind k) ld_c i j c)) (C_lo (place (complexKind k) ld_c i j c)) out ∧
      (((90 : ℤ) - 349 ≤ A.row_exp i ∧ (90 : ℤ) - 349 ≤ (negated sg B).row_exp j) →
        (C_hi (place (complexKind k) ld_c i j c)).IsFin → (C_lo (place (complexKind k) ld_c i j c)).IsFin →
        |(C_hi (place (complexKind k) ld_c i j c)).val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
        |(C_lo (place (complexKind k) ld_c i j c)).val| ≤ (2 : ℝ) ^ (1000 : ℤ) → out.out_hi.IsFin) ∧
      (out.out_hi.IsFin → term (complexKind k) K float64One.neg A (negated sg B) Na (negInts (complexKind k) sg Nb)
          i j c = 0 → (C_hi (place (complexKind k) ld_c i j c)).val = 0 →
        (C_lo (place (complexKind k) ld_c i j c)).val = 0 → out.out_hi.val = 0 ∧ out.out_lo.val = 0) := by
    intro c
    by_cases hc : c < parts (complexKind k)
    · obtain ⟨out, h1, h2, -, h4, h5, h6⟩ := done c hc
      exact ⟨out, fun _ => ⟨h1, h2, h4, h5, h6⟩⟩
    · exact ⟨⟨False, float64Zero, float64Zero, float64Zero⟩, fun h => absurd h hc⟩
  choose out spec using outs
  -- the low words of the entry, whether they were stored or not
  set lo : ℤ → Float64Val := fun x =>
    if x = place (complexKind k) ld_o i j 0 then (out 0).out_lo else (out 1).out_lo with hlo
  have lows : ∀ c < parts (complexKind k), lo (place (complexKind k) ld_o i j c) = (out c).out_lo := by
    intro c hc
    have c2 : c = 0 ∨ c = 1 := by
      have : parts (complexKind k) ≤ 2 := by cases k <;> decide
      omega
    simp only [hlo]
    rcases c2 with rfl | rfl
    · rw [if_pos rfl]
    · rw [if_neg (by unfold place; push_cast; omega)]
  set after' : CrtArrays := { after with o_lo := lo } with hafter
  refine ⟨readPair k after'.o_hi after'.o_lo ld_o i j, rfl, fun low => ?_, ?_⟩
  · have same : ∀ c : Fin (dim k), toD (readPair k after.o_hi lo ld_o i j) c =
        toD (readPair k after.o_hi after.o_lo ld_o i j) c := by
      intro c
      have hc : c.val < parts (complexKind k) := by rw [parts_complexKind]; exact c.isLt
      rw [toD_readPair, toD_readPair, lows c.val hc, (spec c.val hc).2.1 low]
    have e := congrArg (fromD (k := k)) (funext same)
    rwa [fromD_toD, fromD_toD] at e
  change CrtEntry M k Z _ _
  refine ⟨real, after', ld_o, i, j, fun c => C_hi (place (complexKind k) ld_c i j c),
    fun c => C_lo (place (complexKind k) ld_c i j c),
    (90 : ℤ) - 349 ≤ A.row_exp i ∧ (90 : ℤ) - 349 ≤ (negated sg B).row_exp j, ?_, ?_,
    fun c => toD_readPair k C_hi C_lo ld_c i j c, fun c => toD_readPair k after'.o_hi after'.o_lo ld_o i j c⟩
  · refine ⟨by rw [rowsA i hi_]; norm_num, ?_⟩
    change (90 : ℤ) - 349 ≤ B.row_exp j
    rw [rowsB j hj]; norm_num
  · intro c hc
    obtain ⟨h1, -, h4, h5, h6⟩ := spec c hc
    rw [at_ c hc] at h4 h6
    exact ⟨out c, h1, fun _ => lows c hc, fun h => Bool.noConfusion h, h4, h5, h6⟩

/-- **One run of `crt_tile` of `_Sweep.update`** (lines 229-233: both words are written). -/
theorem update_entries (M : ArithModel) {k : Kind} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 (complexKind k)) {K n_a n_b : ℕ} {A B : Factor} {Na Nb : ℕ → ℕ → ℤ}
    {F G : ℕ → ℕ → ℂ}
    (okA : FactorOk (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_a 90 A Na)
    (okB : FactorOk (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_b 90 B Nb)
    (resB : Residues (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_b B.byte Nb)
    (gridA : Grid90 (complexKind k) K n_a Na F) (gridB : Grid90 (complexKind k) K n_b Nb (fun j c => conj (G j c)))
    (rowsA : ∀ i < n_a, A.row_exp i = 90) (rowsB : ∀ j < n_b, B.row_exp j = 90)
    (sg : ℕ → Bool) (length : 128 ∣ K ∧ 0 < K)
    {i0 i1 j0 j1 n_m n_n : ℕ} {diag : Option ℤ} (rows : i1 ≤ n_a) (cols : j1 ≤ n_b)
    (pad_m : i1 - i0 ≤ n_m * 128) (pad_n : j1 - j0 ≤ n_n * 256) (junk : ℕ → ℕ → ℕ → ℕ)
    {C_hi C_lo : ℤ → Float64Val} {ld_c ld_o : ℤ} (layout : (((j1 - j0) * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o)
    {before after : CrtArrays}
    (call : after ∈ crt_tile M (complexKind k) (basisOf M 180 (complexKind k) r 2)
      (tile_buffer (chan90 r) A (negated sg B) junk i0 j0 K n_m n_n diag) (n_m * 128) (n_n * 256) A (negated sg B)
      i0 i1 j0 j1 float64One.neg (some C_hi) (some C_lo) ld_c true false ld_o diag before)
    (no_report : ¬after.fault) :
    ∀ i j, Wanted i0 i1 j0 j1 diag i j →
      readPair k after.o_hi after.o_lo ld_o i j ∈
        crtSub M k (update_Z F G (sign sg) 0 K (i, j)) (readPair k C_hi C_lo ld_c i j) ∧
      ‖update_Z F G (sign sg) 0 K (i, j)‖ ≤ 1 := by
  intro i j w
  obtain ⟨⟨W, -, both, mem⟩, bound⟩ := tile_entries M run okA okB resB gridA gridB rowsA rowsB sg length rows cols
    pad_m pad_n junk layout call no_report i j w
  exact ⟨both rfl ▸ mem, bound⟩

/-- **The calls of `diagonal` and `panel`** (`factor.py` 265 and 292, through `product_of_integers`): the residual is
written to `R`, high words only (`has_o_lo = false`). Each wanted entry has a result `W` of `crtSub` whose high word is
what stands in `R`, which is what `abs_sums` reads. The two factors: `B` is that of `residues_of` (as in
`update_call`), `A` that of the quantising `to_integers` (`IntegersCall.factorOk`, `quant_grid`,
`Audit/Common/GapQuantGrid.lean`). -/
theorem residual_entries (M : ArithModel) {k : Kind} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 (complexKind k)) {K n_a n_b : ℕ} {A B : Factor} {Na Nb : ℕ → ℕ → ℤ}
    {F G : ℕ → ℕ → ℂ}
    (okA : FactorOk (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_a 90 A Na)
    (okB : FactorOk (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_b 90 B Nb)
    (resB : Residues (complexKind k) (basisOf M 180 (complexKind k) r 2) (root90 (complexKind k) r) K n_b B.byte Nb)
    (gridA : Grid90 (complexKind k) K n_a Na F) (gridB : Grid90 (complexKind k) K n_b Nb (fun j c => conj (G j c)))
    (rowsA : ∀ i < n_a, A.row_exp i = 90) (rowsB : ∀ j < n_b, B.row_exp j = 90)
    (sg : ℕ → Bool) (length : 128 ∣ K ∧ 0 < K)
    {i0 i1 j0 j1 n_m n_n : ℕ} {diag : Option ℤ} (rows : i1 ≤ n_a) (cols : j1 ≤ n_b)
    (pad_m : i1 - i0 ≤ n_m * 128) (pad_n : j1 - j0 ≤ n_n * 256) (junk : ℕ → ℕ → ℕ → ℕ)
    {C_hi C_lo : ℤ → Float64Val} {ld_c ld_o : ℤ} (layout : (((j1 - j0) * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o)
    {before after : CrtArrays}
    (call : after ∈ crt_tile M (complexKind k) (basisOf M 180 (complexKind k) r 2)
      (tile_buffer (chan90 r) A (negated sg B) junk i0 j0 K n_m n_n diag) (n_m * 128) (n_n * 256) A (negated sg B)
      i0 i1 j0 j1 float64One.neg (some C_hi) (some C_lo) ld_c false false ld_o diag before)
    (no_report : ¬after.fault) :
    ∀ i j, Wanted i0 i1 j0 j1 diag i j →
      (∃ W : PairOf k, W.hi = readEntry k after.o_hi ld_o i j ∧
        W ∈ crtSub M k (update_Z F G (sign sg) 0 K (i, j)) (readPair k C_hi C_lo ld_c i j)) ∧
      ‖update_Z F G (sign sg) 0 K (i, j)‖ ≤ 1 := by
  intro i j w
  obtain ⟨⟨W, hi, -, mem⟩, bound⟩ := tile_entries M run okA okB resB gridA gridB rowsA rowsB sg length rows cols
    pad_m pad_n junk layout call no_report i j w
  exact ⟨⟨W, hi, mem⟩, bound⟩

/-! ## From the two calls of `residues_of` -/

/-- The rows that were given to `to_integers`: `h + l`, 0 behind the length of a row. -/
noncomputable def rawRows (cx : Bool) (g : RowIntegerArgs) (D : Rows) : ℕ → ℕ → ℂ := fun i k =>
  if k < g.n_inner then cval cx (fun c => D.x i (k * parts cx + c)) else 0

lemma entries_plain (cx : Bool) (g : RowIntegerArgs) (D : Rows) (h : g.conj = false) :
    to_integers.entries cx g D = rawRows cx g D := by
  funext i k
  unfold to_integers.entries rawRows
  simp only [h, Bool.false_eq_true, and_false, if_false, one_mul]

lemma entries_conj (cx : Bool) (g : RowIntegerArgs) (D : Rows) (h : g.conj = cx) (i k : ℕ) :
    to_integers.entries cx g D i k = conj (rawRows cx g D i k) := by
  unfold to_integers.entries rawRows
  split_ifs with hk
  swap
  · simp
  cases cx
  · apply Complex.ext <;> simp [cval]
  · apply Complex.ext <;> simp [cval, h]

/-- **One subtraction of `_Sweep.update` from the two calls of `residues_of`.** `ga`: the call of line 222 on the rows
of `M` (no conjugation), `gb`: the call of line 217 on the rows of `D` (conjugated for a complex front). `F`, `G` are
the rows that the two calls were given. `sg c` says that column `c` of the block belongs to a negative pivot. -/
theorem update_call (M : ArithModel) {k : Kind} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 (complexKind k))
    {ga gb : RowIntegerArgs} {aR1 bR1 : RowArrays} {aN1 bN1 : Norms} {aQ1 bQ1 : Rests} {aN bN : Norms}
    {aR bR : RowArrays} {aQ bQ : Rests}
    (ha : ResiduesCall M (complexKind k) r ga aR1 aN1 aQ1 aN aR aQ)
    (hb : ResiduesCall M (complexKind k) r gb bR1 bN1 bQ1 bN bR bQ)
    (plain : ga.conj = false) (conjugated : gb.conj = complexKind k) (same : gb.inner_padded = ga.inner_padded)
    (width : 0 < ga.inner_padded) (sg : ℕ → Bool)
    {i0 i1 j0 j1 n_m n_n : ℕ} {diag : Option ℤ} (rows : i1 ≤ ga.n_rows) (cols : j1 ≤ gb.n_rows)
    (pad_m : i1 - i0 ≤ n_m * 128) (pad_n : j1 - j0 ≤ n_n * 256) (junk : ℕ → ℕ → ℕ → ℕ)
    {C_hi C_lo : ℤ → Float64Val} {ld_c ld_o : ℤ} (layout : (((j1 - j0) * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o)
    {before after : CrtArrays}
    (call : after ∈ crt_tile M (complexKind k) (basisOf M 180 (complexKind k) r 2)
      (tile_buffer (chan90 r) (to_integers.factor_of ga aR aQ) (negated sg (to_integers.factor_of gb bR bQ)) junk i0 j0
        ga.inner_padded n_m n_n diag) (n_m * 128) (n_n * 256) (to_integers.factor_of ga aR aQ)
      (negated sg (to_integers.factor_of gb bR bQ)) i0 i1 j0 j1 float64One.neg (some C_hi) (some C_lo) ld_c true false
      ld_o diag before)
    (no_report : ¬after.fault) :
    ∀ i j, Wanted i0 i1 j0 j1 diag i j →
      readPair k after.o_hi after.o_lo ld_o i j ∈
        crtSub M k (update_Z (rawRows (complexKind k) ga (ga.rows (complexKind k) aR1))
          (rawRows (complexKind k) gb (gb.rows (complexKind k) bR1)) (sign sg) 0 ga.inner_padded (i, j))
          (readPair k C_hi C_lo ld_c i j) ∧
      ‖update_Z (rawRows (complexKind k) ga (ga.rows (complexKind k) aR1))
          (rawRows (complexKind k) gb (gb.rows (complexKind k) bR1)) (sign sg) 0 ga.inner_padded (i, j)‖ ≤ 1 := by
  have okA := ha.toIntegersCall.factorOk run
  have okB := hb.toIntegersCall.factorOk run
  have resB := hb.toIntegersCall.residues run
  rw [same] at okB resB
  have gridA := ha.grid run
  rw [entries_plain _ _ _ plain] at gridA
  have gridB := hb.grid run
  rw [same] at gridB
  have gridB' : Grid90 (complexKind k) ga.inner_padded gb.n_rows
      (to_integers.ints (complexKind k) gb (gb.rows (complexKind k) bR1))
      (fun j c => conj (rawRows (complexKind k) gb (gb.rows (complexKind k) bR1) j c)) := by
    intro j hj c hc
    beta_reduce
    rw [← entries_conj _ _ _ conjugated]
    exact gridB j hj c hc
  exact update_entries M run okA okB resB gridA gridB' ha.row_exp hb.row_exp sg ⟨same ▸ hb.padded, width⟩ rows cols
    pad_m pad_n junk layout call no_report

end Common.GapSub

#print axioms Common.GapSub.crtSub_parts
#print axioms Common.GapSub.crtSub_real
#print axioms Common.GapSub.update_call
#print axioms Common.GapSub.residual_entries
