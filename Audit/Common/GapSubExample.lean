import Audit.Common.GapSubEntry
import Audit.Common.GapSubPacked

/-!
# The hypotheses of the two subtractions hold together, with data that are not all zero

With the plan of the program (`choose_moduli(180)`, real) and one row, one column:
1. `exists_sweep_entry`: factor of the changed row `F_00 = -2^-90`, factor of the column `G = 0`, `C = 1/2`. A run of
   `crt_tile` exists, it gives no report, and `update_entries` applies to it.
2. `exists_packed_entry`: the same factors as integer rows, the old pair `(1/2, 0)`: `PackedEntry` holds, so
   `reconstructCall` applies.
Both products are 0 here. A run without report with a product that is not 0 is not shown: there is no theorem that
`crt_finish` does not report on such data (the absence of a report is a test of the program, `Assumptions.md`, section 8, N27 (e)).
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Int

namespace Common.GapSub

open arith.residue_product arith.kernels.residue_product arith.MatrixCalls arith.MatrixCallsLong arith.MatrixCallsLow
open elimination.factor (update_Z)
open elimination.packed_front (ReconstructCall)
open elimination.kernels.factor (reconstruct)

private def exN : ℕ → ℕ → ℤ := fun i p => if i = 0 ∧ p = 0 then -1 else 0

private def exA : Factor := ⟨fun _ i k => if i = 0 ∧ k = 0 then -1 else 0, fun _ => 90, fun _ => float64One⟩

private def exB : Factor := ⟨fun _ _ _ => 0, fun _ => 90, fun _ => float64Zero⟩

private noncomputable def exF : ℕ → ℕ → ℂ := fun i k =>
  (cval false fun c => ((exN i (k * parts false + c) : ℤ) : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ)

private lemma modEq_of_eq {n a b : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ Int.ModEq.rfl

private lemma byte_minus : (-1 : BitVec 8).toInt = -1 := by decide

private lemma byte_zero : (0 : BitVec 8).toInt = 0 := by decide

private lemma centred_minus {p : ℕ} (p2 : 2 ≤ p) : ResidueByte p (-1) (-1 : BitVec 8) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [byte_minus]; omega
  · rw [byte_minus]; omega
  · exact congrArg (fun x : ℤ => x % (p : ℤ)) byte_minus

private lemma centred_zero {p : ℕ} (p2 : 2 ≤ p) : ResidueByte p 0 (0 : BitVec 8) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [byte_zero]; omega
  · rw [byte_zero]; omega
  · exact congrArg (fun x : ℤ => x % (p : ℤ)) byte_zero

/-- An entry of a tile whose bytes are all 0 gives no report. -/
private lemma quiet_entry (M : ArithModel) {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 false)
    {res : ℤ → BitVec 8} {p chan_stride : ℤ} {V v : ℕ} (V4 : V ≤ 4) (hv : v < V)
    (bytes : ∀ m < (basisOf M 180 false r 2).n_mod, ∀ w < V,
      entry_byte res p chan_stride (basisOf M 180 false r 2) m 0 w = 0)
    {bound sc1 sc2 c_hi c_lo : Float64Val} (le : Float64Val.le float64Zero bound) :
    ¬(crt_finish M (basisOf M 180 false r 2).n_digits (fun l => accumulate_digits M
      (basisOf M 180 false r 2).n_digits false V (fun _ _ _ => float64Zero) res p chan_stride
      (basisOf M 180 false r 2) v 0 l) (basisOf M 180 false r 2) bound sc1 sc2 c_hi c_lo).fail := by
  have plan := plan_ok2 M run
  have prod : ∀ l < (basisOf M 180 false r 2).n_digits, ((basisOf M 180 false r 2).prod_digits l).IsFin := by
    intro l hl
    rw [plan.prod l hl]
    have small : digit38 (plan_product (basisOf M 180 false r 2)) l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
    have f : IsFloat64 (digit38 (plan_product (basisOf M 180 false r 2)) l : ℝ) := isFloat64_natCast (by omega)
    unfold exactly; rw [dif_pos f]; trivial
  exact zero_no_fail M plan.L_range.1 plan.L_range.2
    (fun l => zero_digits M plan.tables V4 bytes hv l) prod ⟨plan.quot.1.1, plan.quot.2.1.1, plan.quot.2.2.1⟩ le

/-- One entry of `crt_entries` with all bytes 0 and one of the two norms 0 gives no report. The arguments of the
kernel are a variable here. -/
private lemma quiet_crt_entry (M : ArithModel) {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 false) (g : CrtArgs)
    {i j0 v c : ℕ} (hv : v < 4) (c0 : c = 0) (i0 : i = 0) (j00 : j0 = 0)
    (bytes : ∀ m < (basisOf M 180 false r 2).n_mod, ∀ w < 4,
      entry_byte g.res 0 g.chan_stride (basisOf M 180 false r 2) m 0 w = 0)
    (na : g.int_norm_a 0 = float64One) (nb : ∀ j, g.int_norm_b j = float64Zero) :
    ¬(crt_entry M (basisOf M 180 false r 2).n_digits false g (basisOf M 180 false r 2) i j0 v c).fail := by
  subst c0 i0 j00
  unfold crt_entry
  dsimp only
  have p0 : ((0 : ℕ) : ℤ) * (g.cols_padded : ℤ) + ((0 : ℕ) : ℤ) = 0 := by simp
  rw [p0, na, nb]
  refine quiet_entry M run (V := per false) (le_refl 4) hv bytes ?_
  have f : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
    have e : (1 + (2 : ℝ) ^ (-40 : ℤ)) = ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by push_cast; norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have kf : (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).IsFin := by unfold exactly; rw [dif_pos f]; trivial
  have r0 : roundRUVal M.ru M.ru_mem 0 = float64Zero := by rw [roundRUVal_eq_self M isFloat64_zero]; rfl
  have one : float64One.IsFin := trivial
  rw [mul_ru_finite M one isFin_float64Zero, val_float64Zero, mul_zero, r0,
    mul_ru_finite M isFin_float64Zero kf, val_float64Zero, zero_mul, r0]
  exact le_refl (0 : ℝ)

/-- **The hypotheses of `update_entries` hold together** with a factor entry and an entry of `C` that are not 0. -/
theorem exists_sweep_entry (M : ArithModel) : ∃ (r : List (ℕ × ℕ)) (F : ℕ → ℕ → ℂ) (V W : PairOf .real),
    r ∈ choose_moduli 180 false ∧ F 0 0 ≠ 0 ∧ V.hi = pow2i (-1) ∧
    W ∈ crtSub M .real (update_Z F (fun _ _ => 0) (sign fun _ => false) 0 128 (0, 0)) V := by
  obtain ⟨r, run⟩ := plan_exists false
  have plan := plan_ok2 M run
  set basis := basisOf M 180 false r 2 with hbasis
  have p2 : ∀ m < basis.n_mod, 2 ≤ basis.modulus m := fun m hm => (plan.range m hm).1
  have resA : Residues false basis (root90 false r) 128 1 exA.byte exN := by
    intro i _ k _ m hm c hc
    have e : residue_target false (basis.kind m) (root90 false r m) c (exN i (k * parts false))
        (exN i (k * parts false + 1)) = exN i k := by simp [residue_target, parts]
    rw [e]
    unfold exA exN
    dsimp only
    split_ifs
    · exact centred_minus (p2 m hm)
    · exact centred_zero (p2 m hm)
  have resB : Residues false basis (root90 false r) 128 1 exB.byte (fun _ _ => 0) := by
    intro i _ k _ m hm c hc
    have e : residue_target false (basis.kind m) (root90 false r m) c 0 0 = 0 := by simp [residue_target]
    rw [e]
    exact centred_zero (p2 m hm)
  have okA : FactorOk false basis (root90 false r) 128 1 90 exA exN := by
    refine ⟨fun i hi k hk m hm c hc => (resA i hi k hk m hm c hc).2.2, fun i hi => ?_, fun i _ => ?_,
      fun i _ => by norm_num [exA]⟩
    · obtain rfl : i = 0 := by omega
      have s : ∑ p ∈ Finset.range (128 * parts false), ((exN 0 p : ℤ) : ℝ) ^ 2 = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [exN]
        · intro b _ hb; simp [exN, hb]
        · simp [parts]
      rw [s]
      simp [exA, val_float64One]
    · refine ⟨trivial, by norm_num [exA, val_float64One], ?_⟩
      simp only [exA, val_float64One]
      exact one_le_pow₀ (by norm_num)
  have okB : FactorOk false basis (root90 false r) 128 1 90 exB (fun _ _ => 0) := by
    refine ⟨fun i hi k hk m hm c hc => (resB i hi k hk m hm c hc).2.2, fun i _ => ?_, fun i _ => ?_,
      fun i _ => by norm_num [exB]⟩
    · simp [exB, val_float64Zero]
    · exact ⟨isFin_float64Zero, by norm_num [exB, val_float64Zero], by norm_num [exB, val_float64Zero]⟩
  have gridA : Grid90 false 128 1 exN exF := fun i _ k _ => rfl
  have gridB : Grid90 false 128 1 (fun _ _ => 0) (fun j c => conj ((fun _ _ => 0 : ℕ → ℕ → ℂ) j c)) := by
    intro i _ k _
    apply Complex.ext <;> simp [cval]
  set sg : ℕ → Bool := fun _ => false with hsg
  set C_hi : ℤ → Float64Val := fun _ => pow2i (-1) with hC
  set C_lo : ℤ → Float64Val := fun _ => float64Zero with hCl
  set buf := tile_buffer (chan90 r) exA (negated sg exB) (fun _ _ _ => 0) 0 0 128 1 1 none with hbuf
  have test : float64One.neg.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |float64One.neg.val| = (2 : ℝ) ^ e :=
    ⟨isFin_neg_iff.2 trivial, 0, by norm_num, by norm_num, by rw [val_neg, val_float64One]; norm_num⟩
  obtain ⟨after, call⟩ := crt_tile.exists_result M false basis buf (1 * 128) (1 * 256) exA (negated sg exB) 0 1 0 1
    test (some C_hi) (some C_lo) 1 true false 1 none
    ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, False⟩
  have zeros : ∀ m < basis.n_mod, ∀ w < per false,
      entry_byte buf 0 (((1 * 128) * (1 * 256) : ℕ) : ℤ) basis m 0 w = 0 := by
    intro m hm w hw
    have w4 : w < 4 := hw
    have spec := tile_buffer.spec plan exA (negated sg exB) (fun _ _ _ => 0) 0 0 128 1 1 none
      ⟨dvd_refl 128, by norm_num⟩ m hm 0 (by simp [n_channels]) 0 (by norm_num) w (by omega) (by simp)
    have zb : ∀ ch j k, (negated sg exB).byte ch j k = 0 := by
      intro ch j k
      simp [negated, exB, hsg]
    have small := modular_tile.contract (p := basis.modulus m) (plan.range m hm)
      (a := fun i k => (exA.byte (basis.chan0 m + 0) i k).toInt)
      (b := fun j k => ((negated sg exB).byte (basis.chan0 m + 0) j k).toInt)
      (buf := (fun _ _ _ => 0 : ℕ → ℕ → ℕ → ℕ) (basis.chan0 m + 0)) (i0 := 0) (j0 := 0) (K := 128) (n_m := 1)
      (n_n := 1) (diag := (none : Option ℤ).getD 0) (LOWER := (none : Option ℤ).isSome) ⟨dvd_refl 128, by norm_num⟩
      (fun i k => by
        change -128 ≤ (if i = 0 ∧ k = 0 then (-1 : BitVec 8) else 0).toInt ∧
          (if i = 0 ∧ k = 0 then (-1 : BitVec 8) else 0).toInt ≤ 127
        split_ifs <;> simp [byte_minus, byte_zero])
      (fun j k => by
        change -128 ≤ ((negated sg exB).byte (basis.chan0 m + 0) j k).toInt ∧
          ((negated sg exB).byte (basis.chan0 m + 0) j k).toInt ≤ 127
        rw [zb, byte_zero]; omega)
      0 w (by norm_num) (by omega) (by simp)
    obtain ⟨lt, cong⟩ := small
    have s : ∑ k ∈ Finset.range 128, (exA.byte (basis.chan0 m + 0) (0 + 0) k).toInt *
        ((negated sg exB).byte (basis.chan0 m + 0) (0 + w) k).toInt = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [zb, byte_zero, mul_zero]
    have cong' := cong.trans (modEq_of_eq s)
    have out0 := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.1 cong') (by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast lt)
    have place : (0 : ℤ) + ((basis.chan0 m + 0 : ℕ) : ℤ) * (((1 * 128) * (1 * 256) : ℕ) : ℤ) + (w : ℤ) =
        (((basis.chan0 m + 0) * (1 * 128 * (1 * 256)) + 0 * (1 * 256) + w : ℕ) : ℤ) := by
      push_cast; ring
    unfold entry_byte
    rw [place, hbuf]
    exact spec.trans (by exact_mod_cast out0)
  have quiet : ¬after.fault := by
    have c := call
    unfold crt_tile at c
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at c
    obtain ⟨-, -, tile, kernel, rfl⟩ := c
    rw [crt_entries_def] at kernel
    obtain ⟨-, -, -, fault⟩ := kernel
    rintro (h | h)
    · exact h
    obtain ⟨t, mem, fail⟩ := fault.1 h
    obtain ⟨k, -, mem⟩ := List.mem_flatMap.1 mem
    unfold thread_entries at mem
    dsimp only at mem
    split_ifs at mem with c1
    · simp at mem
    obtain ⟨v, hv, mem⟩ := List.mem_flatMap.1 mem
    split_ifs at mem with c2
    · simp at mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mem
    have c0 : c = 0 := by simpa [parts] using List.mem_range.1 hc
    have h1 := (not_or.1 c1).1
    have g1 : groups false 1 = 1 := by decide
    simp only [crt_tile.args, Nat.sub_zero, g1, Nat.div_one] at h1
    have kz : k = 0 := by omega
    subst kz
    refine quiet_crt_entry M run _ (List.mem_range.1 hv) c0 ?_ ?_ ?_ ?_ ?_ fail
    · exact Nat.zero_div _
    · rw [Nat.zero_mod, zero_mul]
    · exact zeros
    · rfl
    · intro j
      rfl
  have main := update_entries M (k := .real) run (K := 128) (n_a := 1) (n_b := 1) (A := exA) (B := exB) (Na := exN)
    (Nb := fun _ _ => 0) (F := exF) (G := fun _ _ => 0) okA okB resB gridA gridB (fun _ _ => rfl) (fun _ _ => rfl) sg
    ⟨dvd_refl 128, by norm_num⟩ (i0 := 0) (i1 := 1) (j0 := 0) (j1 := 1) (n_m := 1) (n_n := 1) (diag := none)
    le_rfl le_rfl (by norm_num) (by norm_num) (fun _ _ _ => 0) (C_hi := C_hi) (C_lo := C_lo) (ld_c := 1) (ld_o := 1)
    (by simp [parts, complexKind]) call quiet 0 0
    ⟨le_rfl, Nat.one_pos, le_rfl, Nat.one_pos, fun d h => by cases h⟩
  refine ⟨r, exF, readPair .real C_hi C_lo 1 0 0, _, run, ?_, rfl, main.1⟩
  intro h
  have := congrArg Complex.re h
  norm_num [exF, cval, exN, parts] at this

/-- **The hypotheses of `PackedEntry.reconstructCall` hold together** with a factor row and an old pair that are not
0. -/
theorem exists_packed_entry (M : ArithModel) : ∃ (r : List (ℕ × ℕ)) (A : ℕ → ℕ → ℕ → ℤ)
    (V W : elimination.factor.DPair (parts false)), r ∈ choose_moduli 180 false ∧ A 0 0 0 ≠ 0 ∧
    (∀ c, (V c).1 = pow2i (-1)) ∧ PackedEntry M false r 1 (fun _ => 128) A (fun _ _ _ => 0) V W ∧
    ReconstructCall M false 0 V W := by
  obtain ⟨r, run⟩ := plan_exists false
  have plan := plan_ok2 M run
  set basis := basisOf M 180 false r 2 with hbasis
  set A : ℕ → ℕ → ℕ → ℤ := fun _ k c => if k = 0 ∧ c = 0 then -1 else 0 with hA
  set V : elimination.factor.DPair (parts false) := fun _ => (pow2i (-1), float64Zero) with hV
  set out := reconstruct M basis.n_digits false 4 (fun _ => 0) 0 0 basis 90 float64One.neg 0 (fun c => (V c).1)
    (fun c => (V c).2) with hout
  have zeros : ∀ m < basis.n_mod, ∀ w < 4, entry_byte (fun _ => (0 : BitVec 8)) 0 0 basis m 0 w = 0 :=
    fun _ _ _ _ => rfl
  have good : ¬out.bad := by
    rintro ⟨c, fail⟩
    obtain rfl : c = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have h : c.val < 1 := c.isLt
      change c.val = 0
      omega)
    refine quiet_entry M run (V := 4) (v := 0) le_rfl (by norm_num) zeros ?_ fail
    change Float64Val.le float64Zero (M.mul_ru (pow2i (2 * 90)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ))))
    have f : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
      have e : (1 + (2 : ℝ) ^ (-40 : ℤ)) = ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by push_cast; norm_num
      rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
    have kl : lit M (1 + (2 : ℝ) ^ (-40 : ℤ)) = exactly (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
      unfold lit exactly
      rw [roundRNVal_eq_self M f, dif_pos f]
    obtain ⟨p180, v180⟩ := arith.kernels.residue_product.pow2i_val (e := 2 * 90) (by norm_num) (by norm_num)
    have kf : (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).IsFin := by unfold exactly; rw [dif_pos f]; trivial
    have kv : (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).val = 1 + (2 : ℝ) ^ (-40 : ℤ) := by
      unfold exactly; rw [dif_pos f]; rfl
    have pr : IsFloat64 ((2 : ℝ) ^ (2 * 90 : ℤ) * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
      have e : (2 : ℝ) ^ (2 * 90 : ℤ) * (1 + (2 : ℝ) ^ (-40 : ℤ)) = ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (140 : ℤ) := by
        push_cast; norm_num
      rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
    rw [kl, mul_ru_finite M p180 kf, v180, kv, roundRUVal_eq_self M pr]
    change (0 : ℝ) ≤ (2 : ℝ) ^ (2 * 90 : ℤ) * (1 + (2 : ℝ) ^ (-40 : ℤ))
    positivity
  have entry : PackedEntry M false r 1 (fun _ => 128) A (fun _ _ _ => 0) V (fun c => (out.hi c, out.lo c)) := by
    refine ⟨4, 0, fun _ => 0, 0, 0, fun _ _ k => if k = 0 then -1 else 0, fun _ _ _ => 0, fun _ _ => 0,
      by simp [parts], by norm_num, fun _ _ => ⟨dvd_refl 128, by norm_num⟩, ?_, ?_, ?_, good, rfl⟩
    · intro q _ k _ m _ c hc
      have c0 : c = 0 := by simpa [n_channels] using hc
      have e : residue_target false (basis.kind m) (root90 false r m) c (A q k 0) (A q k 1) = A q k 0 := by
        simp [residue_target, c0]
      rw [e, hA]
      refine modEq_of_eq ?_
      by_cases h : k = 0
      · simp [h, byte_minus]
      · simp [h, byte_zero]
    · intro q _ k _ m _ c _
      have e : residue_target false (basis.kind m) (root90 false r m) c 0 0 = 0 := by simp [residue_target]
      rw [e]
      exact modEq_of_eq byte_zero
    · intro m hm c _
      have acc := elimination.stored_forms.ResidueSum.accumulate.contract (plan.range m hm)
        (a := fun _ k => ((if k = 0 then -1 else 0 : BitVec 8)).toInt) (b := fun _ _ => (0 : BitVec 8).toInt)
        (K := fun _ => 128) (J := 1) Nat.one_pos (fun _ _ => ⟨dvd_refl 128, by norm_num⟩)
        (fun _ k => by split_ifs <;> simp [byte_minus, byte_zero]) (fun _ _ => by simp [byte_zero]) 0
      obtain ⟨lt, cong⟩ := acc
      have cong' := cong.trans (modEq_of_eq (Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => by
        rw [byte_zero, mul_zero]))
      have out0 := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.1 cong') (by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast lt)
      exact (Int.natCast_eq_zero.1 out0).symm
  refine ⟨r, A, V, _, run, by simp [hA], fun _ => rfl, entry, ?_⟩
  refine entry.reconstructCall run Nat.one_pos ?_
  have z : (cval false fun _ => (((0 : ℤ)) : ℝ)) = 0 := by
    apply Complex.ext <;> simp [cval]
  unfold productSum
  simp only [z, mul_zero, Finset.sum_const_zero, zero_mul]

end Common.GapSub

#print axioms Common.GapSub.exists_sweep_entry
#print axioms Common.GapSub.exists_packed_entry
