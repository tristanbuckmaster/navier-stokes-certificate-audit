import Audit.adjoint.NormsCellTrig
import Audit.adjoint.NormsCellNear
import Audit.adjoint.NormsCellTotal

/-!
# `l3_bound` of `adjoint/norms.py`: the contract

The definition and the exact number `v_exact` are in `NormsCell.lean`; page `norms.md`, `l3_bound`.
The finished file `adjoint/norms.lean` needs `import Audit.adjoint.NormsCellBound`.
Parts of the proof: the sizes at the samples (`NormsCellTrig.lean`), computed against exact size
(`NormsCellNear.lean`), the sum over the groups (`NormsCellTotal.lean`).

**Conclusions** (page, 1 and 2): if the result is finite, then every entry of `mid`, `rad`, `cw` and every weight is
finite, and `v ≤ v̂ + 4.5 * 10^-30`.

**Hypotheses and who supplies them.** Components: 3 or 9 (`cell_norms`, lines 207-211). At most `10^4` nodes and 2000
keys, `|k_i| ≤ 100` (data check `defect/ranges.py:236-244`). Keys distinct, never `k` and `-k` (`data/read.md`,
`_half_families`). `tw`: `twiddle`, within `1.01 u` in each part (`orbit/torus.py:28-35`, L3, L4); `2 u` is enough here.
`rad ≥ 0`: `amplitudes`, `gradient_frame`. `cw ≥ 0` and the weights `≥ 0`: `cell_norms`, test of line 206. `cw ≤ 10^20`:
`1/R ≤ 10^4` (data check). Weights between `10^-30` and `1.1 * 10^60`: data check `ranges.py`, on the balls. The
enclosure with loss `2^-1070`: the caller, by `amplitudes.contract` (no loss) or `gradient_frame.contract`, conclusion 2.
`last_reported`, `kept'`: `product` of `arith/fma_products.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root rv cv)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

/-! ## The contract -/

/-- **`l3_bound`.** If the result is finite, all entries are finite, and it is at least the number `v` of the page for
every field within the radii and all exact weights below the computed ones, up to `4.5 * 10^-30`. -/
theorem l3_bound.contract (M : ArithModel) {lastError : List Bool → Prog ℤ} {tw : ℤ → ℤ → ComplexF}
    {C n K : ℕ} {keys : Fin K → ℤ × ℤ} {mid : Fin C → Fin n → Fin K → ComplexF}
    {rad : Fin C → Fin n → Fin K → Float64Val} {cw : Fin C → Fin n → Float64Val} {w2 w4 : Fin n → Float64Val}
    (C9 : C ≤ 9) (nodes : n ≤ 10000) (K0 : 0 < K) (K2000 : K ≤ 2000)
    (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (inj : Function.Injective keys) (noneg : ∀ i j, keys i = -keys j → keys i = 0)
    (roots : ∀ s j : ℤ, (tw s j).IsFin ∧ ‖(tw s j).val - root (2 * gwidth keys - 1) (s * j)‖ ≤ 2 * u)
    (rad_nn : ∀ c nd k, NonNegOrInf (rad c nd k)) (cw_nn : ∀ c nd, NonNegOrInf (cw c nd))
    (n2 : ∀ nd, NonNegOrInf (w2 nd)) (n4 : ∀ nd, NonNegOrInf (w4 nd))
    (cw_size : ∀ c nd, (cw c nd).IsFin → (cw c nd).val ≤ 10 ^ 20)
    (s2 : ∀ nd, (w2 nd).IsFin → 1 / 10 ^ 30 ≤ (w2 nd).val ∧ (w2 nd).val ≤ 11 * 10 ^ 59)
    (s4 : ∀ nd, (w4 nd).IsFin → 1 / 10 ^ 30 ≤ (w4 nd).val ∧ (w4 nd).val ≤ 11 * 10 ^ 59)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept' : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {v : Float64Val} (out : v ∈ l3_bound keys M lastError tw mid rad cw w2 w4) (fin : v.IsFin) :
    (∀ c nd k, (mid c nd k).IsFin ∧ (rad c nd k).IsFin) ∧ (∀ c nd, (cw c nd).IsFin) ∧
    (∀ nd, (w2 nd).IsFin ∧ (w4 nd).IsFin) ∧ 0 ≤ v.val ∧
    ∀ (z : Fin C → Fin n → Fin K → ℂ) (cc : Fin C → Fin n → ℝ) (W2 W4 : Fin n → ℝ),
      (∀ c nd k, (mid c nd k).IsFin → (rad c nd k).IsFin →
        ‖z c nd k - (mid c nd k).val‖ ≤ (rad c nd k).val + 2 ^ (-1070 : ℤ)) →
      (∀ c nd, 0 ≤ cc c nd ∧ cc c nd ≤ (cw c nd).val) →
      (∀ nd, 0 ≤ W2 nd ∧ W2 nd ≤ (w2 nd).val) → (∀ nd, 0 ≤ W4 nd ∧ W4 nd ≤ (w4 nd).val) →
      v_exact keys z cc W2 W4 ≤ v.val + 45 / 10 ^ 31 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have es := eta_small
  have hu := u_val
  unfold l3_bound at out
  obtain ⟨f, hf, out⟩ := Prog.mem_bind.1 out
  obtain ⟨absm, habs, out⟩ := Prog.mem_bind.1 out
  obtain ⟨lift, hlift, out⟩ := Prog.mem_bind.1 out
  obtain ⟨slift, hslift, out⟩ := Prog.mem_bind.1 out
  obtain ⟨cmax, hcmax, out⟩ := Prog.mem_bind.1 out
  obtain ⟨S, hS, out⟩ := Prog.mem_bind.1 out
  obtain ⟨m2, hm2, out⟩ := Prog.mem_bind.1 out
  obtain ⟨m4, hm4, out⟩ := Prog.mem_bind.1 out
  obtain ⟨I2, hI2, out⟩ := Prog.mem_bind.1 out
  obtain ⟨I4, hI4, out⟩ := Prog.mem_bind.1 out
  obtain ⟨r, hr, out⟩ := Prog.mem_bind.1 out
  obtain ⟨total, htot, out⟩ := Prog.mem_bind.1 out
  replace out := Prog.mem_pure.1 out
  let W := gwidth keys
  let N := 2 * W - 1
  have W1 : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
  have W201 : W ≤ 201 := gwidth_le keys near
  have N0 : 0 < N := by
    show 0 < 2 * W - 1
    omega
  have N401 : N ≤ 401 := by
    show 2 * W - 1 ≤ 401
    omega
  have G0 := card_labels_pos keys K0
  have G102 := card_labels_le keys near
  -- the stored sizes
  let err : Fin n → Fin (labels keys).card → Float64Val := fun nd g =>
    M.mul_rn (M.mul_rn (slift (nd, g)) (M.sqrt_rn (cmax nd))) (UP M)
  let h : Fin N → Fin n → Fin (labels keys).card → Float64Val := fun s nd g =>
    M.add_rn (M.mul_rn (M.sqrt_rn (S (s, nd, g))) (UP M)) (err nd g)
  -- signs
  have UPf := UP_low M
  have UPn : NonNegOrInf (UP M) := nonNegOrInf_of_fin UPf.1 (le_trans (by bnum) UPf.2)
  have ch := fun (c : Fin C) (nd : Fin n) (k : Fin K) =>
    NC.charged M W201 (habs (c, nd, k)) (rad_nn c nd k)
  have card_mem : ∀ (g : Fin (labels keys).card) (k : Fin K),
      ((members keys g).filter fun p => p.1 = k).card ≤ 1000000000 := by
    intro g k
    refine le_trans (Finset.card_filter_le _ _) ?_
    have a := Finset.card_le_univ (members keys g)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at a
    omega
  have mem_val : ∀ k g, Float64Val.IsFin (memberOf keys M k g) ∧
      Float64Val.val (memberOf keys M k g) = (((members keys g).filter fun p => p.1 = k).card : ℝ) :=
    fun k g => lit_nat M (card_mem g k)
  have mem_nn : ∀ k g, NonNegOrInf (memberOf keys M k g) := fun k g =>
    nonNegOrInf_of_fin (mem_val k g).1 (by rw [(mem_val k g).2]; exact Nat.cast_nonneg _)
  have short : K < 2 ^ 50 := lt_of_le_of_lt K2000 (by bnum)
  have shortW : W < 2 ^ 50 := lt_of_le_of_lt W201 (by bnum)
  have P1 := product.contract M lastError hf shortW last_reported kept'
  have P2 := product.contract M lastError hlift short last_reported kept'
  have L := fun (c : Fin C) (nd : Fin n) (g : Fin (labels keys).card) =>
    real_low (w := lift (finProdFinEquiv (c, nd)) g) K2000
      (a := fun k => M.add_rn (rad c nd k) (M.mul_rn (charge M W) (absm (c, nd, k))))
      (m := fun k => memberOf keys M k g)
      (by
        have b := P2 (finProdFinEquiv (c, nd)) g 0 (show 0 < 1 by bnum)
        simp only [Equiv.symm_apply_apply] at b
        exact b)
      (fun k => (ch c nd k).1) (fun k => mem_nn k g)
  have slift_nn : ∀ nd g, NonNegOrInf (slift (nd, g)) := fun nd g =>
    (Assume.torch.sum_lower M (hslift (nd, g)) fun c => (L c nd g).1).1
  have cmax_nn : ∀ nd, NonNegOrInf (cmax nd) := by
    intro nd
    obtain ⟨⟨i, e⟩, -⟩ := hcmax nd
    rw [e]; exact cw_nn i nd
  have err_nn : ∀ nd g, NonNegOrInf (err nd g) := fun nd g =>
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (slift_nn nd g) (sqrt_nni M (cmax_nn nd))) UPn
  have S_nn : ∀ s nd g, NonNegOrInf (S (s, nd, g)) := fun s nd g =>
    (Assume.torch.sum_lower M (hS (s, nd, g)) fun c =>
      nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (sq_nni M _) (sq_nni M _)) (cw_nn c nd)).1
  have h_nn : ∀ s nd g, NonNegOrInf (h s nd g) := fun s nd g =>
    nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (sqrt_nni M (S_nn s nd g)) UPn) (err_nn nd g)
  have m2n : ∀ nd g, NonNegOrInf (m2 (nd, g)) := fun nd g =>
    (mean_low M N0 N401 (hm2 (nd, g)) fun s => nonNegOrInf_mul_rn M (h_nn s nd g) (h_nn s nd g)).1
  have m4n : ∀ nd g, NonNegOrInf (m4 (nd, g)) := fun nd g =>
    (mean_low M N0 N401 (hm4 (nd, g)) fun s =>
      nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (h_nn s nd g) (h_nn s nd g))
        (nonNegOrInf_mul_rn M (h_nn s nd g) (h_nn s nd g))).1
  have I2n : ∀ g, NonNegOrInf (I2 g) := fun g =>
    (Assume.torch.sum_lower M (hI2 g) fun nd => nonNegOrInf_mul_rn M (m2n nd g) (n2 nd)).1
  have I4n : ∀ g, NonNegOrInf (I4 g) := fun g =>
    (Assume.torch.sum_lower M (hI4 g) fun nd => nonNegOrInf_mul_rn M (m4n nd g) (n4 nd)).1
  have R := fun g => root_bound M (I2n g) (I4n g) (hr g)
  -- the sum over the groups
  obtain ⟨tv, htv⟩ : ∃ tv : Fin (labels keys).card → ℝ, tv = fun g => if 0 < labelAt keys g then 2 else 1 :=
    ⟨_, rfl⟩
  have twl : ∀ g, ((if 0 < labelAt keys g then lit M (2 : ℕ) else lit M (1 : ℕ)) : Float64Val).IsFin ∧
      ((if 0 < labelAt keys g then lit M (2 : ℕ) else lit M (1 : ℕ)) : Float64Val).val = tv g := by
    intro g
    simp only [htv]
    split_ifs
    · have a := lit_nat M (n := 2) (by bnum)
      exact ⟨a.1, a.2.trans (by bnum)⟩
    · have a := lit_nat M (n := 1) (by bnum)
      exact ⟨a.1, a.2.trans (by bnum)⟩
  have tv0 : ∀ g, 0 ≤ tv g ∧ tv g ≤ 2 := fun g => by
    simp only [htv]; split_ifs <;> bnum
  have term_nn : ∀ g, NonNegOrInf (M.mul_rn (r g)
      (if 0 < labelAt keys g then lit M (2 : ℕ) else lit M (1 : ℕ))) := fun g =>
    nonNegOrInf_mul_rn M (R g).1 (nonNegOrInf_of_fin (twl g).1 (by rw [(twl g).2]; exact (tv0 g).1))
  rw [out] at fin
  obtain ⟨ftot, -⟩ := mul_rn_isFin_args M fin
  have T := Assume.torch.sum_lower M htot term_nn
  obtain ⟨fterm, tl⟩ := T.2 ftot
  have fr : ∀ g, (r g).IsFin := fun g => (mul_rn_isFin_args M (fterm g)).1
  have RR := fun g => (R g).2 (fr g)
  -- the finite numbers, group by group
  have GB := fun (g : Fin (labels keys).card) (G : Fin n → Fin N → ℝ) (Gp : ∀ i s, 0 ≤ G i s)
      (hG : ∀ i s, (h s i g).IsFin → G i s ≤ (1 + 2 * u) * (h s i g).val + 2 / 10 ^ 150)
      (V2 V4 : Fin n → ℝ) =>
    group_bound M (n := n) (N := N) nodes N0 N401 (G := G) (h := fun i s => h s i g) (W2 := V2) (W4 := V4)
      (w2 := w2) (w4 := w4) (m2 := fun i => m2 (i, g)) (m4 := fun i => m4 (i, g)) (I2 := I2 g) (I4 := I4 g)
      Gp (fun i s => h_nn s i g) hG (fun i => hm2 (i, g)) (fun i => hm4 (i, g)) n2 n4 s2 s4 (hI2 g) (hI4 g)
      (RR g).1 (RR g).2.1
  have zero := fun g => GB g (fun _ _ => 0) (fun _ _ => le_rfl) (fun i s f => by
    have a := (h_nn s i g).2 f
    have b : 0 ≤ (1 + 2 * u) * (h s i g).val := mul_nonneg (by linarith) a
    linarith) (fun _ => 0) (fun _ => 0)
  have g0 : Fin (labels keys).card := ⟨0, G0⟩
  have wf : ∀ nd, (w2 nd).IsFin ∧ (w4 nd).IsFin := (zero g0).1
  have hfin : ∀ s nd g, (h s nd g).IsFin := fun s nd g => (zero g).2.1 nd s
  have parts := fun s nd g => add_rn_isFin_args M (hfin s nd g)
  have s0 : Fin N := ⟨0, N0⟩
  have err_fin : ∀ nd g, (err nd g).IsFin := fun nd g => (parts s0 nd g).2
  have mod_fin : ∀ s nd g, (M.sqrt_rn (S (s, nd, g))).IsFin := fun s nd g =>
    (mul_rn_isFin_args M (parts s nd g).1).1
  have MOD := fun (s : Fin N) (nd : Fin n) (g : Fin (labels keys).card) =>
    modulus_low M C9 (re := fun c => (cv (f s (column c nd g))).1) (im := fun c => (cv (f s (column c nd g))).2)
      (cw := fun c => cw c nd) (S := S (s, nd, g)) (fun c => cw_nn c nd) (fun c => cw_size c nd)
      (hS (s, nd, g)) (mod_fin s nd g)
  have cwf : ∀ c nd, (cw c nd).IsFin := fun c nd => ((MOD s0 nd g0).2.1 c).2.2
  have cmax_max : ∀ nd, (cmax nd).IsFin → ∀ c, (cw c nd).val ≤ (cmax nd).val := by
    intro nd fc c
    obtain ⟨-, m⟩ := hcmax nd
    rcases m with m | m
    · rw [m] at fc; exact fc.elim
    have a : (cw c nd).le (cmax nd) := m c
    have b := cwf c nd
    revert a b fc
    generalize cw c nd = x
    generalize cmax nd = y
    intro fc a b
    cases x <;> cases y <;> first | exact a | exact b.elim | exact fc.elim
  have cmax_small : ∀ nd, (cmax nd).IsFin → (cmax nd).val ≤ 10 ^ 20 := by
    intro nd fc
    obtain ⟨⟨i, e⟩, -⟩ := hcmax nd
    rw [e]; exact cw_size i nd (cwf i nd)
  let E : Fin (labels keys).card → Fin C → Fin n → ℝ := fun g c nd =>
    ∑ p ∈ members keys g, ((rad c nd p.1).val + (4 * W + 4) * u * ‖(mid c nd p.1).val‖)
  have card_le : ∀ g, (members keys g).card ≤ 201 := by
    intro g
    have a := Fintype.card_le_of_injective (β := Fin W)
      (fun p : members keys g => (⟨place keys g p.1, place_lt keys p.2⟩ : Fin W))
      (fun a b e => place_inj keys inj noneg g (Fin.mk.inj e))
    rw [Fintype.card_coe, Fintype.card_fin] at a
    omega
  have lift_low : ∀ c nd g, Float64Val.IsFin (lift (finProdFinEquiv (c, nd)) g) →
      (∀ k, (M.add_rn (rad c nd k) (M.mul_rn (charge M W) (absm (c, nd, k)))).IsFin) ∧
      ((∀ k, (rad c nd k).IsFin ∧ (mid c nd k).IsFin) → 0 ≤ E g c nd ∧
        (1 - 2 / 10 ^ 12) * E g c nd - 6000 * etaMin ≤ Float64Val.val (lift (finProdFinEquiv (c, nd)) g)) := by
    intro c nd g fl
    obtain ⟨fa, low⟩ := (L c nd g).2 fl
    refine ⟨fun k => (fa k).1, fun fin' => ?_⟩
    set A : Fin K → ℝ := fun k => (M.add_rn (rad c nd k) (M.mul_rn (charge M W) (absm (c, nd, k)))).val with hA
    set e : Fin K → ℝ := fun k => (rad c nd k).val + (4 * W + 4) * u * ‖(mid c nd k).val‖ with he
    have e0' : ∀ k, 0 ≤ e k := fun k =>
      add_nonneg ((rad_nn c nd k).2 (fin' k).1) (mul_nonneg (mul_nonneg (by positivity) u0) (norm_nonneg _))
    have Ee : E g c nd = ∑ p ∈ members keys g, e p.1 := rfl
    have E0 : 0 ≤ E g c nd := Finset.sum_nonneg fun p _ => e0' p.1
    refine ⟨E0, ?_⟩
    have Ae : ∀ k, (1 - u) * e k - 5 * etaMin ≤ A k := fun k => ((ch c nd k).2 (fa k).1).2.2
    have fib : ∑ k, A k * Float64Val.val (memberOf keys M k g) = ∑ p ∈ members keys g, A p.1 := by
      rw [← Finset.sum_fiberwise' (members keys g) Prod.fst A]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, (mem_val k g).2]
    have sA : (1 - u) * E g c nd - 1005 * etaMin ≤ ∑ p ∈ members keys g, A p.1 := by
      have a := Finset.sum_le_sum fun p (_ : p ∈ members keys g) => Ae p.1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Ee] at a
      have b : ((members keys g).card : ℝ) * (5 * etaMin) ≤ 201 * (5 * etaMin) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le g) (by linarith)
      linarith
    rw [fib] at low
    have a := mul_le_mul_of_nonneg_left sA (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 12 by bnum)
    have b : (1 - 2 / 10 ^ 12) * E g c nd ≤ (1 - 1 / 10 ^ 12) * ((1 - u) * E g c nd) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hu]; bnum) E0
    have d : (1 - 1 / 10 ^ 12) * (1005 * etaMin) ≤ 1005 * etaMin :=
      mul_le_of_le_one_left (by linarith) (by bnum)
    linarith
  have ERR := fun (nd : Fin n) (g : Fin (labels keys).card) (E : Fin C → ℝ) =>
    err_low M C9 (E := E) (lift := fun c => adjoint.adjoint_defect.rv (lift (finProdFinEquiv (c, nd)) g))
      (slift := slift (nd, g)) (cmax := cmax nd) (cm := (cmax nd).val)
  -- `mid` and `rad` are finite
  have midfin : ∀ c nd k, (mid c nd k).IsFin ∧ (rad c nd k).IsFin := by
    intro c nd k
    have a := ERR nd g0 (fun _ => 0) (fun _ => le_rfl) (fun c => (L c nd g0).1) (fun c fl => by
      have b : 0 ≤ Float64Val.val (lift (finProdFinEquiv (c, nd)) g0) := (L c nd g0).1.2 fl
      change (1 - 2 / 10 ^ 12) * (0 : ℝ) - 6000 * etaMin ≤ Float64Val.val (lift (finProdFinEquiv (c, nd)) g0)
      linarith) (hslift (nd, g0)) (cmax_nn nd) (fun _ => rfl) (cmax_small nd) (err_fin nd g0)
    have b := ((lift_low c nd g0 (a.2.2.1 c)).1 k)
    have d := (ch c nd k).2 b
    exact ⟨d.2.1, d.1⟩
  refine ⟨midfin, cwf, wf, ?_, ?_⟩
  · rw [out, mul_rn_val M fin]
    exact rn_nonneg M (mul_nonneg (T.1.2 ftot) (le_trans (by bnum) UPf.2))
  intro z cc V2 V4 encl hcc hV2 hV4
  -- the exact sizes at the samples
  let Gs : Fin (labels keys).card → Fin n → Fin N → ℝ := fun g nd s =>
    Real.sqrt (∑ c, cc c nd * ‖∑ p : members keys g,
      root N (((s : ℕ) : ℤ) * (place keys g p.1 : ℤ)) * exactMode (z c nd) p.1‖ ^ 2)
  have nearG : ∀ g nd s, (h s nd g).IsFin → Gs g nd s ≤ (1 + 2 * u) * (h s nd g).val + 2 / 10 ^ 150 := by
    intro g nd s fh
    have eb := ERR nd g (E g · nd) (fun c => ?_) (fun c => (L c nd g).1) (fun c fl => ?_) (hslift (nd, g))
      (cmax_nn nd) (fun _ => rfl) (cmax_small nd) (err_fin nd g)
    rotate_left
    · exact Finset.sum_nonneg fun p _ => add_nonneg ((rad_nn c nd p.1).2 (midfin c nd p.1).2)
        (mul_nonneg (mul_nonneg (by positivity) u0) (norm_nonneg _))
    · exact ((lift_low c nd g fl).2 fun k => ⟨(midfin c nd k).2, (midfin c nd k).1⟩).2
    obtain ⟨-, fcm, -, elow⟩ := eb
    obtain ⟨-, fz, mlow⟩ := MOD s nd g
    have E0 : ∀ c, 0 ≤ E g c nd := fun c =>
      Finset.sum_nonneg fun p _ => add_nonneg ((rad_nn c nd p.1).2 (midfin c nd p.1).2)
        (mul_nonneg (mul_nonneg (by positivity) u0) (norm_nonneg _))
    have each : ∀ c, ‖∑ p : members keys g,
        root N (((s : ℕ) : ℤ) * (place keys g p.1 : ℤ)) * exactMode (z c nd) p.1‖ ≤
        ‖(cv (f s (column c nd g))).val‖ + (E g c nd + 6000 * etaMin) := fun c =>
      NC.each_mode keys inj noneg W201 g c nd ((s : ℕ) : ℤ) tw (N := N) (fun j => (roots _ j).2) mid rad z
        (w := cv (f s (column c nd g))) (fun part hp => P1 s (column c nd g) part hp) (fz c).1 (fz c).2.1
        (fun k => encl c nd k (midfin c nd k).1 (midfin c nd k).2)
    exact NC.weighted_near M C9 (cw := fun c => cw c nd) (cc := fun c => cc c nd) (E := fun c => E g c nd)
      (y := fun c => ∑ p : members keys g,
        root N (((s : ℕ) : ℤ) * (place keys g p.1 : ℤ)) * exactMode (z c nd) p.1)
      (x := fun c => cv (f s (column c nd g))) (S := S (s, nd, g)) (err := err nd g) (cm := (cmax nd).val)
      each (fun c => hcc c nd) (fun c => (cw_nn c nd).2 (cwf c nd)) (cmax_max nd fcm) ((cmax_nn nd).2 fcm)
      (cmax_small nd fcm) E0 mlow elow (S_nn s nd g) (mod_fin s nd g) (err_nn nd g) fh
  have cc0 : ∀ c nd, 0 ≤ cc c nd := fun c nd => (hcc c nd).1
  have quad := fun (V : Fin n → ℝ) (g : Fin (labels keys).card) =>
    NC.Ip_samples keys z cc cc0 g V (N := N) rfl (Gs g) (fun nd s => NC.sample_value keys z cc g nd N s)
  have gbound : ∀ g, Ip keys z cc V2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc V4 4 g ^ (1 / 6 : ℝ) ≤
      (1 + 75 / 10 ^ 11) * ((I2 g).val * (I4 g).val) ^ (1 / 6 : ℝ) + 1 / 10 ^ 32 := by
    intro g
    have gb := (GB g (Gs g) (fun _ _ => Real.sqrt_nonneg _) (fun i s => nearG g i s) V2 V4).2.2.2.2 hV2 hV4
    rw [← (quad V2 g).1, ← (quad V4 g).2] at gb
    exact gb
  have tb := NC.total_bound M G102 (r := r) (tv := tv)
    (t := fun g => if 0 < labelAt keys g then lit M (2 : ℕ) else lit M (1 : ℕ))
    (X := fun g => Ip keys z cc V2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc V4 4 g ^ (1 / 6 : ℝ))
    (Y := fun g => ((I2 g).val * (I4 g).val) ^ (1 / 6 : ℝ)) twl tv0 (fun g => (R g).1) gbound
    (fun g _ => (RR g).2.2.2) htot fin
  have ev : v_exact keys z cc V2 V4 =
      ∑ g, tv g * (Ip keys z cc V2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc V4 4 g ^ (1 / 6 : ℝ)) := by
    subst htv
    rfl
  rw [out, ev]
  exact tb.2

end adjoint.norms
