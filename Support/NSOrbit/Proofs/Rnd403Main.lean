import NSOrbit.Statements.Rnd5aA
import NSOrbit.Proofs.Rnd205Main
import NSOrbit.Proofs.Rnd402Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aA

namespace NSOrbit

namespace Rnd403Main

private lemma isFloat64Unbounded_neg {x : ℝ} (h : IsFloat64Unbounded x) : IsFloat64Unbounded (-x) := by
  rcases h with ⟨m, e, hm, he, rfl⟩
  exact ⟨-m, e, by simpa using hm, he, by push_cast; ring⟩

private lemma isFloat64Unbounded_add_of_small {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (hsm : |a + b| < (2 : ℝ) ^ (-1022 : ℤ)) : IsFloat64Unbounded (a + b) := by
  rcases ha with ⟨m1, e1, _, he1, rfl⟩
  rcases hb with ⟨m2, e2, _, he2, rfl⟩
  have hd1 : 0 ≤ e1 + 1074 := by omega
  have hd2 : 0 ≤ e2 + 1074 := by omega
  set k1 : ℕ := (e1 + 1074).toNat
  set k2 : ℕ := (e2 + 1074).toNat
  set M : ℤ := m1 * (2 : ℤ) ^ k1 + m2 * (2 : ℤ) ^ k2
  have hsum : (m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2 = (M : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    have hk1 : (k1 : ℤ) = e1 + 1074 := Int.toNat_of_nonneg hd1
    have hk2 : (k2 : ℤ) = e2 + 1074 := Int.toNat_of_nonneg hd2
    have h1 : (2 : ℝ) ^ e1 = (2 : ℝ) ^ k1 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) k1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have h2 : (2 : ℝ) ^ e2 = (2 : ℝ) ^ k2 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) k2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [h1, h2]
    push_cast [M]
    ring
  refine ⟨M, -1074, ?_, by omega, hsum⟩
  rw [hsum, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ))] at hsm
  have hM_lt_real : |(M : ℝ)| < (2 : ℝ) ^ (52 : ℤ) := by
    have hmul : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1
    rw [hmul] at hsm
    exact lt_of_mul_lt_mul_right hsm (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ)))
  have hM_lt : |M| < (2 : ℤ) ^ 52 := by exact_mod_cast hM_lt_real
  omega

private lemma rn_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma rn_add_rel_err (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a + b|
  · exact Rnd205Main.rn_rel_err_of_ge M h
  · push Not at h
    rw [rn_eq_self M (isFloat64Unbounded_add_of_small ha hb h), sub_self, abs_zero]
    have hu_nn : 0 ≤ u := by unfold u; positivity
    exact mul_nonneg hu_nn (abs_nonneg _)

private lemma rn_sub_rel_err (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a - b) - (a - b)| ≤ u * |a - b| := by
  simpa [sub_eq_add_neg] using rn_add_rel_err M ha (isFloat64Unbounded_neg hb)

private lemma add_rn_zero_left (M : ArithModel) (x : Float64Val) (hx : x.IsFin) :
    M.add_rn float64Zero x = x := by
  cases x with
  | finite xv hxv =>
    rw [M.add_rn_eq]
    change roundRNVal M.rn M.rn_mem (0 + xv) = .finite xv hxv
    rw [zero_add]
    unfold roundRNVal
    rw [dif_pos (by rw [rn_eq_self M hxv.1]; exact hxv.2)]
    congr 1
    exact rn_eq_self M hxv.1
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

private lemma mem_scanl_self {α β : Type} (f : β → α → β) (b : β) (l : List α) :
    b ∈ l.scanl f b := by
  cases l with
  | nil => simp
  | cons a t => simp [List.scanl_cons]

private lemma abs_isFin {x : Float64Val} (hx : x.IsFin) : x.abs.IsFin := by
  cases x with
  | finite xv hxv => simp [Float64Val.abs, Float64Val.IsFin]
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

private lemma abs_val {x : Float64Val} (hx : x.IsFin) : x.abs.val = |x.val| := by
  cases x with
  | finite xv hxv => simp [Float64Val.abs, Float64Val.val]
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

private lemma eval_isFin (M : ArithModel) (t : SignedTree) (hf : t.AllFin M) : (t.eval M).IsFin := by
  induction t with
  | leaf s x x' k =>
    simp only [SignedTree.eval]
    split_ifs
    · exact hf
    · cases x' with
      | finite v hv => simp [Float64Val.neg, Float64Val.IsFin]
      | posInf | negInf | nan => exact hf
  | add t₁ t₂ _ _ => exact hf.2.2
  | sub t₁ t₂ _ _ => exact hf.2.2

private lemma abs_exactSum_le_absSum (t : SignedTree) (hv : t.LeavesValid) :
    |t.exactSum| ≤ t.absSum := by
  induction t with
  | leaf s x x' k =>
    simp only [SignedTree.exactSum, SignedTree.absSum]
    rcases hv.1 with rfl | rfl <;> simp [abs_of_nonneg hv.2.1]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [SignedTree.exactSum, SignedTree.absSum]
    exact le_trans (abs_add_le _ _) (add_le_add (ih₁ hv.1) (ih₂ hv.2))
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [SignedTree.exactSum, SignedTree.absSum]
    exact le_trans (abs_sub _ _) (add_le_add (ih₁ hv.1) (ih₂ hv.2))

private lemma signed_leaf_eval (M : ArithModel) (x : Float64Val) (hx : x.IsFin) :
    (SignedTree.leaf (if 0 ≤ x.val then 1 else -1) |x.val| x.abs 0).eval M = x := by
  cases x with
  | finite xv hxv =>
    change (if (if (0 : ℝ) ≤ xv then (1 : ℝ) else -1) = 1
      then Float64Val.finite |xv| _ else (Float64Val.finite |xv| _).neg) = Float64Val.finite xv hxv
    by_cases h : (0 : ℝ) ≤ xv
    · simp [h, abs_of_nonneg h]
    · simp [h, show (-1 : ℝ) ≠ 1 by norm_num, abs_of_neg (lt_of_not_ge h), Float64Val.neg]
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

private lemma signed_leaf_valid (x : Float64Val) (hx : x.IsFin) :
    (SignedTree.leaf (if 0 ≤ x.val then 1 else -1) |x.val| x.abs 0).LeavesValid := by
  refine ⟨?_, abs_nonneg _, abs_isFin hx, 1, by simp, by simp, ?_⟩
  · split_ifs <;> simp
  · rw [abs_val hx, mul_one]

private lemma signed_fold_exists (M : ArithModel) (xs : List Float64Val) (t0 : SignedTree)
    (hv0 : t0.LeavesValid) (hf0 : t0.AllFin M)
    (hxs : ∀ x ∈ xs, x.IsFin)
    (hscan : ∀ p ∈ xs.scanl (fun acc x => M.add_rn acc x) (t0.eval M), p.IsFin) :
    ∃ t : SignedTree,
      t.LeavesValid ∧
      t.AllFin M ∧
      t.eval M = xs.foldl (fun acc x => M.add_rn acc x) (t0.eval M) ∧
      t.exactSum = t0.exactSum + (xs.map Float64Val.val).sum ∧
      t.absSum = t0.absSum + (xs.map (fun x => |x.val|)).sum ∧
      t.maxDepthCount = t0.maxDepthCount + xs.length := by
  induction xs generalizing t0 with
  | nil =>
    exact ⟨t0, hv0, hf0, rfl, by simp, by simp, by simp⟩
  | cons x rest ih =>
    have hx : x.IsFin := hxs x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, y.IsFin := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hscan_cons : (x :: rest).scanl (fun acc y => M.add_rn acc y) (t0.eval M) =
        t0.eval M :: rest.scanl (fun acc y => M.add_rn acc y) (M.add_rn (t0.eval M) x) :=
      List.scanl_cons ..
    have hscan_rest_raw : ∀ p ∈ rest.scanl (fun acc y => M.add_rn acc y) (M.add_rn (t0.eval M) x),
        p.IsFin := by
      intro p hp
      apply hscan p
      rw [hscan_cons]
      exact List.mem_cons_of_mem _ hp
    have hstep_fin : (M.add_rn (t0.eval M) x).IsFin :=
      hscan_rest_raw _ (mem_scanl_self ..)
    let leafX : SignedTree := SignedTree.leaf (if 0 ≤ x.val then 1 else -1) |x.val| x.abs 0
    let t1 : SignedTree := .add t0 leafX
    have hleafX_eval : leafX.eval M = x := signed_leaf_eval M x hx
    have ht1_eval : t1.eval M = M.add_rn (t0.eval M) x := by
      change M.add_rn (t0.eval M) (leafX.eval M) = M.add_rn (t0.eval M) x
      rw [hleafX_eval]
    have ht1_v : t1.LeavesValid := ⟨hv0, signed_leaf_valid x hx⟩
    have ht1_f : t1.AllFin M := ⟨hf0, abs_isFin hx, by rw [hleafX_eval]; exact hstep_fin⟩
    have hscan_rest : ∀ p ∈ rest.scanl (fun acc y => M.add_rn acc y) (t1.eval M), p.IsFin := by
      rwa [ht1_eval]
    rcases ih t1 ht1_v ht1_f hrest hscan_rest with ⟨t, hv, hf, heval, hex, habs, hdep⟩
    refine ⟨t, hv, hf, ?_, ?_, ?_, ?_⟩
    · simpa [List.foldl, ht1_eval] using heval
    · have hlex : leafX.exactSum = x.val := by
        simp only [leafX, SignedTree.exactSum]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
      simp only [List.map_cons, List.sum_cons, t1, SignedTree.exactSum, hlex] at hex ⊢
      linarith
    · simp only [List.map_cons, List.sum_cons, t1, leafX, SignedTree.absSum] at habs ⊢
      linarith
    · simp only [List.length_cons, t1, leafX, SignedTree.maxDepthCount, Nat.max_zero] at hdep ⊢
      omega

private lemma abs_sum_fold_bounds (M : ArithModel) (xs : List Float64Val) (acc : Float64Val)
    (T0 : ℝ) (k : ℕ)
    (hT0 : 0 ≤ T0) (hacc_f : acc.IsFin) (hacc_nn : 0 ≤ acc.val)
    (hlo : (1 - u) ^ k * T0 ≤ acc.val) (hhi : acc.val ≤ (1 + u) ^ k * T0)
    (hxs : ∀ x ∈ xs, x.IsFin)
    (hscan : ∀ p ∈ xs.scanl (fun a x => M.add_rn a x.abs) acc, p.IsFin) :
    let res := xs.foldl (fun a x => M.add_rn a x.abs) acc
    let T := T0 + (xs.map (fun x => |x.val|)).sum
    res.IsFin ∧ 0 ≤ res.val ∧
    (1 - u) ^ (k + xs.length) * T ≤ res.val ∧
    res.val ≤ (1 + u) ^ (k + xs.length) * T := by
  have hu_pos : 0 < u := by unfold u; positivity
  have hu_le1 : u ≤ 1 := by unfold u; norm_num
  induction xs generalizing acc T0 k with
  | nil =>
    simpa using ⟨hacc_f, hacc_nn, hlo, hhi⟩
  | cons x rest ih =>
    have hx : x.IsFin := hxs x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, y.IsFin := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hscan_cons : (x :: rest).scanl (fun a y => M.add_rn a y.abs) acc =
        acc :: rest.scanl (fun a y => M.add_rn a y.abs) (M.add_rn acc x.abs) :=
      List.scanl_cons ..
    have hscan_rest : ∀ p ∈ rest.scanl (fun a y => M.add_rn a y.abs) (M.add_rn acc x.abs), p.IsFin := by
      intro p hp
      apply hscan p
      rw [hscan_cons]
      exact List.mem_cons_of_mem _ hp
    have hstep_f : (M.add_rn acc x.abs).IsFin :=
      hscan_rest _ (mem_scanl_self ..)
    have hstep_val : (M.add_rn acc x.abs).val = M.rn (acc.val + |x.val|) := by
      rw [Rnd205Main.add_rn_val M hacc_f (abs_isFin hx) hstep_f, abs_val hx]
    have hsum_nn : 0 ≤ acc.val + |x.val| := add_nonneg hacc_nn (abs_nonneg _)
    have hstep_nn : 0 ≤ (M.add_rn acc x.abs).val := by
      rw [hstep_val]; exact Rnd205Main.rn_nonneg M hsum_nn
    have hacc_u : IsFloat64Unbounded acc.val := by
      cases acc with
      | finite v hv => exact hv.1
      | posInf | negInf | nan => simp [Float64Val.IsFin] at hacc_f
    have hxa_u : IsFloat64Unbounded |x.val| := by
      have hf := abs_isFin hx
      rw [← abs_val hx]
      cases h : x.abs with
      | finite v hv => exact hv.1
      | posInf | negInf | nan => simp [h, Float64Val.IsFin] at hf
    have herr := rn_add_rel_err M hacc_u hxa_u
    rw [abs_of_nonneg hsum_nn] at herr
    have hstep_lo : (1 - u) ^ (k + 1) * (T0 + |x.val|) ≤ (M.add_rn acc x.abs).val := by
      have h1 : (1 - u) * (acc.val + |x.val|) ≤ (M.add_rn acc x.abs).val := by
        rw [hstep_val]; linarith [(abs_le.mp herr).1]
      have h2 : (1 - u) ^ k * (T0 + |x.val|) ≤ acc.val + |x.val| := by
        have hp : (1 - u) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith [abs_nonneg x.val]
      have h3 : (1 - u) ^ (k + 1) * (T0 + |x.val|) = (1 - u) * ((1 - u) ^ k * (T0 + |x.val|)) := by
        ring
      rw [h3]
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) h1
    have hstep_hi : (M.add_rn acc x.abs).val ≤ (1 + u) ^ (k + 1) * (T0 + |x.val|) := by
      have h1 : (M.add_rn acc x.abs).val ≤ (1 + u) * (acc.val + |x.val|) := by
        rw [hstep_val]; linarith [(abs_le.mp herr).2]
      have h2 : acc.val + |x.val| ≤ (1 + u) ^ k * (T0 + |x.val|) := by
        have hp : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
        nlinarith [abs_nonneg x.val]
      have h3 : (1 + u) ^ (k + 1) * (T0 + |x.val|) = (1 + u) * ((1 + u) ^ k * (T0 + |x.val|)) := by
        ring
      rw [h3]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
    have hrec := ih (M.add_rn acc x.abs) (T0 + |x.val|) (k + 1)
      (add_nonneg hT0 (abs_nonneg _)) hstep_f hstep_nn hstep_lo hstep_hi hrest hscan_rest
    have hidx : k + 1 + rest.length = k + (x :: rest).length := by simp; omega
    have hT : T0 + |x.val| + (rest.map (fun y => |y.val|)).sum =
        T0 + ((x :: rest).map (fun y => |y.val|)).sum := by simp; ring
    simpa [List.foldl, hidx, hT] using hrec

private lemma c11_bounds (M : ArithModel) :
    (c11 M).IsFin ∧ 90071 * u ≤ (c11 M).val ∧ (c11 M).val ≤ 90072 * u := by
  have hx_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |((1 : ℝ) / 10 ^ 11)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 11)]
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    have h2 : (2 : ℝ) ^ (-40 : ℤ) ≤ (1 : ℝ) / 10 ^ 11 := by norm_num
    exact le_trans h1 h2
  have herr := Rnd205Main.rn_rel_err_of_ge M hx_ge
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 11)] at herr
  have hlo : 90071 * u ≤ M.rn (1 / 10 ^ 11) := by
    have h := (abs_le.mp herr).1
    unfold u at h ⊢
    norm_num at h ⊢
    linarith
  have hhi : M.rn (1 / 10 ^ 11) ≤ 90072 * u := by
    have h := (abs_le.mp herr).2
    unfold u at h ⊢
    norm_num at h ⊢
    linarith
  have hle : |M.rn (1 / 10 ^ 11)| ≤ omegaMax := by
    have hu_pos : 0 < u := by unfold u; positivity
    have hnn : 0 ≤ M.rn (1 / 10 ^ 11) := by linarith
    rw [abs_of_nonneg hnn]
    have h1 : 90072 * u ≤ 1 := by unfold u; norm_num
    have h2 : (1 : ℝ) ≤ omegaMax := by
      unfold omegaMax
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (1023 : ℤ) := by
            rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
            ring
        _ ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) :=
            sub_le_sub_left (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) _
    linarith
  have hc11_eq : c11 M = .finite (M.rn (1 / 10 ^ 11)) ⟨M.rn_mem _, hle⟩ := by
    change roundRNVal M.rn M.rn_mem (1 / 10 ^ 11) = _
    unfold roundRNVal
    rw [dif_pos hle]
  rw [hc11_eq]
  exact ⟨trivial, hlo, hhi⟩

private lemma isFloat64Unbounded_of_isFin {x : Float64Val} (hx : x.IsFin) :
    IsFloat64Unbounded x.val := by
  cases x with
  | finite v hv => exact hv.1
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

private lemma list_sum_le_of_forall2 (ts : List Float64Val) (taus : List ℝ)
    (h : List.Forall₂ (fun t τ => t.val ≤ τ + 90000 * u * |t.val|) ts taus) :
    (ts.map Float64Val.val).sum ≤ taus.sum + 90000 * u * (ts.map (fun t => |t.val|)).sum := by
  induction h with
  | nil => simp
  | cons hhd _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

end Rnd403Main

theorem rnd_403 : RND_403 := by
  intro M ts taus hlen_lo hlen_hi hfin hnouf
  rcases hfin with ⟨h_ts, h_s_scan, h_a_scan, h_mul_fin, h_sub_fin⟩
  cases ts with
  | nil => simp at hlen_lo
  | cons t0 rest =>
    have ht0 : t0.IsFin := h_ts t0 (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.IsFin := fun x hx => h_ts x (List.mem_cons_of_mem _ hx)
    have hrest_le : rest.length ≤ 6 := by simp at hlen_hi; omega
    set S : ℝ := ((t0 :: rest).map Float64Val.val).sum
    set T : ℝ := ((t0 :: rest).map (fun t => |t.val|)).sum
    have hT_nn : 0 ≤ T := List.sum_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact abs_nonneg _)

    have hs_fold_eq : (t0 :: rest).foldl (fun acc t => M.add_rn acc t) float64Zero =
        rest.foldl (fun acc t => M.add_rn acc t) t0 := by
      simp [List.foldl, Rnd403Main.add_rn_zero_left M t0 ht0]
    have ha_fold_eq : (t0 :: rest).foldl (fun acc t => M.add_rn acc t.abs) float64Zero =
        rest.foldl (fun acc t => M.add_rn acc t.abs) t0.abs := by
      simp [List.foldl, Rnd403Main.add_rn_zero_left M t0.abs (Rnd403Main.abs_isFin ht0)]
    set s : Float64Val := (t0 :: rest).foldl (fun acc t => M.add_rn acc t) float64Zero
    set a : Float64Val := (t0 :: rest).foldl (fun acc t => M.add_rn acc t.abs) float64Zero

    let leaf0 : SignedTree := SignedTree.leaf (if 0 ≤ t0.val then 1 else -1) |t0.val| t0.abs 0
    have hleaf0_eval : leaf0.eval M = t0 := Rnd403Main.signed_leaf_eval M t0 ht0
    have hscan_s_rest : ∀ p ∈ rest.scanl (fun acc x => M.add_rn acc x) (leaf0.eval M), p.IsFin := by
      intro p hp
      rw [hleaf0_eval] at hp
      apply h_s_scan p
      have hsc : (t0 :: rest).scanl (fun acc t => M.add_rn acc t) float64Zero =
          float64Zero :: rest.scanl (fun acc t => M.add_rn acc t) (M.add_rn float64Zero t0) :=
        List.scanl_cons ..
      rw [hsc, Rnd403Main.add_rn_zero_left M t0 ht0]
      exact List.mem_cons_of_mem _ hp
    rcases Rnd403Main.signed_fold_exists M rest leaf0
        (Rnd403Main.signed_leaf_valid t0 ht0) (Rnd403Main.abs_isFin ht0) hrest hscan_s_rest
        with ⟨tree, htv, htf, hteval, htex, htabs, htdep⟩
    have hs_eq_tree : s = tree.eval M := by
      rw [hteval, hleaf0_eval, ← hs_fold_eq]
    have hs_fin : s.IsFin := by
      rw [hs_eq_tree]
      exact Rnd403Main.eval_isFin M tree htf
    have htree_ex : tree.exactSum = S := by
      have hl0 : leaf0.exactSum = t0.val := by
        simp only [leaf0, SignedTree.exactSum]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
      simp only [S, List.map_cons, List.sum_cons, hl0] at htex ⊢
      exact htex
    have htree_abs : tree.absSum = T := by
      simp only [T, List.map_cons, List.sum_cons, leaf0, SignedTree.absSum] at htabs ⊢
      exact htabs
    have htree_dep : tree.maxDepthCount ≤ 6 := by
      simp only [leaf0, SignedTree.maxDepthCount, zero_add] at htdep
      omega
    have h6u : (6 : ℝ) * u ≤ 1 / 10 ^ 3 := by unfold u; norm_num
    have hs_err : |s.val - S| ≤ 7 * u * T := by
      have h402 := rnd_402 M 6 tree htv htf htree_dep h6u
      rw [← hs_eq_tree, htree_ex, htree_abs] at h402
      have hcoeff : (6 : ℝ) * (1 + 3 * (6 : ℝ) * u) * u ≤ 7 * u := by
        unfold u; norm_num
      exact le_trans h402 (mul_le_mul_of_nonneg_right hcoeff hT_nn)
    have hs_hi : s.val ≤ S + 7 * u * T := by linarith [(abs_le.mp hs_err).2]
    have habs_S : |S| ≤ T := by
      rw [← htree_ex, ← htree_abs]
      exact Rnd403Main.abs_exactSum_le_absSum tree htv
    have habs_s : |s.val| ≤ (1 + 7 * u) * T := by
      calc |s.val| = |(s.val - S) + S| := by ring_nf
        _ ≤ |s.val - S| + |S| := abs_add_le _ _
        _ ≤ 7 * u * T + T := add_le_add hs_err habs_S
        _ = (1 + 7 * u) * T := by ring

    have hscan_a_rest : ∀ p ∈ rest.scanl (fun acc x => M.add_rn acc x.abs) t0.abs, p.IsFin := by
      intro p hp
      apply h_a_scan p
      have hsc : (t0 :: rest).scanl (fun acc t => M.add_rn acc t.abs) float64Zero =
          float64Zero :: rest.scanl (fun acc t => M.add_rn acc t.abs) (M.add_rn float64Zero t0.abs) :=
        List.scanl_cons ..
      rw [hsc, Rnd403Main.add_rn_zero_left M t0.abs (Rnd403Main.abs_isFin ht0)]
      exact List.mem_cons_of_mem _ hp
    have ha_bds := Rnd403Main.abs_sum_fold_bounds M rest t0.abs |t0.val| 0
      (abs_nonneg _) (Rnd403Main.abs_isFin ht0)
      (by rw [Rnd403Main.abs_val ht0]; exact abs_nonneg _)
      (by rw [Rnd403Main.abs_val ht0]; simp)
      (by rw [Rnd403Main.abs_val ht0]; simp)
      hrest hscan_a_rest
    rw [zero_add] at ha_bds
    have ha_fin : a.IsFin := ha_fold_eq ▸ ha_bds.1
    have ha_nn : 0 ≤ a.val := ha_fold_eq ▸ ha_bds.2.1
    have hu_pos : 0 < u := by unfold u; positivity
    have ha_lo : (1 - u) ^ 6 * T ≤ a.val := by
      have h1 : (1 - u) ^ 6 ≤ (1 - u) ^ rest.length :=
        pow_le_pow_of_le_one (by unfold u; norm_num) (by unfold u; norm_num) hrest_le
      have h2 : (1 - u) ^ rest.length * T ≤ a.val := by
        rw [ha_fold_eq]; simpa [T] using ha_bds.2.2.1
      exact le_trans (mul_le_mul_of_nonneg_right h1 hT_nn) h2
    have ha_hi : a.val ≤ (1 + u) ^ 6 * T := by
      have h1 : (1 + u) ^ rest.length ≤ (1 + u) ^ 6 :=
        pow_le_pow_right₀ (by linarith) hrest_le
      have h2 : a.val ≤ (1 + u) ^ rest.length * T := by
        rw [ha_fold_eq]; simpa [T] using ha_bds.2.2.2
      exact le_trans h2 (mul_le_mul_of_nonneg_right h1 hT_nn)

    rcases Rnd403Main.c11_bounds M with ⟨hc11_fin, hc11_lo, hc11_hi⟩
    have hc11_pos : 0 < (c11 M).val := by
      have : (0 : ℝ) < 90071 * u := by positivity
      linarith

    set p : Float64Val := M.mul_rn (c11 M) a
    have hp_val : p.val = M.rn ((c11 M).val * a.val) :=
      Rnd205Main.mul_rn_val M hc11_fin ha_fin h_mul_fin
    have hp_err : |p.val - (c11 M).val * a.val| ≤ u * ((c11 M).val * a.val) := by
      rw [hp_val]
      rcases hnouf with hz | hge
      · rw [hz, Rnd205Main.rn_zero M]; simp
      · have hprod_nn : 0 ≤ (c11 M).val * a.val := mul_nonneg (le_of_lt hc11_pos) ha_nn
        rw [abs_of_nonneg hprod_nn] at hge
        have h := Rnd205Main.rn_rel_err_of_ge M (by rwa [abs_of_nonneg hprod_nn])
        rwa [abs_of_nonneg hprod_nn] at h
    have hp_lo : 90070 * u * T ≤ p.val := by
      have h1 : (1 - u) * ((c11 M).val * a.val) ≤ p.val := by linarith [(abs_le.mp hp_err).1]
      have h2 : 90071 * u * ((1 - u) ^ 6 * T) ≤ (c11 M).val * a.val :=
        mul_le_mul hc11_lo ha_lo (mul_nonneg (pow_nonneg (by unfold u; norm_num) _) hT_nn) (le_of_lt hc11_pos)
      have h3 : 90070 * u ≤ (1 - u) * (90071 * u * (1 - u) ^ 6) := by
        unfold u; norm_num
      calc 90070 * u * T ≤ (1 - u) * (90071 * u * (1 - u) ^ 6) * T :=
            mul_le_mul_of_nonneg_right h3 hT_nn
        _ = (1 - u) * (90071 * u * ((1 - u) ^ 6 * T)) := by ring
        _ ≤ (1 - u) * ((c11 M).val * a.val) :=
            mul_le_mul_of_nonneg_left h2 (by unfold u; norm_num)
        _ ≤ p.val := h1
    have hp_hi : p.val ≤ 90073 * u * T := by
      have h1 : p.val ≤ (1 + u) * ((c11 M).val * a.val) := by linarith [(abs_le.mp hp_err).2]
      have h2 : (c11 M).val * a.val ≤ 90072 * u * ((1 + u) ^ 6 * T) :=
        mul_le_mul hc11_hi ha_hi ha_nn (by positivity)
      have h3 : (1 + u) * (90072 * u * (1 + u) ^ 6) ≤ 90073 * u := by
        unfold u; norm_num
      calc p.val ≤ (1 + u) * ((c11 M).val * a.val) := h1
        _ ≤ (1 + u) * (90072 * u * ((1 + u) ^ 6 * T)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (1 + u) * (90072 * u * (1 + u) ^ 6) * T := by ring
        _ ≤ 90073 * u * T := mul_le_mul_of_nonneg_right h3 hT_nn
    have hp_nn : 0 ≤ p.val := le_trans (mul_nonneg (by positivity) hT_nn) hp_lo

    have hpart_a : (lowered M (t0 :: rest)).val ≤ S - 90050 * u * T := by
      have hlow_val : (lowered M (t0 :: rest)).val = M.rn (s.val - p.val) := by
        unfold lowered
        exact Rnd205Main.sub_rn_val M hs_fin h_mul_fin h_sub_fin
      have hs_u : IsFloat64Unbounded s.val := Rnd403Main.isFloat64Unbounded_of_isFin hs_fin
      have hp_u : IsFloat64Unbounded p.val := Rnd403Main.isFloat64Unbounded_of_isFin h_mul_fin
      have hsub_err := Rnd403Main.rn_sub_rel_err M hs_u hp_u
      have habs_diff : |s.val - p.val| ≤ 2 * T := by
        have h90073 : 90073 * u ≤ 1 / 1000 := by unfold u; norm_num
        have h7u : 7 * u ≤ 1 / 1000 := by unfold u; norm_num
        calc |s.val - p.val| ≤ |s.val| + |p.val| := abs_sub _ _
          _ = |s.val| + p.val := by rw [abs_of_nonneg hp_nn]
          _ ≤ (1 + 7 * u) * T + 90073 * u * T := add_le_add habs_s hp_hi
          _ ≤ 2 * T := by nlinarith
      rw [hlow_val]
      have h1 : M.rn (s.val - p.val) ≤ s.val - p.val + u * |s.val - p.val| := by
        linarith [(abs_le.mp hsub_err).2]
      have h2 : u * |s.val - p.val| ≤ 2 * u * T := by
        calc u * |s.val - p.val| ≤ u * (2 * T) := mul_le_mul_of_nonneg_left habs_diff (le_of_lt hu_pos)
          _ = 2 * u * T := by ring
      nlinarith
    refine ⟨hpart_a, ?_⟩
    intro hfa
    have hsum_le := Rnd403Main.list_sum_le_of_forall2 (t0 :: rest) taus hfa
    nlinarith

end NSOrbit
