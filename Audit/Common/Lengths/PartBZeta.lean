import Audit.Common.Lengths.PartBSets

/-!
# Part B: the rows `ζ`

The rows `c` of `centre_tests` and `tangent_tests` (`orbit/box.py:495-516`, `:530-537`): `zeta_rows`, which is
`Common.Lengths.ZetaStatement` without its (false) hypothesis `TorusStatement`. The rows `c` of `linear_tests` and
`kappa_tests` (`:847-869`): `Common.Lengths.LinearZetaStatement`, proved as stated. An entry is at most `14·10^43`; a row has fewer than `2·10^8` numbers; the error length of a sampled row
is the root of a sum of at most `10^8` numbers `err2`, each at most `9·10^4` times the square of the size.

The rows `c` do not depend on the values of the torus matrix.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box
open private cell_linear_err root_nni from Audit.Common.Lengths.Parts
open private abs_le_of_mem from Audit.Common.Lengths.Rows
open private sum_upper from Audit.orbit.box

open Common.Lengths.Order

namespace Common.Lengths.PartB

variable (M : ArithModel) (kl : Bool) (C : Cell)

/-! ### Rounded sums, from above -/

/-- `(1 + u)^n` for at most `10^9` terms. -/
lemma pow_u_le {n : ℕ} (h : n ≤ 10 ^ 9) : (1 + u) ^ n ≤ 1001 / 1000 := by
  have u0 := u_nonneg
  have nR : (n : ℝ) ≤ 10 ^ 9 := by exact_mod_cast h
  have nu : (n : ℝ) * u ≤ 2 / 10 ^ 7 :=
    le_trans (mul_le_mul_of_nonneg_right nR u0) (by unfold u; norm_num)
  have h1 : (1 + u) ^ n ≤ Real.exp (n * u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by rw [add_comm]; exact Real.add_one_le_exp u) n
  have nu0 : (0 : ℝ) ≤ n * u := mul_nonneg (Nat.cast_nonneg _) u0
  have y1 : |(n : ℝ) * u| ≤ 1 := by rw [abs_of_nonneg nu0]; exact nu.trans (by norm_num)
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le y1)).2
  rw [abs_of_nonneg nu0] at h2
  have h3 : (2 : ℝ) / 10 ^ 7 * 2 ≤ 1 / 1000 := by norm_num
  linarith

/-- `torch.sum` of at most `10^8` numbers, each nonnegative and at most `E` if finite. -/
lemma torch_sum_le {n : ℕ} (small : n ≤ 10 ^ 8) {x : Fin n → Float64Val} {r : Float64Val}
    (h : r ∈ Assume.torch.sum M x) (hx : ∀ i, NonNegOrInf (x i)) (f : r.IsFin) {E : ℝ}
    (hE : ∀ i, (x i).IsFin → (x i).val ≤ E) : r.val ≤ 1001 / 1000 * (n * E) := by
  have fin : ∀ i, (x i).IsFin := ((Assume.torch.sum_lower M h hx).2 f).1
  have h1 := sum_upper M h hx f
  have h2 : ∑ i, (x i).val ≤ n * E := by
    have h3 : ∑ i, (x i).val ≤ ∑ _i : Fin n, E := Finset.sum_le_sum fun i _ => hE i (fin i)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have u0 := u_nonneg
  exact h1.trans (mul_le_mul (pow_u_le (by omega)) h2 (Finset.sum_nonneg fun i _ => (hx i).2 (fin i)) (by norm_num))

/-! ### `test_field_analysis`: the words and the error from above -/

/-- The step of `test_field_analysis` for balls of size at most `B` and at most `40401` keys: the words of `Ẑ` are the
high words, and `e²` is at most `9·10^4 B²` if finite. -/
lemma analysis_upper {Kc P nk : ℕ} {size : Fin Kc → ℕ} (b : (k : Fin Kc) → Fin (size k) → ComplexBall)
    (T : Fin P → Fin nk → ComplexBall) {B : ℝ} (B1 : 1 ≤ B) (hb : ∀ k m, BoundC (b k m) B)
    (keys : (∑ k, size k) ≤ 40401) {amp : (k : Fin Kc) → Fin (size k) → ComplexF} {D : Fin P → Fin nk → ComplexF}
    {e : Float64Val} (result : (amp, D, e) ∈ test_field_analysis M b T) :
    (∀ k m, amp k m = ((b k m).hi, (b k m).ihi)) ∧ NonNegOrInf e ∧ (e.IsFin → e.val ≤ 9 * 10 ^ 4 * B ^ 2) := by
  rw [test_field_analysis_def] at result
  obtain ⟨low, hlow, result⟩ := Prog.mem_bind.1 result
  obtain ⟨S, hS, result⟩ := Prog.mem_bind.1 result
  obtain ⟨dist, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨largest, -, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, -, rfl⟩ := result
  refine ⟨fun _ _ => rfl, ?_⟩
  have B0 : 0 ≤ B := le_trans zero_le_one B1
  have u0 := u_nonneg
  set c : ℝ := 2 * B ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  have fold : NonNegOrInf S ∧ (S.IsFin →
      S.val ≤ (1 + u) ^ ((List.finRange Kc).map size).sum * (((List.finRange Kc).map size).sum * c)) := by
    refine Prog.foldlM_inv (fun l t => NonNegOrInf t ∧
      (t.IsFin → t.val ≤ (1 + u) ^ (l.map size).sum * ((l.map size).sum * c))) (List.finRange Kc) float64Zero S
      ?_ ?_ hS
    · intro l₁ k l₂ t t' _ inv ht'
      obtain ⟨s, hs, ht'⟩ := Prog.mem_bind.1 ht'
      rw [Prog.mem_pure] at ht'
      subst ht'
      have rows_nn : ∀ m, NonNegOrInf (M.add_rn (low k m) (b k m).rad) := fun m => by
        have h1 := abs_le_of_mem M (show low k m ∈ Assume.cuda.abs M ((b k m).lo, (b k m).ilo) from hlow k m)
        obtain ⟨-, -, -, -, f5, r0, -⟩ := hb k m
        exact nonNegOrInf_add_rn M h1.1 ⟨fun h => by rw [h] at f5; exact f5.elim, fun _ => r0⟩
      have s_nn := (row_square.contract M hs (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)) (keys.trans (by norm_num))) 0).1
      refine ⟨nonNegOrInf_add_rn M inv.1 s_nn, fun f => ?_⟩
      have parts := add_rn_isFin_args M f
      have ks : size k ≤ 2 * 10 ^ 8 :=
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) (keys.trans (by norm_num))
      have sb : (s 0).val ≤ (size k : ℝ) * c := by
        rcases Nat.eq_zero_or_pos (size k) with z | z
        · have h := sum_upper M (show s 0 ∈ Assume.torch.sum M _ by
            rw [row_square_def] at hs; exact hs 0) (fun m => absurd m.isLt (by omega)) parts.2
          rw [Finset.sum_eq_zero (fun i _ => absurd i.isLt (by omega)), mul_zero] at h
          exact h.trans (mul_nonneg (Nat.cast_nonneg _) c0)
        · have h := (row_square_le M hs ks 0 parts.2 (B := 105 / 100 * B) (by positivity) fun fin m => by
            have h1 := abs_le_of_mem M (show low k m ∈ Assume.cuda.abs M ((b k m).lo, (b k m).ilo) from hlow k m)
            obtain ⟨-, -, -, -, -, r0, size_b⟩ := hb k m
            unfold sizeC at size_b
            have a1 := abs_nonneg (b k m).hi.val
            have a2 := abs_nonneg (b k m).ihi.val
            have h2 := low_rad_le M (fin m) (L := |(b k m).lo.val| + |(b k m).ilo.val|) (R := (b k m).rad.val)
              (by positivity) r0 le_rfl h1.1 h1.2
            refine h2.trans ?_
            have t : (1 : ℝ) / 10 ^ 180 ≤ 1 / 10 ^ 3 := by norm_num
            linarith).2
          have k1 : (1 : ℝ) ≤ size k := by exact_mod_cast z
          have B2 : 1 ≤ B ^ 2 := one_le_pow₀ B1
          have t : (1 : ℝ) / 10 ^ 190 ≤ 1 / 10 ^ 3 := by norm_num
          have kB : B ^ 2 ≤ (size k : ℝ) * B ^ 2 := le_mul_of_one_le_left (sq_nonneg B) k1
          have e : 101 / 100 * ((size k : ℝ) * (105 / 100 * B) ^ 2)
              = 4454100 / 4000000 * ((size k : ℝ) * B ^ 2) := by ring
          rw [e] at h
          rw [hc]
          nlinarith [h]
      have tb := inv.2 parts.1
      have val : (M.add_rn t (s 0)).val = M.rn (t.val + (s 0).val) := add_rn_val M f
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      set n := (l₁.map size).sum with hn
      rcases Nat.eq_zero_or_pos (size k) with z | z
      · have s0 : (s 0).val = 0 := by
          refine le_antisymm ?_ (s_nn.2 parts.2)
          rw [z] at sb; simpa using sb
        rw [val, s0, add_zero, rn_of_unbounded M (isFloat64Unbounded_val parts.1), z, add_zero]
        exact tb
      · have st : (M.add_rn t (s 0)).val ≤ (1 + u) * (t.val + (s 0).val) := by
          rw [val]
          exact rn_add_le M (isFloat64Unbounded_val parts.1) (isFloat64Unbounded_val parts.2)
            (add_nonneg (inv.1.2 parts.1) (s_nn.2 parts.2))
        have one : (1 : ℝ) ≤ 1 + u := by linarith
        have g1 : (s 0).val ≤ (1 + u) ^ n * ((size k : ℝ) * c) :=
          sb.trans (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) c0) (one_le_pow₀ one))
        have sum : t.val + (s 0).val ≤ (1 + u) ^ n * (((n + size k : ℕ) : ℝ) * c) := by
          rw [Nat.cast_add, add_mul, mul_add]
          exact add_le_add tb g1
        refine st.trans ((mul_le_mul_of_nonneg_left sum (by linarith)).trans ?_)
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega))
          (mul_nonneg (Nat.cast_nonneg _) c0)
    · refine ⟨nonNegOrInf_zero, fun _ => ?_⟩
      simp [float64Zero, Float64Val.val]
  have total : ((List.finRange Kc).map size).sum = ∑ k, size k := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [total] at fold
  set z : Float64Val := zero_or_nan (largest.lt (lit M (2 ^ (-52 : ℤ)))) with hz
  have z_nn : NonNegOrInf z := by
    rw [hz]; unfold zero_or_nan; split_ifs
    · exact nonNegOrInf_zero
    · exact ⟨by simp, fun h => h.elim⟩
  refine ⟨nonNegOrInf_add_rn M fold.1 z_nn, fun ef => ?_⟩
  change (M.add_rn S z).IsFin at ef
  have hf := add_rn_isFin_args M ef
  have z0 : z = float64Zero := by
    by_cases h : largest.lt (lit M (2 ^ (-52 : ℤ)))
    · rw [hz]; unfold zero_or_nan; rw [if_pos h]
    · have : z = Float64Val.nan := by rw [hz]; unfold zero_or_nan; rw [if_neg h]
      rw [this] at hf
      exact hf.2.elim
  have eS : (M.add_rn S z).val = S.val := by
    rw [add_rn_val M ef, z0]
    have : S.val + float64Zero.val = S.val := by simp [float64Zero, Float64Val.val]
    rw [this]
    exact rn_of_unbounded M (isFloat64Unbounded_val hf.1)
  rw [eS]
  refine (fold.2 hf.1).trans ?_
  have nR : ((∑ k, size k : ℕ) : ℝ) ≤ 40401 := by exact_mod_cast keys
  have h := mul_le_mul (pow_u_le (keys.trans (by norm_num))) (mul_le_mul_of_nonneg_right nR c0)
    (mul_nonneg (Nat.cast_nonneg _) c0) (by norm_num : (0 : ℝ) ≤ 1001 / 1000)
  refine h.trans ?_
  have B2 := sq_nonneg B
  rw [hc]
  nlinarith

/-! ### The rows of the two sampled tables -/

/-- The rows `ζ` and the numbers `err2`: an entry is at most `14·10^43`, `err2` at most `2·10^93` if finite. -/
lemma zrows_bounds (weight : WeightStatement) (T : TorusRun) {m J : ℕ}
    {D : Fin (T.N1 * T.N2) → Fin (T.K * 2) → Float64Val}
    {c : Fin J → Fin (3 * m * (T.K * 2)) → Float64Val} {err2 : Fin J → Fin (3 * m) → Float64Val}
    (Z : ZRows M kl C T D c err2) :
    (∀ z l, |(c z l).val| ≤ 14 * 10 ^ 43) ∧
      ∀ z p, NonNegOrInf (err2 z p) ∧ ((err2 z p).IsFin → (err2 z p).val ≤ 2 * 10 ^ 93) := by
  obtain ⟨data, E, -, -, rows⟩ := Z
  have size := z_size M kl C weight
  have B1 : (1 : ℝ) ≤ 14 * 10 ^ 43 := by norm_num
  have fin : (9 : ℝ) * 10 ^ 4 * (14 * 10 ^ 43) ^ 2 ≤ 2 * 10 ^ 93 := by norm_num
  constructor
  · intro z l
    obtain ⟨⟨p, t⟩, rfl⟩ := finProdFinEquiv.surjective l
    obtain ⟨⟨i, ν⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, w⟩, rfl⟩ := finProdFinEquiv.surjective t
    change |(c z (flat i ν (finProdFinEquiv (j, w)))).val| ≤ _
    rcases rows z i ν with ⟨zero, -⟩ | ⟨Kc, sz, cols, b, mem, out, D', e, run, words, -⟩
    · rw [zero]
      simp [float64Zero, Float64Val.val]
    have hb : ∀ k j, BoundC (b k j) (14 * 10 ^ 43) := fun k j => size _ (mem k j)
    have keys : (∑ k, sz k) ≤ 40401 := by
      have h := Fintype.card_congr cols
      rw [Fintype.card_sigma] at h
      simp only [Fintype.card_fin] at h
      rw [h]; exact data.keys
    have amp := (analysis_upper M b E B1 hb keys run).1
    obtain ⟨⟨k, j'⟩, rfl⟩ := cols.surjective j
    obtain ⟨-, -, -, -, -, r0, hs⟩ := hb k j'
    unfold sizeC at hs
    have a1 := abs_nonneg (b k j').hi.val
    have a2 := abs_nonneg (b k j').ihi.val
    have a3 := abs_nonneg (b k j').lo.val
    have a4 := abs_nonneg (b k j').ilo.val
    fin_cases w
    · change |(c z (flat i ν (finProdFinEquiv (cols ⟨k, j'⟩, 0)))).val| ≤ _
      rw [(words k j').1, amp k j']
      change |(b k j').hi.val| ≤ _
      linarith
    · change |(c z (flat i ν (finProdFinEquiv (cols ⟨k, j'⟩, 1)))).val| ≤ _
      rw [(words k j').2, amp k j']
      change |(b k j').ihi.val| ≤ _
      linarith
  · intro z p
    obtain ⟨⟨i, ν⟩, rfl⟩ := finProdFinEquiv.surjective p
    rcases rows z i ν with ⟨-, out, D', run⟩ | ⟨Kc, sz, cols, b, mem, out, D', e, run, -, he⟩
    · have h := (analysis_upper M (Kc := 0) (size := fun _ => 0) (fun k => k.elim0) E B1 (fun k => k.elim0)
        (by simp) run).2
      exact ⟨h.1, fun f => (h.2 f).trans fin⟩
    · have hb : ∀ k j, BoundC (b k j) (14 * 10 ^ 43) := fun k j => size _ (mem k j)
      have keys : (∑ k, sz k) ≤ 40401 := by
        have h := Fintype.card_congr cols
        rw [Fintype.card_sigma] at h
        simp only [Fintype.card_fin] at h
        rw [h]; exact data.keys
      have h := (analysis_upper M b E B1 hb keys run).2
      rw [he]
      exact ⟨h.1, fun f => (h.2 f).trans fin⟩

/-- **The rows `c` of the tables `centre_tests` and `tangent_tests`.** No hypothesis on the torus. -/
theorem zeta_rows (weight : WeightStatement) (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (kl : Bool) (C : Cell)
    (X : Call) (h : FCall M M0 lastError kl C X) :
    (∀ j, NonNegOrInf (X.err_c j)) ∧
      ∀ i j, (X.err_a i).IsFin → (X.err_c j).IsFin →
        l2 (fun l => (X.c j l).val) ≤ 10 ^ 56 ∧ (X.err_c j).val ≤ 10 ^ 56 := by
  obtain ⟨R, J, m, T, a, ea, c, ec, D, err2, z2, rfl, K0, short, -, -, -, Z, pair⟩ := h
  have bounds := zrows_bounds M kl C weight T Z
  rw [pair_with_tests_def] at pair
  obtain ⟨zerr, hz, pair⟩ := Prog.mem_bind.1 pair
  obtain ⟨aerr, -, pair⟩ := Prog.mem_bind.1 pair
  rw [Prog.mem_pure] at pair
  simp only [Prod.mk.injEq] at pair
  have ee := pair.2
  have one : ∀ j, ∃ s, s ∈ Assume.torch.sum M (z2 j) ∧ ec j = M.sqrt_rn s := fun j => by
    obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 (hz j)
    exact ⟨s, hs, by rw [ee]; exact Prog.mem_pure.1 e⟩
  have pieces : 3 * m ≤ 10 ^ 8 := by
    have h1 : 3 * m * 2 ≤ 3 * m * (T.K * 2) := Nat.mul_le_mul le_rfl (by omega)
    omega
  refine ⟨fun j => ?_, fun _ j _ f => ?_⟩
  · obtain ⟨s, -, e⟩ := one j
    change NonNegOrInf (ec j)
    rw [e]; exact root_nni M s
  change (ec j).IsFin at f
  change l2 (fun l => (c j l).val) ≤ 10 ^ 56 ∧ (ec j).val ≤ 10 ^ 56
  refine ⟨?_, ?_⟩
  · refine (length_le short.le _ (A := 14 * 10 ^ 43) (by norm_num) fun l => bounds.1 j l).trans (by norm_num)
  obtain ⟨s, hs, e⟩ := one j
  rw [e] at f ⊢
  have sq : s.IsFin → s.val ≤ (10 ^ 51) ^ 2 := fun sf => by
    have h := torch_sum_le M pieces hs (fun p => (bounds.2 j p).1) sf (E := 2 * 10 ^ 93)
      (fun p => (bounds.2 j p).2)
    have pR : ((3 * m : ℕ) : ℝ) ≤ 10 ^ 8 := by exact_mod_cast pieces
    have h2 := mul_le_mul_of_nonneg_right pR (show (0 : ℝ) ≤ 2 * 10 ^ 93 by norm_num)
    have h3 : (1001 : ℝ) / 1000 * (10 ^ 8 * (2 * 10 ^ 93)) ≤ (10 ^ 51) ^ 2 := by norm_num
    linarith
  exact (sqrt_rn_le M f (by positivity) sq).trans (by norm_num)

/-- **Part B, second statement** (`ZetaStatement`). Its hypothesis `TorusStatement` is false (`PartCFalse.lean`);
`zeta_rows` is the same without it. -/
theorem zeta_statement : ZetaStatement := fun _ => zeta_rows

/-- **Part B, fourth statement** (`LinearZetaStatement`). -/
theorem linear_zeta_statement : LinearZetaStatement := by
  rintro weight M kl C A X ⟨R, J, N, a, ea, c, ec, rfl, small, -, hc⟩
  refine ⟨fun j => ?_, fun j f => ?_⟩
  · obtain ⟨b, -, z, run, -⟩ := hc j
    exact cell_linear_err M run
  obtain ⟨b, mem, z, run, e⟩ := hc j
  have hb : ∀ p, BoundC (b p) (14 * 10 ^ 43) := fun p => z_size M kl C weight (b p) (mem p)
  have h1 := cell_linear_real_row M small b (by norm_num) hb run
  have h2 := (cell_linear_lengths M (by omega) b (by norm_num) hb run).2.2 f
  dsimp only
  rw [e]
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩

end Common.Lengths.PartB
