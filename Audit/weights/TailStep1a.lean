import Audit.weights.TailStep1aTerms

/-!
# `weights/tail.py`: `tail_enclosures`, the contract of the page

Page: `tail.md`, `tail_enclosures`. The sizes of step 1a, then the six conclusions on the rows under `PageData`, then
`tail_enclosures.contract`: all conclusions of the page that `Conclusions` lists, without the assumption that the six
doubles are finite.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common

namespace weights.tail

open NSOrbit.OutsideFactsV2 (leafPairs)
open private zeroE c3E f5E innerE AE BE TAE TBE AAE TAAE b1E scaledF sEps Pq Gq g_x nn_add fadd fsub fmul fdiv
  factor_float factor_nonneg row0_bound class_bounds row_of zero_val rowE_fin c_fin c_bound omega_bound sq_facts
  flag_nonneg gradF
  from Audit.weights.tail

namespace Step1a

variable {n : ℕ}

/-! ### Upper bounds of the graded sums -/

lemma tree_up (M : ArithModel) : ∀ t : DotTree,
    (∀ p ∈ leafPairs t, Factor p.1 ∧ (p.2.IsFin ∧ 0 ≤ p.2.val)) → (t.evalRN M).IsFin →
    1 ≤ (leafPairs t).length ∧ 0 ≤ (t.evalRN M).val ∧
    (t.evalRN M).val ≤ (1 + u) ^ (leafPairs t).length * ((leafPairs t).map fun p => p.1.val * p.2.val).sum := by
  have u0 := u_nonneg
  have one_le : (1 : ℝ) ≤ 1 + u := by linarith
  intro t
  induction t with
  | prod a b =>
    intro h hf
    have h' := h (a, b) (List.mem_singleton_self _)
    have ff := factor_float h'.1 h'.2.1
    change (M.mul_rn a b).IsFin at hf
    have v : (M.mul_rn a b).val = a.val * b.val := by
      rw [mul_rn_val M hf, rn_of_unbounded M ff.1]
    have nn : 0 ≤ a.val * b.val := mul_nonneg ff.2 h'.2.2
    refine ⟨by simp [leafPairs], ?_, ?_⟩
    · change 0 ≤ (M.mul_rn a b).val
      rw [v]; exact nn
    · change (M.mul_rn a b).val ≤ _
      rw [v]
      simp only [leafPairs, List.length_singleton, pow_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact le_mul_of_one_le_left nn one_le
  | add t s iht ihs =>
    intro h hf
    change (M.add_rn (t.evalRN M) (s.evalRN M)).IsFin at hf
    have hab := add_rn_isFin_args M hf
    obtain ⟨l1, n1, b1⟩ := iht (fun p hp => h p (List.mem_append_left _ hp)) hab.1
    obtain ⟨l2, n2, b2⟩ := ihs (fun p hp => h p (List.mem_append_right _ hp)) hab.2
    have e : leafPairs (.add t s) = leafPairs t ++ leafPairs s := rfl
    rw [e, List.map_append, List.sum_append, List.length_append]
    have vadd : (DotTree.evalRN M (.add t s)) = M.add_rn (t.evalRN M) (s.evalRN M) := rfl
    rw [vadd]
    set L1 := (leafPairs t).length
    set L2 := (leafPairs s).length
    set s1 := ((leafPairs t).map fun p => p.1.val * p.2.val).sum
    set s2 := ((leafPairs s).map fun p => p.1.val * p.2.val).sum
    have pos : ∀ (w : DotTree), (∀ p ∈ leafPairs w, Factor p.1 ∧ (p.2.IsFin ∧ 0 ≤ p.2.val)) →
        0 ≤ ((leafPairs w).map fun p => p.1.val * p.2.val).sum := by
      intro w hw
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (factor_float (hw p hp).1 (hw p hp).2.1).2 (hw p hp).2.2
    have s10 : 0 ≤ s1 := pos t fun p hp => h p (List.mem_append_left _ hp)
    have s20 : 0 ≤ s2 := pos s fun p hp => h p (List.mem_append_right _ hp)
    have nn : 0 ≤ (M.add_rn (t.evalRN M) (s.evalRN M)).val := by
      rw [add_rn_val M hf]; exact rn_nonneg M (add_nonneg n1 n2)
    have err := add_rn_rel_err M hf
    rw [abs_of_nonneg (add_nonneg n1 n2)] at err
    have up := (abs_le.1 err).2
    refine ⟨by omega, nn, ?_⟩
    have g1 : (t.evalRN M).val ≤ (1 + u) ^ (L1 + L2 - 1) * s1 :=
      b1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le (by omega)) s10)
    have g2 : (s.evalRN M).val ≤ (1 + u) ^ (L1 + L2 - 1) * s2 :=
      b2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le (by omega)) s20)
    have hs : L1 + L2 = (L1 + L2 - 1) + 1 := by omega
    calc (M.add_rn (t.evalRN M) (s.evalRN M)).val ≤ (1 + u) * ((t.evalRN M).val + (s.evalRN M).val) := by
          linarith
      _ ≤ (1 + u) * ((1 + u) ^ (L1 + L2 - 1) * s1 + (1 + u) ^ (L1 + L2 - 1) * s2) :=
          mul_le_mul_of_nonneg_left (add_le_add g1 g2) (by linarith)
      _ = (1 + u) ^ ((L1 + L2 - 1) + 1) * (s1 + s2) := by rw [pow_succ]; ring
      _ = (1 + u) ^ (L1 + L2) * (s1 + s2) := by rw [← hs]
  | fma a b t ih =>
    intro h hf
    change (M.fma_rn a b (t.evalRN M)).IsFin at hf
    have h' := h (a, b) (List.mem_cons_self ..)
    have ff := factor_float h'.1 h'.2.1
    have hab := fma_rn_isFin_args M hf
    obtain ⟨l1, n1, b1⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hab.2.2
    have nn : 0 ≤ a.val * b.val := mul_nonneg ff.2 h'.2.2
    have fv : (M.fma_rn a b (t.evalRN M)).val = M.rn (a.val * b.val + (t.evalRN M).val) := fma_rn_val M hf
    have tu : IsFloat64Unbounded (t.evalRN M).val := isFloat64Unbounded_val hab.2.2
    have err := rn_add_err M ff.1 tu
    rw [abs_of_nonneg (add_nonneg nn n1), ← fv] at err
    have up := (abs_le.1 err).2
    have e : leafPairs (.fma a b t) = (a, b) :: leafPairs t := rfl
    rw [e, List.map_cons, List.sum_cons, List.length_cons]
    have vf : (DotTree.evalRN M (.fma a b t)) = M.fma_rn a b (t.evalRN M) := rfl
    rw [vf]
    set L1 := (leafPairs t).length
    set s1 := ((leafPairs t).map fun p => p.1.val * p.2.val).sum
    refine ⟨by omega, by rw [fv]; exact rn_nonneg M (add_nonneg nn n1), ?_⟩
    have g1 : a.val * b.val + (t.evalRN M).val ≤ (1 + u) ^ L1 * (a.val * b.val + s1) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left nn (one_le_pow₀ one_le)) b1
    calc (M.fma_rn a b (t.evalRN M)).val ≤ (1 + u) * (a.val * b.val + (t.evalRN M).val) := by linarith
      _ ≤ (1 + u) * ((1 + u) ^ L1 * (a.val * b.val + s1)) := mul_le_mul_of_nonneg_left g1 (by linarith)
      _ = (1 + u) ^ (L1 + 1) * (a.val * b.val + s1) := by rw [pow_succ]; ring

/-- A finite graded sum is at most 4 times the exact one. -/
lemma graded_up (M : ArithModel) (hn : n ≤ 1200) {k x : Fin n → Float64Val} (hk : ∀ i, Factor (k i))
    (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) {v : Float64Val} (hv : v ∈ graded M k x) (vf : v.IsFin) :
    v.val ≤ 4 * ∑ i, (k i).val * (x i).val := by
  obtain ⟨r, hr, hv⟩ := Prog.mem_bind.1 hv
  rw [Prog.mem_pure] at hv
  obtain ⟨t, perm, rt⟩ := hr
  subst hv
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have fr := (mul_rn_isFin_args M vf).1
  have ft : (t.evalRN M).IsFin := rt ▸ fr
  have pairs : ∀ p ∈ leafPairs t, Factor p.1 ∧ (p.2.IsFin ∧ 0 ≤ p.2.val) := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hp)
    exact ⟨hk i, hx i⟩
  obtain ⟨-, r0, up⟩ := tree_up M t pairs ft
  have hlen : (leafPairs t).length = n := by rw [perm.length_eq, List.length_ofFn]
  have hsum : ((leafPairs t).map fun p => p.1.val * p.2.val).sum = ∑ i, (k i).val * (x i).val := by
    rw [(perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  rw [hlen, hsum] at up
  rw [← rt] at r0 up
  have S0 : 0 ≤ ∑ i, (k i).val * (x i).val :=
    Finset.sum_nonneg fun i _ => mul_nonneg (factor_float (hk i) (hx i).1).2 (hx i).2
  have p2 : (1 + u) ^ n ≤ 2 := by
    have h1 : (1 + u) ^ n * (1 - u) ^ n ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (mul_nonneg (by linarith) one_sub_u_nonneg) ?_
      nlinarith [mul_nonneg hu0 hu0]
    have h2 : (1 : ℝ) / 2 ≤ (1 - u) ^ n := by
      have b := q_bernoulli n
      have : (n : ℝ) ≤ 1200 := by exact_mod_cast hn
      have := mul_le_mul_of_nonneg_right this hu0
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (show (0 : ℝ) ≤ 1 + u by linarith) n)
    linarith
  have r2 : r.val ≤ 2 * ∑ i, (k i).val * (x i).val := up.trans (mul_le_mul_of_nonneg_right p2 S0)
  obtain ⟨-, -, mhi⟩ := margin_facts M
  have m2 : (margin M).val ≤ 2 := by linarith
  have two : Factor float64Two := ⟨trivial, Or.inr (Or.inr val_float64Two)⟩
  have f2 : IsFloat64Unbounded (2 * r.val) := by
    have := (factor_float two fr).1
    rwa [val_float64Two] at this
  have le : r.val * (margin M).val ≤ 2 * r.val := by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left m2 r0
  have h := rn_le_of_le M f2 le
  rw [← mul_rn_val M vf] at h
  linarith

/-- A graded sum of entries `≤ 2^128` is at most `2^142`. -/
lemma graded_size (M : ArithModel) (hn : n ≤ 1200) {k x : Fin n → Float64Val} (hk : ∀ i, Factor (k i))
    (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) (hb : ∀ i, (x i).val ≤ 2 ^ 128) {v : Float64Val}
    (hv : v ∈ graded M k x) : v.val ≤ 2 ^ 142 := by
  by_cases vf : v.IsFin
  swap
  · have z : v.val = 0 := by
      cases v with
      | finite a ha => exact absurd trivial vf
      | posInf => rfl
      | negInf => rfl
      | nan => rfl
    rw [z]; positivity
  refine (graded_up M hn hk hx hv vf).trans ?_
  have each : ∀ i : Fin n, (k i).val * (x i).val ≤ 2 * 2 ^ 128 := by
    intro i
    have k2 : (k i).val ≤ 2 := by
      rcases (hk i).2 with c | c | c <;> rw [c] <;> norm_num
    exact mul_le_mul k2 (hb i) (hx i).2 (by norm_num)
  have s : ∑ i, (k i).val * (x i).val ≤ (n : ℝ) * (2 * 2 ^ 128) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have n12 : (n : ℝ) ≤ 1200 := by exact_mod_cast hn
  have s' := s.trans (mul_le_mul_of_nonneg_right n12 (by positivity))
  refine (mul_le_mul_of_nonneg_left s' (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  have e : (2 : ℝ) ^ 142 = 2 ^ 13 * 2 ^ 129 := by rw [← pow_add]
  have e' : (2 : ℝ) * 2 ^ 128 = 2 ^ 129 := by rw [← pow_succ']
  rw [e, e', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### Small facts on sizes -/

lemma omega_le : omegaMax ≤ (2 : ℝ) ^ 1024 := by
  have e : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1024 : ℕ) := zpow_natCast 2 1024
  have p : (0 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_nonneg (by norm_num) _
  unfold omegaMax
  exact (sub_le_self _ p).trans_eq e

/-- A finite expression that stands for `X` within at most 100 roundings has `X ≤ 2^1025`. -/
lemma gd_size (M : ArithModel) {k : ℕ} {X : ℝ} {e : FE} (g : Gd M k X e) (kp : e.Kept M) (f : (e.ev M).IsFin)
    (hk : k ≤ 100) : X ≤ (2 : ℝ) ^ 1025 := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have w := (g.2 kp f).ge g.1
  have top : (e.ev M).val ≤ (2 : ℝ) ^ 1024 :=
    ((le_abs_self _).trans (abs_val_le_omegaMax f)).trans omega_le
  have half : (1 : ℝ) / 2 ≤ 1 - k * u := by
    have : (k : ℝ) ≤ 100 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this hu0
    linarith
  have h := (mul_le_mul_of_nonneg_right half g.1).trans (w.trans top)
  rw [pow_succ]
  linarith

lemma sq_size {x : ℝ} (h : x * x ≤ (2 : ℝ) ^ 1025) : x ≤ (2 : ℝ) ^ 513 := by
  by_contra c
  rw [not_le] at c
  have p : (0 : ℝ) < (2 : ℝ) ^ 513 := pow_pos two_pos _
  have m := mul_lt_mul'' c c p.le p.le
  rw [← pow_add] at m
  have l : (2 : ℝ) ^ 1025 < (2 : ℝ) ^ (513 + 513) := pow_lt_pow_right₀ one_lt_two (by norm_num)
  exact lt_irrefl _ (lt_of_lt_of_le (l.trans m) h)

/-- A constant whose double is `+∞` is above `2^1022`. -/
lemma lost_big (M : ArithModel) {t : Float64Val} (t0 : t.IsFin ∧ 0 < t.val)
    (h : ¬(M.mul_rn float64Two t).IsFin) : (2 : ℝ) ^ 1022 < t.val := by
  by_contra c
  rw [not_lt] at c
  apply h
  have two : float64Two.IsFin := trivial
  rw [mul_rn_finite M two t0.1, roundRNVal_isFin_iff, val_float64Two]
  have b : |2 * t.val| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    have e : (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1023 : ℕ) := zpow_natCast 2 1023
    rw [e, pow_succ, abs_of_pos (mul_pos two_pos t0.2)]
    linarith
  exact (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) b).trans
    (two_zpow_le_omegaMax (by norm_num))

lemma quot_small {num t : ℝ} (h1 : num ≤ (2 : ℝ) ^ 700) (ht : (2 : ℝ) ^ 1022 < t) :
    num / (2 * t) ≤ 1 / 10 ^ 30 := by
  have p : (0 : ℝ) < (2 : ℝ) ^ 1022 := pow_pos two_pos _
  have tp : 0 < t := p.trans ht
  rw [div_le_iff₀ (mul_pos two_pos tp)]
  have a : (2 : ℝ) ^ 700 ≤ 1 / 10 ^ 30 * (2 * (2 : ℝ) ^ 1022) := by
    have e : (2 : ℝ) ^ 1022 = 2 ^ 700 * 2 ^ 322 := by rw [← pow_add]
    have b : (1 : ℝ) ≤ 1 / 10 ^ 30 * (2 * 2 ^ 322) := by
      have h1 : (10 : ℝ) ^ 30 ≤ 2 ^ 101 := by norm_num
      have h2 : (2 : ℝ) ^ 101 ≤ 2 ^ 323 := pow_le_pow_right₀ one_le_two (by norm_num)
      rw [← pow_succ', one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 30), one_mul]
      exact h1.trans h2
    have c := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 2 ^ 700 by positivity)
    rw [mul_one] at c
    refine c.trans (le_of_eq ?_)
    rw [e]; ring
  refine h1.trans (a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  linarith

/-! ### The entry of the class `L+1` -/

/-- The cell of the class `L+1` of the same mesh cell and side. -/
def top (C : Cell n) (fw bw : Fin n → Float64Val) (N' : Float64Val) : Cell n :=
  { C with fwd := fw, bwd := bw, member := true, N := N' }

/-- What the run of a cell gives. -/
lemma run_of (M : ArithModel) (C : Cell n) (o : Out) (ho : o ∈ tail_enclosures M C) :
    ∃ h : Held, Run M C h ∧ Quiet M C h ∧
      ((row0 M h).IsFin ∧ (row1 M h).IsFin ∧ (row2 M h).IsFin ∧ (row3 M h).IsFin) ∧
      (((quotE M (AE M h) (TAE M h) (zeroE h) float64One).ev M).le float64One ∧
        ((quotE M (AAE h) (TAAE h) (zeroE h) float64One).ev M).le float64One ∧
        ((quotE M (BE M h) (TBE M h) (zeroE h) h.L0sq).ev M).le float64One) ∧
      (float64Zero.lt (cTest M C) ∧
        (cTest M C).le (M.mul_rn C.cw (M.add_rn float64One (lit M (1 / 10 ^ 15))))) ∧
      ((weights.functions.real_lower M C.thp).IsFin ∧ (weights.functions.real_upper M C.thp).IsFin ∧
        ((thd2E M C h.L0sq).ev M).IsFin ∧ (weights.functions.real_lower M C.vpp).IsFin ∧
        (weights.functions.real_upper M C.vpp).IsFin ∧ C.vpN.IsFin) ∧
      o = { c := cTest M C, a_up := aUp M C, Omega1 := omega1 M C, L0sq := h.L0sq, row0 := row0 M h,
            row1 := row1 M h, row2 := row2 M h, row3 := row3 M h,
            th_lo := weights.functions.real_lower M C.thp, th_up := weights.functions.real_upper M C.thp,
            th_d2 := (thd2E M C h.L0sq).ev M, vp_lo := weights.functions.real_lower M C.vpp,
            vp_up := weights.functions.real_upper M C.vpp, vp_d2 := C.vpN } := by
  unfold tail_enclosures at ho
  obtain ⟨L0sq, hsq, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨cubeP, hcP, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨cubeB, hcB, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨Wf, h1, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gWf, h2, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨oWf, h3, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gGf, h4, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨Wb, h5, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gWb, h6, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨oWb, h7, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gGb, h8, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gAll, h9, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, hc, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, Q, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, hfin, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, htest, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, hcl, ho⟩ := Prog.mem_bind.1 ho
  rw [Prog.mem_pure] at ho
  rw [Prog.mem_require] at hc Q hfin htest hcl
  exact ⟨heldOf M C L0sq cubeP cubeB Wf gWf oWf gGf Wb gWb oWb gGb gAll,
    ⟨rfl, hsq, hcP, hcB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, Q, hfin, htest, hc, hcl, ho⟩

/-- What the passing entry of the class `L+1` says about the sizes of the held numbers of `C`. -/
structure Sizes (M : ArithModel) (C : Cell n) (h : Held) (bw : Fin n → Float64Val) : Prop where
  E : sE C h ≤ (2 : ℝ) ^ 513
  mu : h.mu_up.val ≤ (2 : ℝ) ^ 513
  om : sE C h * ax C C.omega_sup.val * C.t0.val ≤ (2 : ℝ) ^ 1026
  gg : ∃ gGbT : Float64Val, gGbT ∈ graded M bw C.XG ∧ (C.t_lo.val ≠ 0 → gGbT.IsFin) ∧
    sE C h * Gq C gGbT.val * (flag bw).val * C.t2.val ≤ (2 : ℝ) ^ 1026

lemma sizes (M : ArithModel) {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h) (p : Point n)
    (P : AtPoint C p) {fw bw : Fin n → Float64Val} {N' : Float64Val} (DT : PageData M (top C fw bw N'))
    {oT : Out} (hoT : oT ∈ tail_enclosures M (top C fw bw N')) : Sizes M C h bw := by
  obtain ⟨hT, RT, QT, ⟨-, f1, -, f3⟩, -, -, -, -⟩ := run_of M _ oT hoT
  have al : 0 ≤ C.a_lo.val := D.speeds.2.2.2.1.le
  have a1 : (1 - 4 * u) * (top C fw bw N').a_lo.val ≤ C.a_lo.val := by
    change (1 - 4 * u) * C.a_lo.val ≤ C.a_lo.val
    have := mul_nonneg u_nonneg al
    linarith
  have PT : AtPoint (top C fw bw N') p := { P with }
  have NT : Nonneg hT := nonneg_of M DT RT QT p PT _ a1
  have mT : hT.member = true := by rw [RT.held]; rfl
  have eE : hT.eps_up = h.eps_up := by rw [RT.held, R.held]; rfl
  have eM : hT.mu_up = h.mu_up := by rw [RT.held, R.held]; rfl
  have eB : hT.flagB = flag bw := by rw [RT.held]; rfl
  have esE : sE (top C fw bw N') hT = sE C h := by unfold sE; rw [eE]; rfl
  have XA := (rowE_fin M f1).1
  have XB := (rowE_fin M f3).1
  have kA : (AE M hT).Kept M := QT.r1.1.1
  have kB : (BE M hT).Kept M := QT.r3.1.1
  unfold AE at XA kA
  unfold BE at XB kB
  simp only [mT, if_true] at XA kA XB kB
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, k4⟩, k5⟩, -⟩ := kA
  obtain ⟨g5, -⟩ := fsub M XA
  obtain ⟨g4, t5⟩ := fsub M g5
  obtain ⟨-, t4⟩ := fsub M g4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, k7⟩, -⟩ := kB
  obtain ⟨b7, -⟩ := fsub M XB
  obtain ⟨-, t7⟩ := fsub M b7
  -- `s1 ε+`
  have E1 : sE C h ≤ (2 : ℝ) ^ 513 := by
    unfold c3E at t4 k4
    have s : (FE.ev M (.mul (sEps hT) (sEps hT))).IsFin :=
      (fmul M (fmul M (fmul M (fdiv M t4)).1).1).1
    have sk : (FE.mul (sEps hT) (sEps hT)).Kept M := k4.1.1.1.1
    have g := (k_sEps M DT RT NT).mul (k_sEps M DT RT NT)
    have := gd_size M g sk s (by norm_num)
    rw [esE] at this
    exact sq_size this
  -- `μ+`
  have M1 : h.mu_up.val ≤ (2 : ℝ) ^ 513 := by
    unfold f5E at t7 k7
    have s : (FE.ev M (.mul (.f hT.mu_up) (.f hT.mu_up))).IsFin := (fmul M t7).2
    have sk : (FE.mul (.f hT.mu_up) (.f hT.mu_up)).Kept M := k7.2.1
    have g := (g_x M NT.M).mul (g_x M NT.M)
    have := gd_size M g sk s (by norm_num)
    rw [eM] at this
    exact sq_size this
  -- the bracket of row 1
  have gi := k_inner M DT RT NT
  have vin := gd_size M gi k5 t5 (by norm_num)
  have E0 : 0 ≤ sE C h := by rw [← esE]; exact (k_sEps M DT RT NT).1
  have L0p : 0 ≤ C.L0.val := le_trans (by norm_num) D.L0.2.1
  have axT : ∀ x : Float64Val, 0 ≤ x.val → 0 ≤ ax C x.val := fun x hx => (k_area M DT RT NT x hx).1
  have aw := axT _ D.omega_sup.2
  have gq : 0 ≤ Gq C hT.gGb.val := (k_grad M DT RT NT RT.cubeB NT.gGb).1
  have fl : 0 ≤ (flag bw).val := flag_nonneg _
  have t00 := D.t0.2.le
  have t10 := D.t1.2.le
  have t20 := D.t2.2.le
  have t30 := D.t3.2.le
  have v : vinner (top C fw bw N') hT = sE C h * (hT.a_up.val + 1 / 2 * (1 + C.t0.val) * ax C C.omega_sup.val
      + 1 / 2 * C.t1.val * ax C hT.gWb.val + 1 / 2 * C.t2.val * Gq C hT.gGb.val * (flag bw).val
      + 1 / 2 * C.t3.val * ax C hT.oWb.val) := by
    unfold vinner
    rw [esE, eB]
    rfl
  rw [v] at vin
  have p1 : 0 ≤ 1 / 2 * (1 + C.t0.val) * ax C C.omega_sup.val :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) aw
  have p2 : 0 ≤ 1 / 2 * C.t1.val * ax C hT.gWb.val := mul_nonneg (mul_nonneg (by norm_num) t10) (axT _ NT.gWb)
  have p3 : 0 ≤ 1 / 2 * C.t2.val * Gq C hT.gGb.val * (flag bw).val :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) t20) gq) fl
  have p4 : 0 ≤ 1 / 2 * C.t3.val * ax C hT.oWb.val := mul_nonneg (mul_nonneg (by norm_num) t30) (axT _ NT.oWb)
  have aU := NT.aU
  have twice : (2 : ℝ) ^ 1026 = 2 * 2 ^ 1025 := by rw [← pow_succ']
  have O1 : sE C h * ax C C.omega_sup.val * C.t0.val ≤ (2 : ℝ) ^ 1026 := by
    have le : 1 / 2 * C.t0.val * ax C C.omega_sup.val ≤ hT.a_up.val
        + 1 / 2 * (1 + C.t0.val) * ax C C.omega_sup.val + 1 / 2 * C.t1.val * ax C hT.gWb.val
        + 1 / 2 * C.t2.val * Gq C hT.gGb.val * (flag bw).val + 1 / 2 * C.t3.val * ax C hT.oWb.val := by
      have : 1 / 2 * C.t0.val * ax C C.omega_sup.val ≤ 1 / 2 * (1 + C.t0.val) * ax C C.omega_sup.val :=
        mul_le_mul_of_nonneg_right (by linarith) aw
      linarith
    have h1 := (mul_le_mul_of_nonneg_left le E0).trans vin
    have e : sE C h * (1 / 2 * C.t0.val * ax C C.omega_sup.val)
        = sE C h * ax C C.omega_sup.val * C.t0.val / 2 := by ring
    rw [e] at h1
    rw [twice]; linarith
  have O2 : sE C h * Gq C hT.gGb.val * (flag bw).val * C.t2.val ≤ (2 : ℝ) ^ 1026 := by
    have le : 1 / 2 * C.t2.val * Gq C hT.gGb.val * (flag bw).val ≤ hT.a_up.val
        + 1 / 2 * (1 + C.t0.val) * ax C C.omega_sup.val + 1 / 2 * C.t1.val * ax C hT.gWb.val
        + 1 / 2 * C.t2.val * Gq C hT.gGb.val * (flag bw).val + 1 / 2 * C.t3.val * ax C hT.oWb.val := by
      linarith
    have h1 := (mul_le_mul_of_nonneg_left le E0).trans vin
    have e : sE C h * (1 / 2 * C.t2.val * Gq C hT.gGb.val * (flag bw).val)
        = sE C h * Gq C hT.gGb.val * (flag bw).val * C.t2.val / 2 := by ring
    rw [e] at h1
    rw [twice]; linarith
  refine ⟨E1, M1, O1, hT.gGb, RT.gGb, fun c => ?_, O2⟩
  have first : hT.first = false := by
    have e : hT.first = open Classical in decide (C.t_lo.val = 0) := by rw [RT.held]; rfl
    rw [e]; simpa using c
  unfold innerE at t5
  have br := fadd M (fmul M t5).2
  have br3 := fadd M br.1
  have t := (fmul M (fmul M br3.2).1).2
  unfold gradF at t
  rw [first] at t
  simp only [Bool.false_eq_true, if_false] at t
  unfold gradientE at t
  exact (fmul M (fmul M (fdiv M t)).1).2

/-! ### The exact values of the terms that are held as 0 -/

section Loss
variable (M : ArithModel) {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h) (N : Nonneg h)
  {bw : Fin n → Float64Val} (S : Sizes M C h bw)
include D R N S

omit N S in
lemma S1_facts : 0 ≤ S1 C ∧ S1 C ≤ 1 := by
  unfold S1; constructor <;> linarith [D.t_lo.2.1, D.t_lo.2.2]

omit N S R in
lemma ax_le {x : ℝ} (x0 : 0 ≤ x) : ax C x ≤ x := by
  have s0 : 0 ≤ S1 C := by unfold S1; linarith [D.t_lo.2.2]
  have s1 : S1 C ≤ 1 := by unfold S1; linarith [D.t_lo.2.1]
  have L1 : 1 ≤ C.L0.val := le_trans (by norm_num) D.L0.2.1
  unfold ax
  refine (div_le_self (mul_nonneg (mul_nonneg s0 s0) x0) L1).trans ?_
  exact mul_le_of_le_one_left x0 (mul_le_one₀ s1 s0 s1)

omit S in
lemma held_size : h.Wf.val ≤ 2 ^ 142 ∧ h.gWf.val ≤ 2 ^ 142 ∧ h.oWf.val ≤ 2 ^ 142 ∧ h.gAll.val ≤ 2 ^ 142 := by
  have fw := fun i => (D.fwd i).1
  exact ⟨graded_size M D.harmonics fw D.XW (fun i => (D.stored32 i).1) R.Wf,
    graded_size M D.harmonics fw D.Xg (fun i => (D.stored32 i).2.1) R.gWf,
    graded_size M D.harmonics fw D.Xo (fun i => (D.stored32 i).2.2.1) R.oWf,
    graded_size M D.harmonics D.conj D.Xg (fun i => (D.stored32 i).2.1) R.gAll⟩

/-- `s1 ε+ · x` with `x ≤ 2^142`. -/
lemma num_small {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 2 ^ 142) : sE C h * ax C x ≤ (2 : ℝ) ^ 700 := by
  have ax0 : 0 ≤ ax C x := by
    have s0 := (S1_facts M D R).1
    unfold ax
    exact div_nonneg (mul_nonneg (mul_nonneg s0 s0) x0) (le_trans (by norm_num) D.L0.2.1)
  have h1 := mul_le_mul S.E ((ax_le M D x0).trans x1) ax0 (by positivity)
  refine h1.trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by norm_num)

lemma loss_a1 (l : ¬(M.mul_rn float64Two C.t1).IsFin) : va1 C h ≤ 1 / 10 ^ 30 :=
  quot_small (num_small M D R N S N.gWf (held_size M D R N).2.1) (lost_big M D.t1 l)

lemma loss_a2 (l : ¬(M.mul_rn float64Two C.t3).IsFin) : va2 C h ≤ 1 / 10 ^ 30 :=
  quot_small (num_small M D R N S N.oWf (held_size M D R N).2.2.1) (lost_big M D.t3 l)

omit D R N S in
/-- A product of two numbers below `2^142` or `2^513`, times factors in `[0,1]`. -/
lemma prod_small {s a b : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 2 ^ 513) (b0 : 0 ≤ b)
    (b1 : b ≤ 2 ^ 142) : s * s * a * b ≤ (2 : ℝ) ^ 700 := by
  have h1 : s * s * a * b ≤ a * b :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left a0 (mul_le_one₀ s1 s0 s1)) b0
  refine h1.trans ((mul_le_mul a1 b1 b0 (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by norm_num)

lemma loss_a3 (l : ¬(M.mul_rn float64Two C.t4).IsFin) : va3 C h ≤ 1 / 10 ^ 30 := by
  have s := S1_facts M D R
  have W := (held_size M D R N).1
  have tu : C.t_up.val * S1 C ≤ 1 := mul_le_one₀ D.t_up.2.2 s.1 s.2
  have w : C.t_up.val * S1 C * h.Wf.val ≤ 2 ^ 142 :=
    (mul_le_of_le_one_left N.Wf tu).trans W
  exact quot_small (prod_small s.1 s.2 N.M S.mu (mul_nonneg (mul_nonneg D.t_up.2.1 s.1) N.Wf) w)
    (lost_big M D.t4 l)

lemma loss_b2 (l : ¬(M.mul_rn float64Two C.eta).IsFin) : vb2 C h ≤ 1 / 10 ^ 30 := by
  have s := S1_facts M D R
  have W := (held_size M D R N)
  have g5 : h.gAll.val ≤ 2 ^ 513 := W.2.2.2.trans (pow_le_pow_right₀ one_le_two (by norm_num))
  exact quot_small (prod_small s.1 s.2 N.gAll g5 N.gWf W.2.1) (lost_big M D.eta l)

lemma loss_f6 (l : ¬(M.mul_rn float64Two C.eta).IsFin) : vf6 C h ≤ 1 / 10 ^ 30 := by
  have s := S1_facts M D R
  have W := (held_size M D R N).2.2.2
  have g5 : h.gAll.val ≤ 2 ^ 513 := W.trans (pow_le_pow_right₀ one_le_two (by norm_num))
  have h1 := prod_small s.1 s.2 N.gAll g5 N.gAll W
  have e : S1 C * S1 C * (h.gAll.val * h.gAll.val) = S1 C * S1 C * h.gAll.val * h.gAll.val := by ring
  unfold vf6
  rw [e]
  exact quot_small h1 (lost_big M D.eta l)

lemma loss_d1 (l : ¬(M.mul_rn float64Two C.t0).IsFin) : vd1 C h ≤ 1 / 10 ^ 30 := by
  have tb := lost_big M D.t0 l
  have small : sE C h * ax C C.omega_sup.val ≤ 16 := by
    by_contra c
    rw [not_le] at c
    have m := mul_lt_mul'' c tb (by norm_num) (by positivity)
    have e : (16 : ℝ) * 2 ^ 1022 = 2 ^ 1026 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    rw [e] at m
    exact lt_irrefl _ (lt_of_lt_of_le m S.om)
  refine quot_small (small.trans ?_) tb
  exact le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ one_le_two (by norm_num))

lemma loss_b1 (le : ∀ i, (C.fwd i).val ≤ 2 * (bw i).val) (bwf : ∀ i, Factor (bw i)) (tlt : C.t_lo.val < 1)
    (S2p : C.t_lo.val = 0 → 0 < S2 C) (b1 : ((b1E h).ev M).IsFin) (l : ¬(M.mul_rn float64Two C.t2).IsFin) :
    vb1 C h ≤ 1 / 10 ^ 30 := by
  have tb := lost_big M D.t2 l
  have eF : h.flagF = flag C.fwd := by rw [R.held]; rfl
  by_cases c : ∃ i, 0 < (C.fwd i).val
  swap
  · have z : h.flagF.val = 0 := by rw [eF]; unfold flag; rw [if_neg c, val_float64Zero]
    have v : vb1 C h = 0 := by unfold vb1; rw [z, mul_zero, zero_div]
    rw [v]; positivity
  have F1 : h.flagF.val = 1 := by rw [eF]; unfold flag; rw [if_pos c, val_float64One]
  have c' : ∃ i, 0 < (bw i).val := by
    obtain ⟨i, hi⟩ := c
    exact ⟨i, by linarith [le i]⟩
  have B1 : (flag bw).val = 1 := by unfold flag; rw [if_pos c', val_float64One]
  obtain ⟨gT, gTm, gTf, gg⟩ := S.gg
  rw [B1, mul_one] at gg
  have E0 : 0 ≤ sE C h := mul_nonneg (S1_facts M D R).1 N.E
  have gT0 : 0 ≤ gT.val := (graded_facts' M D bwf D.XG gTm).1
  have gq0 : 0 ≤ Gq C gT.val := by
    have L2 : 0 ≤ C.L0.val ^ 2 := sq_nonneg _
    have s0 := (S1_facts M D R).1
    unfold S1 at s0
    unfold Gq
    split_ifs
    · exact D.g.2
    · exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg s0 3) gT0) (one_div_nonneg.2 D.t_lo.2.1)) L2
  have small : sE C h * Gq C gT.val ≤ 16 := by
    by_contra d
    rw [not_le] at d
    have m := mul_lt_mul'' d tb (by norm_num) (by positivity)
    have e : (16 : ℝ) * 2 ^ 1022 = 2 ^ 1026 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    rw [e] at m
    exact lt_irrefl _ (lt_of_lt_of_le m gg)
  have L100 : C.L0.val ^ 2 ≤ 10000 := by
    rw [sq]
    exact le_trans (mul_le_mul D.L0.2.2 D.L0.2.2 (le_trans (by norm_num) D.L0.2.1) (by norm_num)) (by norm_num)
  have L0p : 0 < C.L0.val ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num) D.L0.2.1) 2
  have low : ∀ t : Float64Val, t.IsFin → t.val < 1 → 1 / 2 ^ 53 ≤ 1 - t.val := by
    intro t tf t1
    have h := float_lt_one tf t1
    rwa [show (-53 : ℤ) = -((53 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at h
  -- `8 L0^2 ≤ 2^123 s^2` for `s ≥ 2^-53`
  have key : ∀ s : ℝ, 1 / 2 ^ 53 ≤ s → 8 * C.L0.val ^ 2 ≤ 2 ^ 123 * s ^ 2 := by
    intro s hs
    have h1 := pow_le_pow_left₀ (by positivity) hs 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ 123 by positivity)
    have e : (2 : ℝ) ^ 123 * (1 / 2 ^ 53) ^ 2 = 131072 := by norm_num
    rw [e] at h2
    linarith
  have P : Pq C h.gGf.val ≤ 2 ^ 123 * Gq C gT.val := by
    unfold Pq Gq
    split_ifs with c0
    · have S2pos : 0 < 1 - C.t_up.val := S2p c0
      have s := low C.t_up D.t_up.1 (by linarith)
      have k := key _ s
      rw [div_le_iff₀ (mul_pos S2pos S2pos)]
      have h1 : C.L0.val ^ 2 ≤ 2 ^ 123 * ((1 - C.t_up.val) * (1 - C.t_up.val)) := by
        rw [← sq]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 D.g.2
      refine h2.trans (le_of_eq (by ring))
    · have s := low C.t_lo D.t_lo.1 tlt
      have S0 : 0 < 1 - C.t_lo.val := lt_of_lt_of_le (by positivity) s
      have k := key _ s
      have gGf : h.gGf ∈ graded M C.fwd C.XG := R.gGf
      have vf : h.gGf.IsFin := by
        have first : h.first = false := by
          have e : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
          rw [e]; simpa using c0
        unfold b1E at b1
        have t := (fmul M (fmul M (fdiv M b1)).1).2
        unfold scaledF scaledE at t
        rw [first] at t
        simp only [Bool.false_eq_true, if_false] at t
        exact (fmul M (fmul M t).1).2
      have up := graded_up M D.harmonics (fun i => (D.fwd i).1) D.XG gGf vf
      have low' := graded_ge M D.harmonics bwf D.XG gTm (gTf c0)
      have cmp : ∑ i, (C.fwd i).val * (C.XG i).val ≤ 2 * ∑ i, (bw i).val * (C.XG i).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le i) (D.XG i).2
      have x8 : h.gGf.val ≤ 8 * gT.val := by linarith
      set sv := 1 - C.t_lo.val
      set y := gT.val * (1 / C.t_lo.val) with hy
      have y0 : 0 ≤ y := mul_nonneg gT0 (one_div_nonneg.2 D.t_lo.2.1)
      have h1 : sv * h.gGf.val * (1 / C.t_lo.val) ≤ 8 * sv * y := by
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x8 S0.le)
          (one_div_nonneg.2 D.t_lo.2.1)
        refine h2.trans (le_of_eq (by rw [hy]; ring))
      refine h1.trans ?_
      have e : 2 ^ 123 * (sv ^ 3 * gT.val * (1 / C.t_lo.val) / C.L0.val ^ 2)
          = (2 ^ 123 * sv ^ 2) * (sv * y) / C.L0.val ^ 2 := by rw [hy]; ring
      rw [e, le_div_iff₀ L0p]
      have h3 := mul_le_mul_of_nonneg_right k (mul_nonneg S0.le y0)
      refine le_trans (le_of_eq (by ring)) h3
  have num : sE C h * Pq C h.gGf.val * h.flagF.val ≤ (2 : ℝ) ^ 700 := by
    rw [F1, mul_one]
    have h1 := mul_le_mul_of_nonneg_left P E0
    have e : sE C h * (2 ^ 123 * Gq C gT.val) = 2 ^ 123 * (sE C h * Gq C gT.val) := by ring
    rw [e] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left small (by positivity))
    refine h2.trans ?_
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  exact quot_small num tb

end Loss

/-! ### The six conclusions on the rows -/

/-- One row: the watched value `y` is below the exact number less the margin `B`. -/
private lemma close_row {y E K c B A t : ℝ} (h1 : y ≤ K - c) (low : K ≤ E + t) (h3 : B ≤ A) (h4 : A + t ≤ c) :
    y ≤ E - B := by
  linarith only [h1, low, h3, h4]

/-- Conclusions 3, 6, 7 of the page and `L0^2`, under `PageData`, for a cell whose entry of the class `L+1` passes.
`bw` are the factors `G` of that class. -/
theorem core (M : ArithModel) (C : Cell n) (D : PageData M C) (fw bw : Fin n → Float64Val) (N' : Float64Val)
    (DT : PageData M (top C fw bw N')) (le : ∀ i, (C.fwd i).val ≤ 2 * (bw i).val) (tlt : C.t_lo.val < 1)
    (oT : Out) (hoT : oT ∈ tail_enclosures M (top C fw bw N'))
    (cform : ℝ) (cf : 0 ≤ cform) (c0lo : (1 - u) * cform ≤ C.c0.val) (o : Out) (ho : o ∈ tail_enclosures M C) :
    (o.c.IsFin ∧ (1 + 7 * u) * cform ≤ o.c.val) ∧
    (o.a_up.IsFin → (1 + 90000 * u) * C.a_hi.val ≤ o.a_up.val) ∧
    (o.Omega1.IsFin → o.Omega1.val ≤ (1 - 90000 * u) * (C.mF.val * C.a_lo.val)) ∧
    (o.L0sq.IsFin ∧ |o.L0sq.val - C.L0.val ^ 2| ≤ 8 * u * C.L0.val ^ 2) ∧
    (∀ p : Point n, AtPoint C p → ∀ a : ℝ, (1 - 4 * u) * C.a_lo.val ≤ a → a ≤ (1 + 4 * u) * C.a_hi.val →
      RowBounds M C o p a) ∧
    (∀ q : Angle, AtAngle C q → ClassBounds C o q) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨h, R, Q, hfin, htest, hc, hcl, eo⟩ := run_of M C o ho
  have D1 := data1 M D
  have cls : ∀ q : Angle, AtAngle C q → ClassBounds C o q := by
    intro q A
    have H := class_bounds M D1 R.sq Q.d2 hcl o (congrArg Out.th_lo eo) (congrArg Out.th_up eo)
      (congrArg Out.th_d2 eo) (congrArg Out.vp_lo eo) (congrArg Out.vp_up eo) (congrArg Out.vp_d2 eo) q { A with }
    exact { H with }
  subst eo
  have cfin := c_fin M D1 hc
  obtain ⟨sqf, sqe, sq99⟩ : h.L0sq.IsFin ∧ |h.L0sq.val - C.L0.val ^ 2| ≤ 8 * u * C.L0.val ^ 2 ∧
      99 ≤ h.L0sq.val := by
    have H := sq_facts M D1 R.sq
    exact ⟨H.1, H.2.1, H.2.2.2⟩
  refine ⟨⟨cfin, c_bound M Q.c cform cf c0lo cfin⟩, fun f => aup_bound' M D Q.up f,
    fun f => (omega_bound M D1 Q.om1 Q.om2 f).2, ⟨sqf, sqe⟩, fun p P a a1 a2 => ?_,
    cls⟩
  have N : Nonneg h := nonneg_of M D R Q p P a a1
  have S : Sizes M C h bw := sizes M D R p P DT hoT
  have bwf : ∀ i, Factor (bw i) := fun i => (DT.bwd i).1
  obtain ⟨f0, f1, f2, f3⟩ := hfin
  obtain ⟨t1, t2, t3⟩ := htest
  have hz : ((zeroE h).ev M).IsFin → ((zeroE h).ev M).val = 0 := zero_val M h
  have one1 : float64One.IsFin ∧ 1 ≤ float64One.val := ⟨trivial, by rw [val_float64One]⟩
  have Lf : h.L0sq.IsFin ∧ 1 ≤ h.L0sq.val := ⟨sqf, by linarith⟩
  have XB : ((BE M h).ev M).IsFin := (rowE_fin M f3).1
  have b1fin : ((b1E h).ev M).IsFin := by
    have hm : h.member = C.member := by rw [R.held]; rfl
    have XB' := XB
    unfold BE at XB'
    rw [hm] at XB'
    by_cases m : C.member = true
    · simp only [m, if_true] at XB'
      have t := fsub M (fsub M (fsub M (fsub M XB').1).1).1
      have t' := fadd M t.1
      exact (fsub M (fsub M (fsub M t'.1).1).1).2
    · simp only [m, if_false, Bool.false_eq_true] at XB'
      exact (fsub M (fsub M XB').1).2
  have S2p : C.t_lo.val = 0 → 0 < S2 C := by
    intro c0
    have t : ((scaledF h h.gGf).ev M).IsFin := by
      unfold b1E at b1fin
      exact (fmul M (fmul M (fdiv M b1fin)).1).2
    have first : h.first = true := by
      have e : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
      rw [e]; simpa using c0
    unfold scaledF scaledE at t
    rw [first] at t
    simp only [if_true] at t
    have es : h.s_lo = sOf M C.t_up := by rw [R.held]; rfl
    obtain ⟨sf, sw, s0, -⟩ := sOf_facts M D.t_up.1 D.t_up.2.1 D.t_up.2.2
    have S20 : 0 ≤ S2 C := by unfold S2; linarith [D.t_up.2.2]
    refine lt_of_le_of_ne S20 fun c => ?_
    have z : (sOf M C.t_up).val = 0 := by
      have h1 := sw.2
      rw [pow_one, show 1 - C.t_up.val = 0 by unfold S2 at c; exact c.symm] at h1
      exact le_antisymm (nonpos_of_mul_nonpos_left h1 one_sub_u_pos) s0
    have t' : (M.div_rn (M.mul_rn h.g h.L0sq) (M.mul_rn h.s_lo h.s_lo)).IsFin := t
    have nf : (M.mul_rn h.g h.L0sq).IsFin := div_rn_isFin_left M t'
    rw [es] at t'
    have df : (M.mul_rn (sOf M C.t_up) (sOf M C.t_up)).IsFin := by
      rw [mul_rn_finite M sf sf, z, mul_zero, roundRNVal_isFin_iff, rn_zero, abs_zero]
      exact omegaMax_nonneg
    refine div_rn_ne_zero M nf df t' ?_
    rw [mul_rn_val M df, z, mul_zero, rn_zero]
  obtain ⟨TsA, IA⟩ := rowA_in' M D R N
  obtain ⟨TsAA, IAA⟩ := rowAA_in' M D R N
  have IB := rowB_in' M D R N S2p
  have rA := row_of M (Z := zeroE h) (f := float64One) le_rfl IA hz one1 Q.r1 Q.q1 f1 t1
  have rAA := row_of M (Z := zeroE h) (f := float64One) (by norm_num) IAA hz one1 Q.r2 Q.q2 f2 t2
  have rB := row_of M (Z := zeroE h) (f := h.L0sq) (by norm_num) IB hz Lf Q.r3 Q.q3 f3 t3
  have r0 := row0_bound M D1 (run1 M R) (nn1 N) p (at1 P) Q.r0 f0
  have XA := rowE_fin M f1
  have XAA := rowE_fin M f2
  have mA := rowA_le M D R N p P a a1 a2 Q XA.1
  have mAA := rowAA_le M D R N p P XAA.1
  have vone : float64One.val = 1 := val_float64One
  -- what the terms held as 0 take away
  have e30 : (0 : ℝ) ≤ 1 / 10 ^ 30 := by positivity
  have la1 := keep_loss M (t := C.t1) e30 (loss_a1 M D R N S)
  have la2 := keep_loss M (t := C.t3) e30 (loss_a2 M D R N S)
  have la3 := keep_loss M (t := C.t4) e30 (loss_a3 M D R N S)
  have ld1 := keep_loss M (t := C.t0) e30 (loss_d1 M D R N S)
  have lb1 := keep_loss M (t := C.t2) e30 (loss_b1 M D R N S le bwf tlt S2p b1fin)
  have lb2 := keep_loss M (t := C.eta) e30 (loss_b2 M D R N S)
  have lf6 := keep_loss M (t := C.eta) e30 (loss_f6 M D R N S)
  -- the moduli of row 3
  have W3 : 0 ≤ |((BE M h).ev M).val| + h.L0sq.val := add_nonneg (abs_nonneg _) (le_trans zero_le_one Lf.2)
  have Lq := abs_le.1 sqe
  have L2 : 100 ≤ C.L0.val ^ 2 := by
    rw [pow_two]; exact le_trans (by norm_num) (mul_le_mul D.L0.2.1 D.L0.2.1 (by norm_num) (le_trans (by norm_num) D.L0.2.1))
  have Lup : h.L0sq.val ≤ (1 + 8 * u) * C.L0.val ^ 2 := by linarith [Lq.2]
  have Llo : (1 - 8 * u) * C.L0.val ^ 2 ≤ h.L0sq.val := by linarith [Lq.1]
  have loss3 : moduli3 C h ≤ moduli' M C h + 3 / 10 ^ 30 := by
    unfold moduli3 moduli'
    by_cases m : C.member = true
    · simp only [m, if_true]; linarith only [lb1, lb2, lf6]
    · simp only [m, if_false, Bool.false_eq_true]; linarith only [lb1, lb2, e30]
  have Ts1001 : moduli3 C h ≤ 1001 * (|((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val| + C.L0.val ^ 2) := by
    have h1 := rB.2.2.1
    have h2 := rB.2.2.2
    set y := |((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val| with hy
    have y0 : 0 ≤ y := abs_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10002 / 10 by norm_num)
    have h4 : y + h.L0sq.val ≤ (1 + 8 * u) * (y + C.L0.val ^ 2) := by
      have := mul_nonneg hu0 y0
      linarith only [Lup, this]
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 10002 / 10 * (1 + 1 / 10 ^ 9) by norm_num)
    have h6 : 10002 / 10 * (1 + 1 / 10 ^ 9) * (1 + 8 * u) ≤ 10005 / 10 := by
      have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
      rw [e]; norm_num
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ y + C.L0.val ^ 2 by
      have := sq_nonneg C.L0.val; linarith only [y0, this])
    linarith only [loss3, h1, h3, h5, h7, L2, y0]
  refine
    { finite := ⟨f0, f1, f2, f3⟩
      th_nonneg := r0.1
      row0 := r0.2
      row1 := ?_
      row2 := ?_
      row3 := fun c' c1 cc => ?_
      moduli := ⟨h, R, Ts1001⟩ }
  · change ((rowE M (AE M h) (zeroE h) float64One).ev M).val ≤ _ - 49000 * u * (|((rowE M (AE M h) (zeroE h)
      float64One).ev M).val| + 1)
    have h1 := rA.1
    have h2 := rA.2.1
    rw [vone] at h1 h2
    set y := ((rowE M (AE M h) (zeroE h) float64One).ev M).val with hy
    set W := |((AE M h).ev M).val| + 1 with hW
    have W1 : 1 ≤ W := by rw [hW]; linarith only [abs_nonneg ((AE M h).ev M).val]
    have W0 : 0 ≤ W := le_trans zero_le_one W1
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (show (0 : ℝ) ≤ 49000 by norm_num) hu0)
    have h4 : 49000 * u * ((1 + 1 / 10 ^ 9) * W) + 1 / 10 ^ 30 ≤ (90060 - 1002 * ((37 : ℕ) + 1)) * u * W := by
      have e : 49000 * u * ((1 + 1 / 10 ^ 9) * W) = (49000 * (1 + 1 / 10 ^ 9)) * (u * W) := by ring
      have e2 : (90060 - 1002 * (((37 : ℕ) : ℝ) + 1)) * u * W = 51984 * (u * W) := by push_cast; ring
      have big : 1 / 10 ^ 30 ≤ 1000 * u := by unfold u; norm_num
      have uW : u ≤ u * W := le_mul_of_one_le_right hu0 W1
      have c : (49000 * (1 + 1 / 10 ^ 9) : ℝ) * (u * W) ≤ 50000 * (u * W) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hu0 W0)
      rw [e, e2]
      linarith only [c, big, uW]
    have low : (if C.member then 0 - keep M C.t1 (va1 C h) + vc1 C h - vc2 C h - vc3 C h - vinner C h - vc4 C h
        else 0 - keep M C.t1 (va1 C h)) ≤ exactA C p C.mF.val a + 1 / 10 ^ 30 := by
      by_cases m : C.member = true
      · simp only [m, if_true] at mA ⊢; linarith only [mA, la1]
      · simp only [m, if_false, Bool.false_eq_true] at mA ⊢; linarith only [mA, la1]
    by_cases m : C.member = true
    · simp only [m, if_true] at h1 low; exact close_row h1 low h3 h4
    · simp only [m, if_false, Bool.false_eq_true] at h1 low; exact close_row h1 low h3 h4
  · change ((rowE M (AAE h) (zeroE h) float64One).ev M).val ≤ _ - 69000 * u * (|((rowE M (AAE h) (zeroE h)
      float64One).ev M).val| + 1)
    have h1 := rAA.1
    have h2 := rAA.2.1
    rw [vone] at h1 h2
    set y := ((rowE M (AAE h) (zeroE h) float64One).ev M).val with hy
    set W := |((AAE h).ev M).val| + 1 with hW
    have W1 : 1 ≤ W := by rw [hW]; linarith only [abs_nonneg ((AAE h).ev M).val]
    have W0 : 0 ≤ W := le_trans zero_le_one W1
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (show (0 : ℝ) ≤ 69000 by norm_num) hu0)
    have h4 : 69000 * u * ((1 + 1 / 10 ^ 9) * W) + 3 / 10 ^ 30 ≤ (90060 - 1002 * ((14 : ℕ) + 1)) * u * W := by
      have e : 69000 * u * ((1 + 1 / 10 ^ 9) * W) = (69000 * (1 + 1 / 10 ^ 9)) * (u * W) := by ring
      have e2 : (90060 - 1002 * (((14 : ℕ) : ℝ) + 1)) * u * W = 75030 * (u * W) := by push_cast; ring
      have big : 3 / 10 ^ 30 ≤ 1000 * u := by unfold u; norm_num
      have uW : u ≤ u * W := le_mul_of_one_le_right hu0 W1
      have c : (69000 * (1 + 1 / 10 ^ 9) : ℝ) * (u * W) ≤ 70000 * (u * W) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hu0 W0)
      rw [e, e2]
      linarith only [c, big, uW]
    have low : (if C.member then 0 - keep M C.t3 (va2 C h) - keep M C.t4 (va3 C h) - keep M C.t0 (vd1 C h) - vd2 C
        else 0 - keep M C.t3 (va2 C h) - keep M C.t4 (va3 C h)) ≤ exactAA C p + 3 / 10 ^ 30 := by
      by_cases m : C.member = true
      · simp only [m, if_true] at mAA ⊢; linarith only [mAA, la2, la3, ld1]
      · simp only [m, if_false, Bool.false_eq_true] at mAA ⊢; linarith only [mAA, la2, la3, e30]
    by_cases m : C.member = true
    · simp only [m, if_true] at h1 low; exact close_row h1 low h3 h4
    · simp only [m, if_false, Bool.false_eq_true] at h1 low; exact close_row h1 low h3 h4
  · change ((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val ≤ _ - 51000 * u * (|((rowE M (BE M h) (zeroE h)
      h.L0sq).ev M).val| + C.L0.val ^ 2)
    have h1 := rB.1
    have h2 := rB.2.1
    have h3 := rB.2.2.1
    have mB := rowB_le M D R N p P a a1 a2 Q S2p XB c' c1
    set y := ((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val with hy
    set W := |((BE M h).ev M).val| + h.L0sq.val with hW
    have W0 : 0 ≤ W := W3
    have W1 : 1 ≤ W := by rw [hW]; linarith only [abs_nonneg ((BE M h).ev M).val, Lf.2]
    -- the change of `c_mu`
    have change : (if C.member then 0 - keep M C.t2 (vb1 C h) - keep M C.eta (vb2 C h) - vf1 C h
          + vf2 C h (1 - C.c_mu.val) - vf3 C h - vf4 C h - vf5 C h - keep M C.eta (vf6 C h)
          else 0 - keep M C.t2 (vb1 C h) - keep M C.eta (vb2 C h))
        ≤ exactB C p C.mF.val a c' + 9 * u * (10002 / 10 * W) + 3 / 10 ^ 30 := by
      have k0 : 0 ≤ 1 - C.c_mu.val := by linarith [D.c_mu.2.2]
      have TW0 : 0 ≤ 9 * u * (10002 / 10 * W) :=
        mul_nonneg (mul_nonneg (by norm_num) hu0) (mul_nonneg (by norm_num) W0)
      by_cases m : C.member = true
      swap
      · simp only [m, if_false, Bool.false_eq_true] at mB ⊢
        linarith only [mB, TW0, lb1, lb2, e30]
      simp only [m, if_true] at mB ⊢
      have diff : vf2 C h (1 - C.c_mu.val) - vf2 C h (1 - c') ≤ 9 * u * vf2 C h (1 - C.c_mu.val) := by
        have base : 0 ≤ C.L0.val ^ 2 * h.mu_lo.val * h.OmegaN.val :=
          mul_nonneg (mul_nonneg (sq_nonneg _) N.Ml) N.ON
        have h4 := mul_le_mul_of_nonneg_right (show (1 - C.c_mu.val) - (1 - c') ≤ 9 * u * (1 - C.c_mu.val) by
          linarith [(abs_le.1 cc).1]) base
        unfold vf2
        linarith
      have le2 : vf2 C h (1 - C.c_mu.val) ≤ moduli' M C h := by
        have g1 := keep_nonneg M (t := C.t2) (vb1_nonneg M D R N S2p)
        have g2 := keep_nonneg M (t := C.eta) (vb2_nonneg M D R N)
        have e1 := (k_f1 M D R N S2p).1
        have e3 := (k_f3 M D R N).1
        have e4 := (k_f4 M D R N).1
        have e5 := (k_f5 M D R N).1
        have e6 := keep_nonneg M (t := C.eta) (vf6_nonneg M D R N)
        unfold moduli'
        simp only [m, if_true]
        linarith only [g1, g2, e1, e3, e4, e5, e6]
      have h5 := mul_le_mul_of_nonneg_left (le2.trans h3) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hu0)
      linarith only [mB, diff, h5, lb1, lb2, lf6]
    have far : y ≤ exactB C p C.mF.val a c' + 9 * u * (10002 / 10 * W) + 3 / 10 ^ 30
        - (90060 - 1002 * ((28 : ℕ) + 1)) * u * W := le_trans h1 (sub_le_sub_right change _)
    have size : |y| + C.L0.val ^ 2 ≤ (1 + 1 / 10 ^ 6) * W := by
      have h4 : C.L0.val ^ 2 ≤ (1 + 1 / 10 ^ 7) * h.L0sq.val := by
        have h5 := mul_le_mul_of_nonneg_left Llo (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 by norm_num)
        have h6 : 1 ≤ (1 + 1 / 10 ^ 7) * (1 - 8 * u) := by
          have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
          rw [e]; norm_num
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg C.L0.val)
        linarith only [h5, h7]
      have y0 := abs_nonneg y
      have h8 : |y| + C.L0.val ^ 2 ≤ (1 + 1 / 10 ^ 7) * (|y| + h.L0sq.val) := by linarith only [h4, y0]
      refine h8.trans ((mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 by norm_num)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) W0
    have h9 := mul_le_mul_of_nonneg_left size (mul_nonneg (show (0 : ℝ) ≤ 51000 by norm_num) hu0)
    have h10 : 51000 * u * ((1 + 1 / 10 ^ 6) * W) + 9 * u * (10002 / 10 * W) + 3 / 10 ^ 30
        ≤ (90060 - 1002 * ((28 : ℕ) + 1)) * u * W := by
      have e : 51000 * u * ((1 + 1 / 10 ^ 6) * W) + 9 * u * (10002 / 10 * W)
          = (51000 * (1 + 1 / 10 ^ 6) + 9 * (10002 / 10)) * (u * W) := by ring
      have e2 : (90060 - 1002 * (((28 : ℕ) : ℝ) + 1)) * u * W = 61002 * (u * W) := by push_cast; ring
      have big : 3 / 10 ^ 30 ≤ 500 * u := by unfold u; norm_num
      have uW : u ≤ u * W := le_mul_of_one_le_right hu0 W1
      have c : (51000 * (1 + 1 / 10 ^ 6) + 9 * (10002 / 10) : ℝ) * (u * W) ≤ 60100 * (u * W) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hu0 W0)
      rw [e, e2]
      linarith only [c, big, uW]
    linarith only [far, h9, h10]

end Step1a

/-- **`tail_enclosures`**, the contract of the page: the assumptions do not include that `2 t0 … 2 t4`, `2 η` are
finite. The entry `T` of the class `L+1` of the same mesh cell must pass too (line 224 tests the whole table). -/
theorem tail_enclosures.contract : tail_enclosures.Contract := by
  intro M n C T X D DT E TC hT cform cf c0lo o f ho
  obtain ⟨oT, hoT⟩ := hT
  have eT : T = Step1a.top C T.fwd T.bwd T.N := by
    have e := TC.same
    rw [TC.member] at e
    exact e
  have DT' : PageData M (Step1a.top C T.fwd T.bwd T.N) := by
    have h := DT
    rw [eT] at h
    exact h
  have hoT' : oT ∈ tail_enclosures M (Step1a.top C T.fwd T.bwd T.N) := by
    have h := hoT
    rw [eT] at h
    exact h
  unfold tail_enclosures_all at ho
  obtain ⟨o', ho1, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨f', hf', ho⟩ := Prog.mem_bind.1 ho
  rw [Prog.mem_pure] at ho
  have eo : o = o' := congrArg Prod.fst ho
  have ef : f = f' := congrArg Prod.snd ho
  subst eo ef
  exact conclusions_of_core M C X D.t_lo D.t_up D.lam D.L0 E cform o f
    (Step1a.core M C D T.fwd T.bwd T.N DT' TC.factors E.t_lo oT hoT' cform cf c0lo o ho1) hf'

end weights.tail
