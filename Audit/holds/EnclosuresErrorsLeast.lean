import Audit.holds.EnclosuresErrorsSums

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature`, the least size of `e2`

Page: `enclosures.md`, `cell_errors`, conclusion 1 and "Least size": each number of `e2` is 0 or above `10^-201`.
`holds/merge.py` uses this (`merge_parts.errors.Contract` has it as a hypothesis).

The page asks for 0 events of the range monitor. Here no hypothesis on the monitor is needed: the floor `10^-200`
keeps all numbers in question far above the smallest normal number.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (pyMax)

namespace holds.enclosures

namespace HoldErrors._quadrature

open err

/-- The term of one piece (line 751) is at least `4 * 10^-201` if `rem > 0`, and 0 if `rem = 0`. -/
private lemma piece_least (M : ArithModel) {nv mc H : ℕ} (Dh : Fin nv → Fin mc → Fin H → ComplexF)
    (J : Fin nv → Float64Val) (rem : Float64Val) (res : Float64Val × Float64Val × Float64Val)
    (h : res ∈ piece_sum M Dh J rem) (remf : rem.IsFin) (rem0 : 0 ≤ rem.val) :
    NonNegOrInf res.2.2 ∧ (res.2.2.IsFin → (0 < rem.val → 4 / 10 ^ 201 ≤ res.2.2.val) ∧
      (rem.val = 0 → res.2.2.val = 0)) := by
  classical
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  unfold piece_sum at h
  rw [Prog.mem_bind] at h
  obtain ⟨hh, _, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨f, _, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨g, _, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨F2, hF2, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨_, hreq, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨W, _, h⟩ := h
  rw [Prog.mem_pure] at h
  subst h
  simp only
  rw [Prog.mem_require] at hreq
  set G := if Float64Val.lt float64Zero rem then pyMax g F2 else g with hG
  set t := M.add_rn (M.sqrt_rn G) (M.mul_rn rem (M.sqrt_rn W)) with ht
  refine ⟨nni_sq M t, fun hf => ?_⟩
  have tf : t.IsFin := (mul_rn_isFin_args M hf).1
  have ta := add_rn_isFin_args M tf
  have Gs := sqrt_rn_isFin_args M ta.1
  have mr := mul_rn_isFin_args M ta.2
  have Ws := sqrt_rn_isFin_args M mr.2
  have sGv : (M.sqrt_rn G).val = M.rn (Real.sqrt G.val) := sqrt_rn_val M ta.1
  have sWv : (M.sqrt_rn W).val = M.rn (Real.sqrt W.val) := sqrt_rn_val M mr.2
  have sW0 : 0 ≤ (M.sqrt_rn W).val := by rw [sWv]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have tv : t.val = M.rn ((M.sqrt_rn G).val + (M.mul_rn rem (M.sqrt_rn W)).val) := add_rn_val M tf
  have mv : (M.mul_rn rem (M.sqrt_rn W)).val = M.rn (rem.val * (M.sqrt_rn W).val) := mul_rn_val M ta.2
  have outv : (M.mul_rn t t).val = M.rn (t.val * t.val) := mul_rn_val M hf
  have normal : ∀ x : ℝ, 1 / 10 ^ 250 ≤ x → (1 - u) * x ≤ M.rn x := fun x hx =>
    rn_ge_of_normal M (tiny_le hx)
  have half : (99 : ℝ) / 100 ≤ 1 - u := by unfold u; norm_num
  constructor
  swap
  · intro r0
    have nlt : ¬ Float64Val.lt float64Zero rem := by
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin remf
      rw [e] at r0 ⊢
      intro c
      have : (0 : ℝ) < v := c
      have : v = 0 := r0
      linarith
    have gz := hreq.resolve_left nlt
    have Gv : G.val = 0 := by rw [hG, if_neg nlt]; exact gz.2
    have a0 : (M.sqrt_rn G).val = 0 := by rw [sGv, Gv, Real.sqrt_zero, rn_zero]
    have b0 : (M.mul_rn rem (M.sqrt_rn W)).val = 0 := by rw [mv, r0, zero_mul, rn_zero]
    have t0 : t.val = 0 := by rw [tv, a0, b0, add_zero, rn_zero]
    rw [outv, t0, mul_zero, rn_zero]
  · intro rpos
    have lt0 : Float64Val.lt float64Zero rem := by
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin remf
      rw [e] at rpos ⊢
      exact rpos
    -- the floor
    have l100 := lit_spec M (x := 1 / 10 ^ 100) (by positivity) (by norm_num)
    have l100ge : 99 / 100 / 10 ^ 100 ≤ (lit M (1 / 10 ^ 100)).val := by
      rw [l100.2]
      refine le_trans ?_ (normal _ (by norm_num))
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right half (by positivity))
    have l100le : (lit M (1 / 10 ^ 100)).val ≤ 1 := by
      rw [l100.2]
      exact (rn_mono M (show (1 : ℝ) / 10 ^ 100 ≤ 1 by norm_num)).trans (le_of_eq (rn_one M))
    set y := (lit M (1 / 10 ^ 100)).val ^ 2 with hy
    have yge : (99 / 100 / 10 ^ 100) ^ 2 ≤ y := pow_le_pow_left₀ (by positivity) l100ge 2
    have yle : y ≤ 1 := pow_le_one₀ (le_trans (by positivity) l100ge) l100le
    have ypos : 0 < y := lt_of_lt_of_le (by positivity) yge
    rw [Lib.rel, Prog.mem_any] at hF2
    have small : |y| ≤ omegaMax / 2 := by
      rw [abs_of_pos ypos, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (e := 1) (by norm_num)
      rw [zpow_one] at h2
      linarith
    have F2s := hF2 trivial (Or.inr (by
      rw [abs_of_pos ypos]; exact tiny_le (le_trans (by norm_num) yge))) small
    have F2ge : (99 / 100 / 10 ^ 100) ^ 2 / 2 ≤ F2.val := by
      have h1 := (abs_le.1 F2s.2).1
      rw [abs_of_pos ypos] at h1
      have h2 : 3 * u * y ≤ y / 2 := by
        have c : 3 * u ≤ 1 / 2 := by unfold u; norm_num
        have := mul_le_mul_of_nonneg_right c ypos.le
        linarith
      linarith
    have Gm : G = pyMax g F2 := by rw [hG, if_pos lt0]
    have Gge : (99 / 100 / 10 ^ 100) ^ 2 / 2 ≤ G.val := by
      refine le_trans F2ge ?_
      have h1 := Gs.1
      rw [Gm] at h1 ⊢
      unfold pyMax at h1 ⊢
      split
      · exact le_rfl
      · rename_i c
        rw [if_neg c] at h1
        obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin h1
        obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin F2s.1
        rw [ea, eb] at c ⊢
        exact le_of_not_gt c
    have sq_ge : 7 / 10 / 10 ^ 100 ≤ Real.sqrt G.val :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) Gge)
    have a_ge : 69 / 100 / 10 ^ 100 ≤ (M.sqrt_rn G).val := by
      rw [sGv]
      refine le_trans ?_ (rn_mono M sq_ge)
      refine le_trans ?_ (normal _ (by norm_num))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right half (by positivity))
      norm_num
    have b0 : 0 ≤ (M.mul_rn rem (M.sqrt_rn W)).val := by
      rw [mv]; exact rn_nonneg M (mul_nonneg rem0 sW0)
    have t_ge : 68 / 100 / 10 ^ 100 ≤ t.val := by
      rw [tv]
      refine le_trans ?_ (rn_mono M (le_add_of_le_of_nonneg a_ge b0))
      refine le_trans ?_ (normal _ (by norm_num))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right half (by positivity))
      norm_num
    have tt : (68 / 100 / 10 ^ 100) * (68 / 100 / 10 ^ 100) ≤ t.val * t.val :=
      mul_le_mul t_ge t_ge (by positivity) (le_trans (by positivity) t_ge)
    rw [outv]
    refine le_trans ?_ (rn_mono M tt)
    refine le_trans ?_ (normal _ (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right half (by positivity))
    norm_num

/-- `e2` is 0 or at least `10^-201`, and it is 0 if every `rem` is 0. -/
def e2_least.Contract : Prop :=
  ∀ (M : ArithModel) (n mc H K : ℕ) (Dh : Fin n → Fin K → Fin mc → Fin H → ComplexF) (J : Fin n → Fin K → Float64Val)
    (rem : Fin n → Float64Val) (res : Fin n → Float64Val × Float64Val × Float64Val),
    n ≤ 10 ^ 10 → (∀ p, (rem p).IsFin ∧ 0 ≤ (rem p).val) → (∀ p, res p ∈ piece_sum M (Dh p) (J p) (rem p)) →
    ∀ out ∈ e2 M (fun p => (res p).2.2), out.IsFin →
      (out.val = 0 ∨ 1 / 10 ^ 201 ≤ out.val) ∧ ((∀ p, (rem p).val = 0) → out.val = 0)

theorem e2_least.contract : e2_least.Contract := by
  intro M n mc H K Dh J rem res hn hrem hres out hout hf
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  unfold e2 at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sm, hsm, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  have pl := fun p => piece_least M (Dh p) (J p) (rem p) (res p) (hres p) (hrem p).1 (hrem p).2
  have sl := torch.sum_lower M hsm fun p => (pl p).1
  have op := onePlus_spec M (x := 5 / 10 ^ 4) (by norm_num) (by norm_num)
  have half : (99 : ℝ) / 100 ≤ 1 - u := by unfold u; norm_num
  have one1 : 1 ≤ (onePlus M (5 / 10 ^ 4)).val := le_trans (by unfold u; norm_num) op.2.1
  have sf : sm.IsFin := (mul_rn_isFin_args M hf).1
  have tf := (sl.2 sf).1
  have ssum : (1 - u) ^ (n - 1) * ∑ p, (res p).2.2.val ≤ sm.val := (sl.2 sf).2
  by_cases hall : ∀ p, (rem p).val = 0
  · have sz := sum_zero M hsm fun p => ⟨tf p, ((pl p).2 (tf p)).2 (hall p)⟩
    have z := (mul_zero_spec M sf op.1 (by rw [sz.2, zero_mul])).2
    exact ⟨Or.inl z, fun _ => z⟩
  refine ⟨Or.inr ?_, fun h => absurd h hall⟩
  obtain ⟨p0, hp0⟩ := not_forall.1 hall
  have pos0 : 0 < (rem p0).val := lt_of_le_of_ne (hrem p0).2 (Ne.symm hp0)
  have big : 4 / 10 ^ 201 ≤ ∑ p, (res p).2.2.val :=
    le_trans (((pl p0).2 (tf p0)).1 pos0)
      (Finset.single_le_sum (fun p _ => (pl p).1.2 (tf p)) (Finset.mem_univ p0))
  have c1 : (1 : ℝ) / 2 ≤ (1 - u) ^ (n - 1) := by
    refine half_le_pow (n - 1) ?_
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ 10 ^ 10 := by exact_mod_cast le_trans (Nat.sub_le _ _) hn
    exact h1.trans (by norm_num)
  have sbig : 2 / 10 ^ 201 ≤ sm.val := by
    refine le_trans ?_ ((mul_le_mul c1 big (by positivity) (pow_nonneg hu0 _)).trans ssum)
    exact le_of_eq (by ring)
  have s1 : sm.val ≤ sm.val * (onePlus M (5 / 10 ^ 4)).val :=
    le_mul_of_one_le_right (le_trans (by positivity) sbig) one1
  rw [mul_rn_val M hf]
  refine le_trans ?_ (rn_ge_of_normal M (tiny_le (le_trans (by norm_num) (sbig.trans s1))))
  refine le_trans ?_ (mul_le_mul half (sbig.trans s1) (by positivity) hu0)
  norm_num

/-- The hypotheses of the statement can hold together (no piece; a run of `piece_sum` for one piece with all
numbers 0 is in the last example of `EnclosuresErrorsQuad.lean`). -/
example (M : ArithModel) : ∃ (rem : Fin 0 → Float64Val) (res : Fin 0 → Float64Val × Float64Val × Float64Val),
    (0 : ℕ) ≤ 10 ^ 10 ∧ (∀ p, (rem p).IsFin ∧ 0 ≤ (rem p).val) ∧
    (∀ p, res p ∈ piece_sum M (nv := 0) (mc := 0) (H := 0) (fun v => v.elim0) (fun v => v.elim0) (rem p)) :=
  ⟨fun p => p.elim0, fun p => p.elim0, by norm_num, fun p => p.elim0, fun p => p.elim0⟩

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.e2_least.contract
