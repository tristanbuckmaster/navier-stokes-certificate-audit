import Audit.bounds.SubCellSum

/-!
# `_sub_cell_suprema`, output (I): the first bound of a field (`omega_sup`, `gradomega_sup`, `gradomega_nonmean_sup`,
and the field of `W_sup`)

Page: `second_model_suprema.md`, steps 6 and 7.

`field_first` is the first bound of step 7, the one that the program takes when `single` is false. It is one theorem
for the four fields: `p` is the part, `S'` the sampled labels that are in the field, `O'` the labels of the field
that are not sampled.

**Not covered:** the second bound, step 8, which the program takes (as the smaller of the two) when `single` is true.
So in that case nothing is proved here about the four field arrays.

**Named parts that are not in Lean**, besides `Step1`, `Step4` of the labels: the hypotheses `good` and `goodD` of
`field_first`, the page's (6.2). `good`: the computed values at the samples are within `0.96 e0` of the exact field.
`goodD`: the computed deviations `vals - mean2` are within `0.96 e0` of the exact field less some function that does
not depend on `a2`. Supplier: page, steps 4 and 6, with statement (B) for the products of the card (assumed,
`Assumptions.md`, section 5, row "Matrix products").
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-! ## The first bound of a field -/

/-- The samples: two angles and one node. -/
abbrev Sample (N1 N2 m n : ℕ) := Fin N1 × Fin N2 × Fin m × Fin n

noncomputable def angle {N : ℕ} (s : Fin N) : ℝ := 2 * Real.pi * ((s : ℕ) : ℝ) / N

/-- What the second angle part and `ehlich_zeller` must not lose. -/
structure NoLossF (zt zx fac1 fac2 an a2 e0 e1 e2 : Float64Val) : Prop where
  a : Kept (a2.val * (M.add_rn float64One (lit M (1 / 10 ^ 9))).val)
  b : Kept ((M.sub_rn fac2 float64One).val *
    (M.add_rn (M.mul_rn a2 (M.add_rn float64One (lit M (1 / 10 ^ 9)))) e0).val)
  c : Kept ((M.add_rn an (errA2 M fac2 a2 e0)).val * (M.add_rn float64One (lit M (1 / 10 ^ 11))).val)
  d : Kept (fac1.val * (M.add_rn (M.mul_rn (M.add_rn an (errA2 M fac2 a2 e0))
    (M.add_rn float64One (lit M (1 / 10 ^ 11)))) e0).val)
  ez1 : Kept (zx.val * (M.add_rn (M.add_rn (sampledArg M fac1 fac2 an a2 e0) float64Zero) e2).val)
  ez2 : Kept (zt.val * (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn (sampledArg M fac1 fac2 an a2 e0)
    float64Zero) e2)) e2) e1).val)
  ez3 : Kept ((M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn
    (sampledArg M fac1 fac2 an a2 e0) float64Zero) e2)) e2) e1)) e1).val * (ru1 M).val)

lemma one_plus {x : ℝ} (x0 : 1 / 10 ^ 11 ≤ x) (x1 : x ≤ 1 / 10 ^ 6) :
    (M.add_rn float64One (lit M x)).IsFin ∧ 1 + x / 2 ≤ (M.add_rn float64One (lit M x)).val := by
  have u0 := u_pos
  have u1 := u_small
  have xp : 0 ≤ x := le_trans (by positivity) x0
  have x30 : |x| ≤ 10 ^ 30 := by
    rw [abs_of_nonneg xp]; exact x1.trans (by norm_num)
  obtain ⟨lf, lv⟩ := lit_small M x30
  have l := rn_two M (x := x) (tiny (le_trans (by norm_num) x0))
  rw [← lv] at l
  have lhi : (lit M x).val ≤ 1 := by
    refine l.2.trans ?_
    have := mul_le_mul (show 1 + u ≤ 2 by linarith [u_lt_one]) x1 xp (by norm_num)
    exact this.trans (by norm_num)
  have llo : x * (1 - u) ≤ (lit M x).val := by rw [mul_comm]; exact l.1
  have l0 : 0 ≤ (lit M x).val := le_trans (mul_nonneg xp one_sub_u_nonneg) llo
  obtain ⟨f, v⟩ := add_ok M (a := float64One) (b := lit M x) trivial lf (by
    rw [val_float64One, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : 1 + (lit M x).val ≤ 2) (by norm_num))
  rw [val_float64One] at v
  have r := (rn_two M (x := 1 + (lit M x).val)
    (le_trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) (by linarith))).1
  rw [← v] at r
  refine ⟨f, le_trans ?_ r⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right llo 1) one_sub_u_nonneg)
  have h1 : u * u ≤ u := mul_le_of_le_one_right u0.le u_lt_one.le
  have h2 : 0 ≤ x * (u * u) * u := by positivity
  have ux : u ≤ x / 10 ^ 4 := by
    have : (1 : ℝ) / 10 ^ 15 ≤ x / 10 ^ 4 := by
      rw [le_div_iff₀ (by positivity)]; exact le_trans (by norm_num) x0
    exact u1.trans this
  have h3 : x * (2 * u) ≤ x * (1 / 10 ^ 6) := by
    refine mul_le_mul_of_nonneg_left ?_ xp
    norm_num at u1 ⊢; linarith
  nlinarith

/-- **The argument of line 638** is above `v + (fac2 - 1) Dd`. -/
lemma sampled_low {zt zx fac1 fac2 an a2 e0 e1 e2 : Float64Val} (nl : NoLossF M zt zx fac1 fac2 an a2 e0 e1 e2)
    (f : (sampledArg M fac1 fac2 an a2 e0).IsFin) (one1 : 1 ≤ fac1.val) (one2 : 1 ≤ fac2.val)
    (an0 : 0 ≤ an.val) (a20 : 0 ≤ a2.val) (e00 : 0 ≤ e0.val) :
    fac1.val * (((1 + 11 * u) * an.val + 96 / 100 * e0.val)
        + (fac2.val - 1) * ((1 + 12 * u) * a2.val + 96 / 100 * e0.val))
      ≤ (sampledArg M fac1 fac2 an a2 e0).val := by
  have u0 := u_pos
  have u1 := u_small
  have c0 := one_sub_u_nonneg
  unfold sampledArg at f ⊢
  have nl1 := nl.a
  have nl2 := nl.b
  have nl3 := nl.c
  have nl4 := nl.d
  unfold errA2 at f nl3 nl4 ⊢
  set k9 := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hk9
  set k11 := M.add_rn float64One (lit M (1 / 10 ^ 11)) with hk11
  set s := M.sub_rn fac2 float64One with hs
  set m := M.mul_rn a2 k9 with hm
  set q := M.add_rn m e0 with hq
  set er := M.mul_rn s q with her
  set t := M.add_rn an er with ht
  set w := M.mul_rn t k11 with hw
  set W := M.add_rn w e0 with hW
  obtain ⟨fac1f, Wf⟩ := mul_rn_isFin_args M f
  obtain ⟨wf, e0f⟩ := add_rn_isFin_args M Wf
  obtain ⟨tf, k11f⟩ := mul_rn_isFin_args M wf
  obtain ⟨anf, erf⟩ := add_rn_isFin_args M tf
  obtain ⟨sf, qf⟩ := mul_rn_isFin_args M erf
  obtain ⟨mf, -⟩ := add_rn_isFin_args M qf
  obtain ⟨a2f, k9f⟩ := mul_rn_isFin_args M mf
  obtain ⟨fac2f, -⟩ := sub_rn_isFin_args M sf
  have k9l : 1 + 1 / 10 ^ 9 / 2 ≤ k9.val := (one_plus M (x := 1 / 10 ^ 9) (by norm_num) (by norm_num)).2
  have k11l : 1 + 1 / 10 ^ 11 / 2 ≤ k11.val := (one_plus M (x := 1 / 10 ^ 11) le_rfl (by norm_num)).2
  have k90 : 0 ≤ k9.val := le_trans (by positivity) k9l
  have k110 : 0 ≤ k11.val := le_trans (by positivity) k11l
  have addlow : ∀ x y : Float64Val, x.IsFin → y.IsFin → (M.add_rn x y).IsFin → 0 ≤ x.val → 0 ≤ y.val →
      (1 - u) * (x.val + y.val) ≤ (M.add_rn x y).val := by
    intro x y xf yf xyf x0 y0
    rw [add_rn_val M xyf]
    exact rn_add_ge M (isFloat64Unbounded_val xf) (isFloat64Unbounded_val yf) (add_nonneg x0 y0)
  have mullow : ∀ x y : Float64Val, (M.mul_rn x y).IsFin → Kept (x.val * y.val) → 0 ≤ x.val → 0 ≤ y.val →
      (1 - u) * (x.val * y.val) ≤ (M.mul_rn x y).val := by
    intro x y xyf k x0 y0
    rw [mul_rn_val M xyf]
    exact rn_ge_kept M k (mul_nonneg x0 y0)
  have d0 : 0 ≤ fac2.val - 1 := by linarith
  have sl : (1 - u) * (fac2.val - 1) ≤ s.val := by
    have h := rn_add_ge M (a := fac2.val) (b := -1) (isFloat64Unbounded_val fac2f)
      (unbounded_neg isFloat64Unbounded_one) (by linarith)
    have e : s.val = M.rn (fac2.val + -1) := by
      rw [hs, sub_rn_val M sf, val_float64One, sub_eq_add_neg]
    rw [e, sub_eq_add_neg]; exact h
  have s0 : 0 ≤ s.val := le_trans (mul_nonneg c0 d0) sl
  have ml := mullow a2 k9 mf nl1 a20 k90
  rw [← hm] at ml
  have m0 : 0 ≤ m.val := le_trans (mul_nonneg c0 (mul_nonneg a20 k90)) ml
  have ql := addlow m e0 mf e0f qf m0 e00
  rw [← hq] at ql
  have q0 : 0 ≤ q.val := le_trans (mul_nonneg c0 (add_nonneg m0 e00)) ql
  have erl := mullow s q erf nl2 s0 q0
  rw [← her] at erl
  have er0 : 0 ≤ er.val := le_trans (mul_nonneg c0 (mul_nonneg s0 q0)) erl
  have tl := addlow an er anf erf tf an0 er0
  rw [← ht] at tl
  have t0 : 0 ≤ t.val := le_trans (mul_nonneg c0 (add_nonneg an0 er0)) tl
  have wl := mullow t k11 wf nl3 t0 k110
  rw [← hw] at wl
  have w0 : 0 ≤ w.val := le_trans (mul_nonneg c0 (mul_nonneg t0 k110)) wl
  have Wl := addlow w e0 wf e0f Wf w0 e00
  rw [← hW] at Wl
  have W0 : 0 ≤ W.val := le_trans (mul_nonneg c0 (add_nonneg w0 e00)) Wl
  have argl := mullow fac1 W f nl4 (le_trans zero_le_one one1) W0
  refine le_trans ?_ argl
  -- powers of (1 - u)
  have pw : ∀ k : ℕ, k ≤ 10 → 1 - 10 * u ≤ (1 - u) ^ k := by
    intro k hk
    refine le_trans ?_ (one_sub_u_pow_anti hk)
    have := bernoulli_one_sub_u 10
    push_cast at this; linarith
  have q1 : (1 - u) ^ 2 * (a2.val * k9.val + e0.val) ≤ q.val := by
    refine le_trans ?_ ql
    rw [pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    have h1 := mul_le_of_le_one_left e00 one_sub_u_le_one
    linarith [ml]
  have er1 : (1 - u) ^ 4 * ((fac2.val - 1) * (a2.val * k9.val + e0.val)) ≤ er.val := by
    refine le_trans ?_ erl
    have h := mul_le_mul sl q1 (mul_nonneg (one_sub_u_pow_nonneg 2) (add_nonneg (mul_nonneg a20 k90) e00)) s0
    have h2 := mul_le_mul_of_nonneg_left h c0
    exact le_trans (le_of_eq (by ring)) h2
  have t1 : (1 - u) * (an.val + er.val) ≤ t.val := tl
  have w1 : (1 - u) ^ 2 * (k11.val * (an.val + er.val)) ≤ w.val := by
    refine le_trans ?_ wl
    rw [pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    have := mul_le_mul_of_nonneg_right t1 k110
    exact le_trans (le_of_eq (by ring)) this
  have W1 : (1 - u) ^ 3 * (k11.val * (an.val + er.val)) + (1 - u) * e0.val ≤ W.val := by
    refine le_trans ?_ Wl
    have h := mul_le_mul_of_nonneg_left (add_le_add w1 (le_refl e0.val)) c0
    exact le_trans (le_of_eq (by ring)) h
  -- the margins
  have uu : u * u ≤ u / 10 ^ 7 := by
    have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 ^ 7 by norm_num at u1 ⊢; linarith) u0.le
    linarith
  have A : (1 + 2 * u) * (1 + 11 * u) * an.val ≤ (1 - u) * ((1 - u) ^ 3 * (k11.val * an.val)) := by
    have h1 : (1 + 2 * u) * (1 + 11 * u) ≤ (1 - 10 * u) * (1 + 1 / 10 ^ 11 / 2) := by
      have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
      nlinarith
    have h2 : (1 - 10 * u) * (1 + 1 / 10 ^ 11 / 2) ≤ (1 - u) ^ 4 * k11.val :=
      mul_le_mul (pw 4 (by norm_num)) k11l (by positivity) (one_sub_u_pow_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) an0
    exact h3.trans (le_of_eq (by ring))
  have B : (1 + 2 * u) * ((fac2.val - 1) * ((1 + 12 * u) * a2.val + 96 / 100 * e0.val))
      ≤ (1 - u) * ((1 - u) ^ 3 * (k11.val * er.val)) := by
    have k11one : 1 ≤ k11.val := le_trans (by norm_num) k11l
    have h0 : (1 - u) * ((1 - u) ^ 3 * er.val) ≤ (1 - u) * ((1 - u) ^ 3 * (k11.val * er.val)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (one_sub_u_pow_nonneg 3)) c0
      exact le_mul_of_one_le_left er0 k11one
    refine le_trans ?_ h0
    have h1 : (1 - u) ^ 8 * ((fac2.val - 1) * (a2.val * k9.val + e0.val)) ≤ (1 - u) * ((1 - u) ^ 3 * er.val) := by
      have h := mul_le_mul_of_nonneg_left er1 (one_sub_u_pow_nonneg 4)
      exact le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))
    refine le_trans ?_ h1
    have c1 : (1 + 2 * u) * (1 + 12 * u) ≤ (1 - u) ^ 8 * k9.val := by
      have h2 : (1 + 2 * u) * (1 + 12 * u) ≤ (1 - 10 * u) * (1 + 1 / 10 ^ 9 / 2) := by
        have us : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num
        nlinarith
      exact h2.trans (mul_le_mul (pw 8 (by norm_num)) k9l (by positivity) (one_sub_u_pow_nonneg _))
    have c2 : (1 + 2 * u) * (96 / 100) ≤ (1 - u) ^ 8 := by
      refine le_trans ?_ (pw 8 (by norm_num))
      norm_num at u1 ⊢; linarith
    have inner : (1 + 2 * u) * ((1 + 12 * u) * a2.val + 96 / 100 * e0.val)
        ≤ (1 - u) ^ 8 * (a2.val * k9.val + e0.val) := by
      have h3 := mul_le_mul_of_nonneg_right c1 a20
      have h4 := mul_le_mul_of_nonneg_right c2 e00
      have := add_le_add h3 h4
      exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    have := mul_le_mul_of_nonneg_left inner d0
    exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have E : (1 + 2 * u) * (96 / 100 * e0.val) ≤ (1 - u) * ((1 - u) * e0.val) := by
    have c : (1 + 2 * u) * (96 / 100) ≤ (1 - u) * (1 - u) := by
      rw [← pow_two]
      refine le_trans ?_ (pw 2 (by norm_num))
      norm_num at u1 ⊢; linarith
    have := mul_le_mul_of_nonneg_right c e00
    exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  set v := (1 + 11 * u) * an.val + 96 / 100 * e0.val with hv
  set dd := (fac2.val - 1) * ((1 + 12 * u) * a2.val + 96 / 100 * e0.val) with hdd
  have key : (1 + 2 * u) * (v + dd) ≤ (1 - u) * W.val := by
    have h := mul_le_mul_of_nonneg_left W1 c0
    refine le_trans ?_ h
    have := add_le_add (add_le_add A B) E
    refine le_trans (le_of_eq (by rw [hv]; ring)) (this.trans (le_of_eq (by ring)))
  have vd0 : 0 ≤ v + dd := by
    have h1 : 0 ≤ v := by
      rw [hv]; exact add_nonneg (mul_nonneg (by positivity) an0) (mul_nonneg (by norm_num) e00)
    have h2 : 0 ≤ dd := by
      rw [hdd]
      exact mul_nonneg d0 (add_nonneg (mul_nonneg (by positivity) a20) (mul_nonneg (by norm_num) e00))
    linarith
  have f10 : 0 ≤ fac1.val := le_trans zero_le_one one1
  have le : v + dd ≤ (1 - u) * W.val :=
    le_trans (le_mul_of_one_le_left vd0 (by linarith)) key
  refine (mul_le_mul_of_nonneg_left le f10).trans (le_of_eq ?_)
  ring

/-! ## Arithmetic of the factors, in a clean context -/

lemma u_le16 : u ≤ 2 / 10 ^ 16 := by rw [u_eq]; norm_num

private lemma uu_small : 0 ≤ u * u ∧ u * u ≤ u / 10 ^ 7 := by
  have u0 := u_pos
  refine ⟨mul_nonneg u0.le u0.le, ?_⟩
  have h : u ≤ 1 / 10 ^ 7 := u_le16.trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left h u0.le).trans (le_of_eq (by ring))

private lemma n_sum : 1 + 11 * u ≤ (1 + 1300 * u) * (1 - 1201 * u) := by
  have u0 := u_pos
  obtain ⟨q0, q1⟩ := uu_small
  have e : (1 + 1300 * u) * (1 - 1201 * u) = 1 + 99 * u - 1561300 * (u * u) := by ring
  rw [e]; linarith

private lemma n_A : (1 + 4000 * u) * (1 + 1300 * u) ≤ (1 - u) * (1 + 8900 * u) := by
  have u0 := u_pos
  obtain ⟨q0, q1⟩ := uu_small
  have e1 : (1 + 4000 * u) * (1 + 1300 * u) = 1 + 5300 * u + 5200000 * (u * u) := by ring
  have e2 : (1 - u) * (1 + 8900 * u) = 1 + 8899 * u - 8900 * (u * u) := by ring
  rw [e1, e2]; linarith

private lemma n_B : 1 + 4000 * u ≤ (1 - u) * ((1 + 8000 * u) * (1 - 1201 * u)) := by
  have u0 := u_pos
  obtain ⟨q0, q1⟩ := uu_small
  have e : (1 - u) * ((1 + 8000 * u) * (1 - 1201 * u))
      = 1 + 6798 * u - 9614799 * (u * u) + 9608000 * (u * u * u) := by ring
  have c : 0 ≤ u * u * u := mul_nonneg q0 u0.le
  rw [e]; linarith

private lemma combine {NS NO N X ez out s : ℝ} (tri : N ≤ NS + NO) (inS : NS ≤ (1 + 1300 * u) * X) (X0 : 0 ≤ X)
    (low : (1 + 8900 * u) * X ≤ ez) (inO : (1 + 8000 * u) * NO * (1 - 1201 * u) ≤ out) (NO0 : 0 ≤ NO)
    (sum : (1 - u) * (ez + out) ≤ s) : (1 + 4000 * u) * N ≤ s := by
  have u0 := u_pos
  have k : (0 : ℝ) ≤ 1 + 4000 * u := by linarith
  have A : (1 + 4000 * u) * NS ≤ (1 - u) * ez := by
    have h1 := mul_le_mul_of_nonneg_left inS k
    have h2 := mul_le_mul_of_nonneg_left low one_sub_u_nonneg
    have h3 := mul_le_mul_of_nonneg_right n_A X0
    rw [← mul_assoc] at h1 h2
    exact h1.trans (h3.trans h2)
  have B : (1 + 4000 * u) * NO ≤ (1 - u) * out := by
    have h1 := mul_le_mul_of_nonneg_left inO one_sub_u_nonneg
    have h2 := mul_le_mul_of_nonneg_right n_B NO0
    refine h2.trans (le_trans (le_of_eq (by ring)) h1)
  refine (mul_le_mul_of_nonneg_left tri k).trans (le_trans ?_ sum)
  rw [mul_add, mul_add]
  exact add_le_add A B

/-- A part `S'` of a `weighted` sum, with the factor of the cut errors. -/
private lemma part_sum {S S' : Finset (Fin nh)} (hS : S' ⊆ S) {g : Fin nh → ℝ} (g0 : ∀ h ∈ S, 0 ≤ g h) {r : ℝ}
    (r0 : 0 ≤ r) (low : (1 - 1201 * u) * ∑ h ∈ S, (weight D h).val * g h ≤ r) :
    0 ≤ ∑ h ∈ S', (weight D h).val * ((1 + 11 * u) * g h) ∧
      ∑ h ∈ S', (weight D h).val * ((1 + 11 * u) * g h) ≤ (1 + 1300 * u) * r := by
  have u0 := u_pos
  have term : ∀ h ∈ S, 0 ≤ (weight D h).val * g h := fun h hh => mul_nonneg (weight_nonneg D h) (g0 h hh)
  have e : ∑ h ∈ S', (weight D h).val * ((1 + 11 * u) * g h)
      = (1 + 11 * u) * ∑ h ∈ S', (weight D h).val * g h := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  have mono : ∑ h ∈ S', (weight D h).val * g h ≤ ∑ h ∈ S, (weight D h).val * g h :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun h hh _ => term h hh
  have n0 : 0 ≤ ∑ h ∈ S', (weight D h).val * g h := Finset.sum_nonneg fun h hh => term h (hS hh)
  have k : (0 : ℝ) ≤ 1 + 11 * u := by linarith
  rw [e]
  refine ⟨mul_nonneg k n0, ?_⟩
  have X0 : 0 ≤ ∑ h ∈ S, (weight D h).val * g h := Finset.sum_nonneg term
  have h1 := mul_le_mul_of_nonneg_left mono k
  have h2 := mul_le_mul_of_nonneg_right n_sum X0
  have h3 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 + 1300 * u by linarith)
  rw [mul_assoc] at h2
  exact h1.trans (h2.trans h3)

/-- Step 6: the field of the sampled labels at the nodes, for all angles. -/
private lemma field_at_nodes (p : Fin 4) (S' : Finset (Fin nh)) (J Lm : ℕ)
    (hJ : ∀ h ∈ S', ((D.beta h).1 - (D.beta h).2).natAbs ≤ J) (hLm : ∀ h ∈ S', (D.beta h).2.natAbs ≤ Lm)
    {N1 N2 m n : ℕ} (hN1 : 2 * J < N1) (hN2 : 2 * Lm < N2) {fac1 fac2 : ℝ} (f1 : angleFactor J N1 ≤ fac1)
    (f2 : angleFactor Lm N2 ≤ fac2) (A : Fin m → Fin n → Fin nh → Fin 24 → ℂ)
    (V dv : Sample N1 N2 m n → Fin (partSize p) → Float64Val) {an a2 e0 w : ℝ} (an0 : 0 ≤ an) (a20 : 0 ≤ a2)
    (e00 : 0 ≤ e0) (peakV : ∀ s, Real.sqrt (∑ i, (V s i).val ^ 2) ≤ (1 + 11 * u) * an)
    (peakD : ∀ s, Real.sqrt (∑ i, (dv s i).val ^ 2) ≤ (1 + 11 * u) * a2)
    (good : ∀ s : Sample N1 N2 m n, ‖(WithLp.toLp 2 fun i => (V s i).val : EuclideanSpace ℝ (Fin (partSize p)))
      - field D S' p (A s.2.2.1 s.2.2.2) (angle s.1) (angle s.2.1)‖ ≤ 96 / 100 * e0)
    (F0 : Fin m → Fin n → ℝ → EuclideanSpace ℝ (Fin (partSize p)))
    (goodD : ∀ s : Sample N1 N2 m n, ‖(WithLp.toLp 2 fun i => (dv s i).val : EuclideanSpace ℝ (Fin (partSize p)))
      - (field D S' p (A s.2.2.1 s.2.2.2) (angle s.1) (angle s.2.1) - F0 s.2.2.1 s.2.2.2 (angle s.1))‖
        ≤ 96 / 100 * e0)
    (arg : fac1 * (((1 + 11 * u) * an + 96 / 100 * e0) + (fac2 - 1) * ((1 + 12 * u) * a2 + 96 / 100 * e0)) ≤ w)
    (r : Fin m) (t : Fin n) (β1 β2 : ℝ) : ‖field D S' p (A r t) β1 β2‖ ≤ w := by
  have u0 := u_pos
  set v := (1 + 11 * u) * an + 96 / 100 * e0 with hv
  set dd := (1 + 12 * u) * a2 + 96 / 100 * e0 with hdd
  have norm_vec : ∀ X : Fin (partSize p) → Float64Val,
      ‖(WithLp.toLp 2 fun i => (X i).val : EuclideanSpace ℝ (Fin (partSize p)))‖
        = Real.sqrt (∑ i, (X i).val ^ 2) := by
    intro X
    rw [EuclideanSpace.norm_eq]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
  have sv : ∀ i < N1, ∀ j < N2, ‖field D S' p (A r t) (2 * Real.pi * i / N1) (2 * Real.pi * j / N2)‖ ≤ v := by
    intro i hi j hj
    have g : ‖(WithLp.toLp 2 fun k => (V (⟨i, hi⟩, ⟨j, hj⟩, r, t) k).val : EuclideanSpace ℝ (Fin (partSize p)))
        - field D S' p (A r t) (2 * Real.pi * i / N1) (2 * Real.pi * j / N2)‖ ≤ 96 / 100 * e0 :=
      good (⟨i, hi⟩, ⟨j, hj⟩, r, t)
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ g)
    rw [norm_vec]
    exact peakV _
  have sD : ∀ i < N1, ∀ j < N2, ‖field D S' p (A r t) (2 * Real.pi * i / N1) (2 * Real.pi * j / N2)
      - F0 r t (2 * Real.pi * i / N1)‖ ≤ dd := by
    intro i hi j hj
    have g : ‖(WithLp.toLp 2 fun k => (dv (⟨i, hi⟩, ⟨j, hj⟩, r, t) k).val : EuclideanSpace ℝ (Fin (partSize p)))
        - (field D S' p (A r t) (2 * Real.pi * i / N1) (2 * Real.pi * j / N2) - F0 r t (2 * Real.pi * i / N1))‖
          ≤ 96 / 100 * e0 :=
      goodD (⟨i, hi⟩, ⟨j, hj⟩, r, t)
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ g)
    have h12 : (1 + 11 * u) * a2 ≤ (1 + 12 * u) * a2 := mul_le_mul_of_nonneg_right (by linarith) a20
    rw [norm_vec]
    exact (peakD _).trans h12
  have ab := angle_bound (F := field D S' p (A r t)) (F0 := F0 r t) hN1 hN2
    (fun g b => field_trig1 D S' p (A r t) hJ g b) (fun g b => field_trig2 D S' p (A r t) hLm g b) sv sD β1 β2
  refine ab.trans (le_trans ?_ arg)
  have v0 : 0 ≤ v := by
    rw [hv]; exact add_nonneg (mul_nonneg (by linarith) an0) (mul_nonneg (by norm_num) e00)
  have d0 : 0 ≤ dd := by
    rw [hdd]; exact add_nonneg (mul_nonneg (by linarith) a20) (mul_nonneg (by norm_num) e00)
  have l1 := one_le_angleFactor hN2
  have l2 := one_le_angleFactor hN1
  refine mul_le_mul f1 (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) d0)) ?_
    (le_trans zero_le_one (l2.trans f1))
  exact add_nonneg v0 (mul_nonneg (by linarith) d0)

/-- The two series that are cut, summed over labels. -/
private lemma field_cut (H : Run M D P T C zt zx czT czX hn L a) {S S' : Finset (Fin nh)} (hS : S' ⊆ S) (p : Fin 4)
    (ft : ∀ h ∈ S, ((L h).fTq p).IsFin) (fx : ∀ h ∈ S, ((L h).fXq p).IsFin) (α1 α2 : ℝ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖field D S' p (fun h c => a h c x y) α1 α2
          - field D S' p (fun h c => ChebyshevCut.chebCut P.nt (fun t => a h c t y) x) α1 α2‖
        ≤ ∑ h ∈ S', (weight D h).val * ((1 + 11 * u) * ((L h).fTq p).val) ∧
      ‖field D S' p (fun h c => a h c x y) α1 α2
          - field D S' p (fun h c => ChebyshevCut.chebCut P.nx (fun t => a h c x t) y) α1 α2‖
        ≤ ∑ h ∈ S', (weight D h).val * ((1 + 11 * u) * ((L h).fXq p).val) := by
  intro x hx y hy
  rw [field_sub, field_sub]
  constructor
  · refine (field_norm D S' p _ α1 α2).trans (Finset.sum_le_sum fun h hh => ?_)
    exact mul_le_mul_of_nonneg_left (label_cut M D H h p (ft h (hS hh)) (fx h (hS hh)) x hx y hy).1
      (weight_nonneg D h)
  · refine (field_norm D S' p _ α1 α2).trans (Finset.sum_le_sum fun h hh => ?_)
    exact mul_le_mul_of_nonneg_left (label_cut M D H h p (ft h (hS hh)) (fx h (hS hh)) x hx y hy).2
      (weight_nonneg D h)

/-- Step 7: from the nodes to the sub-cell. -/
private lemma field_two_var (p : Fin 4) (S' : Finset (Fin nh)) (b : Fin nh → Fin 24 → ℝ → ℝ → ℂ) {nt nx m n : ℕ}
    (y1 : Fin m → ℝ) (y2 : Fin n → ℝ) {c1 c2 w E1 E2 : ℝ} (S1 : Samples nt y1 c1) (S2 : Samples nx y2 c2)
    (b1 : ∀ i, |y1 i| ≤ 1) (b2 : ∀ j, |y2 j| ≤ 1) (α1 α2 : ℝ)
    (cut : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖field D S' p (fun h c => b h c x y) α1 α2
          - field D S' p (fun h c => ChebyshevCut.chebCut nt (fun t => b h c t y) x) α1 α2‖ ≤ E1 ∧
      ‖field D S' p (fun h c => b h c x y) α1 α2
          - field D S' p (fun h c => ChebyshevCut.chebCut nx (fun t => b h c x t) y) α1 α2‖ ≤ E2)
    (nodes : ∀ i j, ‖field D S' p (fun h c => b h c (y1 i) (y2 j)) α1 α2‖ ≤ w) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) (hη : η ∈ Set.Icc (-1 : ℝ) 1) :
    ‖field D S' p (fun h c => b h c ξ η) α1 α2‖ ≤ (((w + E2) * c2 + E2) + E1) * c1 + E1 :=
  two_var (n1 := nt) (n2 := nx) (y1 := y1) (y2 := y2) (c1 := c1) (c2 := c2) (v := w) (E1 := E1) (E2 := E2) S1 S2
    (fun i => abs_le.1 (b1 i)) (fun j => abs_le.1 (b2 j))
    (fun x y => field D S' p (fun h c => b h c x y) α1 α2)
    (fun x y => field D S' p (fun h c => ChebyshevCut.chebCut nt (fun t => b h c t y) x) α1 α2)
    (fun x y => field D S' p (fun h c => ChebyshevCut.chebCut nx (fun t => b h c x t) y) α1 α2)
    (fun y _ => field_poly D S' p (fun h c x => ChebyshevCut.chebCut nt (fun t => b h c t y) x)
      (fun _ _ => chebCut_poly _ _) α1 α2)
    (fun x _ => field_poly D S' p (fun h c y => ChebyshevCut.chebCut nx (fun t => b h c x t) y)
      (fun _ _ => chebCut_poly _ _) α1 α2)
    (fun x hx y hy => (cut x hx y hy).1) (fun x hx y hy => (cut x hx y hy).2) nodes hξ hη

/-- The labels that are not sampled. -/
private lemma field_out (H : Run M D P T C zt zx czT czX hn L a) {O O' : Finset (Fin nh)} (hO : O' ⊆ O)
    (p : Fin 4) (fb : ∀ h ∈ O, ((L h).boundH p).IsFin) {r : ℝ}
    (outl : (1 - 1201 * u) * ∑ h ∈ O, (weight D h).val * ((L h).boundH p).val ≤ r)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) (hη : η ∈ Set.Icc (-1 : ℝ) 1) (α1 α2 : ℝ) :
    (1 + 8000 * u) * ‖field D O' p (fun h c => a h c ξ η) α1 α2‖ * (1 - 1201 * u) ≤ r := by
  have u0 := u_pos
  have small : (0 : ℝ) ≤ 1 - 1201 * u := by
    have := u_le16
    norm_num at this ⊢; linarith
  have key : (1 + 8000 * u) * ‖field D O' p (fun h c => a h c ξ η) α1 α2‖
      ≤ ∑ h ∈ O, (weight D h).val * ((L h).boundH p).val := by
    refine (mul_le_mul_of_nonneg_left (field_norm D O' p _ α1 α2) (by linarith)).trans ?_
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun h hh => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hO fun h hh _ =>
      mul_nonneg (weight_nonneg D h) ((nn_label M D H h p).2.2.2 (fb h hh)))
    have lb := label_bound M D H.ok (h := h) H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct
      H.hcx H.hhn (H.hL h) (a h) (H.step1t h) (H.step1x h) (H.step4 h) (H.noloss h) p (fb h (hO hh)) ξ hξ η hη
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left lb (weight_nonneg D h)
  have h1 := mul_le_mul_of_nonneg_right key small
  exact h1.trans ((mul_comm _ _).le.trans outl)

/-- **The first bound of a field** (`field_bound` when `single` is false). -/
theorem field_first (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) (p : Fin 4)
    (S S' O O' : Finset (Fin nh)) (hS : S' ⊆ S) (hO : O' ⊆ O) (dis : Disjoint S' O')
    (J Lm : ℕ) (hJ : ∀ h ∈ S', ((D.beta h).1 - (D.beta h).2).natAbs ≤ J) (hLm : ∀ h ∈ S', (D.beta h).2.natAbs ≤ Lm)
    {N1 N2 : ℕ} (hN1 : 2 * J < N1) (hN2 : 2 * Lm < N2)
    {fac1 fac2 : Float64Val} (f1 : angleFactor J N1 ≤ fac1.val) (f2 : angleFactor Lm N2 ≤ fac2.val)
    (V dv : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) → Fin (partSize p) → Float64Val)
    {an a2 : Float64Val} (han : an ∈ peakRss M V) (ha2 : a2 ∈ peakRss M dv)
    (keptV : ∀ s i, Kept ((V s i).val * (V s i).val)) (keptD : ∀ s i, Kept ((dv s i).val * (dv s i).val))
    {e0 e1 e2 out : Float64Val}
    (h1 : e1 ∈ weighted M D S (fun h => (L h).fTq p)) (h2 : e2 ∈ weighted M D S (fun h => (L h).fXq p))
    (hout : out ∈ weighted M D O (fun h => (L h).boundH p))
    (good : e0.IsFin → ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖(WithLp.toLp 2 fun i => (V s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - field D S' p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)‖
        ≤ 96 / 100 * e0.val)
    (goodD : ∃ F0 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin (partSize p)), e0.IsFin →
      ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖(WithLp.toLp 2 fun i => (dv s i).val : EuclideanSpace ℝ (Fin (partSize p)))
        - (field D S' p (fun h c => a h c (yT M D czT s.2.2.1) (yH D hn s.2.2.2)) (angle s.1) (angle s.2.1)
          - F0 (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1))‖ ≤ 96 / 100 * e0.val)
    (nl : NoLossF M zt zx fac1 fac2 an a2 e0 e1 e2)
    (fin : (fieldFirst M zt zx fac1 fac2 an a2 e0 e1 e2 out).IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 4000 * u) * ‖field D (S' ∪ O') p (fun h c => a h c ξ η) α1 α2‖
        ≤ (fieldFirst M zt zx fac1 fac2 an a2 e0 e1 e2 out).val := by
  intro ξ hξ η hη α1 α2
  -- finiteness
  unfold fieldFirst at fin ⊢
  obtain ⟨ezf, outf⟩ := add_rn_isFin_args M fin
  have ezf' := ezf
  unfold ez at ezf'
  obtain ⟨g6, -⟩ := mul_rn_isFin_args M ezf'
  obtain ⟨g5, e1f⟩ := add_rn_isFin_args M g6
  obtain ⟨-, g4⟩ := mul_rn_isFin_args M g5
  obtain ⟨g3, -⟩ := add_rn_isFin_args M g4
  obtain ⟨g2, e2f⟩ := add_rn_isFin_args M g3
  obtain ⟨-, g1⟩ := mul_rn_isFin_args M g2
  obtain ⟨g0, -⟩ := add_rn_isFin_args M g1
  obtain ⟨argf, -⟩ := add_rn_isFin_args M g0
  have argf' := argf
  unfold sampledArg at argf'
  obtain ⟨-, Wf⟩ := mul_rn_isFin_args M argf'
  obtain ⟨wf, e0f⟩ := add_rn_isFin_args M Wf
  obtain ⟨tf, -⟩ := mul_rn_isFin_args M wf
  obtain ⟨anf, erf⟩ := add_rn_isFin_args M tf
  unfold errA2 at erf
  obtain ⟨-, qf⟩ := mul_rn_isFin_args M erf
  obtain ⟨mf, -⟩ := add_rn_isFin_args M qf
  obtain ⟨a2f, -⟩ := mul_rn_isFin_args M mf
  have ten : partSize p + 1 ≤ 10 := by fin_cases p <;> simp [partSize]
  have peakV := peak_low M ten han anf keptV
  have peakD := peak_low M ten ha2 a2f keptD
  have s0 : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) :=
    (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by unfold nodeCount; omega⟩, ⟨0, by unfold nodeCount; omega⟩)
  have an0 := (peakV s0).1
  have a20 := (peakD s0).1
  have e00 : 0 ≤ e0.val := by
    have := le_trans (norm_nonneg _) (good e0f s0)
    linarith
  -- the sums
  obtain ⟨ft, e10, e1l⟩ := weighted_low M D many S (fun h _ => (nn_label M D H h p).1) h1 e1f
  obtain ⟨fx, e20, e2l⟩ := weighted_low M D many S (fun h _ => (nn_label M D H h p).2.1) h2 e2f
  obtain ⟨fb, out0, outl⟩ := weighted_low M D many O (fun h _ => (nn_label M D H h p).2.2) hout outf
  obtain ⟨c1, c2, S1, S2, bt, bx, c10, c20, c1zt, c12⟩ :=
    sampling M D H.ok H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct H.hcx H.hhn
  have one1 : 1 ≤ fac1.val := le_trans (one_le_angleFactor hN1) f1
  have one2 : 1 ≤ fac2.val := le_trans (one_le_angleFactor hN2) f2
  have arg := sampled_low M nl argf one1 one2 an0 a20 e00
  -- the field at the nodes, all angles
  obtain ⟨F0, gD⟩ := goodD
  have at_nodes := field_at_nodes D p S' J Lm hJ hLm hN1 hN2 f1 f2
    (fun r t h c => a h c (yT M D czT r) (yH D hn t)) V dv an0 a20 e00 (fun s => (peakV s).2) (fun s => (peakD s).2)
    (good e0f) (fun r t β => F0 (yT M D czT r) (yH D hn t) β) (gD e0f) arg
  have w0 : 0 ≤ (sampledArg M fac1 fac2 an a2 e0).val := le_trans (norm_nonneg _)
    (at_nodes ⟨0, by unfold nodeCount; omega⟩ ⟨0, by unfold nodeCount; omega⟩ 0 0)
  -- the field on the sub-cell
  have cut := field_cut M D H hS p ft fx α1 α2
  have main := field_two_var D p S' a (yT M D czT) (yH D hn) S1 S2 bt bx α1 α2 cut
    (fun i j => at_nodes i j α1 α2) hξ hη
  obtain ⟨E10, E1l⟩ := part_sum D hS (g := fun h => ((L h).fTq p).val)
    (fun h hh => (nn_label M D H h p).1.2 (ft h hh)) e10 e1l
  obtain ⟨E20, E2l⟩ := part_sum D hS (g := fun h => ((L h).fXq p).val)
    (fun h hh => (nn_label M D H h p).2.1.2 (fx h hh)) e20 e2l
  have zt0 : 0 ≤ zt.val := le_trans zero_le_one H.testT.2
  have zx0 : 0 ≤ zx.val := le_trans zero_le_one H.testX.2
  have K1 : (1 : ℝ) ≤ 1 + 1300 * u := by have := u_pos; linarith
  have all := two_var_le (V := (sampledArg M fac1 fac2 an a2 e0).val) w0 E10 E20 E1l E2l K1 c10 c20 c1zt c12
    zt0 zx0 e10 e20
  have low := ez_low M (zt := zt) (zx := zx) (v := sampledArg M fac1 fac2 an a2 e0) (rnd := float64Zero)
    (e1 := e1) (e2 := e2) ezf H.testT.2 H.testX.2 w0 (le_of_eq rfl) e10 e20 nl.ez1 nl.ez2 nl.ez3
  have zero : (float64Zero : Float64Val).val = 0 := rfl
  rw [zero, add_zero] at low
  have X0 : 0 ≤ zt.val * (zx.val * ((sampledArg M fac1 fac2 an a2 e0).val + e2.val) + e2.val + e1.val) + e1.val :=
    add_nonneg (mul_nonneg zt0 (add_nonneg (add_nonneg (mul_nonneg zx0 (add_nonneg w0 e20)) e20) e10)) e10
  -- the labels that are not sampled
  have inO := field_out M D H hO p fb outl hξ hη α1 α2
  -- together
  have split : field D (S' ∪ O') p (fun h c => a h c ξ η) α1 α2
      = field D S' p (fun h c => a h c ξ η) α1 α2 + field D O' p (fun h c => a h c ξ η) α1 α2 := by
    ext i
    simp only [field, PiLp.add_apply, WithLp.ofLp_toLp]
    rw [Finset.sum_union dis]
  have tri : ‖field D (S' ∪ O') p (fun h c => a h c ξ η) α1 α2‖
      ≤ ‖field D S' p (fun h c => a h c ξ η) α1 α2‖ + ‖field D O' p (fun h c => a h c ξ η) α1 α2‖ := by
    rw [split]; exact norm_add_le _ _
  have ez0 : 0 ≤ (ez M zt zx (sampledArg M fac1 fac2 an a2 e0) float64Zero e1 e2).val :=
    le_trans (mul_nonneg (by have := u_pos; linarith) X0) low
  have sum := rn_add_ge M (isFloat64Unbounded_val ezf) (isFloat64Unbounded_val outf) (add_nonneg ez0 out0)
  rw [← add_rn_val M fin] at sum
  exact combine tri (main.trans all) X0 low inO (norm_nonneg _) sum

#print axioms field_first

end bounds.second_model_suprema.SubCell
