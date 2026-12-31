import Audit.bounds.SubCellEig

/-!
# `_sub_cell_suprema`, step 9: the roundings of `lam_bound` and of the norm

`lamArg` is the argument of `form` in `lam_bound`, `lamOuter` its result. The number `spread` pays for the error of
`extreme_eigenvalues` in `lamArg` and for the roundings in `lamOuter`. `*_notLow` say that a sum is never `-∞`: the
cut `clamp(min=0)` would hide it.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

/-! ## Never `-∞` -/

lemma max_spec {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ Assume.torch.max x) (f : r.IsFin)
    (nl : ∀ i, x i ≠ .negInf) (i : Fin n) : (x i).IsFin ∧ (x i).val ≤ r.val := by
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin f
  have le : (x i).le (.finite b hb) := by
    rcases h.2 with e | e
    · cases e
    · exact e i
  have n := nl i
  rcases hx : x i with ⟨y, hy⟩ | _ | _ | _
  · rw [hx] at le; exact ⟨trivial, le⟩
  · rw [hx] at le; exact le.elim
  · exact absurd hx n
  · rw [hx] at le; exact le.elim

lemma maximum_spec {a b r : Float64Val} (h : r ∈ Assume.torch.maximum a b) (f : r.IsFin) (na : a ≠ .negInf)
    (nb : b ≠ .negInf) : a.IsFin ∧ b.IsFin ∧ a.val ≤ r.val ∧ b.val ≤ r.val ∧ (r = a ∨ r = b) := by
  have nl : ∀ i, (![a, b] : Fin 2 → Float64Val) i ≠ .negInf := by intro i; fin_cases i <;> assumption
  have h0 := max_spec h f nl 0
  have h1 := max_spec h f nl 1
  refine ⟨h0.1, h1.1, h0.2, h1.2, ?_⟩
  obtain ⟨⟨i, hi⟩, -⟩ := h
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

variable (M : ArithModel)

lemma add_notLow {a b : Float64Val} (ha : a ≠ .negInf) (hb : NonNegOrInf b) : M.add_rn a b ≠ .negInf := by
  rw [M.add_rn_eq]
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · rcases b with ⟨y, hy⟩ | _ | _ | _
    · have y0 : 0 ≤ y := hb.2 trivial
      simp only [ieeeAdd, roundRNVal]
      split_ifs with h1 h2
      · simp
      · simp
      · exfalso
        refine h1 (abs_le.2 ⟨?_, ?_⟩)
        · have h3 : M.rn x ≤ M.rn (x + y) := rn_mono M (by linarith)
          rw [rn_of_isFloat64 M hx] at h3
          exact (abs_le.1 hx.2).1.trans h3
        · have h3 : M.rn (x + y) ≤ M.rn 0 := rn_mono M (not_lt.1 h2)
          rw [rn_zero] at h3
          exact h3.trans omegaMax_nonneg
    · simp [ieeeAdd]
    · exact absurd rfl hb.1
    · simp [ieeeAdd]
  · rcases b with ⟨y, hy⟩ | _ | _ | _ <;> simp [ieeeAdd]
  · exact absurd rfl ha
  · rcases b with ⟨y, hy⟩ | _ | _ | _ <;> simp [ieeeAdd]

/-- A product with a number between 0 and 2 of a number that is not far below 0. -/
lemma mul_notLow {a k : Float64Val} (ha : a ≠ .negInf) (low : a.IsFin → -1 ≤ a.val) (kf : k.IsFin) (k0 : 0 < k.val)
    (k2 : k.val ≤ 2) : M.mul_rn a k ≠ .negInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin kf
  change 0 < y at k0
  change y ≤ 2 at k2
  rw [M.mul_rn_eq]
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · have x1 : -1 ≤ x := low trivial
    simp only [ieeeMul, roundRNVal]
    split_ifs with h1 h2
    · simp
    · simp
    · exfalso
      refine h1 (fin_rn M ?_)
      have h3 : -2 ≤ x * y := by nlinarith
      rw [abs_le]
      exact ⟨le_trans (by norm_num) h3, le_trans (not_lt.1 h2) (by positivity)⟩
  · simp [ieeeMul, k0.ne', k0]
  · exact absurd rfl ha
  · simp [ieeeMul]

lemma abs_isFin {x : Float64Val} (h : x.abs.IsFin) : x.IsFin ∧ x.abs.val = |x.val| := by
  rcases x with ⟨y, hy⟩ | _ | _ | _
  · exact ⟨trivial, rfl⟩
  all_goals exact h.elim

/-- If `|a| + |b|` is finite, so are `a + b` and `a - b`. -/
lemma fin_of_abs {a b : Float64Val} (h : (M.add_rn a.abs b.abs).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).IsFin ∧ (M.sub_rn a b).IsFin := by
  obtain ⟨h1, h2⟩ := add_rn_isFin_args M h
  obtain ⟨af, av⟩ := abs_isFin h1
  obtain ⟨bf, bv⟩ := abs_isFin h2
  have o := ((add_rn_isFin_iff M).1 h).2.2
  rw [av, bv] at o
  have top : M.rn (|a.val| + |b.val|) ≤ omegaMax := (le_abs_self _).trans o
  have key : ∀ y : ℝ, |y| ≤ |a.val| + |b.val| → |M.rn y| ≤ omegaMax := by
    intro y hy
    have y1 := abs_le.1 hy
    rw [abs_le]
    refine ⟨?_, (rn_mono M y1.2).trans top⟩
    have h3 := rn_mono M y1.1
    rw [rn_neg] at h3
    linarith
  exact ⟨af, bf, (add_rn_isFin_iff M).2 ⟨af, bf, key _ (abs_add_le _ _)⟩,
    (sub_rn_isFin_iff M).2 ⟨af, bf, key _ (abs_sub _ _)⟩⟩

lemma hundred_tiny {n : ℕ} (n1 : n ≤ 298) : (100 : ℝ) * (1 / 10 ^ 300) ≤ 1 / 10 ^ n := by
  have e : (10 : ℝ) ^ 300 = 100 * 10 ^ 298 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_add]
  have h : (100 : ℝ) * (1 / 10 ^ 300) = 1 / 10 ^ 298 := by rw [e]; field_simp
  rw [h]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) n1)

/-! ## `spread` -/

/-- `spread`, line 653: `2e-7` times the sum of the two moduli. -/
noncomputable def spreadN (la mu : Float64Val) : Float64Val :=
  M.mul_rn (lit M (2 / 10 ^ 7)) (M.add_rn la.abs mu.abs)

lemma nn_lit {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 10 ^ 30) : NonNegOrInf (lit M x) := by
  obtain ⟨f, v⟩ := lit_small M (x := x) (by rwa [abs_of_nonneg x0])
  exact nonNegOrInf_of_fin f (by rw [v]; exact rn_nonneg M x0)

lemma nn_spread (la mu : Float64Val) : NonNegOrInf (spreadN M la mu) :=
  nonNegOrInf_mul_rn M (nn_lit M (by positivity) (by norm_num))
    (nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _))

lemma spread_val {la mu : Float64Val} (f : (spreadN M la mu).IsFin) :
    la.IsFin ∧ mu.IsFin ∧ (M.add_rn la mu).IsFin ∧ (M.sub_rn la mu).IsFin ∧
      199 / 10 ^ 9 * (|la.val| + |mu.val|) - 1 / 10 ^ 300 ≤ (spreadN M la mu).val ∧
      (spreadN M la mu).val ≤ 201 / 10 ^ 9 * (|la.val| + |mu.val|) + 1 / 10 ^ 300 := by
  have f' := f
  unfold spreadN at f' ⊢
  obtain ⟨kf, sf⟩ := mul_rn_isFin_args M f'
  obtain ⟨laf, muf, plus, minus⟩ := fin_of_abs M sf
  refine ⟨laf, muf, plus, minus, ?_⟩
  obtain ⟨h1, h2⟩ := add_rn_isFin_args M sf
  have e1 := add_rn_rel_err M sf
  have e2 := mul_rn_abs_err M f'
  rw [(abs_isFin h1).2, (abs_isFin h2).2] at e1
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 6 := u_le16.trans (by norm_num)
  have eta := eta_tiny
  have k := rn_two M (x := 2 / 10 ^ 7) (tiny (by norm_num))
  rw [← (lit_small M (x := 2 / 10 ^ 7) (by rw [abs_of_nonneg (by positivity)]; norm_num)).2] at k
  set A := |la.val| + |mu.val| with hA
  have A0 : 0 ≤ A := by positivity
  set A' := (M.add_rn la.abs mu.abs).val
  set c := (lit M (2 / 10 ^ 7)).val
  set s := (M.mul_rn (lit M (2 / 10 ^ 7)) (M.add_rn la.abs mu.abs)).val
  rw [abs_of_nonneg A0] at e1
  have a1 := abs_le.1 e1
  have uA : u * A ≤ 1 / 10 ^ 6 * A := mul_le_mul_of_nonneg_right u1 A0
  have c1 : 1999 / 10 ^ 10 ≤ c := le_trans (by norm_num at u1 ⊢; linarith) k.1
  have c2 : c ≤ 2001 / 10 ^ 10 := le_trans k.2 (by norm_num at u1 ⊢; linarith)
  have A1 : 0 ≤ A' := by norm_num at uA; linarith
  have p1 : 1999 / 10 ^ 10 * A' ≤ c * A' := mul_le_mul_of_nonneg_right c1 A1
  have p2 : c * A' ≤ 2001 / 10 ^ 10 * A' := mul_le_mul_of_nonneg_right c2 A1
  have p0 : 0 ≤ c * A' := le_trans (by positivity) p1
  rw [abs_of_nonneg p0] at e2
  have up : u * (c * A') ≤ 1 / 10 ^ 6 * (c * A') := mul_le_mul_of_nonneg_right u1 p0
  have a2 := abs_le.1 e2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 300 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  rw [← hη] at eta ⊢
  norm_num at uA up p1 p2 ⊢
  constructor
  · linarith only [a2.1, up, p1, a1.1, uA, eta, η0, A0]
  · linarith only [a2.2, up, p2, a1.2, uA, eta, η0, A0]

/-! ## Halving -/

lemma two_inv : (M.div_rn float64One (lit M 2)).IsFin ∧ (M.div_rn float64One (lit M 2)).val = 1 / 2 := by
  obtain ⟨tf, tv⟩ := two_lit M
  have h : M.rn (1 / 2) = 1 / 2 := by
    rw [rn_of_unbounded M]; exact ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  have f : (M.div_rn float64One (lit M 2)).IsFin := by
    rw [div_rn_finite M (show float64One.IsFin from trivial) tf (by rw [tv]; norm_num), roundRNVal_isFin_iff, val_float64One, tv, h]
    exact le_trans (by rw [abs_of_nonneg (by norm_num)]; norm_num) one_le_omegaMax
  refine ⟨f, ?_⟩
  rw [div_rn_val M (show float64One.IsFin from trivial) tf f, val_float64One, tv, h]

lemma halve {x : Float64Val} (h : (tdivN M x (lit M 2)).IsFin) :
    x.IsFin ∧ |(tdivN M x (lit M 2)).val - x.val / 2| ≤ u * |x.val| + 1 / 10 ^ 300 := by
  have h' := h
  unfold tdivN at h' ⊢
  refine ⟨(mul_rn_isFin_args M h').1, ?_⟩
  have e := mul_rn_abs_err M h'
  rw [(two_inv M).2] at e
  have eta := eta_tiny
  have p : (0 : ℝ) < 1 / 10 ^ 300 := by positivity
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at e
  have := mul_nonneg u_pos.le (abs_nonneg x.val)
  rw [show x.val / 2 = x.val * (1 / 2) by ring]
  refine e.trans ?_
  linarith

lemma halve_fin {x : Float64Val} (h : x.IsFin) : (tdivN M x (lit M 2)).IsFin := by
  unfold tdivN
  obtain ⟨f, v⟩ := two_inv M
  rw [mul_rn_isFin_iff]
  refine ⟨h, f, ?_⟩
  rw [v]
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin h
  refine abs_rn_le_omegaMax M ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := hy.2
  have := abs_nonneg y
  change |y| * (1 / 2) ≤ omegaMax
  linarith

/-! ## The argument of `form` -/

/-- `(la + mu).clamp(min=0) / 2 * (1 + 1e-11) + spread + extra`, with the cut number `c`. -/
noncomputable def lamArg (la mu c extra : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (M.mul_rn (tdivN M c (lit M 2)) (onePlus M (1 / 10 ^ 11))) (spreadN M la mu)) extra

/-- The result of `lam_bound`, with the number `b` of `form`. -/
noncomputable def lamOuter (la mu b : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (tdivN M (M.sub_rn la mu) (lit M 2)) (spreadN M la mu)) b

lemma lamBound_mem {la mu extra lb : Float64Val} {form : Float64Val → Float64Val}
    (h : lb ∈ lamBound M la mu form extra) :
    ∃ c ∈ Assume.torch.maximum (M.add_rn la mu) float64Zero, lb = lamOuter M la mu (form (lamArg M la mu c extra)) := by
  unfold lamBound at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

lemma onePlus_ok {x : ℝ} (x0 : 1 / 10 ^ 11 ≤ x) (x1 : x ≤ 1 / 10 ^ 6) :
    (onePlus M x).IsFin ∧ 1 + x / 2 ≤ (onePlus M x).val ∧ (onePlus M x).val ≤ 2 := by
  obtain ⟨f, l⟩ := one_plus M x0 x1
  refine ⟨f, l, ?_⟩
  have xp : 0 ≤ x := le_trans (by positivity) x0
  obtain ⟨-, lv⟩ := lit_small M (x := x) (by rw [abs_of_nonneg xp]; exact x1.trans (by norm_num))
  change (M.add_rn float64One (lit M x)).val ≤ 2
  have two : IsFloat64Unbounded 2 := ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
  rw [add_rn_val M f, val_float64One, lv]
  refine rn_le_of_le M two ?_
  have : M.rn x ≤ 1 := rn_le_of_le M isFloat64Unbounded_one (x1.trans (by norm_num))
  linarith

lemma lamArg_low {la mu c extra : Float64Val} (hc : c ∈ Assume.torch.maximum (M.add_rn la mu) float64Zero)
    (f : (lamArg M la mu c extra).IsFin) (ex0 : 0 ≤ extra.val) :
    0 ≤ (lamArg M la mu c extra).val ∧
      (la.val + mu.val) / 2 + 19 / 10 ^ 8 * (|la.val| + |mu.val|) + extra.val
        ≤ (1 + 10 * u) * (lamArg M la mu c extra).val + 1 / 10 ^ 200 := by
  have f' := f
  unfold lamArg at f' ⊢
  obtain ⟨s1f, exf⟩ := add_rn_isFin_args M f'
  obtain ⟨gf, spf⟩ := add_rn_isFin_args M s1f
  obtain ⟨tf, kf⟩ := mul_rn_isFin_args M gf
  obtain ⟨cf, te⟩ := halve M tf
  obtain ⟨laf, muf, plus, -, sl, -⟩ := spread_val M spf
  obtain ⟨-, -, c1, c0, cc⟩ := maximum_spec hc cf (by intro e; rw [e] at plus; exact plus) (by simp [float64Zero])
  change 0 ≤ c.val at c0
  have ce := add_rn_rel_err M plus
  obtain ⟨-, kl, k2⟩ := onePlus_ok M (x := 1 / 10 ^ 11) le_rfl (by norm_num)
  have ge := mul_rn_abs_err M gf
  have s1e := add_rn_rel_err M s1f
  have ae := add_rn_rel_err M f'
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  have eta := eta_tiny
  set A := |la.val| + |mu.val| with hA
  have A0 : 0 ≤ A := by positivity
  have pm : |la.val + mu.val| ≤ A := abs_add_le _ _
  set t := (tdivN M c (lit M 2)).val with ht
  set k := (onePlus M (1 / 10 ^ 11)).val
  set g := (M.mul_rn (tdivN M c (lit M 2)) (onePlus M (1 / 10 ^ 11))).val with hg
  set s := (spreadN M la mu).val with hs
  set s1 := (M.add_rn (M.mul_rn (tdivN M c (lit M 2)) (onePlus M (1 / 10 ^ 11))) (spreadN M la mu)).val with hs1
  set r := (M.add_rn (M.add_rn (M.mul_rn (tdivN M c (lit M 2)) (onePlus M (1 / 10 ^ 11))) (spreadN M la mu)) extra).val
  have t0 : 0 ≤ t := by
    rw [ht]; unfold tdivN
    rw [mul_rn_val M (show (M.mul_rn _ _).IsFin from tf), (two_inv M).2]
    exact rn_nonneg M (by positivity)
  have k0 : 0 ≤ k := le_trans (by positivity) kl
  have g0 : 0 ≤ g := by rw [hg, mul_rn_val M gf]; exact rn_nonneg M (mul_nonneg t0 k0)
  have s0 : 0 ≤ s := (nn_spread M la mu).2 spf
  have s10 : 0 ≤ s1 := by rw [hs1, add_rn_val M s1f]; exact rn_nonneg M (add_nonneg g0 s0)
  have r0 : 0 ≤ r := by
    change 0 ≤ (M.add_rn _ _).val
    rw [add_rn_val M f']; exact rn_nonneg M (add_nonneg s10 ex0)
  refine ⟨r0, ?_⟩
  -- upper bound of c
  have cA : c.val ≤ 2 * A := by
    rcases cc with e | e
    · rw [e]
      have := (abs_le.1 ce).2
      have h3 := mul_le_mul (show u ≤ 1 by linarith [u_lt_one]) pm (abs_nonneg _) zero_le_one
      have := (abs_le.1 pm).2
      linarith
    · rw [e]; change (0 : ℝ) ≤ 2 * A; linarith
  have c3 : la.val + mu.val - u * A ≤ c.val := by
    have := (abs_le.1 ce).1
    have := mul_le_mul_of_nonneg_left pm u0.le
    linarith
  rw [abs_of_nonneg c0] at te
  have uc := mul_le_mul_of_nonneg_left cA u0.le
  have tA : t ≤ 2 * A + 1 / 10 ^ 300 := by
    have := (abs_le.1 te).2
    have h3 := mul_le_mul_of_nonneg_right u1 A0
    norm_num at h3
    linarith
  have tk : t ≤ t * k := le_mul_of_one_le_right t0 (le_trans (by linarith [show (0 : ℝ) ≤ 1 / 10 ^ 11 / 2 by positivity]) kl)
  have tk2 : t * k ≤ 2 * t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right k2 t0
  rw [abs_of_nonneg (mul_nonneg t0 k0)] at ge
  rw [abs_of_nonneg (add_nonneg g0 s0)] at s1e
  rw [abs_of_nonneg (add_nonneg s10 ex0)] at ae
  have ut := mul_le_mul_of_nonneg_left (tk2.trans (mul_le_mul_of_nonneg_left tA two_pos.le)) u0.le
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 300 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have h200 : 100 * η ≤ 1 / 10 ^ 200 := by
    rw [hη]; exact hundred_tiny (by norm_num)
  rw [← hη] at te sl eta tA ut
  have uη : u * η ≤ η := mul_le_of_le_one_left η0.le u_lt_one.le
  have uA := mul_le_mul_of_nonneg_right u1 A0
  -- the two outer sums
  have q1 : s1 + extra.val ≤ (1 + 2 * u) * r := by
    have h3 := (abs_le.1 ae).1
    have X0 : 0 ≤ s1 + extra.val := add_nonneg s10 ex0
    have h4 : (1 - u) * (s1 + extra.val) ≤ r := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + 2 * u by linarith)
    refine le_trans ?_ h5
    rw [← mul_assoc]
    refine le_mul_of_one_le_left X0 ?_
    nlinarith
  have q2 : (1 + 2 * u) * r ≤ (1 + 10 * u) * r := mul_le_mul_of_nonneg_right (by linarith) r0
  have gA : g ≤ 9 * A + 9 * η := by
    have := (abs_le.1 ge).2
    norm_num at uA
    linarith only [this, tk2, tA, ut, uη, uA, eta, A0, η0]
  have sA := (spread_val M spf).2.2.2.2.2
  rw [← hη] at sA
  have ugs : u * (g + s) ≤ 10 * (u * A) + 10 * (u * η) := by
    have : g + s ≤ 10 * A + 10 * η := by norm_num at sA; linarith only [gA, sA, A0, η0]
    refine (mul_le_mul_of_nonneg_left this u0.le).trans (le_of_eq (by ring))
  have q3 := (abs_le.1 s1e).1
  have q4 := (abs_le.1 ge).1
  have q5 := (abs_le.1 te).1
  norm_num at uA sl ⊢
  norm_num at h200
  linarith only [q1, q2, q3, q4, q5, ugs, ut, uc, c3, sl, tk, uA, uη, h200, η0, A0, eta]

/-! ## The outer sums -/

lemma lamOuter_low {la mu b : Float64Val} (f : (lamOuter M la mu b).IsFin) {q τ : ℝ}
    (small : 1 / 10 ^ 150 ≤ τ + 1 / 10 ^ 7 * (|la.val| + |mu.val|)) (τ0 : 0 ≤ τ)
    (hb : (1 + 7000 * u) * |q - (la.val - mu.val) / 2| + τ ≤ b.val) :
    q + 3000 * u * |q| ≤ (lamOuter M la mu b).val := by
  have f' := f
  unfold lamOuter at f' ⊢
  obtain ⟨s1f, bf⟩ := add_rn_isFin_args M f'
  obtain ⟨hf, spf⟩ := add_rn_isFin_args M s1f
  obtain ⟨laf, muf, -, minus, sl, su⟩ := spread_val M spf
  obtain ⟨-, he⟩ := halve M hf
  have de := sub_rn_rel_err M minus
  have s1e := add_rn_rel_err M s1f
  have re := add_rn_rel_err M f'
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  set A := |la.val| + |mu.val| with hA
  have A0 : 0 ≤ A := by positivity
  have pm : |la.val - mu.val| ≤ A := abs_sub _ _
  set d := (M.sub_rn la mu).val
  set h := (tdivN M (M.sub_rn la mu) (lit M 2)).val
  set s := (spreadN M la mu).val
  set s1 := (M.add_rn (tdivN M (M.sub_rn la mu) (lit M 2)) (spreadN M la mu)).val
  set r := (M.add_rn (M.add_rn (tdivN M (M.sub_rn la mu) (lit M 2)) (spreadN M la mu)) b).val
  set w := la.val - mu.val with hw
  set δ := |q - w / 2| with hδ
  have δ0 : 0 ≤ δ := abs_nonneg _
  have b0 : 0 ≤ b.val := le_trans (by positivity) hb
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 300 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have h150 : 100 * η ≤ 1 / 10 ^ 150 := by
    rw [hη]; exact hundred_tiny (by norm_num)
  rw [← hη] at he sl su
  have small' := h150.trans small
  have uη : u * η ≤ η := mul_le_of_le_one_left η0.le u_lt_one.le
  have uA0 : 0 ≤ u * A := mul_nonneg u0.le A0
  have uA := mul_le_mul_of_nonneg_right u1 A0
  have uw := mul_le_mul_of_nonneg_left pm u0.le
  have dA : |d| ≤ 2 * A := by
    have h1 := abs_sub_abs_le_abs_sub d w
    have h2 := mul_le_mul_of_nonneg_right u_lt_one.le A0
    linarith only [h1, h2, de, uw, pm]
  have ud := mul_le_mul_of_nonneg_left dA u0.le
  have hh : |h| ≤ 3 * A + η := by
    have h1 := abs_sub_abs_le_abs_sub h (d / 2)
    rw [abs_div, abs_two] at h1
    have h2 := mul_le_mul_of_nonneg_right u_lt_one.le A0
    linarith only [h1, h2, he, ud, dA]
  have s0 : 0 ≤ s := (nn_spread M la mu).2 spf
  have hs : |h + s| ≤ 4 * A + 2 * η := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg s0]
    norm_num at su
    linarith only [hh, su, A0]
  have uhs := mul_le_mul_of_nonneg_left hs u0.le
  have s1b : |s1| ≤ 9 * A + 9 * η := by
    have h1 := abs_sub_abs_le_abs_sub s1 (h + s)
    have h2 := mul_le_mul_of_nonneg_right u_lt_one.le (abs_nonneg (h + s))
    linarith only [h1, h2, s1e, hs, A0, η0]
  have us1b : u * |s1 + b.val| ≤ 9 * (u * A) + 9 * (u * η) + u * b.val := by
    have h1 : |s1 + b.val| ≤ 9 * A + 9 * η + b.val := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg b0]; linarith only [s1b]
    exact (mul_le_mul_of_nonneg_left h1 u0.le).trans (le_of_eq (by ring))
  -- b pays δ and τ
  have bb : (1 + 6000 * u) * δ + τ / 2 ≤ (1 - u) * b.val := by
    have h1 := mul_le_mul_of_nonneg_left hb one_sub_u_nonneg
    refine le_trans ?_ h1
    have h2 : (1 + 6000 * u) ≤ (1 - u) * (1 + 7000 * u) := by norm_num at u1; nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 δ0
    have h4 : τ / 2 ≤ (1 - u) * τ := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - u by norm_num at u1 ⊢; linarith) τ0
      linarith
    linarith
  have qq : |q| ≤ A + δ := by
    have h1 : |q| ≤ |w / 2| + δ := by
      have := abs_add_le (w / 2) (q - w / 2)
      rwa [add_sub_cancel] at this
    rw [abs_div, abs_two] at h1
    linarith only [h1, pm, A0]
  have uq := mul_le_mul_of_nonneg_left qq u0.le
  have q1 : q ≤ w / 2 + δ := by linarith only [le_abs_self (q - w / 2), hδ]
  have uδ : 0 ≤ u * δ := mul_nonneg u0.le δ0
  have e1 := (abs_le.1 re).1
  have e2 := (abs_le.1 s1e).1
  have e3 := (abs_le.1 he).1
  have e4 := (abs_le.1 de).1
  norm_num at uA sl small'
  linarith only [e1, e2, e3, e4, us1b, uhs, ud, uw, bb, uq, q1, sl, small', uA, uη, uδ, η0, A0, τ0, uA0]

lemma lamOuter_notLow {la mu b : Float64Val} (nb : NonNegOrInf b) : lamOuter M la mu b ≠ .negInf := by
  refine add_notLow M ?_ nb
  intro e
  have hlow : tdivN M (M.sub_rn la mu) (lit M 2) = .negInf := by
    by_contra c; exact add_notLow M c (nn_spread M la mu) e
  have sf : (spreadN M la mu).IsFin := by
    rw [hlow, M.add_rn_eq] at e
    have nn := nn_spread M la mu
    rcases hs : spreadN M la mu with ⟨y, hy⟩ | _ | _ | _
    · trivial
    · rw [hs] at e; simp [ieeeAdd] at e
    · exact absurd hs nn.1
    · rw [hs] at e; simp [ieeeAdd] at e
  have := halve_fin M (spread_val M sf).2.2.2.1
  rw [hlow] at this
  exact this

/-- `(x + out).clamp(min=0)`. -/
lemma clamp_low {x out r : Float64Val} (h : r ∈ Assume.torch.maximum (M.add_rn x out) float64Zero) (f : r.IsFin)
    (nx : x ≠ .negInf) (no : NonNegOrInf out) :
    0 ≤ r.val ∧ (M.add_rn x out).IsFin ∧ (M.add_rn x out).val ≤ r.val := by
  obtain ⟨a, -, b, c, -⟩ := maximum_spec h f (add_notLow M nx no) (by simp [float64Zero])
  exact ⟨c, a, b⟩

variable {M} in
/-- `x + k u |x|` survives an addition, with `k - 2` left. -/
lemma add_margin {x y k : ℝ} {a b : Float64Val} (k2 : 2 ≤ k) (k1 : k ≤ 8000) (ha : x + k * u * |x| ≤ a.val)
    (hb : y + k * u * |y| ≤ b.val) (f : (M.add_rn a b).IsFin) :
    (x + y) + (k - 2) * u * |x + y| ≤ (M.add_rn a b).val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨af, bf⟩ := add_rn_isFin_args M f
  have ku : k * u ≤ 1 := by
    have := mul_le_mul k1 u1 u0.le (by norm_num)
    exact this.trans (by norm_num)
  have key : ∀ X Y : ℝ, X ≤ Y → X - u * |X| ≤ Y - u * |Y| := by
    intro X Y h
    have h1 := abs_sub_abs_le_abs_sub Y X
    rw [abs_of_nonneg (sub_nonneg.2 h)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 u0.le
    have h3 := mul_le_mul_of_nonneg_right u_lt_one.le (sub_nonneg.2 h)
    linarith
  have e := (abs_le.1 (add_rn_rel_err M f)).1
  set X := (x + k * u * |x|) + (y + k * u * |y|) with hX
  have h1 := key X (a.val + b.val) (add_le_add ha hb)
  have x0 := abs_nonneg x
  have y0 := abs_nonneg y
  have kx : k * u * |x| ≤ |x| := by have := mul_le_mul_of_nonneg_right ku x0; linarith
  have ky : k * u * |y| ≤ |y| := by have := mul_le_mul_of_nonneg_right ku y0; linarith
  have kx0 : 0 ≤ k * u * |x| := by positivity
  have ky0 : 0 ≤ k * u * |y| := by positivity
  have h2 : |X| ≤ 2 * (|x| + |y|) := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x, neg_abs_le y, le_abs_self x, le_abs_self y]
  have h3 := mul_le_mul_of_nonneg_left h2 u0.le
  have h4 : (k - 2) * u * |x + y| ≤ (k - 2) * u * (|x| + |y|) :=
    mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg (by linarith) u0.le)
  linarith

/-! ## The factor `1 + 4e-7` -/

/-- `b * (1 + 4e-7)`, for a number that may be below 0 by the error of `extreme_eigenvalues`. -/
lemma up4_low {b : Float64Val} (f : (M.mul_rn b (onePlus M (4 / 10 ^ 7))).IsFin) (b0 : -(1 / 10 ^ 138) ≤ b.val) :
    (1 + 1 / 10 ^ 7) * b.val ≤ (M.mul_rn b (onePlus M (4 / 10 ^ 7))).val + 1 / 10 ^ 137 ∧
      -(1 / 10 ^ 137) ≤ (M.mul_rn b (onePlus M (4 / 10 ^ 7))).val := by
  obtain ⟨-, kl, k2⟩ := onePlus_ok M (x := 4 / 10 ^ 7) (by norm_num) (by norm_num)
  have e := mul_rn_abs_err M f
  have eta := eta_tiny
  have u0 := u_pos
  have u1 : u ≤ 1 / 10 ^ 15 := u_le16.trans (by norm_num)
  set k := (onePlus M (4 / 10 ^ 7)).val
  set t := (M.mul_rn b (onePlus M (4 / 10 ^ 7))).val
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / 10 ^ 138 := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have p137 : (1 : ℝ) / 10 ^ 137 = 10 * τ := by
    rw [hτ, show (10 : ℝ) ^ 138 = 10 * 10 ^ 137 by ring]; field_simp
  have p300 : (1 : ℝ) / 10 ^ 300 ≤ τ := by
    rw [hτ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [p137]
  rw [← hτ] at b0
  have eta' := eta.trans p300
  have k0 : 0 ≤ k := le_trans (by positivity) kl
  rcases le_total 0 b.val with h | h
  · have h1 := mul_le_mul_of_nonneg_left kl h
    have X0 : 0 ≤ b.val * k := mul_nonneg h k0
    rw [abs_of_nonneg X0] at e
    have h2 := mul_le_mul_of_nonneg_right u1 X0
    have h3 := mul_le_mul_of_nonneg_left k2 h
    have e1 := (abs_le.1 e).1
    norm_num at h1 h2 ⊢
    constructor <;> linarith only [h1, h2, h3, e1, eta', τ0, h]
  · have h1 : -(2 * τ) ≤ b.val * k := by nlinarith
    have h4 : b.val * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h k0
    have h5 : |b.val * k| ≤ 2 * τ := by rw [abs_of_nonpos h4]; linarith
    have h2 := mul_le_mul u_lt_one.le h5 (abs_nonneg _) zero_le_one
    have e1 := (abs_le.1 e).1
    norm_num
    constructor <;> linarith only [h1, h2, e1, eta', τ0, h]

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.lamArg_low
#print axioms bounds.second_model_suprema.SubCell.lamOuter_low
#print axioms bounds.second_model_suprema.SubCell.up4_low
