import Audit.Common.Lengths.BallSizesMore
import Audit.arith.balls

/-!
# Sizes: the sums of products (`band_apply`, the short products)

`Common/Lengths.md`, section 3. The factor is `1 + 2^-30` here (the page has `1 + 2^-40`): up to 4095 roundings upwards
of the radius add up to about `1 + 2^-40` already. The short product has the absolute term
`2^-990 (1 + Σ A_k + Σ C_k)`, because `mid_bound` of the smallest double is twice that double.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

/-- The relative factor for long sums. -/
noncomputable def wide : ℝ := 1 + 2 ^ (-30 : ℤ)

lemma wide_pos : 0 < wide := by unfold wide; positivity

lemma pow_two_u_le {n : ℕ} (hn : n ≤ 2 ^ 17) : (1 + 2 * u) ^ n ≤ 1 + 2 ^ (-34 : ℤ) := by
  have u0 := u_pos'
  have nx : (n : ℝ) * (2 * u) ≤ 2 ^ (-35 : ℤ) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (17 : ℤ) := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ (17 : ℤ) * (2 * u) = 2 ^ (-35 : ℤ) := by unfold u; norm_num
    exact h2 ▸ mul_le_mul_of_nonneg_right h1 (by linarith only [u0])
  have nx0 : 0 ≤ (n : ℝ) * (2 * u) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [u0])
  have nx1 : (n : ℝ) * (2 * u) ≤ 1 := nx.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  have h1 : (1 + 2 * u) ^ n ≤ Real.exp ((n : ℝ) * (2 * u)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith only [u0]) (by linarith only [Real.add_one_le_exp (2 * u)]) n
  have h2 := Real.abs_exp_sub_one_le (x := (n : ℝ) * (2 * u)) (by rwa [abs_of_nonneg nx0])
  rw [abs_of_nonneg nx0] at h2
  have h3 := (le_abs_self _).trans h2
  have e : (2 : ℝ) ^ (-34 : ℤ) = 2 * 2 ^ (-35 : ℤ) := by
    rw [show (-34 : ℤ) = 1 + -35 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
  rw [e]
  linarith only [h1, h3, nx]

lemma list_sum_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma sum_flatMap {α β : Type} (ks : List α) (g : α → List β) (f : β → ℝ) :
    ((ks.flatMap g).map f).sum = (ks.map fun k => ((g k).map f).sum).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [List.flatMap_cons, ih]

/-- A sum of two floats that are not negative, rounded upwards, has a relative error only. -/
lemma add_ru_up0 (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Up a A) (hb : Up b B) (h : A + B ≤ big) :
    Up (M.add_ru a b) ((1 + 2 * u) * (A + B)) := by
  have t := (add_ru_up M ha hb h).1
  have om : (0 : ℝ) ≤ omegaMax :=
    le_trans (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ)) (two_zpow_le_omegaMax (by norm_num))
  have s0 := add_nonneg ha.2.1 hb.2.1
  have v : (M.add_ru a b).val = M.ru (a.val + b.val) := by
    have fin := t.1
    rw [add_ru_finite M ha.1 hb.1] at fin ⊢
    exact roundRUVal_val M (le_trans (neg_nonpos.2 om) s0) fin
  refine ⟨t.1, t.2.1, ?_⟩
  rw [v]
  exact (ru_add_le M (isFloat64Unbounded_val ha.1) (isFloat64Unbounded_val hb.1) s0).trans
    (mul_le_mul_of_nonneg_left (add_le_add ha.2.2 hb.2.2) (by linarith only [u_pos']))

/-- A running sum rounded upwards: at most `c` per step, plus `e`. -/
lemma foldl_up {α : Type} (F : Float64Val → α → Float64Val) (w : α → ℝ) {c e L : ℝ} (c1 : 1 ≤ c) (e0 : 0 ≤ e) :
    ∀ (l : List α) (s : Float64Val) (X : ℝ), (∀ k ∈ l, 0 ≤ w k) →
      (∀ k ∈ l, ∀ t S, Up t S → S + w k ≤ L → Up (F t k) (c * (S + w k) + e)) →
      Up s X → c ^ l.length * (X + (l.map w).sum + l.length * e) ≤ L →
      Up (l.foldl F s) (c ^ l.length * (X + (l.map w).sum + l.length * e)) := by
  intro l
  induction l with
  | nil => intro s X _ _ hs _; simpa using hs
  | cons k l ih =>
    intro s X w0 step hs hL
    have c0 : 0 ≤ c := zero_le_one.trans c1
    have X0 := hs.nonneg
    have wk := w0 k List.mem_cons_self
    have rest : 0 ≤ (l.map w).sum := List.sum_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact w0 y (List.mem_cons_of_mem _ hy)
    have le0 : 0 ≤ (l.length : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) e0
    have total : c ^ l.length * (c * (X + w k) + e + (l.map w).sum + l.length * e)
        ≤ c ^ (k :: l).length * (X + ((k :: l).map w).sum + (k :: l).length * e) := by
      rw [List.length_cons, pow_succ, mul_assoc, List.map_cons, List.sum_cons, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg c0 _)
      have a : e ≤ c * e := le_mul_of_one_le_left e0 c1
      have b : (l.map w).sum + l.length * e ≤ c * ((l.map w).sum + l.length * e) :=
        le_mul_of_one_le_left (add_nonneg rest le0) c1
      linarith only [a, b, show c * (X + (w k + (l.map w).sum) + (l.length + 1) * e)
        = c * (X + w k) + c * e + c * ((l.map w).sum + l.length * e) by ring]
    have first : X + w k ≤ L := by
      refine le_trans ?_ hL
      have a : X + w k ≤ X + ((k :: l).map w).sum + (k :: l).length * e := by
        rw [List.map_cons, List.sum_cons]
        have : 0 ≤ ((k :: l).length : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) e0
        linarith only [rest, this]
      exact a.trans (le_mul_of_one_le_left (le_trans (add_nonneg X0 wk) a) (one_le_pow₀ c1))
    have hk := step k List.mem_cons_self s X hs first
    rw [List.foldl_cons]
    refine (ih (F s k) _ (fun x hx => w0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => step x (List.mem_cons_of_mem _ hx)) hk (total.trans hL)).mono total

/-! ### The loop of `pair_fma_unnormalised` -/

/-- The product of the sizes of the two factors of a term. -/
noncomputable def termWeight (t : arith.kernels.balls.Term) : ℝ :=
  (|t.ah.val| + |t.al.val|) * (|t.bh.val| + |t.bl.val|)

private lemma weight_nonneg (t : arith.kernels.balls.Term) : 0 ≤ termWeight t := by
  unfold termWeight; positivity

private lemma loop_fold (M : ArithModel) : ∀ (l : List arith.kernels.balls.Term) (g : Float64Val × Float64Val) (X : ℝ),
    (∀ t ∈ l, t.Fin ∧ termWeight t ≤ P800) → g.1.IsFin → g.2.IsFin → |g.1.val| + |g.2.val| ≤ X →
    (1 + u) ^ (4 * l.length) * (X + (l.map fun t => (1 + 8 * u) * termWeight t + 10 * etaMin).sum) ≤ P900 →
    let r := l.foldl (fun g t => pair_fma_unnormalised M g.1 g.2 t.ah t.al t.bh t.bl) g
    r.1.IsFin ∧ r.2.IsFin ∧ |r.1.val| + |r.2.val| ≤
      (1 + u) ^ (4 * l.length) * (X + (l.map fun t => (1 + 8 * u) * termWeight t + 10 * etaMin).sum) := by
  intro l
  induction l with
  | nil => intro g X _ g1 g2 hg _; exact ⟨g1, g2, by simpa using hg⟩
  | cons t l ih =>
    intro g X ht g1 g2 hg hL
    have u0 := u_pos'
    have u1 := u_tiny
    have η0 := eta_pos'
    have p900 := P900_pos
    have big900 := P900_le_big
    have h900 := mul_P900_le_P990
    have p990big := mul_P990_le_big
    obtain ⟨⟨f1, f2, f3, f4⟩, hw⟩ := ht t List.mem_cons_self
    have W0 : ∀ s : arith.kernels.balls.Term, 0 ≤ (1 + 8 * u) * termWeight s + 10 * etaMin := fun s =>
      add_nonneg (mul_nonneg (by linarith only [u0]) (weight_nonneg s)) (by linarith only [η0])
    set W := fun s : arith.kernels.balls.Term => (1 + 8 * u) * termWeight s + 10 * etaMin with hW
    have rest : 0 ≤ (l.map W).sum := List.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact W0 y
    have X0 : 0 ≤ X := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hg
    have k1 : (1 : ℝ) ≤ (1 + u) ^ (4 * (t :: l).length) := one_le_pow₀ (by linarith only [u0])
    have XW : X + W t ≤ P900 := by
      refine le_trans ?_ hL
      have a : X + W t ≤ X + ((t :: l).map W).sum := by
        rw [List.map_cons, List.sum_cons]; linarith only [rest]
      exact a.trans (le_mul_of_one_le_left (le_trans (add_nonneg X0 (W0 t)) a) k1)
    obtain ⟨p1, p2, pv⟩ := pair_prod_le M (le_self f1) (le_self f2) (le_self f3) (le_self f4)
      (le_trans hw (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [List.foldl_cons, pair_fma_unnormalised_def]
    rcases hp : pair_prod M t.ah t.al t.bh t.bl with ⟨p, e⟩
    rw [hp] at p1 p2 pv
    dsimp only at p1 p2 pv
    change |p.val| + |e.val| ≤ W t at pv
    have pp := abs_nonneg p.val
    have pe := abs_nonneg e.val
    have n1 := abs_nonneg g.1.val
    have n2 := abs_nonneg g.2.val
    obtain ⟨s1, s2, sv, tv⟩ := sum_exact_le M (le_self g1) (le_self p1)
      (show |g.1.val| + |p.val| ≤ big by linarith only [hg, pv, pe, XW, n2, big900])
    rcases hs : arith.kernels.exact_arith.sum_exact M g.1 p with ⟨s, r⟩
    rw [hs] at s1 s2 sv tv
    dsimp only at s1 s2 sv tv ⊢
    rw [hs]
    dsimp only
    have re : |r.val| ≤ u * ((1 + u) * (|g.1.val| + |p.val|)) := tv.trans (mul_le_mul_of_nonneg_left sv u0)
    have gp : |g.1.val| + |p.val| ≤ P900 := by linarith only [hg, pv, pe, XW, n2]
    have re900 : u * ((1 + u) * (|g.1.val| + |p.val|)) ≤ P900 := by
      have a : u * (1 + u) * (|g.1.val| + |p.val|) ≤ 1 * P900 :=
        mul_le_mul (by nlinarith only [u0, u1]) gp (add_nonneg n1 pp) zero_le_one
      linarith only [a, mul_assoc u (1 + u) (|g.1.val| + |p.val|)]
    have e900 : |e.val| ≤ P900 := by linarith only [hg, pv, pp, XW, n1, n2]
    obtain ⟨te, -⟩ := add_rn_le M ⟨s2, re⟩ (le_self p2) (show
        u * ((1 + u) * (|g.1.val| + |p.val|)) + |e.val| ≤ big by linarith only [re900, e900, h900, p990big, p900])
    have te900 : (1 + u) * (u * ((1 + u) * (|g.1.val| + |p.val|)) + |e.val|) ≤ 4 * P900 := by
      have a := mul_le_mul (show 1 + u ≤ 2 by linarith only [u1])
        (show u * ((1 + u) * (|g.1.val| + |p.val|)) + |e.val| ≤ 2 * P900 by linarith only [re900, e900])
        (add_nonneg (mul_nonneg u0 (mul_nonneg (by linarith only [u0]) (add_nonneg n1 pp))) pe) (by norm_num)
      linarith only [a]
    have g900 : |g.2.val| ≤ P900 := by linarith only [hg, pv, pp, pe, XW, n1]
    obtain ⟨gl, -⟩ := add_rn_le M (le_self g2) te (show
        |g.2.val| + (1 + u) * (u * ((1 + u) * (|g.1.val| + |p.val|)) + |e.val|) ≤ big by
      linarith only [g900, te900, h900, p990big, p900])
    have step : |s.val| + |(M.add_rn g.2 (M.add_rn r e)).val| ≤ (1 + u) ^ 4 * (X + W t) := by
      refine (add_le_add sv gl.2).trans ?_
      have k2 : (1 + u) + (1 + u) * ((1 + u) * (u * (1 + u))) ≤ (1 + u) ^ 4 := by
        nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3,
          pow_le_pow_left₀ u0 u1 4, pow_nonneg u0 3, pow_nonneg u0 4]
      have k3 : (1 + u) ≤ (1 + u) ^ 4 := le_self_pow₀ (by linarith only [u0]) (by norm_num)
      have k4 : (1 + u) * (1 + u) ≤ (1 + u) ^ 4 := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + u by linarith only [u0]) (show 2 ≤ 4 by norm_num)
        rwa [pow_two] at this
      have a := mul_le_mul_of_nonneg_right k2 (add_nonneg n1 pp)
      have b := mul_le_mul_of_nonneg_right k3 n2
      have c := mul_le_mul_of_nonneg_right k4 pe
      have d : (1 + u) ^ 4 * (|g.1.val| + |p.val| + |g.2.val| + |e.val|) ≤ (1 + u) ^ 4 * (X + W t) :=
        mul_le_mul_of_nonneg_left (by linarith only [hg, pv]) (by positivity)
      linarith only [a, b, c, d,
        show (1 + u) * (|g.1.val| + |p.val|)
            + (1 + u) * (|g.2.val| + (1 + u) * (u * ((1 + u) * (|g.1.val| + |p.val|)) + |e.val|))
          = ((1 + u) + (1 + u) * ((1 + u) * (u * (1 + u)))) * (|g.1.val| + |p.val|) + (1 + u) * |g.2.val|
            + (1 + u) * (1 + u) * |e.val| by ring,
        show (1 + u) ^ 4 * (|g.1.val| + |p.val| + |g.2.val| + |e.val|)
          = (1 + u) ^ 4 * (|g.1.val| + |p.val|) + (1 + u) ^ 4 * |g.2.val| + (1 + u) ^ 4 * |e.val| by ring]
    have total : (1 + u) ^ (4 * l.length) * ((1 + u) ^ 4 * (X + W t) + (l.map W).sum)
        ≤ (1 + u) ^ (4 * (t :: l).length) * (X + ((t :: l).map W).sum) := by
      rw [List.length_cons, Nat.mul_succ, pow_add, mul_assoc, List.map_cons, List.sum_cons]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a : (l.map W).sum ≤ (1 + u) ^ 4 * (l.map W).sum :=
        le_mul_of_one_le_left rest (one_le_pow₀ (by linarith only [u0]))
      linarith only [a, show (1 + u) ^ 4 * (X + (W t + (l.map W).sum))
        = (1 + u) ^ 4 * (X + W t) + (1 + u) ^ 4 * (l.map W).sum by ring]
    have := ih (s, M.add_rn g.2 (M.add_rn r e)) _ (fun x hx => ht x (List.mem_cons_of_mem _ hx)) s1 gl.1 step
      (total.trans hL)
    exact ⟨this.1, this.2.1, this.2.2.trans total⟩

/-- The whole loop followed by `sum_exact`: the size of the two words. -/
lemma loop_size (M : ArithModel) {terms : List arith.kernels.balls.Term} (len : terms.length ≤ 4095)
    (fin : ∀ t ∈ terms, t.Fin ∧ termWeight t ≤ P800) (low : ∀ t ∈ terms, t.Low) :
    let r := arith.kernels.exact_arith.sum_exact M (pair_fma_loop M terms).1 (pair_fma_loop M terms).2
    r.1.IsFin ∧ r.2.IsFin ∧ |r.1.val| + |r.2.val| ≤ (1 + 5 * u) * (terms.map termWeight).sum + Q1000 := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p800 := P800_pos
  have p900 := P900_pos
  set S := (terms.map termWeight).sum with hS
  have S0 : 0 ≤ S := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact weight_nonneg y
  have S800 : S ≤ 4095 * P800 := by
    have h := List.sum_le_card_nsmul (terms.map termWeight) P800 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (fin y hy).2
    rw [List.length_map, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) p800.le)
  have h800900 : 100000 * P800 ≤ P900 := zpow_mul_le 17 800 900 (by norm_num) (by norm_num)
  have eta800 : 100 * etaMin ≤ P800 := zpow_mul_le 7 (-1074) 800 (by norm_num) (by norm_num)
  set W := fun s : arith.kernels.balls.Term => (1 + 8 * u) * termWeight s + 10 * etaMin with hW
  have sumW : (terms.map W).sum = (1 + 8 * u) * S + terms.length * (10 * etaMin) := by
    rw [hS, hW]
    clear len fin low hS S0 S800
    induction terms with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]; ring
  have lenR : (terms.length : ℝ) ≤ 4095 := by exact_mod_cast len
  have pw : (1 + u) ^ (4 * terms.length) ≤ 2 := one_add_u_pow_le_two (by omega)
  have W900 : (1 + u) ^ (4 * terms.length) * (0 + (terms.map W).sum) ≤ P900 := by
    rw [zero_add, sumW]
    have a : (1 + 8 * u) * S ≤ 2 * (4095 * P800) := mul_le_mul (by linarith only [u1]) S800 S0 (by norm_num)
    have b : (terms.length : ℝ) * (10 * etaMin) ≤ 4095 * (10 * etaMin) :=
      mul_le_mul_of_nonneg_right lenR (by linarith only [η0])
    have c : (1 + 8 * u) * S + terms.length * (10 * etaMin) ≤ 9000 * P800 := by
      linarith only [a, b, eta800, p800]
    have c0 : 0 ≤ (1 + 8 * u) * S + terms.length * (10 * etaMin) :=
      add_nonneg (mul_nonneg (by linarith only [u0]) S0)
        (mul_nonneg (Nat.cast_nonneg _) (by linarith only [η0]))
    have := mul_le_mul pw c c0 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this, h800900, p800]
  have lf := loop_fold M terms (float64Zero, float64Zero) 0 fin trivial trivial
    (by change |(0 : ℝ)| + |(0 : ℝ)| ≤ 0; simp) W900
  change (pair_fma_loop M terms).1.IsFin ∧ (pair_fma_loop M terms).2.IsFin ∧
    |(pair_fma_loop M terms).1.val| + |(pair_fma_loop M terms).2.val| ≤
      (1 + u) ^ (4 * terms.length) * (0 + (terms.map W).sum) at lf
  obtain ⟨g1, g2, gv⟩ := lf
  have gbig : |(pair_fma_loop M terms).1.val| + |(pair_fma_loop M terms).2.val| ≤ big := by
    linarith only [gv, W900, P900_le_big]
  have hfin := (sum_exact_le M (le_self g1) (le_self g2) gbig).1
  rcases out : arith.kernels.exact_arith.sum_exact M (pair_fma_loop M terms).1 (pair_fma_loop M terms).2 with ⟨h, l⟩
  rw [out] at hfin
  dsimp only at hfin ⊢
  obtain ⟨-, lfin, hl, err⟩ := (pair_fma_unnormalised.contract M len low out).1 hfin
  refine ⟨hfin, lfin, ?_⟩
  have each : ∀ t ∈ terms, |t.value| ≤ termWeight t ∧ t.size ≤ termWeight t ∧ t.spill ≤ 2 * u * termWeight t := by
    intro t ht
    have a1 := abs_nonneg t.ah.val
    have a2 := abs_nonneg t.al.val
    have b1 := abs_nonneg t.bh.val
    have b2 := abs_nonneg t.bl.val
    have size : |t.ah.val| * |t.bh.val| ≤ termWeight t := by
      unfold termWeight
      exact mul_le_mul (le_add_of_nonneg_right a2) (le_add_of_nonneg_right b2) b1 (add_nonneg a1 a2)
    obtain ⟨f1, f2, f3, f4⟩ := (fin t ht).1
    have exa : excess t.ah.val t.al.val ≤ u * |t.ah.val| := by
      unfold excess
      refine max_le ?_ (mul_nonneg u0 a1)
      have := (low t ht).1 f1 f2
      linarith only [this]
    have exb : excess t.bh.val t.bl.val ≤ u * |t.bh.val| := by
      unfold excess
      refine max_le ?_ (mul_nonneg u0 b1)
      have := (low t ht).2 f3 f4
      linarith only [this]
    refine ⟨?_, ?_, ?_⟩
    · unfold arith.kernels.balls.Term.value termWeight
      rw [abs_mul]
      exact mul_le_mul (abs_add_le _ _) (abs_add_le _ _) (abs_nonneg _) (add_nonneg a1 a2)
    · unfold arith.kernels.balls.Term.size
      rw [abs_mul]; exact size
    · unfold arith.kernels.balls.Term.spill
      have x := mul_le_mul_of_nonneg_right exa b1
      have y := mul_le_mul_of_nonneg_right exb a1
      have z := mul_le_mul_of_nonneg_left size (show 0 ≤ 2 * u by linarith only [u0])
      linarith only [x, y, z, show u * |t.ah.val| * |t.bh.val| + u * |t.bh.val| * |t.ah.val|
        = 2 * u * (|t.ah.val| * |t.bh.val|) by ring]
  have vsum : |(terms.map arith.kernels.balls.Term.value).sum| ≤ S := by
    rw [hS]
    have : ∀ l : List arith.kernels.balls.Term, (∀ t ∈ l, |t.value| ≤ termWeight t) →
        |(l.map arith.kernels.balls.Term.value).sum| ≤ (l.map termWeight).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add (h t List.mem_cons_self)
          (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact this terms fun t ht => (each t ht).1
  have szsum : (terms.map arith.kernels.balls.Term.size).sum ≤ S := hS ▸ List.sum_le_sum fun t ht => (each t ht).2.1
  have spsum : (terms.map arith.kernels.balls.Term.spill).sum ≤ 2 * u * S := by
    rw [hS, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun t ht => (each t ht).2.2
  have sz0 : 0 ≤ (terms.map arith.kernels.balls.Term.size).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.size_nonneg
  have sp0 : 0 ≤ (terms.map arith.kernels.balls.Term.spill).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.spill_nonneg
  have lf0 : 0 ≤ loopFactor terms.length := by unfold loopFactor; positivity
  have lfb : loopFactor terms.length ≤ 10000000 := by
    unfold loopFactor
    have a : (terms.length : ℝ) * (terms.length + 1) ≤ 4095 * 4096 :=
      mul_le_mul lenR (by linarith only [lenR]) (by positivity) (by norm_num)
    linarith only [a, lenR]
  have E : (1 + u) ^ (terms.length + 2) * (loopFactor terms.length * u ^ 2 * (terms.map arith.kernels.balls.Term.size).sum
      + (terms.length + 5) * u * (terms.map arith.kernels.balls.Term.spill).sum) ≤ u * S := by
    have p2 : (1 + u) ^ (terms.length + 2) ≤ 2 := one_add_u_pow_le_two (by omega)
    have a : loopFactor terms.length * u ^ 2 * (terms.map arith.kernels.balls.Term.size).sum
        ≤ 10000000 * u ^ 2 * S :=
      mul_le_mul (mul_le_mul_of_nonneg_right lfb (sq_nonneg _)) szsum sz0 (by positivity)
    have b : (terms.length + 5) * u * (terms.map arith.kernels.balls.Term.spill).sum ≤ 4100 * u * (2 * u * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [lenR]) u0) spsum sp0 (by positivity)
    have c := add_le_add a b
    have d0 : 0 ≤ loopFactor terms.length * u ^ 2 * (terms.map arith.kernels.balls.Term.size).sum
        + (terms.length + 5) * u * (terms.map arith.kernels.balls.Term.spill).sum :=
      add_nonneg (mul_nonneg (mul_nonneg lf0 (sq_nonneg _)) sz0) (mul_nonneg (mul_nonneg (by positivity) u0) sp0)
    have d := mul_le_mul p2 c d0 (by norm_num : (0 : ℝ) ≤ 2)
    have k : 2 * (10000000 * u ^ 2 + 4100 * u * (2 * u)) ≤ u := by
      have : 30000000 * u ≤ 1 := by linarith only [u1]
      have := mul_le_mul_of_nonneg_right this u0
      nlinarith only [this, u0]
    have f := mul_le_mul_of_nonneg_right k S0
    linarith only [d, f, show 2 * (10000000 * u ^ 2 * S + 4100 * u * (2 * u * S))
      = 2 * (10000000 * u ^ 2 + 4100 * u * (2 * u)) * S by ring]
  have tiny1060 : 4 * (2 : ℝ) ^ (-1060 : ℤ) ≤ Q1000 := zpow_mul_le 2 (-1060) (-1000) (by norm_num) (by norm_num)
  have t0 : (0 : ℝ) ≤ 2 ^ (-1060 : ℤ) := by positivity
  have hsum : |h.val + l.val| ≤ (1 + u) * S + 2 ^ (-1060 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (h.val + l.val) (terms.map arith.kernels.balls.Term.value).sum
    linarith only [a, err, E, vsum]
  have hh : (1 - u) * |h.val| ≤ |h.val + l.val| := by
    have a := abs_sub_abs_le_abs_sub h.val (-l.val)
    rw [abs_neg, sub_neg_eq_add] at a
    linarith only [a, hl]
  have h1 : |h.val| + |l.val| ≤ (1 + 3 * u) * |h.val + l.val| := by
    have b := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 + 3 * u by linarith only [u0])
    have c : 1 + u ≤ (1 + 3 * u) * (1 - u) := by nlinarith only [u0, u1]
    have d := mul_le_mul_of_nonneg_right c (abs_nonneg h.val)
    linarith only [hl, b, d]
  refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by linarith only [u0])).trans ?_)
  have k : (1 + 3 * u) * (1 + u) ≤ 1 + 5 * u := by nlinarith only [u0, u1]
  have a := mul_le_mul_of_nonneg_right k S0
  have b : (1 + 3 * u) * (2 : ℝ) ^ (-1060 : ℤ) ≤ 4 * 2 ^ (-1060 : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith only [u1]) t0
  linarith only [a, b, tiny1060]

end Common.Lengths
