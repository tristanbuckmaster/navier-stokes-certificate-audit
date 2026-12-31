import Audit.adjoint.AdjointBoundsGrowth

/-!
# `adjoint/adjoint_defect.py`: the column ROUNDING of `cell_bounds` (lines 517-521)

Page: `adjoint_defect.md`, section `cell_bounds`, row ROUNDING of the table.

`cell_bounds.rounding.contract`: the column ROUNDING is at least `sum of 12 eta^2 W`, where `eta` is formed exactly from
the held bounds and errors of `synthesis`, and from the held number `g = g_A + 40 u`. This is the last step only. Why
`eta / R` bounds the errors of the modes (Bessel, the errors of `synthesis`, Why (i)) is not in Lean, nor that the held
`g` is not below the exact `g_A + 40 u`.

Model. As in `AdjointBoundsHardy.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

/-! ### ROUNDING -/

/-- The slots 0, 3, 6 among 12 or 15. -/
def cell_bounds.vals {m : ℕ} (hm : 7 ≤ m) (v : Fin 3) : Fin m := ⟨3 * v.val, by omega⟩

/-- Lines 517-521 and 527-531 for one adjoint: `A`, `e` the bounds and errors of `synthesis` for the adjoint (12
slots), `Aw`, `ew` those for `W_0` (15 slots), `g` the held `g_A + 40 u`, `wt = wts['remainder']`. -/
noncomputable def cell_bounds.rounding (M : ArithModel) {N : ℕ} (A e : Fin 12 → Fin N → Float64Val)
    (Aw ew : Fin 15 → Fin N → Float64Val) (g : Float64Val) (wt : Fin N → Float64Val) : Prog Float64Val := do
  let Av ← Prog.each fun n => Assume.torch.sum M fun v => A (cell_bounds.vals (by norm_num) v) n
  let Aa ← Prog.each fun n => Assume.torch.sum M fun s => A s n
  let ev ← Prog.each fun n => Assume.torch.sum M fun v => e (cell_bounds.vals (by norm_num) v) n
  let ea ← Prog.each fun n => Assume.torch.sum M fun s => e s n
  let Bv ← Prog.each fun n => Assume.torch.sum M fun v => Aw (cell_bounds.vals (by norm_num) v) n
  let Ba ← Prog.each fun n => Assume.torch.sum M fun s => Aw s n
  let dv ← Prog.each fun n => Assume.torch.sum M fun v => ew (cell_bounds.vals (by norm_num) v) n
  let da ← Prog.each fun n => Assume.torch.sum M fun s => ew s n
  let s ← Assume.torch.sum M fun n =>
    let AN := M.add_rn (M.mul_rn (Av n) (Ba n)) (M.mul_rn (Bv n) (Aa n))
    let H := M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.mul_rn (Av n) (da n)) (M.mul_rn (ev n) (Ba n)))
      (M.mul_rn (Bv n) (ea n))) (M.mul_rn (dv n) (Aa n))) (M.mul_rn g AN)
    M.mul_rn (M.mul_rn (lit M 12) (M.mul_rn H H)) (wt n)
  pure (M.add_rn float64Zero s)

/-- The exact `eta` of one node, from the values of the held bounds and errors. -/
noncomputable def cell_bounds.eta {N : ℕ} (A e : Fin 12 → Fin N → Float64Val)
    (Aw ew : Fin 15 → Fin N → Float64Val) (g : ℝ) (n : Fin N) : ℝ :=
  let Av := ∑ v, (A (cell_bounds.vals (by norm_num) v) n).val
  let Aa := ∑ s, (A s n).val
  let ev := ∑ v, (e (cell_bounds.vals (by norm_num) v) n).val
  let ea := ∑ s, (e s n).val
  let Bv := ∑ v, (Aw (cell_bounds.vals (by norm_num) v) n).val
  let Ba := ∑ s, (Aw s n).val
  let dv := ∑ v, (ew (cell_bounds.vals (by norm_num) v) n).val
  let da := ∑ s, (ew s n).val
  Av * da + ev * Ba + Bv * ea + dv * Aa + g * (Av * Ba + Bv * Aa)

/-- With at most `10^4` nodes, bounds and errors `>= 0` (or infinite), `0 <= g <= 1`, and held weights not below the
exact ones `0 <= W <= 10^88`: the returned number bounds (`E ≲ S`) the sum of `12 eta^2 W`, `eta` exact. -/
def cell_bounds.rounding.Contract : Prop :=
  ∀ (M : ArithModel) (N : ℕ) (A e : Fin 12 → Fin N → Float64Val) (Aw ew : Fin 15 → Fin N → Float64Val)
    (g : Float64Val) (wt : Fin N → Float64Val) (W : Fin N → ℝ),
    N ≤ 10 ^ 4 → (∀ s n, NonNegOrInf (A s n)) → (∀ s n, NonNegOrInf (e s n)) →
    (∀ s n, NonNegOrInf (Aw s n)) → (∀ s n, NonNegOrInf (ew s n)) →
    NonNegOrInf g → (g.IsFin → g.val ≤ 1) →
    (∀ n, 0 ≤ W n ∧ W n ≤ 10 ^ 88 ∧ NonNegOrInf (wt n) ∧ ((wt n).IsFin → W n ≤ (wt n).val)) →
    ∀ S ∈ cell_bounds.rounding M A e Aw ew g wt,
      cell_bounds.Below (∑ n, W n * (12 * cell_bounds.eta A e Aw ew g.val n ^ 2)) S

namespace cell_bounds

/-- A held number `>= 0` that is at most `14` rounding steps below the exact `E >= 0`. -/
def Sum14 (E : ℝ) (x : Float64Val) : Prop := NonNegOrInf x ∧ (x.IsFin → 0 ≤ E ∧ (1 - u) ^ 14 * E ≤ x.val)

lemma sum14 (M : ArithModel) {m : ℕ} (hm : m ≤ 15) {f : Fin m → Float64Val} {r : Float64Val}
    (hr : r ∈ Assume.torch.sum M f) (hf : ∀ i, NonNegOrInf (f i)) : Sum14 (∑ i, (f i).val) r := by
  have s := Assume.torch.sum_lower M hr hf
  refine ⟨s.1, fun fin => ?_⟩
  obtain ⟨ff, low⟩ := s.2 fin
  have E0 : 0 ≤ ∑ i, (f i).val := Finset.sum_nonneg fun i _ => (hf i).2 (ff i)
  refine ⟨E0, le_trans (mul_le_mul_of_nonneg_right ?_ E0) low⟩
  exact pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one (by omega)

/-- One product of two sums. -/
lemma prod_low (M : ArithModel) {Ea Eb : ℝ} {a b : Float64Val} (ha : Sum14 Ea a) (hb : Sum14 Eb b)
    (f : (M.mul_rn a b).IsFin) :
    0 ≤ Ea * Eb ∧ 0 ≤ (M.mul_rn a b).val ∧ (1 - u) ^ 29 * (Ea * Eb) - etaMin / 2 ≤ (M.mul_rn a b).val := by
  obtain ⟨af, bf⟩ := mul_rn_isFin_args M f
  obtain ⟨Ea0, al⟩ := ha.2 af
  obtain ⟨Eb0, bl⟩ := hb.2 bf
  have a0 := ha.1.2 af
  have b0 := hb.1.2 bf
  have c0 := one_sub_u_nonneg
  have v : (M.mul_rn a b).val = M.rn (a.val * b.val) := mul_rn_val M f
  have low := rn_ge M (mul_nonneg a0 b0)
  rw [← v] at low
  refine ⟨mul_nonneg Ea0 Eb0, v ▸ rn_nonneg M (mul_nonneg a0 b0), ?_⟩
  have h1 := mul_le_mul al bl (mul_nonneg (pow_nonneg c0 14) Eb0) a0
  have h2 := mul_le_mul_of_nonneg_left h1 c0
  have e : (1 - u) * ((1 - u) ^ 14 * Ea * ((1 - u) ^ 14 * Eb)) = (1 - u) ^ 29 * (Ea * Eb) := by ring
  linarith only [h2, e, low]

/-- One rounded addition of two numbers that are below their exact values by the factor `(1-u)^k` and a loss. -/
lemma add_low' (M : ArithModel) {k : ℕ} {Ea Eb da db : ℝ} {a b : Float64Val} (da0 : 0 ≤ da) (db0 : 0 ≤ db)
    (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) (al : (1 - u) ^ k * Ea - da ≤ a.val) (bl : (1 - u) ^ k * Eb - db ≤ b.val)
    (f : (M.add_rn a b).IsFin) :
    0 ≤ (M.add_rn a b).val ∧ (1 - u) ^ (k + 1) * (Ea + Eb) - (da + db) ≤ (M.add_rn a b).val := by
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have low := one_sub_mul_le_add_rn M f (add_nonneg a0 b0)
  refine ⟨le_trans (mul_nonneg c0 (add_nonneg a0 b0)) low, ?_⟩
  have h := mul_le_mul_of_nonneg_left (add_le_add al bl) c0
  have h2 : (1 - u) * (da + db) ≤ da + db := mul_le_of_le_one_left (add_nonneg da0 db0) c1
  have e : (1 - u) * ((1 - u) ^ k * Ea - da + ((1 - u) ^ k * Eb - db)) =
      (1 - u) ^ (k + 1) * (Ea + Eb) - (1 - u) * (da + db) := by rw [pow_succ]; ring
  linarith only [h, h2, e, low]

/-- One node of lines 519-521. -/
lemma rounding_node (M : ArithModel) {Av Aa ev ea Bv Ba dv da g w : Float64Val} {xAv xAa xev xea xBv xBa xdv xda W : ℝ}
    (hAv : Sum14 xAv Av) (hAa : Sum14 xAa Aa) (hev : Sum14 xev ev) (hea : Sum14 xea ea) (hBv : Sum14 xBv Bv)
    (hBa : Sum14 xBa Ba) (hdv : Sum14 xdv dv) (hda : Sum14 xda da) (gn : NonNegOrInf g) (g1 : g.IsFin → g.val ≤ 1)
    (W0 : 0 ≤ W) (W1 : W ≤ 10 ^ 88) (wn : NonNegOrInf w) (wl : w.IsFin → W ≤ w.val) :
    let AN := M.add_rn (M.mul_rn Av Ba) (M.mul_rn Bv Aa)
    let H := M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.mul_rn Av da) (M.mul_rn ev Ba)) (M.mul_rn Bv ea))
      (M.mul_rn dv Aa)) (M.mul_rn g AN)
    let t := M.mul_rn (M.mul_rn (lit M 12) (M.mul_rn H H)) w
    NonNegOrInf t ∧ (t.IsFin →
      W * (12 * (xAv * xda + xev * xBa + xBv * xea + xdv * xAa + g.val * (xAv * xBa + xBv * xAa)) ^ 2) ≤
        (1 + 200 * u) * t.val + 10 ^ 92 * etaMin) := by
  intro AN H t
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  have h12 : (lit M 12).IsFin ∧ (lit M 12).val = 12 := by
    have h := int_lit M (m := 12) (by norm_num)
    simpa using h
  have n12 : NonNegOrInf (lit M 12) := nonNegOrInf_of_fin h12.1 (by rw [h12.2]; norm_num)
  have nn : ∀ {a b}, NonNegOrInf a → NonNegOrInf b → NonNegOrInf (M.mul_rn a b) := fun ha hb =>
    nonNegOrInf_mul_rn M ha hb
  have ANn : NonNegOrInf AN := nonNegOrInf_add_rn M (nn hAv.1 hBa.1) (nn hBv.1 hAa.1)
  have Hn : NonNegOrInf H := nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
    (nonNegOrInf_add_rn M (nn hAv.1 hda.1) (nn hev.1 hBa.1)) (nn hBv.1 hea.1)) (nn hdv.1 hAa.1)) (nn gn ANn)
  have tn : NonNegOrInf t := nn (nn n12 (nn Hn Hn)) wn
  refine ⟨tn, fun f => ?_⟩
  obtain ⟨mf, wf⟩ := mul_rn_isFin_args M f
  obtain ⟨-, sf⟩ := mul_rn_isFin_args M mf
  obtain ⟨Hf, -⟩ := mul_rn_isFin_args M sf
  obtain ⟨f4, f5⟩ := add_rn_isFin_args M Hf
  obtain ⟨f3, p4⟩ := add_rn_isFin_args M f4
  obtain ⟨f2, p3⟩ := add_rn_isFin_args M f3
  obtain ⟨p1, p2⟩ := add_rn_isFin_args M f2
  obtain ⟨gf, ANf⟩ := mul_rn_isFin_args M f5
  obtain ⟨q1, q2⟩ := add_rn_isFin_args M ANf
  have a1 := prod_low M hAv hda p1
  have a2 := prod_low M hev hBa p2
  have a3 := prod_low M hBv hea p3
  have a4 := prod_low M hdv hAa p4
  have b1 := prod_low M hAv hBa q1
  have b2 := prod_low M hBv hAa q2
  have half : 0 ≤ etaMin / 2 := by linarith only [eta]
  have AN' := add_low' M (k := 29) half half b1.2.1 b2.2.1 b1.2.2 b2.2.2 ANf
  have h2 := add_low' M (k := 29) half half a1.2.1 a2.2.1 a1.2.2 a2.2.2 f2
  have a3' : (1 - u) ^ 30 * (xBv * xea) - etaMin / 2 ≤ (M.mul_rn Bv ea).val :=
    le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 c1 (by norm_num)) a3.1) _) a3.2.2
  have h3 := add_low' M (k := 30) (add_nonneg half half) half h2.1 a3.2.1 h2.2 a3' f3
  have a4' : (1 - u) ^ 31 * (xdv * xAa) - etaMin / 2 ≤ (M.mul_rn dv Aa).val :=
    le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 c1 (by norm_num)) a4.1) _) a4.2.2
  have h4 := add_low' M (k := 31) (add_nonneg (add_nonneg half half) half) half h3.1 a4.2.1 h3.2 a4' f4
  -- the product with `g`
  set N0 := xAv * xBa + xBv * xAa with hN0
  have N00 : 0 ≤ N0 := add_nonneg b1.1 b2.1
  have g0 : 0 ≤ g.val := gn.2 gf
  have gv : (M.mul_rn g AN).val = M.rn (g.val * AN.val) := mul_rn_val M f5
  have AN0 : 0 ≤ AN.val := AN'.1
  have glow := rn_ge M (mul_nonneg g0 AN0)
  rw [← gv] at glow
  have gAN0 : 0 ≤ (M.mul_rn g AN).val := gv ▸ rn_nonneg M (mul_nonneg g0 AN0)
  have a5 : (1 - u) ^ 32 * (g.val * N0) - 3 / 2 * etaMin ≤ (M.mul_rn g AN).val := by
    have h1 := mul_le_mul_of_nonneg_left AN'.2 g0
    have h5 := mul_le_mul_of_nonneg_left h1 c0
    have s1 : (1 - u) * g.val ≤ 1 := mul_le_one₀ c1 g0 (g1 gf)
    have s2 := mul_le_mul_of_nonneg_right s1 (show 0 ≤ etaMin / 2 + etaMin / 2 by linarith only [eta])
    have s3 : (1 - u) ^ 32 * (g.val * N0) ≤ (1 - u) ^ 31 * (g.val * N0) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 c1 (by norm_num)) (mul_nonneg g0 N00)
    have e : (1 - u) * (g.val * ((1 - u) ^ (29 + 1) * N0 - (etaMin / 2 + etaMin / 2))) =
        (1 - u) ^ 31 * (g.val * N0) - (1 - u) * g.val * (etaMin / 2 + etaMin / 2) := by ring
    linarith only [h5, e, s2, s3, glow]
  have h5 := add_low' M (k := 32) (add_nonneg (add_nonneg (add_nonneg half half) half) half)
    (show 0 ≤ 3 / 2 * etaMin by linarith only [eta]) h4.1 gAN0 h4.2 a5 Hf
  set Eta := xAv * xda + xev * xBa + xBv * xea + xdv * xAa + g.val * N0 with hEta
  have Eta0 : 0 ≤ Eta := add_nonneg (add_nonneg (add_nonneg (add_nonneg a1.1 a2.1) a3.1) a4.1)
    (mul_nonneg g0 N00)
  have H0 : 0 ≤ H.val := h5.1
  have Hlow : (1 - u) ^ 33 * Eta - 4 * etaMin ≤ H.val := by
    have : (1 - u) ^ 33 * Eta - (etaMin / 2 + etaMin / 2 + etaMin / 2 + etaMin / 2 + 3 / 2 * etaMin) ≤ H.val :=
      h5.2
    linarith only [this, eta]
  have up : Eta ≤ (1 + 25 * u) * ((1 + 20 * u) * H.val) + 4000 * etaMin := by
    have b : 1 - 33 * u ≤ (1 - u) ^ 33 := by
      have := bernoulli_one_sub_u 33
      push_cast at this
      exact this
    have k : 1 ≤ (1 + 45 * u) * (1 - u) ^ 33 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 + 45 * u by linarith only [un]))
      have e : (1 + 45 * u) * (1 - 33 * u) = 1 + u * (12 - 1485 * u) := by ring
      rw [e]
      exact le_add_of_nonneg_right (mul_nonneg un (by linarith only [uu]))
    have h1 := le_mul_of_one_le_left Eta0 k
    have h6 := mul_le_mul_of_nonneg_left (show (1 - u) ^ 33 * Eta ≤ H.val + 4 * etaMin by linarith only [Hlow])
      (show (0 : ℝ) ≤ 1 + 45 * u by linarith only [un])
    rw [mul_assoc] at h1
    have h7 : (1 + 45 * u) * H.val ≤ (1 + 25 * u) * ((1 + 20 * u) * H.val) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ H0
      have e : (1 + 25 * u) * (1 + 20 * u) = 1 + 45 * u + 500 * u ^ 2 := by ring
      linarith only [e, sq_nonneg u]
    have h8 : (1 + 45 * u) * (4 * etaMin) ≤ 4000 * etaMin := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [uu]) eta
    have e : (1 + 45 * u) * (H.val + 4 * etaMin) = (1 + 45 * u) * H.val + (1 + 45 * u) * (4 * etaMin) := by ring
    linarith only [h1, h6, h7, h8, e]
  -- the square, 12 and the weight
  set B := (1 + 20 * u) * H.val with hB
  have B0 : 0 ≤ B := mul_nonneg (by linarith only [un]) H0
  have key := square_le (h := 1) Eta0 B0 (show 0 ≤ 4000 * etaMin by linarith only [eta]) le_rfl zero_le_one
    (by norm_num) up
  rw [one_mul, one_mul] at key
  have sv : (M.mul_rn H H).val = M.rn (H.val * H.val) := mul_rn_val M sf
  have slow := rn_ge M (mul_self_nonneg H.val)
  rw [← sv, ← pow_two] at slow
  have s0 : 0 ≤ (M.mul_rn H H).val := sv ▸ rn_nonneg M (mul_self_nonneg _)
  set sq := (M.mul_rn H H).val with hsq
  have mv : (M.mul_rn (lit M 12) (M.mul_rn H H)).val = M.rn (12 * sq) := by
    rw [mul_rn_val M mf, h12.2]
  have mlow := rn_ge M (show 0 ≤ 12 * sq by linarith only [s0])
  rw [← mv] at mlow
  have m0 : 0 ≤ (M.mul_rn (lit M 12) (M.mul_rn H H)).val := mv ▸ rn_nonneg M (by linarith only [s0])
  set m := (M.mul_rn (lit M 12) (M.mul_rn H H)).val with hm
  have w0 : 0 ≤ w.val := wn.2 wf
  have tv : t.val = M.rn (m * w.val) := mul_rn_val M f
  have tlow := rn_ge M (mul_nonneg m0 w0)
  rw [← tv] at tlow
  have T0 : 0 ≤ t.val := tn.2 f
  have m2 : (1 - u) ^ 2 * (12 * H.val ^ 2) - 7 * etaMin ≤ m := by
    have h1 := mul_le_mul_of_nonneg_left slow (show (0 : ℝ) ≤ (1 - u) * 12 by linarith only [c0])
    have s3 : (1 - u) * 12 * (etaMin / 2) ≤ 12 * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [un]) (by linarith only [eta])
    have e1 : (1 - u) * 12 * ((1 - u) * H.val ^ 2 - etaMin / 2) =
        (1 - u) ^ 2 * (12 * H.val ^ 2) - (1 - u) * 12 * (etaMin / 2) := by ring
    have e2 : (1 - u) * 12 * sq = (1 - u) * (12 * sq) := by ring
    linarith only [h1, s3, e1, e2, mlow, eta]
  have tlow2 : (1 - u) ^ 3 * (12 * H.val ^ 2 * W) - 10 ^ 89 * etaMin ≤ t.val := by
    have h1 := mul_le_mul_of_nonneg_left (wl wf) m0
    have h6 := mul_le_mul_of_nonneg_right m2 W0
    have h7 := mul_le_mul_of_nonneg_left (h6.trans h1) c0
    have s4 : (1 - u) * (7 * etaMin * W) ≤ 7 * etaMin * 10 ^ 88 :=
      (mul_le_of_le_one_left (mul_nonneg (by linarith only [eta]) W0) c1).trans
        (mul_le_mul_of_nonneg_left W1 (by linarith only [eta]))
    have e : (1 - u) * (((1 - u) ^ 2 * (12 * H.val ^ 2) - 7 * etaMin) * W) =
        (1 - u) ^ 3 * (12 * H.val ^ 2 * W) - (1 - u) * (7 * etaMin * W) := by ring
    have s5 : 7 * etaMin * 10 ^ 88 + etaMin / 2 ≤ 10 ^ 89 * etaMin := by
      have e6 : 7 * etaMin * 10 ^ 88 + etaMin / 2 = (7 * 10 ^ 88 + 1 / 2) * etaMin := by ring
      rw [e6]
      exact mul_le_mul_of_nonneg_right (by norm_num) eta
    linarith only [h7, s4, e, s5, tlow]
  have coef : (1 + u) * (1 + 25 * u) ^ 2 * (1 + 20 * u) ^ 2 ≤ (1 + 200 * u) * (1 - u) ^ 3 := by
    have k1 : (1 + 25 * u) ^ 2 ≤ 1 + 51 * u := by
      have e : (1 + 25 * u) ^ 2 = 1 + 50 * u + u * (625 * u) := by ring
      have := mul_le_mul_of_nonneg_left (show 625 * u ≤ 1 by linarith only [uu]) un
      linarith only [e, this]
    have k2 : (1 + 20 * u) ^ 2 ≤ 1 + 41 * u := by
      have e : (1 + 20 * u) ^ 2 = 1 + 40 * u + u * (400 * u) := by ring
      have := mul_le_mul_of_nonneg_left (show 400 * u ≤ 1 by linarith only [uu]) un
      linarith only [e, this]
    have k3 : (1 + u) * (1 + 25 * u) ^ 2 ≤ 1 + 53 * u := by
      have h1 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 + u by linarith only [un])
      have e : (1 + u) * (1 + 51 * u) = 1 + 52 * u + u * (51 * u) := by ring
      have := mul_le_mul_of_nonneg_left (show 51 * u ≤ 1 by linarith only [uu]) un
      linarith only [h1, e, this]
    have k4 : (1 + u) * (1 + 25 * u) ^ 2 * (1 + 20 * u) ^ 2 ≤ 1 + 95 * u := by
      have h1 := mul_le_mul k3 k2 (sq_nonneg _) (show (0 : ℝ) ≤ 1 + 53 * u by linarith only [un])
      have e : (1 + 53 * u) * (1 + 41 * u) = 1 + 94 * u + u * (2173 * u) := by ring
      have := mul_le_mul_of_nonneg_left (show 2173 * u ≤ 1 by linarith only [uu]) un
      linarith only [h1, e, this]
    have b : 1 - 3 * u ≤ (1 - u) ^ 3 := by
      have := bernoulli_one_sub_u 3
      push_cast at this
      exact this
    refine k4.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 + 200 * u by linarith only [un])))
    have e : (1 + 200 * u) * (1 - 3 * u) = 1 + 197 * u - u * (600 * u) := by ring
    have := mul_le_mul_of_nonneg_left (show 600 * u ≤ 1 by linarith only [uu]) un
    linarith only [e, this, un]
  have P0 : 0 ≤ 12 * H.val ^ 2 * W := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) W0
  have h1 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 12 * W by linarith only [W0])
  have h6 := mul_le_mul_of_nonneg_right coef P0
  have h7 := mul_le_mul_of_nonneg_left (show (1 - u) ^ 3 * (12 * H.val ^ 2 * W) ≤ t.val + 10 ^ 89 * etaMin by
    linarith only [tlow2]) (show (0 : ℝ) ≤ 1 + 200 * u by linarith only [un])
  have h8 := mul_le_mul_of_nonneg_right W1 (show 0 ≤ 12 * etaMin by linarith only [eta])
  have h9 : (1 + 200 * u) * (10 ^ 89 * etaMin) + 10 ^ 88 * (12 * etaMin) ≤ 10 ^ 92 * etaMin := by
    have s6 := mul_le_mul_of_nonneg_right (show 1 + 200 * u ≤ 2 by linarith only [uu])
      (show (0 : ℝ) ≤ 10 ^ 89 * etaMin from mul_nonneg (by norm_num) etaMin_nonneg)
    have s7 : 2 * ((10 : ℝ) ^ 89 * etaMin) + 10 ^ 88 * (12 * etaMin) ≤ 10 ^ 92 * etaMin := by
      have e6 : 2 * ((10 : ℝ) ^ 89 * etaMin) + 10 ^ 88 * (12 * etaMin) =
          (2 * 10 ^ 89 + 10 ^ 88 * 12) * etaMin := by ring
      rw [e6]
      exact mul_le_mul_of_nonneg_right (by norm_num) eta
    linarith only [s6, s7]
  have e1 : 12 * W * ((1 + u) * (1 + 25 * u) ^ 2 * B ^ 2 + etaMin) =
      (1 + u) * (1 + 25 * u) ^ 2 * (1 + 20 * u) ^ 2 * (12 * H.val ^ 2 * W) + W * (12 * etaMin) := by
    rw [hB]; ring
  have e2 : 12 * W * Eta ^ 2 = W * (12 * Eta ^ 2) := by ring
  have e3 : (1 + 200 * u) * (1 - u) ^ 3 * (12 * H.val ^ 2 * W) =
      (1 + 200 * u) * ((1 - u) ^ 3 * (12 * H.val ^ 2 * W)) := by ring
  have e4 : (1 + 200 * u) * (t.val + 10 ^ 89 * etaMin) =
      (1 + 200 * u) * t.val + (1 + 200 * u) * (10 ^ 89 * etaMin) := by ring
  linarith only [h1, h6, h7, h8, h9, e1, e2, e3, e4]

end cell_bounds

/-- The contract of the column ROUNDING (statement: `cell_bounds.rounding.Contract`). -/
theorem cell_bounds.rounding.contract : cell_bounds.rounding.Contract := by
  intro M N A e Aw ew g wt W hN hA he hAw hew gn g1 hW S hS
  unfold cell_bounds.rounding at hS
  obtain ⟨Av, h1, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Aa, h2, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨ev, h3, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨ea, h4, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Bv, h5, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Ba, h6, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨dv, h7, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨da, h8, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨s, hs, hS⟩ := Prog.mem_bind.1 hS
  have eS := Prog.mem_pure.1 hS
  rw [eS]
  refine cell_bounds.below_add_zero M ?_
  have nd := fun n => cell_bounds.rounding_node M (g := g) (w := wt n) (W := W n)
    (cell_bounds.sum14 M (by norm_num) (h1 n) (fun _ => hA _ _))
    (cell_bounds.sum14 M (by norm_num) (h2 n) (fun _ => hA _ _))
    (cell_bounds.sum14 M (by norm_num) (h3 n) (fun _ => he _ _))
    (cell_bounds.sum14 M (by norm_num) (h4 n) (fun _ => he _ _))
    (cell_bounds.sum14 M (by norm_num) (h5 n) (fun _ => hAw _ _))
    (cell_bounds.sum14 M (by norm_num) (h6 n) (fun _ => hAw _ _))
    (cell_bounds.sum14 M (by norm_num) (h7 n) (fun _ => hew _ _))
    (cell_bounds.sum14 M (by norm_num) (h8 n) (fun _ => hew _ _))
    gn g1 (hW n).1 (hW n).2.1 (hW n).2.2.1 (hW n).2.2.2
  have total := cell_bounds.sum_up M (hN.trans (by norm_num)) (a := 200) (d := 10 ^ 92 * etaMin)
    (e := fun n => W n * (12 * cell_bounds.eta A e Aw ew g.val n ^ 2)) (by norm_num) (by norm_num)
    (mul_nonneg (by norm_num) etaMin_nonneg) hs (fun n => (nd n).1) (fun n => (nd n).2)
  refine cell_bounds.below_of total.1 (fun f => ?_)
  have S0 : 0 ≤ s.val := total.1.2 f
  have k1 := total.2 f
  have k2 : (1 + (200 + 200000) * u) * s.val ≤ (1 + 10 ^ 6 * u) * s.val :=
    mul_le_mul_of_nonneg_right (by linarith only [u_nonneg]) S0
  have k3 : (80401 : ℝ) * (10 ^ 92 * etaMin) ≤ 10 ^ 101 * etaMin := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) etaMin_nonneg
  exact k1.trans (add_le_add k2 k3)

/-- A result exists. -/
theorem cell_bounds.rounding.exists_result (M : ArithModel) {N : ℕ} (A e : Fin 12 → Fin N → Float64Val)
    (Aw ew : Fin 15 → Fin N → Float64Val) (g : Float64Val) (wt : Fin N → Float64Val) :
    ∃ S, S ∈ cell_bounds.rounding M A e Aw ew g wt := by
  unfold cell_bounds.rounding
  have s : ∀ {m : ℕ} (f : Fin N → Fin m → Float64Val),
      ∃ r, r ∈ Prog.each fun n => Assume.torch.sum M (f n) := fun _ =>
    Prog.exists_each fun _ => Assume.torch.exists_sum M _
  exact Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ =>
    Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ =>
    Prog.exists_bind (s _) fun _ _ => Prog.exists_bind (s _) fun _ _ =>
    Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

/-- The hypotheses of the contract can hold together (one node, all numbers 0). -/
example (M : ArithModel) : ∀ S ∈ cell_bounds.rounding M (N := 1) (fun _ _ => float64Zero) (fun _ _ => float64Zero)
    (fun _ _ => float64Zero) (fun _ _ => float64Zero) float64Zero (fun _ => float64Zero),
    cell_bounds.Below (∑ n : Fin 1, (0 : ℝ) * (12 * cell_bounds.eta (fun _ _ => float64Zero) (fun _ _ => float64Zero)
      (fun _ _ => float64Zero) (fun _ _ => float64Zero) float64Zero.val n ^ 2)) S := by
  have zf : NonNegOrInf float64Zero := nonNegOrInf_zero
  exact cell_bounds.rounding.contract M 1 _ _ _ _ _ _ (fun _ => 0) (by norm_num) (fun _ _ => zf) (fun _ _ => zf)
    (fun _ _ => zf) (fun _ _ => zf) zf (fun _ => by simp [val_float64Zero])
    (fun _ => ⟨le_rfl, by norm_num, zf, fun _ => by simp [val_float64Zero]⟩)

#print axioms adjoint.adjoint_defect.cell_bounds.rounding.contract

end adjoint.adjoint_defect
