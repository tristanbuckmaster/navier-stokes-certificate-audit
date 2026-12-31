import Audit.adjoint.AdjointBoundsHardy

/-!
# `adjoint/adjoint_defect.py`: `hardy` of `cell_bounds`, one component (lines 405-413)

The radius, the number `B` of one component and its weighted square bound the exact combination. Used by
`AdjointBoundsHardyProof.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

namespace cell_bounds

/-! ### One component -/

/-- The radius `R.sum(0) + 16 u G.abs().sum(0)` is large enough for the sum of the radii and `8 u s`. -/
lemma radius_low (M : ArithModel) {G : Fin 3 → ComplexF} {R mu : Fin 3 → Float64Val} {sR sG : Float64Val}
    (hR : ∀ i, NonNegOrInf (R i)) (hsR : sR ∈ Assume.torch.sum M R) (hmu : ∀ i, mu i ∈ torch_modulus (G i))
    (hsG : sG ∈ Assume.torch.sum M mu) (f : (M.add_rn sR (M.mul_rn (lit M (16 * u)) sG)).IsFin) :
    (∀ i, (R i).IsFin ∧ (G i).IsFin) ∧ 0 ≤ (M.add_rn sR (M.mul_rn (lit M (16 * u)) sG)).val ∧
    (1 - u) * ((1 - u) ^ 2 * ((R 0).val + (R 1).val + (R 2).val) +
        8 * u * (‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖) - etaMin) ≤
      (M.add_rn sR (M.mul_rn (lit M (16 * u)) sG)).val := by
  have un := u_nonneg
  have uu : u ≤ 1 / 1000 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  obtain ⟨sRf, pf⟩ := add_rn_isFin_args M f
  obtain ⟨lf, sGf⟩ := mul_rn_isFin_args M pf
  have s1 := Assume.torch.sum_lower M hsR hR
  have s2 := Assume.torch.sum_lower M hsG fun i => (hmu i).1
  obtain ⟨Rf, Rlow⟩ := s1.2 sRf
  obtain ⟨muf, mulow⟩ := s2.2 sGf
  rw [Fin.sum_univ_three] at Rlow mulow
  have m := fun i => modulus_facts (hmu i) (muf i)
  refine ⟨fun i => ⟨Rf i, (m i).1⟩, ?_⟩
  have sR0 : 0 ≤ sR.val := s1.1.2 sRf
  have sG0 : 0 ≤ sG.val := s2.1.2 sGf
  have n16 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 16 * u := by
    refine small_normal (le_trans (show (1 : ℝ) / 10 ^ 200 ≤ 16 * (1 / 10 ^ 18) by norm_num) ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold u; norm_num
  have l16 : (1 - u) * (16 * u) ≤ (lit M (16 * u)).val := by
    have h : (lit M (16 * u)).val = M.rn (16 * u) := roundRNVal_val M lf
    rw [h]; exact rn_ge_of_normal M n16
  have l0 : 0 ≤ (lit M (16 * u)).val := le_trans (mul_nonneg c0 (by linarith only [un])) l16
  set s := ‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖ with hs
  have s0 : 0 ≤ s := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have musum : (1 - 6 * u) * s - 9 * etaMin ≤ (mu 0).val + (mu 1).val + (mu 2).val := by
    have e : (1 - 6 * u) * s = (1 - 6 * u) * ‖(G 0).val‖ + (1 - 6 * u) * ‖(G 1).val‖ +
        (1 - 6 * u) * ‖(G 2).val‖ := by rw [hs]; ring
    linarith only [e, (m 0).2.2.2, (m 1).2.2.2, (m 2).2.2.2]
  have e2 : (3 : ℕ) - 1 = 2 := rfl
  rw [e2] at Rlow mulow
  have sGlow : (1 - u) ^ 2 * ((1 - 6 * u) * s - 9 * etaMin) ≤ sG.val :=
    (mul_le_mul_of_nonneg_left musum (pow_nonneg c0 2)).trans mulow
  have prod : (1 - u) ^ 3 * (16 * u) * ((1 - 6 * u) * s - 9 * etaMin) ≤ (lit M (16 * u)).val * sG.val := by
    have h1 := mul_le_mul_of_nonneg_right l16 sG0
    have h2 := mul_le_mul_of_nonneg_left sGlow (mul_nonneg c0 (show 0 ≤ 16 * u by linarith only [un]))
    have e : (1 - u) * (16 * u) * ((1 - u) ^ 2 * ((1 - 6 * u) * s - 9 * etaMin)) =
        (1 - u) ^ 3 * (16 * u) * ((1 - 6 * u) * s - 9 * etaMin) := by ring
    linarith only [h1, h2, e]
  have v : (M.mul_rn (lit M (16 * u)) sG).val = M.rn ((lit M (16 * u)).val * sG.val) := mul_rn_val M pf
  have lp := rn_ge M (mul_nonneg l0 sG0)
  rw [← v] at lp
  have p0 : 0 ≤ (M.mul_rn (lit M (16 * u)) sG).val := v ▸ rn_nonneg M (mul_nonneg l0 sG0)
  -- the product is large enough
  have coef : 8 * u ≤ (1 - u) ^ 4 * (16 * u) * (1 - 6 * u) := by
    have b : 1 - 4 * u ≤ (1 - u) ^ 4 := by
      have := bernoulli_one_sub_u 4
      push_cast at this
      exact this
    have c5 : (0 : ℝ) ≤ 1 - 6 * u := by linarith only [uu]
    have half : 1 / 2 ≤ (1 - u) ^ 4 * (1 - 6 * u) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right b c5)
      nlinarith only [uu, un, mul_nonneg un un]
    have := mul_le_mul_of_nonneg_left half (show 0 ≤ 16 * u by linarith only [un])
    have e : (1 - u) ^ 4 * (16 * u) * (1 - 6 * u) = 16 * u * ((1 - u) ^ 4 * (1 - 6 * u)) := by ring
    linarith only [this, e]
  have etas : (1 - u) ^ 4 * (16 * u) * (9 * etaMin) ≤ etaMin / 2 := by
    have h1 : (1 - u) ^ 4 ≤ 1 := pow_le_one₀ c0 one_sub_u_le_one
    have h2 : (1 - u) ^ 4 * (16 * u) ≤ 16 * u := mul_le_of_le_one_left (by linarith only [un]) h1
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * etaMin by linarith only [eta])
    have h4 := mul_le_mul_of_nonneg_right (show 16 * u * 9 ≤ 1 / 2 by linarith only [uu]) eta
    have e : 16 * u * (9 * etaMin) = 16 * u * 9 * etaMin := by ring
    linarith only [h3, h4, e]
  have low16 : 8 * u * s - etaMin ≤ (M.mul_rn (lit M (16 * u)) sG).val := by
    have h1 := mul_le_mul_of_nonneg_left prod c0
    have h2 := mul_le_mul_of_nonneg_right coef s0
    have e : (1 - u) * ((1 - u) ^ 3 * (16 * u) * ((1 - 6 * u) * s - 9 * etaMin)) =
        (1 - u) ^ 4 * (16 * u) * (1 - 6 * u) * s - (1 - u) ^ 4 * (16 * u) * (9 * etaMin) := by ring
    linarith only [h1, h2, e, etas, lp]
  have la := one_sub_mul_le_add_rn M f (add_nonneg sR0 p0)
  refine ⟨le_trans (mul_nonneg c0 (add_nonneg sR0 p0)) la, le_trans ?_ la⟩
  refine mul_le_mul_of_nonneg_left ?_ c0
  linarith only [Rlow, low16]

/-- The number `B` of one component bounds the exact combination: `|C| <= (1+25u) B + 4000 eta`. `Rs` is the radius
before the potential, `Rc` after it, `cart` the held component, `P`, `Pv` the potential and its radius (0 without one). -/
lemma comp_le {nc m s sR3 Rs Rc B pv C : ℝ} (m0 : 0 ≤ m) (s0 : 0 ≤ s) (R0 : 0 ≤ sR3) (p0 : 0 ≤ pv)
    (hmod : nc ≤ (1 + 6 * u) * m + 3 * etaMin)
    (hC : C ≤ (1 + 2 * u) * nc + 8 * u * s + (1 + 8 * u) * sR3 + 3003 * etaMin + pv)
    (Rslow : (1 - u) * ((1 - u) ^ 2 * sR3 + 8 * u * s - etaMin) ≤ Rs)
    (Rclow : (1 - u) * Rs + (1 - u) ^ 2 * pv ≤ Rc)
    (Blow : (1 - u) * (((1 - u) * m - etaMin / 2) + Rc) ≤ B) :
    C ≤ (1 + 25 * u) * B + 4000 * etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 1000 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  set X := m + sR3 + 8 * u * s + pv with hX
  have us : 0 ≤ 8 * u * s := mul_nonneg (by linarith only [un]) s0
  have X0 : 0 ≤ X := by linarith only [hX, m0, R0, p0, us]
  have low : (1 - u) ^ 5 * X - 2 * etaMin ≤ B := by
    have pow : ∀ k : ℕ, k ≤ 5 → (1 - u) ^ 5 ≤ (1 - u) ^ k := fun k hk => pow_le_pow_of_le_one c0 c1 hk
    have a1 := mul_le_mul_of_nonneg_right (pow 2 (by norm_num)) m0
    have a2 := mul_le_mul_of_nonneg_right (pow 3 (by norm_num)) us
    have a3 := mul_le_mul_of_nonneg_right (pow 3 (by norm_num)) p0
    have h1 := mul_le_mul_of_nonneg_left Rslow (mul_nonneg c0 c0)
    have h2 := mul_le_mul_of_nonneg_left Rclow c0
    have e1 : (1 - u) * (1 - u) * ((1 - u) * ((1 - u) ^ 2 * sR3 + 8 * u * s - etaMin)) =
        (1 - u) ^ 5 * sR3 + (1 - u) ^ 3 * (8 * u * s) - (1 - u) ^ 3 * etaMin := by ring
    have e2 : (1 - u) * ((1 - u) * Rs + (1 - u) ^ 2 * pv) = (1 - u) * (1 - u) * Rs + (1 - u) ^ 3 * pv := by ring
    have e3 : (1 - u) * (((1 - u) * m - etaMin / 2) + Rc) =
        (1 - u) ^ 2 * m - (1 - u) * (etaMin / 2) + (1 - u) * Rc := by ring
    have s1 : (1 - u) ^ 3 * etaMin ≤ etaMin := mul_le_of_le_one_left eta (pow_le_one₀ c0 c1)
    have s2 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by linarith only [eta]) c1
    have e4 : (1 - u) ^ 5 * X = (1 - u) ^ 5 * m + (1 - u) ^ 5 * sR3 + (1 - u) ^ 5 * (8 * u * s) +
        (1 - u) ^ 5 * pv := by rw [hX]; ring
    linarith only [a1, a2, a3, h1, h2, e1, e2, e3, e4, s1, s2, Blow, eta]
  have up : (1 + 9 * u) * X ≤ (1 + 25 * u) * ((1 - u) ^ 5 * X) := by
    have b : 1 - 5 * u ≤ (1 - u) ^ 5 := by
      have := bernoulli_one_sub_u 5
      push_cast at this
      exact this
    have k : (0 : ℝ) ≤ 1 + 25 * u := by linarith only [un]
    have h : 1 + 9 * u ≤ (1 + 25 * u) * (1 - u) ^ 5 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left b k)
      nlinarith only [un, mul_nonneg un (show (0 : ℝ) ≤ 11 - 125 * u by linarith only [uu])]
    have := mul_le_mul_of_nonneg_right h X0
    rwa [mul_assoc] at this
  have C9 : C ≤ (1 + 9 * u) * X + 3007 * etaMin := by
    have k : (0 : ℝ) ≤ 1 + 2 * u := by linarith only [un]
    have h1 := mul_le_mul_of_nonneg_left hmod k
    have c2 : (1 + 2 * u) * (1 + 6 * u) ≤ 1 + 9 * u := by
      nlinarith only [un, mul_nonneg un (show (0 : ℝ) ≤ 1 - 12 * u by linarith only [uu])]
    have h2 := mul_le_mul_of_nonneg_right c2 m0
    have h3 := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 4 / 3 by linarith only [uu])
      (show 0 ≤ 3 * etaMin by linarith only [eta])
    have e : (1 + 2 * u) * ((1 + 6 * u) * m + 3 * etaMin) =
        (1 + 2 * u) * (1 + 6 * u) * m + (1 + 2 * u) * (3 * etaMin) := by ring
    have eX : (1 + 9 * u) * X = (1 + 9 * u) * m + (1 + 9 * u) * sR3 + (1 + 9 * u) * (8 * u * s) +
        (1 + 9 * u) * pv := by rw [hX]; ring
    have a1 := mul_le_mul_of_nonneg_right (show 1 + 8 * u ≤ 1 + 9 * u by linarith only [un]) R0
    have a2 := le_mul_of_one_le_left us (show (1 : ℝ) ≤ 1 + 9 * u by linarith only [un])
    have a3 := le_mul_of_one_le_left p0 (show (1 : ℝ) ≤ 1 + 9 * u by linarith only [un])
    linarith only [hC, h1, h2, h3, e, eX, a1, a2, a3]
  have h1 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 + 25 * u by linarith only [un])
  have h2 := mul_le_mul_of_nonneg_right (show 1 + 25 * u ≤ 2 by linarith only [uu])
    (show 0 ≤ 2 * etaMin by linarith only [eta])
  have e : (1 + 25 * u) * ((1 - u) ^ 5 * X - 2 * etaMin) =
      (1 + 25 * u) * ((1 - u) ^ 5 * X) - (1 + 25 * u) * (2 * etaMin) := by ring
  linarith only [C9, up, h1, h2, e, eta]

/-- The square times the weight: from `B` to the term `t` that is summed. -/
lemma term_le (M : ArithModel) {B hw : Float64Val} {h x : ℝ} (B0 : 0 ≤ B.val) (h0 : 0 ≤ h) (h8 : h ≤ 8)
    (x0 : 0 ≤ x) (hwlow : hw.IsFin → (1 - u) * h ≤ hw.val) (hwn : NonNegOrInf hw)
    (le : x ≤ (1 + 25 * u) * B.val + 4000 * etaMin) (f : (M.mul_rn (M.mul_rn B B) hw).IsFin) :
    h * x ^ 2 ≤ (1 + 100 * u) * (M.mul_rn (M.mul_rn B B) hw).val + 10 * etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 1000 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  obtain ⟨sf, hf⟩ := mul_rn_isFin_args M f
  have key := square_le x0 B0 (mul_nonneg (by norm_num) eta) le_rfl h0 h8 le
  have vs : (M.mul_rn B B).val = M.rn (B.val * B.val) := mul_rn_val M sf
  have ls := rn_ge M (mul_self_nonneg B.val)
  rw [← vs, ← pow_two] at ls
  have s0 : 0 ≤ (M.mul_rn B B).val := vs ▸ rn_nonneg M (mul_self_nonneg _)
  have w0 : 0 ≤ hw.val := hwn.2 hf
  have vt : (M.mul_rn (M.mul_rn B B) hw).val = M.rn ((M.mul_rn B B).val * hw.val) := mul_rn_val M f
  have lt := rn_ge M (mul_nonneg s0 w0)
  rw [← vt] at lt
  have low : (1 - u) ^ 3 * (h * B.val ^ 2) - 5 * etaMin ≤ (M.mul_rn (M.mul_rn B B) hw).val := by
    have h1 := mul_le_mul_of_nonneg_left (hwlow hf) s0
    have h2 := mul_le_mul_of_nonneg_right ls (mul_nonneg c0 h0)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) c0
    have e : (1 - u) * (((1 - u) * B.val ^ 2 - etaMin / 2) * ((1 - u) * h)) =
        (1 - u) ^ 3 * (h * B.val ^ 2) - (1 - u) ^ 2 * h * (etaMin / 2) := by ring
    have s1 : (1 - u) ^ 2 * h ≤ 8 := (mul_le_of_le_one_left h0 (pow_le_one₀ c0 c1)).trans h8
    have s2 := mul_le_mul_of_nonneg_right s1 (div_nonneg eta zero_le_two)
    linarith only [h3, e, s2, lt, eta]
  have coef : (1 + u) * (1 + 25 * u) ^ 2 ≤ (1 + 100 * u) * (1 - u) ^ 3 := by
    have b : 1 - 3 * u ≤ (1 - u) ^ 3 := by
      have := bernoulli_one_sub_u 3
      push_cast at this
      exact this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 + 100 * u by linarith only [un]))
    have u2 := mul_nonneg un un
    have u3 := mul_nonneg u2 (show (0 : ℝ) ≤ 1 - 625 * u by
      have : u ≤ 1 / 1000000 := u_le.trans (by norm_num)
      linarith only [this])
    nlinarith only [un, u2, u3, mul_nonneg un (show (0 : ℝ) ≤ 1 - 1000 * u by linarith only [uu])]
  have hB : 0 ≤ h * B.val ^ 2 := mul_nonneg h0 (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right coef hB
  have h2 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 + 100 * u by linarith only [un])
  have h3 := mul_le_mul_of_nonneg_right (show 1 + 100 * u ≤ 9 / 8 by linarith only [uu])
    (show 0 ≤ 5 * etaMin by linarith only [eta])
  have e : (1 + 100 * u) * ((1 - u) ^ 3 * (h * B.val ^ 2) - 5 * etaMin) =
      (1 + 100 * u) * (1 - u) ^ 3 * (h * B.val ^ 2) - (1 + 100 * u) * (5 * etaMin) := by ring
  linarith only [key, h1, h2, h3, e, eta]

end cell_bounds

end adjoint.adjoint_defect
