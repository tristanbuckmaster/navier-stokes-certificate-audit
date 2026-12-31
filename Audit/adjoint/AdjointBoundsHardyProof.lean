import Audit.adjoint.AdjointBoundsHardyTerm

/-!
# `adjoint/adjoint_defect.py`: the contract of `hardy` (lines 404-415)

`cell_bounds.hardy.contract : cell_bounds.hardy.Contract`. The statement and the model are in `AdjointBoundsHardy.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

namespace cell_bounds

/-- A literal between 0 and 2 is finite and is the rounded number. -/
lemma lit_small (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (x2 : x ≤ 2) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x ∧ NonNegOrInf (lit M x) := by
  have fit : |x| ≤ omegaMax := by
    rw [abs_of_nonneg x0]
    refine x2.trans ?_
    have := two_zpow_le_omegaMax (e := 1) (by norm_num)
    rwa [zpow_one] at this
  obtain ⟨f, v⟩ := lit_val M fit
  exact ⟨f, v, nonNegOrInf_of_fin f (v ▸ rn_nonneg M x0)⟩

/-- One node and key: the three numbers that are summed. -/
lemma key_bound (M : ArithModel) {x q : Float64Val} {G : Fin 3 → ComplexF} {R : Fin 3 → Float64Val} {pot : Bool}
    {P : Fin 3 → ComplexF} {Pr hw : Fin 3 → Float64Val} {xe qe : ℝ} {g p : Fin 3 → ℂ} {h : Fin 3 → ℝ}
    (xf : x.IsFin) (x1 : |xe| ≤ 1) (xx : |x.val - xe| ≤ 2 * u * |xe|) (q0 : 0 ≤ qe) (q1 : qe ≤ 1)
    (qq : |q.val - qe| ≤ 2 * u * qe)
    (hR : ∀ i, NonNegOrInf (R i) ∧ ((G i).IsFin → (R i).IsFin →
      ‖g i - (G i).val‖ ≤ (1 + 8 * u) * (R i).val + 1000 * etaMin))
    (hP : ∀ c, pot = true → NonNegOrInf (Pr c) ∧ ((P c).IsFin → (Pr c).IsFin → ‖p c - (P c).val‖ ≤ (Pr c).val))
    (hhw : ∀ c, NonNegOrInf (hw c) ∧ 0 ≤ h c ∧ h c ≤ 8 ∧ ((hw c).IsFin → (1 - u) * h c ≤ (hw c).val))
    {t : Fin 3 → Float64Val} (ht : t ∈ cell_bounds.hardy_key M x q G R pot P Pr hw) (c : Fin 3) :
    NonNegOrInf (t c) ∧ ((t c).IsFin →
      h c * ‖cell_bounds.Cart xe qe g (fun c => if pot then p c else 0) c‖ ^ 2 ≤
        (1 + 100 * u) * (t c).val + 10 * etaMin) := by
  unfold cell_bounds.hardy_key at ht
  obtain ⟨sR, hsR, ht⟩ := Prog.mem_bind.1 ht
  obtain ⟨mu, hmu, ht⟩ := Prog.mem_bind.1 ht
  obtain ⟨sG, hsG, ht⟩ := Prog.mem_bind.1 ht
  obtain ⟨muP, hmuP, ht⟩ := Prog.mem_bind.1 ht
  obtain ⟨m, hm, ht⟩ := Prog.mem_bind.1 ht
  have e := Prog.mem_pure.1 ht
  have un := u_nonneg
  have uu : u ≤ 1 / 1000 := u_le.trans (by norm_num)
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  set Rs := M.add_rn sR (M.mul_rn (lit M (16 * u)) sG) with hRs
  set Rc := (if pot then M.add_rn Rs (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))) else Rs) with hRc
  set cc := (if pot then cell_bounds.cadd M (cell_bounds.cart M x q G c) (P c) else cell_bounds.cart M x q G c)
    with hcc
  set B := M.add_rn (M.mul_rn (m c) (lit M (1 + 8 * u))) Rc with hB
  have tc : t c = M.mul_rn (M.mul_rn B B) (hw c) := congrFun e c
  have hmc : m c ∈ torch_modulus cc := hm c
  have l16 := lit_small M (x := 16 * u) (by linarith only [un]) (by linarith only [uu])
  have l4 := lit_small M (x := 4 * u) (by linarith only [un]) (by linarith only [uu])
  have l18 := lit_small M (x := 1 + 8 * u) (by linarith only [un]) (by linarith only [uu])
  have s1 := Assume.torch.sum_lower M hsR fun i => (hR i).1
  have s2 := Assume.torch.sum_lower M hsG fun i => (hmu i).1
  have Rsnn : NonNegOrInf Rs := nonNegOrInf_add_rn M s1.1 (nonNegOrInf_mul_rn M l16.2.2 s2.1)
  have Xnn : pot = true → NonNegOrInf (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))) := fun hp =>
    nonNegOrInf_add_rn M (hP c hp).1 (nonNegOrInf_mul_rn M l4.2.2 (hmuP c).1)
  have Rcnn : NonNegOrInf Rc := by
    rw [hRc]
    split_ifs with hp
    · exact nonNegOrInf_add_rn M Rsnn (Xnn hp)
    · exact Rsnn
  have Bnn : NonNegOrInf B := nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (hmc).1 l18.2.2) Rcnn
  refine ⟨?_, fun f => ?_⟩
  · rw [tc]
    exact nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M Bnn Bnn) (hhw c).1
  rw [tc] at f ⊢
  obtain ⟨sf, -⟩ := mul_rn_isFin_args M f
  obtain ⟨Bf, -⟩ := mul_rn_isFin_args M sf
  obtain ⟨pf, Rcf⟩ := add_rn_isFin_args M Bf
  obtain ⟨mf, -⟩ := mul_rn_isFin_args M pf
  have Rsf : Rs.IsFin := by
    rw [hRc] at Rcf
    split_ifs at Rcf with hp
    · exact (add_rn_isFin_args M Rcf).1
    · exact Rcf
  obtain ⟨fin, Rs0, Rslow⟩ := radius_low M (fun i => (hR i).1) hsR hmu hsG Rsf
  rw [← hRs] at Rs0 Rslow
  obtain ⟨ccf, m0, hmod, -⟩ := modulus_facts hmc mf
  have ge := fun i => (hR i).2 (fin i).2 (fin i).1
  set p' : Fin 3 → ℂ := fun c => if pot then p c else 0 with hp'
  -- the potential
  have potc : ∃ pv : ℝ, 0 ≤ pv ∧ (cell_bounds.cart M x q G c).IsFin ∧
      ‖(cell_bounds.cart M x q G c).val + p' c‖ ≤ (1 + 2 * u) * ‖cc.val‖ + pv ∧
      (1 - u) * Rs.val + (1 - u) ^ 2 * pv ≤ Rc.val := by
    by_cases hp : pot = true
    · have ecc : cc = cell_bounds.cadd M (cell_bounds.cart M x q G c) (P c) := by rw [hcc, if_pos hp]
      have eRc : Rc = M.add_rn Rs (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))) := by rw [hRc, if_pos hp]
      have ep : p' c = p c := by rw [hp']; exact if_pos hp
      rw [ecc] at ccf
      obtain ⟨c0f, Pf, ce⟩ := cadd_err M ccf
      rw [eRc] at Rcf
      obtain ⟨-, Xf⟩ := add_rn_isFin_args M Rcf
      obtain ⟨Prf, mvf⟩ := add_rn_isFin_args M Xf
      have pe := (hP c hp).2 Pf Prf
      have Pr0 : 0 ≤ (Pr c).val := (hP c hp).1.2 Prf
      refine ⟨(Pr c).val, Pr0, c0f, ?_, ?_⟩
      · rw [ep, ecc]
        set a := (cell_bounds.cart M x q G c).val + (P c).val with ha
        set z := (cell_bounds.cadd M (cell_bounds.cart M x q G c) (P c)).val with hz
        have h1 := norm_le_norm_add_norm_sub' a z
        rw [norm_sub_rev] at h1
        have h2 : (1 - u) * ‖a‖ ≤ ‖z‖ := by linarith only [h1, ce]
        have h3 : ‖a‖ ≤ (1 + 2 * u) * ‖z‖ := by
          have k : 1 ≤ (1 + 2 * u) * (1 - u) := by
            nlinarith only [un, mul_nonneg un (show (0 : ℝ) ≤ 1 - 2 * u by linarith only [uu])]
          have h4 := le_mul_of_one_le_left (norm_nonneg a) k
          have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 2 * u by linarith only [un])
          rw [mul_assoc] at h4
          exact h4.trans h5
        have e2 : (cell_bounds.cart M x q G c).val + p c = a + (p c - (P c).val) := by rw [ha]; ring
        rw [e2]
        exact (norm_add_le _ _).trans (add_le_add h3 pe)
      · have mv0 : 0 ≤ (M.mul_rn (lit M (4 * u)) (muP c)).val :=
          (nonNegOrInf_mul_rn M l4.2.2 (hmuP c).1).2 mvf
        have X0 : 0 ≤ (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))).val := (Xnn hp).2 Xf
        have h1 := one_sub_mul_le_add_rn M Xf (add_nonneg Pr0 mv0)
        have h2 := one_sub_mul_le_add_rn M Rcf (add_nonneg Rs0 X0)
        have h3 : (1 - u) * (Pr c).val ≤ (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))).val :=
          le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right mv0) c0) h1
        have h4 := mul_le_mul_of_nonneg_left h3 c0
        rw [eRc]
        have e2 : (1 - u) * (Rs.val + (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))).val) =
            (1 - u) * Rs.val + (1 - u) * (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))).val := by ring
        have e3 : (1 - u) ^ 2 * (Pr c).val = (1 - u) * ((1 - u) * (Pr c).val) := by ring
        linarith only [h2, h4, e2, e3]
    · have ecc : cc = cell_bounds.cart M x q G c := by rw [hcc, if_neg hp]
      have eRc : Rc = Rs := by rw [hRc, if_neg hp]
      have ep : p' c = 0 := by rw [hp']; exact if_neg hp
      refine ⟨0, le_rfl, ecc ▸ ccf, ?_, ?_⟩
      · rw [ep, add_zero, add_zero, ecc]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [un])
      · rw [eRc, mul_zero, add_zero]
        exact mul_le_of_le_one_left Rs0 c1
  obtain ⟨pv, pv0, cf, hcart, Rclow⟩ := potc
  have cerr := cart_err M xf x1 xx q0 q1 qq c cf
  have Rc0 : 0 ≤ Rc.val := Rcnn.2 Rcf
  -- the exact combination
  have hC : ‖cell_bounds.Cart xe qe g p' c‖ ≤ (1 + 2 * u) * ‖cc.val‖ +
      8 * u * (‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖) +
      (1 + 8 * u) * ((R 0).val + (R 1).val + (R 2).val) + 3003 * etaMin + pv := by
    have dC := Cart_diff xe qe x1 q0 q1 g (fun i => (G i).val) p' c
    set CG := cell_bounds.Cart xe qe (fun i => (G i).val) 0 c with hCG
    set Cg := cell_bounds.Cart xe qe g p' c with hCg
    have d3 : ‖g 0 - (G 0).val‖ + ‖g 1 - (G 1).val‖ + ‖g 2 - (G 2).val‖ ≤
        (1 + 8 * u) * ((R 0).val + (R 1).val + (R 2).val) + 3000 * etaMin := by
      have e2 : (1 + 8 * u) * ((R 0).val + (R 1).val + (R 2).val) = (1 + 8 * u) * (R 0).val +
          (1 + 8 * u) * (R 1).val + (1 + 8 * u) * (R 2).val := by ring
      linarith only [ge 0, ge 1, ge 2, e2]
    have t1 : ‖Cg‖ ≤ ‖Cg - p' c - CG‖ + ‖p' c + CG‖ := by
      have e2 : Cg = (Cg - p' c - CG) + (p' c + CG) := by ring
      conv_lhs => rw [e2]
      exact norm_add_le _ _
    have t2 : ‖p' c + CG‖ ≤ ‖(cell_bounds.cart M x q G c).val + p' c‖ +
        ‖(cell_bounds.cart M x q G c).val - CG‖ := by
      have e2 : p' c + CG = ((cell_bounds.cart M x q G c).val + p' c) -
          ((cell_bounds.cart M x q G c).val - CG) := by ring
      rw [e2]
      exact norm_sub_le _ _
    linarith only [t1, t2, dC, d3, cerr, hcart]
  -- the number `B`
  have Blow : (1 - u) * (((1 - u) * (m c).val - etaMin / 2) + Rc.val) ≤ B.val := by
    have l1 : 1 ≤ (lit M (1 + 8 * u)).val := by
      rw [l18.2.1]
      exact le_rn_of_le M isFloat64_one.1 (by linarith only [un])
    have v : (M.mul_rn (m c) (lit M (1 + 8 * u))).val = M.rn ((m c).val * (lit M (1 + 8 * u)).val) :=
      mul_rn_val M pf
    have prod0 := mul_nonneg m0 (le_trans zero_le_one l1)
    have low := rn_ge M prod0
    rw [← v] at low
    have pv0' : 0 ≤ (M.mul_rn (m c) (lit M (1 + 8 * u))).val := v ▸ rn_nonneg M prod0
    have h1 : (1 - u) * (m c).val ≤ (1 - u) * ((m c).val * (lit M (1 + 8 * u)).val) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right m0 l1) c0
    have h2 := one_sub_mul_le_add_rn M Bf (add_nonneg pv0' Rc0)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) h2
    linarith only [h1, low]
  have s0 : 0 ≤ ‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖ :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have R0 : 0 ≤ (R 0).val + (R 1).val + (R 2).val :=
    add_nonneg (add_nonneg ((hR 0).1.2 (fin 0).1) ((hR 1).1.2 (fin 1).1)) ((hR 2).1.2 (fin 2).1)
  have le := comp_le m0 s0 R0 pv0 hmod hC Rslow Rclow Blow
  exact term_le M (Bnn.2 Bf) (hhw c).2.1 (hhw c).2.2.1 (norm_nonneg _) (hhw c).2.2.2 (hhw c).1 le f

/-- A sum in some order over at most 80401 terms, each of which bounds an exact number. -/
lemma sum_up (M : ArithModel) {K : ℕ} (hK : K ≤ 80401) {t : Fin K → Float64Val} {e : Fin K → ℝ} {a d : ℝ}
    (a0 : 0 ≤ a) (a1 : a ≤ 10 ^ 6) (d0 : 0 ≤ d) {r : Float64Val} (hr : r ∈ Assume.torch.sum M t)
    (tn : ∀ k, NonNegOrInf (t k)) (he : ∀ k, (t k).IsFin → e k ≤ (1 + a * u) * (t k).val + d) :
    NonNegOrInf r ∧ (r.IsFin → ∑ k, e k ≤ (1 + (a + 200000) * u) * r.val + 80401 * d) := by
  have s := Assume.torch.sum_lower M hr tn
  refine ⟨s.1, fun f => ?_⟩
  obtain ⟨tf, low⟩ := s.2 f
  have r0 : 0 ≤ r.val := s.1.2 f
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have T0 : 0 ≤ ∑ k, (t k).val := Finset.sum_nonneg fun k _ => (tn k).2 (tf k)
  have b : 1 - 80401 * u ≤ (1 - u) ^ (K - 1) := by
    have h := bernoulli_one_sub_u (K - 1)
    have c : ((K - 1 : ℕ) : ℝ) ≤ 80401 := by exact_mod_cast (show K - 1 ≤ 80401 by omega)
    have := mul_le_mul_of_nonneg_right c un
    linarith only [h, this]
  have h1 : (1 - 80401 * u) * (∑ k, (t k).val) ≤ r.val := (mul_le_mul_of_nonneg_right b T0).trans low
  have coef : 1 + a * u ≤ (1 + (a + 200000) * u) * (1 - 80401 * u) := by
    have h : (a + 200000) * u ≤ 1200000 * (1 / 10 ^ 15) :=
      mul_le_mul (by linarith only [a1]) uu un (by norm_num)
    have h' : (a + 200000) * u * (80401 * u) ≤ 1 * (80401 * u) :=
      mul_le_mul_of_nonneg_right (h.trans (by norm_num)) (by linarith only [un])
    have e2 : (1 + (a + 200000) * u) * (1 - 80401 * u) =
        1 + (a + 200000) * u - 80401 * u - (a + 200000) * u * (80401 * u) := by ring
    linarith only [h', e2, un]
  have sumle : ∑ k, e k ≤ (1 + a * u) * (∑ k, (t k).val) + (K : ℝ) * d := by
    refine (Finset.sum_le_sum fun k _ => he k (tf k)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right coef T0
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + (a + 200000) * u from
    add_nonneg zero_le_one (mul_nonneg (by linarith only [a0]) un))
  have h4 : (K : ℝ) * d ≤ 80401 * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) d0
  rw [mul_assoc] at h2
  linarith only [sumle, h2, h3, h4]

/-- One node of line 415: `((q * (c0 + c1) + c2) * weight)`. -/
lemma node_le (M : ArithModel) {q c0 c1 c2 w : Float64Val} {qe W E0 E1 E2 : ℝ} (qf : q.IsFin) (q0 : 0 ≤ qe)
    (q1 : qe ≤ 1) (qq : |q.val - qe| ≤ 2 * u * qe) (n0 : NonNegOrInf c0) (n1 : NonNegOrInf c1) (n2 : NonNegOrInf c2)
    (e0 : c0.IsFin → E0 ≤ (1 + 210000 * u) * c0.val + 10 ^ 6 * etaMin)
    (e1 : c1.IsFin → E1 ≤ (1 + 210000 * u) * c1.val + 10 ^ 6 * etaMin)
    (e2 : c2.IsFin → E2 ≤ (1 + 210000 * u) * c2.val + 10 ^ 6 * etaMin)
    (W0 : 0 ≤ W) (W1 : W ≤ 102 / 100 * 10 ^ 88) (wn : NonNegOrInf w) (wl : w.IsFin → (1 - u) ^ 5 * W ≤ w.val) :
    NonNegOrInf (M.mul_rn (M.add_rn (M.mul_rn q (M.add_rn c0 c1)) c2) w) ∧
    ((M.mul_rn (M.add_rn (M.mul_rn q (M.add_rn c0 c1)) c2) w).IsFin →
      W * (qe * (E0 + E1) + E2) ≤
        (1 + 300000 * u) * (M.mul_rn (M.add_rn (M.mul_rn q (M.add_rn c0 c1)) c2) w).val + 10 ^ 95 * etaMin) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have u1 : u ≤ 1 / 10 ^ 7 := uu.trans (by norm_num)
  have c0' := one_sub_u_nonneg
  have c1' := one_sub_u_le_one
  have eta := etaMin_nonneg
  have qlow : (1 - 2 * u) * qe ≤ q.val := by
    have := (abs_le.1 qq).1
    linarith only [this]
  have u2 : (0 : ℝ) ≤ 1 - 2 * u := by linarith only [u1]
  have q0' : 0 ≤ q.val := le_trans (mul_nonneg u2 q0) qlow
  have qn : NonNegOrInf q := nonNegOrInf_of_fin qf q0'
  have vn := nonNegOrInf_add_rn M n0 n1
  have mn := nonNegOrInf_mul_rn M qn vn
  have zn := nonNegOrInf_add_rn M mn n2
  refine ⟨nonNegOrInf_mul_rn M zn wn, fun f => ?_⟩
  obtain ⟨zf, wf⟩ := mul_rn_isFin_args M f
  obtain ⟨mf, c2f⟩ := add_rn_isFin_args M zf
  obtain ⟨-, vf⟩ := mul_rn_isFin_args M mf
  obtain ⟨c0f, c1f⟩ := add_rn_isFin_args M vf
  have a0 := n0.2 c0f
  have a1 := n1.2 c1f
  have a2 := n2.2 c2f
  set v := M.add_rn c0 c1 with hv
  set m := M.mul_rn q v with hm
  set z := M.add_rn m c2 with hz
  have vlow : (1 - u) * (c0.val + c1.val) ≤ v.val := one_sub_mul_le_add_rn M vf (add_nonneg a0 a1)
  have v0 : 0 ≤ v.val := vn.2 vf
  have mv : m.val = M.rn (q.val * v.val) := mul_rn_val M mf
  have mlow0 := rn_ge M (mul_nonneg q0' v0)
  rw [← mv] at mlow0
  have m0 : 0 ≤ m.val := mn.2 mf
  have zlow0 : (1 - u) * (m.val + c2.val) ≤ z.val := one_sub_mul_le_add_rn M zf (add_nonneg m0 a2)
  have z0 : 0 ≤ z.val := zn.2 zf
  have tv : (M.mul_rn z w).val = M.rn (z.val * w.val) := mul_rn_val M f
  have w0 : 0 ≤ w.val := wn.2 wf
  have tlow0 := rn_ge M (mul_nonneg z0 w0)
  rw [← tv] at tlow0
  set T := (M.mul_rn z w).val with hT
  have T0 : 0 ≤ T := by rw [tv]; exact rn_nonneg M (mul_nonneg z0 w0)
  set D := qe * (c0.val + c1.val) with hD
  have D0 : 0 ≤ D := mul_nonneg q0 (add_nonneg a0 a1)
  have mlow : (1 - u) ^ 2 * (1 - 2 * u) * D - etaMin / 2 ≤ m.val := by
    have h1 := mul_le_mul qlow vlow (mul_nonneg c0' (add_nonneg a0 a1)) q0'
    have h2 := mul_le_mul_of_nonneg_left h1 c0'
    have e3 : (1 - u) * ((1 - 2 * u) * qe * ((1 - u) * (c0.val + c1.val))) = (1 - u) ^ 2 * (1 - 2 * u) * D := by
      rw [hD]; ring
    linarith only [h2, e3, mlow0]
  have zlow : (1 - u) ^ 3 * (1 - 2 * u) * (D + c2.val) - etaMin / 2 ≤ z.val := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 - u) ^ 2 * (1 - 2 * u) * D - etaMin / 2 + c2.val ≤
      m.val + c2.val by linarith only [mlow]) c0'
    have k : (1 - u) ^ 2 * (1 - 2 * u) ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ c0' c1') u2 (by linarith only [un])
    have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left a2 k) c0'
    have h3 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by linarith only [eta]) c1'
    have e3 : (1 - u) * ((1 - u) ^ 2 * (1 - 2 * u) * D - etaMin / 2 + c2.val) =
        (1 - u) ^ 3 * (1 - 2 * u) * D - (1 - u) * (etaMin / 2) + (1 - u) * c2.val := by ring
    have e4 : (1 - u) * ((1 - u) ^ 2 * (1 - 2 * u) * c2.val) = (1 - u) ^ 3 * (1 - 2 * u) * c2.val := by ring
    have e5 : (1 - u) ^ 3 * (1 - 2 * u) * (D + c2.val) =
        (1 - u) ^ 3 * (1 - 2 * u) * D + (1 - u) ^ 3 * (1 - 2 * u) * c2.val := by ring
    linarith only [h1, h2, h3, e3, e4, e5, zlow0]
  set A := D + c2.val with hA
  have A0 : 0 ≤ A := add_nonneg D0 a2
  have low : (1 - 11 * u) * (W * A) ≤ T + 10 ^ 89 * etaMin := by
    have h1 := mul_le_mul_of_nonneg_left (wl wf) z0
    have p6 : 0 ≤ (1 - u) ^ 5 * W := mul_nonneg (pow_nonneg c0' 5) W0
    have h2 := mul_le_mul_of_nonneg_right zlow p6
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) c0'
    have e3 : (1 - u) * (((1 - u) ^ 3 * (1 - 2 * u) * A - etaMin / 2) * ((1 - u) ^ 5 * W)) =
        (1 - u) ^ 9 * (1 - 2 * u) * (W * A) - (1 - u) ^ 6 * W * (etaMin / 2) := by ring
    have s1 : (1 - u) ^ 6 * W ≤ 102 / 100 * 10 ^ 88 :=
      (mul_le_of_le_one_left W0 (pow_le_one₀ c0' c1')).trans W1
    have s2 := mul_le_mul_of_nonneg_right s1 (show 0 ≤ etaMin / 2 by linarith only [eta])
    have k : 1 - 11 * u ≤ (1 - u) ^ 9 * (1 - 2 * u) := by
      have b : 1 - 9 * u ≤ (1 - u) ^ 9 := by
        have := bernoulli_one_sub_u 9
        push_cast at this
        exact this
      refine le_trans ?_ (mul_le_mul_of_nonneg_right b u2)
      have e4 : (1 - 9 * u) * (1 - 2 * u) = 1 - 11 * u + 18 * u ^ 2 := by ring
      linarith only [e4, sq_nonneg u]
    have h4 := mul_le_mul_of_nonneg_right k (mul_nonneg W0 A0)
    have e5 : (102 : ℝ) / 100 * 10 ^ 88 * (etaMin / 2) + etaMin / 2 ≤ 10 ^ 89 * etaMin := by
      have e6 : (102 : ℝ) / 100 * 10 ^ 88 * (etaMin / 2) + etaMin / 2 =
          (102 / 100 * 10 ^ 88 / 2 + 1 / 2) * etaMin := by ring
      rw [e6]
      exact mul_le_mul_of_nonneg_right (by norm_num) eta
    linarith only [h3, e3, s2, h4, e5, tlow0]
  have WA : W * A ≤ (1 + 12 * u) * (T + 10 ^ 89 * etaMin) := by
    have k : 1 ≤ (1 + 12 * u) * (1 - 11 * u) := by
      have e3 : (1 + 12 * u) * (1 - 11 * u) = 1 + u * (1 - 132 * u) := by ring
      rw [e3]
      exact le_add_of_nonneg_right (mul_nonneg un (by linarith only [u1]))
    have h1 := le_mul_of_one_le_left (mul_nonneg W0 A0) k
    have h2 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 + 12 * u by linarith only [un])
    rw [mul_assoc] at h1
    exact h1.trans h2
  set l := 1 + 210000 * u with hl
  have l0 : 0 ≤ l := by rw [hl]; linarith only [un]
  have Ele : qe * (E0 + E1) + E2 ≤ l * A + 3 * 10 ^ 6 * etaMin := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (e0 c0f) (e1 c1f)) q0
    have h2 : qe * (2 * (10 ^ 6 * etaMin)) ≤ 2 * (10 ^ 6 * etaMin) :=
      mul_le_of_le_one_left (mul_nonneg zero_le_two (mul_nonneg (by norm_num) etaMin_nonneg)) q1
    have e3 : qe * (l * c0.val + 10 ^ 6 * etaMin + (l * c1.val + 10 ^ 6 * etaMin)) =
        l * D + qe * (2 * (10 ^ 6 * etaMin)) := by rw [hD]; ring
    have e4 : l * A = l * D + l * c2.val := by rw [hA]; ring
    linarith only [h1, h2, e3, e4, e2 c2f]
  have coef : l * (1 + 12 * u) ≤ 1 + 300000 * u := by
    have e3 : l * (1 + 12 * u) = 1 + 210012 * u + u * (2520000 * u) := by rw [hl]; ring
    have h1 : u * (2520000 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith only [u1]) un
    linarith only [e3, h1, un]
  have coef2 : l * (1 + 12 * u) ≤ 2 := coef.trans (by linarith only [u1])
  have h1 := mul_le_mul_of_nonneg_left Ele W0
  have h2 := mul_le_mul_of_nonneg_left WA l0
  have X0 : 0 ≤ (10 : ℝ) ^ 89 * etaMin := mul_nonneg (by norm_num) etaMin_nonneg
  have h3 := mul_le_mul_of_nonneg_right coef T0
  have h4 := mul_le_mul_of_nonneg_right coef2 X0
  have h5 := mul_le_mul_of_nonneg_right W1 (show 0 ≤ 3 * 10 ^ 6 * etaMin from mul_nonneg (by norm_num) etaMin_nonneg)
  have e3 : W * (l * A + 3 * 10 ^ 6 * etaMin) = l * (W * A) + W * (3 * 10 ^ 6 * etaMin) := by ring
  have e4 : l * ((1 + 12 * u) * (T + 10 ^ 89 * etaMin)) =
      l * (1 + 12 * u) * T + l * (1 + 12 * u) * (10 ^ 89 * etaMin) := by ring
  have e5 : 2 * ((10 : ℝ) ^ 89 * etaMin) + 102 / 100 * 10 ^ 88 * (3 * 10 ^ 6 * etaMin) ≤ 10 ^ 95 * etaMin := by
    have e6 : 2 * ((10 : ℝ) ^ 89 * etaMin) + 102 / 100 * 10 ^ 88 * (3 * 10 ^ 6 * etaMin) =
        (2 * 10 ^ 89 + 102 / 100 * 10 ^ 88 * (3 * 10 ^ 6)) * etaMin := by ring
    rw [e6]
    exact mul_le_mul_of_nonneg_right (by norm_num) eta
  linarith only [h1, h2, h3, h4, h5, e3, e4, e5]

/-- The last step `S[...] += t` from 0 does not change the number. -/
lemma below_add_zero (M : ArithModel) {E : ℝ} {t : Float64Val} (h : cell_bounds.Below E t) :
    cell_bounds.Below E (M.add_rn float64Zero t) := by
  refine ⟨nonNegOrInf_add_rn M nonNegOrInf_zero h.1, fun f => ?_⟩
  obtain ⟨-, tf⟩ := add_rn_isFin_args M f
  have v : (M.add_rn float64Zero t).val = t.val := by
    rw [add_rn_val M f, val_float64Zero, zero_add]
    exact rn_of_isFloat64 M (isFloat64_val tf)
  rw [v]
  exact h.2 tf

end cell_bounds

/-- The contract of `hardy` (statement: `cell_bounds.hardy.Contract`). -/
theorem cell_bounds.hardy.contract : cell_bounds.hardy.Contract := by
  intro M N K x q G R pot P Pr hw weight xe qe W g p h hN hK hx hq hR hP hhw hW S hS
  unfold cell_bounds.hardy at hS
  obtain ⟨t, ht, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨cart, hcart, hS⟩ := Prog.mem_bind.1 hS
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  set C : Fin N → Fin K → Fin 3 → ℂ := fun n k => cell_bounds.Cart (xe n) (qe n) (fun i => g i n k)
    (fun c => if pot k then p c n k else 0) with hC
  set E : Fin N → Fin 3 → ℝ := fun n c => ∑ k, h c k * ‖C n k c‖ ^ 2 with hE
  have kb : ∀ n k c, NonNegOrInf (t n k c) ∧ ((t n k c).IsFin →
      h c k * ‖C n k c‖ ^ 2 ≤ (1 + 100 * u) * (t n k c).val + 10 * etaMin) := fun n k c =>
    cell_bounds.key_bound M (g := fun i => g i n k) (p := fun c => p c n k) (h := fun c => h c k)
      (hx n).1 (hx n).2.1 (hx n).2.2 (hq n).2.1 (hq n).2.2.1 (hq n).2.2.2 (fun i => hR i n k)
      (fun c hp => hP c n k hp) (fun c => hhw c k) (ht n k) c
  have ks : ∀ n c, NonNegOrInf (cart c n) ∧ ((cart c n).IsFin →
      E n c ≤ (1 + 210000 * u) * (cart c n).val + 10 ^ 6 * etaMin) := by
    intro n c
    have s := cell_bounds.sum_up M hK (a := 100) (d := 10 * etaMin) (e := fun k => h c k * ‖C n k c‖ ^ 2)
      (by norm_num) (by norm_num) (mul_nonneg (by norm_num) etaMin_nonneg) (hcart c n) (fun k => (kb n k c).1) (fun k => (kb n k c).2)
    refine ⟨s.1, fun f => ?_⟩
    have c0 : 0 ≤ (cart c n).val := s.1.2 f
    have h1 := s.2 f
    have h2 : (1 + (100 + 200000) * u) * (cart c n).val ≤ (1 + 210000 * u) * (cart c n).val :=
      mul_le_mul_of_nonneg_right (by linarith only [un]) c0
    have h3 : (80401 : ℝ) * (10 * etaMin) ≤ 10 ^ 6 * etaMin := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) eta
    exact h1.trans (add_le_add h2 h3)
  have nd := fun n => cell_bounds.node_le M (q := q n) (qe := qe n) (W := W n) (w := weight n)
    (E0 := E n 0) (E1 := E n 1) (E2 := E n 2) (hq n).1 (hq n).2.1 (hq n).2.2.1 (hq n).2.2.2
    (ks n 0).1 (ks n 1).1 (ks n 2).1 (ks n 0).2 (ks n 1).2 (ks n 2).2
    (hW n).1 (hW n).2.1 (hW n).2.2.1 (hW n).2.2.2
  have total := cell_bounds.sum_up M (hN.trans (by norm_num)) (a := 300000) (d := 10 ^ 95 * etaMin)
    (e := fun n => W n * (qe n * (E n 0 + E n 1) + E n 2)) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) etaMin_nonneg) hS
    (fun n => (nd n).1) (fun n => (nd n).2)
  have form : ∀ n, ∑ k, cell_bounds.form (qe n) (fun c => h c k) (C n k) = qe n * (E n 0 + E n 1) + E n 2 := by
    intro n
    simp only [cell_bounds.form, hE, Finset.sum_add_distrib, ← Finset.mul_sum]
  have goal : (∑ n, W n * ∑ k, cell_bounds.form (qe n) (fun c => h c k) (C n k)) =
      ∑ n, W n * (qe n * (E n 0 + E n 1) + E n 2) := Finset.sum_congr rfl fun n _ => by rw [form n]
  show cell_bounds.Below (∑ n, W n * ∑ k, cell_bounds.form (qe n) (fun c => h c k) (C n k)) S
  rw [goal]
  refine cell_bounds.below_of total.1 (fun f => ?_)
  have S0 : 0 ≤ S.val := total.1.2 f
  have h1 := total.2 f
  have h2 : (1 + (300000 + 200000) * u) * S.val ≤ (1 + 10 ^ 6 * u) * S.val :=
    mul_le_mul_of_nonneg_right (by linarith only [un]) S0
  have h3 : (80401 : ℝ) * (10 ^ 95 * etaMin) ≤ 10 ^ 101 * etaMin := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) eta
  exact h1.trans (add_le_add h2 h3)

/-- A result exists. -/
theorem cell_bounds.hardy.exists_result (M : ArithModel) {N K : ℕ} (x q : Fin N → Float64Val)
    (G : Fin 3 → Fin N → Fin K → ComplexF) (R : Fin 3 → Fin N → Fin K → Float64Val) (pot : Fin K → Bool)
    (P : Fin 3 → Fin N → Fin K → ComplexF) (Pr : Fin 3 → Fin N → Fin K → Float64Val) (hw : Fin 3 → Fin K → Float64Val)
    (weight : Fin N → Float64Val) : ∃ S, S ∈ cell_bounds.hardy M x q G R pot P Pr hw weight := by
  have key : ∀ n k, ∃ t, t ∈ cell_bounds.hardy_key M (x n) (q n) (fun i => G i n k) (fun i => R i n k) (pot k)
      (fun i => P i n k) (fun i => Pr i n k) (fun c => hw c k) := by
    intro n k
    unfold cell_bounds.hardy_key
    exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ =>
      Prog.exists_bind (Prog.exists_each fun _ => torch_modulus.exists_result _) fun _ _ =>
      Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ =>
      Prog.exists_bind (Prog.exists_each fun _ => torch_modulus.exists_result _) fun _ _ =>
      Prog.exists_bind (Prog.exists_each fun _ => torch_modulus.exists_result _) fun _ _ => Prog.exists_pure _
  unfold cell_bounds.hardy
  exact Prog.exists_bind (Prog.exists_each fun n => Prog.exists_each fun k => key n k) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun _ _ =>
      Assume.torch.exists_sum M _

/-- The hypotheses of the contract can hold together (all numbers 0, one node, one key, with a potential). -/
example (M : ArithModel) : ∀ S ∈ cell_bounds.hardy M (N := 1) (K := 1) (fun _ => float64Zero) (fun _ => float64Zero)
    (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) (fun _ => true)
    (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) (fun _ _ => float64Zero)
    (fun _ => float64Zero),
    cell_bounds.Below (∑ n : Fin 1, (0 : ℝ) * ∑ k : Fin 1, cell_bounds.form 0 (fun _ => 0)
      (cell_bounds.Cart 0 0 (fun _ => 0) (fun c => if true then (0 : ℂ) else 0))) S := by
  have z : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl
  have zv : ComplexF.val (float64Zero, float64Zero) = 0 := z
  have zf : NonNegOrInf float64Zero := nonNegOrInf_zero
  have r : (0 : ℝ) ≤ 1000 * etaMin := mul_nonneg (by norm_num) etaMin_nonneg
  exact cell_bounds.hardy.contract M 1 1 _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (by norm_num) (by norm_num)
    (fun _ => ⟨trivial, by simp, by simp [val_float64Zero]⟩)
    (fun _ => ⟨trivial, le_rfl, zero_le_one, by simp [val_float64Zero]⟩)
    (fun _ _ _ => ⟨zf, fun _ _ => by simpa [zv, val_float64Zero] using r⟩)
    (fun _ _ _ _ => ⟨zf, fun _ _ => by simp [zv, val_float64Zero]⟩)
    (fun _ _ => ⟨zf, le_rfl, by norm_num, fun _ => by simp [val_float64Zero]⟩)
    (fun _ => ⟨le_rfl, by norm_num, zf, fun _ => by simp [val_float64Zero]⟩)

end adjoint.adjoint_defect
