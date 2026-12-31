import Audit.weights.TailEnclosuresFull
import Batteries.Tactic.OpenPrivate

/-!
# `weights/tail.py`: `tail_enclosures`, step 1a, first part

Page: `tail.md`. `tail.lean` proves the rows under `Data`, which assumes that the six doubles `2 t0 … 2 t4`, `2 η`
are finite. The page does not assume this. Here the lemmas on the exact rows are stated again under `PageData`
(without the six doubles). Their proofs are those of `tail.lean` (copied by script): they never use the six doubles.
The helper lemmas of `tail.lean` are called for the cell `unit C`, in which the six constants are 1; none of them
depends on these constants.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common

namespace weights.tail

open private a1E a2E a3E b1E b2E th1E innerE c1E c2s c2E c3E c4E d1E d2E f1E f2E f3s f3E f4E f5E f6E thetaE AE TAE
  AAE TAAE BE TBE zeroE two four half areaF velF gradF scaledF sEps sUp2 Pq Gq eps_facts mu_facts sum_bound gq_pq
  gg_bound aup_bound omegaN_bound frame_bound graded_facts val_nonneg_of lo_bound up_bound grad_bound
  mul_nonneg_val flag_nonneg factor_nonneg ksum_nonneg to_ax div_mono fadd fsub fmul fdiv area_fin vel_fin
  from Audit.weights.tail

namespace Step1a

variable {n : ℕ}

/-- The cell with the six constants `t0 … t4`, `η` replaced by 1. -/
noncomputable def unit (C : Cell n) : Cell n :=
  { C with t0 := float64One, t1 := float64One, t2 := float64One, t3 := float64One, t4 := float64One,
           eta := float64One }

/-- The held numbers with the same change. -/
noncomputable def unitH (h : Held) : Held :=
  { h with t0 := float64One, t1 := float64One, t2 := float64One, t3 := float64One, t4 := float64One,
           eta := float64One }

lemma dbl_one (M : ArithModel) : (M.mul_rn float64Two float64One).IsFin := by
  have two : float64Two.IsFin := trivial
  rw [mul_rn_finite M two isFin_float64One, roundRNVal_isFin_iff]
  refine abs_rn_le_omegaMax M ?_
  rw [val_float64Two, val_float64One, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact two_le_omegaMax

lemma data1 (M : ArithModel) {C : Cell n} (D : PageData M C) : Data M (unit C) :=
  have one : float64One.IsFin ∧ 0 < float64One.val := ⟨trivial, by rw [val_float64One]; exact one_pos⟩
  { D with t0 := one, t1 := one, t2 := one, t3 := one, t4 := one, eta := one, d0 := dbl_one M, d1 := dbl_one M,
           d2 := dbl_one M, d3 := dbl_one M, d4 := dbl_one M, deta := dbl_one M }

lemma run1 (M : ArithModel) {C : Cell n} {h : Held} (R : Run M C h) : Run M (unit C) (unitH h) :=
  { R with held := by
             have e := congrArg unitH R.held
             exact e }

lemma at1 {C : Cell n} {p : Point n} (P : AtPoint C p) : AtPoint (unit C) p := { P with }

lemma nn1 {h : Held} (N : Nonneg h) : Nonneg (unitH h) := { N with }

lemma eps_facts' (M : ArithModel) {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h)
    (p : Point n) (P : AtPoint C p) (f : h.eps_up.IsFin) : p.ε ≤ h.eps_up.val :=
  eps_facts M (data1 M D) (run1 M R) p (at1 P) f

lemma mu_facts' (M : ArithModel) {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h)
    (p : Point n) (P : AtPoint C p) (f : h.mu_up.IsFin) : p.μ ≤ h.mu_up.val :=
  mu_facts M (data1 M D) (run1 M R) p (at1 P) f

lemma sum_bound' (M : ArithModel) {C : Cell n} (D : PageData M C) {k x : Fin n → Float64Val}
    (hk : ∀ i, Factor (k i)) (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) {v : Float64Val} (hv : v ∈ graded M k x)
    (vf : v.IsFin) {y : Fin n → ℝ} {c : ℝ} (hy : ∀ i, y i ≤ c * (x i).val) (c0 : 0 ≤ c) :
    ksum k y ≤ c * v.val :=
  sum_bound M (data1 M D) hk hx hv vf hy c0

lemma graded_facts' (M : ArithModel) {C : Cell n} (D : PageData M C) {k x : Fin n → Float64Val}
    (hk : ∀ i, Factor (k i)) (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) {v : Float64Val} (hv : v ∈ graded M k x) :
    0 ≤ v.val ∧ (v.IsFin → ∑ i, (k i).val * (x i).val ≤ v.val) :=
  graded_facts M (data1 M D) hk hx hv

lemma gq_pq' (M : ArithModel) {C : Cell n} (D : PageData M C) (p : Point n) (P : AtPoint C p)
    {q X : ℝ} (q0 : 0 ≤ q) (X0 : 0 ≤ X)
    (off : C.t_lo.val ≠ 0 → q ≤ p.s ^ 3 * X / (C.L0.val ^ 2 * (1 - p.s))) (first : C.t_lo.val = 0 → q ≤ C.g.val) :
    q ≤ Gq C X ∧ ((C.t_lo.val = 0 → 0 < S2 C) → C.L0.val ^ 2 / p.s ^ 2 * q ≤ Pq C X) :=
  gq_pq M (data1 M D) p (at1 P) q0 X0 off first

lemma gg_bound' (M : ArithModel) {C : Cell n} (D : PageData M C) (p : Point n) (P : AtPoint C p)
    {k : Fin n → Float64Val} (hk : ∀ i, Factor (k i) ∧ (k i).val ≤ (C.conj i).val) {v : Float64Val}
    (hv : v ∈ graded M k C.XG) (vf : C.t_lo.val ≠ 0 → v.IsFin) :
    ksum k p.gg ≤ Gq C v.val * (flag k).val ∧
    ((C.t_lo.val = 0 → 0 < S2 C) → C.L0.val ^ 2 / p.s ^ 2 * ksum k p.gg ≤ Pq C v.val * (flag k).val) :=
  gg_bound M (data1 M D) p (at1 P) hk hv vf

lemma aup_bound' (M : ArithModel) {C : Cell n} (D : PageData M C)
    (q : Monitor.small (C.a_hi.val * (margin M).val) (aUp M C) = false) (f : (aUp M C).IsFin) :
    (1 + 90000 * u) * C.a_hi.val ≤ (aUp M C).val :=
  aup_bound (C := unit C) M (data1 M D) q f

lemma omegaN_bound' (M : ArithModel) {C : Cell n} (D : PageData M C)
    (q1 : Monitor.small (C.mF.val * C.a_lo.val) (M.mul_rn C.mF C.a_lo) = false)
    (q2 : Monitor.small ((M.mul_rn C.mF C.a_lo).val / (margin M).val) (omega1 M C) = false)
    (qN : Monitor.small (C.N.val * (omega1 M C).val) (omegaN M C) = false) (f : (omegaN M C).IsFin)
    (a : ℝ) (ha : (1 - 4 * u) * C.a_lo.val ≤ a) :
    0 ≤ (omegaN M C).val ∧ (omegaN M C).val ≤ C.N.val * (C.mF.val * a) :=
  omegaN_bound (C := unit C) M (data1 M D) q1 q2 qN f a ha

lemma frame_bound' (M : ArithModel) {C : Cell n} (D : PageData M C)
    (q1 : Monitor.small ((shiftMax M C).val * C.L0.val) (M.mul_rn (shiftMax M C) C.L0) = false)
    (q2 : Monitor.small ((M.mul_rn (shiftMax M C) C.L0).val * (margin M).val) (shift M C) = false)
    (f : (frameOf M C).IsFin) : 0 ≤ (frameOf M C).val ∧ ∀ p : Point n, AtPoint C p → ∀ a : ℝ,
      (1 - 4 * u) * C.a_lo.val ≤ a → a ≤ (1 + 4 * u) * C.a_hi.val →
      p.s * p.U a ≤ (frameOf M C).val / (1 - u) := by
  have H := frame_bound M (data1 M D) q1 q2 f
  exact ⟨H.1, fun p P a a1 a2 => H.2 p (at1 P) a a1 a2⟩

/-- Row 1: the exact sum of the held terms is at most `A°`. -/
lemma rowA_le (M : ArithModel) {n : ℕ} {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p) (a : ℝ) (a1 : (1 - 4 * u) * C.a_lo.val ≤ a)
    (a2 : a ≤ (1 + 4 * u) * C.a_hi.val) (Q : Quiet M C h) (f : ((AE M h).ev M).IsFin) :
    (if C.member then 0 - va1 C h + vc1 C h - vc2 C h - vc3 C h - vinner C h - vc4 C h else 0 - va1 C h)
      ≤ exactA C p C.mF.val a := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have hm : h.member = C.member := by rw [R.held]; rfl
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  have s1 : p.s ≤ S1 C := P.s_hi
  have S10 : 0 ≤ S1 C := le_trans sp.le s1
  have sE0 : 0 ≤ sE C h := mul_nonneg S10 N.E
  have hfirst : ((a1E h).ev M).IsFin ∧ (C.member = true → ((c1E h).ev M).IsFin ∧ ((c2E M h).ev M).IsFin ∧
      ((c3E M h).ev M).IsFin ∧ ((innerE M h).ev M).IsFin ∧ ((c4E M h).ev M).IsFin) := by
    unfold AE at f
    rw [hm] at f
    by_cases m : C.member = true
    · simp only [m, if_true] at f
      obtain ⟨f5, t6⟩ := fsub M f
      obtain ⟨f4, t5⟩ := fsub M f5
      obtain ⟨f3, t4⟩ := fsub M f4
      obtain ⟨f2, t3⟩ := fsub M f3
      obtain ⟨f1, t2⟩ := fadd M f2
      exact ⟨(fsub M f1).2, fun _ => ⟨t2, t3, t4, t5, t6⟩⟩
    · simp only [m, if_false, Bool.false_eq_true] at f
      exact ⟨(fsub M f).2, fun c => absurd c m⟩
  obtain ⟨fa1, fmem⟩ := hfirst
  have fa := fmul M (fdiv M fa1)
  have eup : p.ε ≤ h.eps_up.val := eps_facts' M D R p P (fmul M fa.1).2
  have se : p.s * p.ε ≤ sE C h := mul_le_mul s1 eup P.ε0 S10
  have se0 : 0 ≤ p.s * p.ε := mul_nonneg sp.le P.ε0
  have gWf : h.gWf ∈ graded M C.fwd C.Xg := R.gWf
  have gF : ksum C.fwd p.gw ≤ ax C h.gWf.val := by
    refine le_trans (sum_bound' M D (fun i => (D.fwd i).1) D.Xg gWf (area_fin M fa.2) (c := p.s ^ 2 / C.L0.val)
      (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le))
      (to_ax C rfl L0p sp.le s1 N.gWf)
  have gF0 : 0 ≤ ksum C.fwd p.gw := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.gw0
  have A1 : p.s * p.ε * ksum C.fwd p.gw / (2 * C.t1.val) ≤ va1 C h :=
    div_mono (mul_le_mul se gF gF0 sE0) (mul_pos two_pos D.t1.2)
  have e1 : -(p.s * p.ε) * ksum C.fwd p.gw / (2 * C.t1.val)
      = -(p.s * p.ε * ksum C.fwd p.gw / (2 * C.t1.val)) := by ring
  unfold exactA
  by_cases m : C.member = true
  swap
  · simp only [m, if_false, Bool.false_eq_true, add_zero]
    rw [e1]; linarith
  simp only [m, if_true]
  obtain ⟨fc1, fc2, fc3, fi, fc4⟩ := fmem m
  have gWb : h.gWb ∈ graded M C.bwd C.Xg := R.gWb
  have Wb : h.Wb ∈ graded M C.bwd C.XW := R.Wb
  have oWb : h.oWb ∈ graded M C.bwd C.Xo := R.oWb
  have gGb : h.gGb ∈ graded M C.bwd C.XG := R.gGb
  have s2 : S2 C ≤ p.s := P.s_lo
  have S20 : 0 ≤ S2 C := by unfold S2; linarith [D.t_up.2.2]
  -- c1
  have C1 : vc1 C h ≤ C.N.val * (C.mF.val * a) * (p.s * p.ε) := by
    have el : h.eps_lo.val ≤ p.ε := by
      have e : h.eps_lo = max0 (weights.functions.real_lower M C.eps) := by rw [R.held]; rfl
      rw [e]; exact (lo_bound M D.eps_rad P.ε_pair P.ε0).2
    have onf : h.OmegaN.IsFin := (fmul M fc1).2
    have e : h.OmegaN = omegaN M C := by rw [R.held]; rfl
    have onb := omegaN_bound' M D Q.om1 Q.om2 Q.omN (e ▸ onf) a a1
    rw [← e] at onb
    have h1 := mul_le_mul (mul_le_mul s2 el N.El sp.le) onb.2 N.ON (mul_nonneg sp.le P.ε0)
    unfold vc1
    refine h1.trans (le_of_eq (by ring))
  -- c2
  have hv : p.s * p.U a ≤ Vf h := by
    have s := fmul M (fdiv M fc2)
    have t := fadd M s.1
    have ff : h.frame.IsFin := (fmul M t.1).2
    have e : h.frame = frameOf M C := by rw [R.held]; rfl
    have fb := (frame_bound' M D Q.sh1 Q.sh2 (e ▸ ff)).2 p P a a1 a2
    unfold Vf; rw [e]; exact fb
  have C2 : (p.s * p.ε * p.U a + p.gε) ^ 2 / (4 * C.th1.val) ≤ vc2 C h := by
    have s := fmul M (fdiv M fc2)
    have t := fadd M s.1
    have gf : h.gradE.IsFin := (fmul M (fdiv M t.2)).2
    have e : h.gradE = M.mul_rn C.G C.eps_on := by rw [R.held]; rfl
    have ge : p.gε ≤ p.s ^ 2 * h.gradE.val / C.L0.val := by
      rw [e]
      exact grad_bound M D.G D.eps_on (fun c => (P.ε_off c).2) P.gε (e ▸ gf)
    have ge2 : p.gε ≤ S1 C * S1 C * h.gradE.val / C.L0.val := by
      refine ge.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ N.G) L0p.le)
      rw [pow_two]; exact mul_le_mul s1 s1 sp.le S10
    have U0 := P.U0 a
    have le : p.s * p.ε * p.U a + p.gε ≤ vc2s C h := by
      unfold vc2s
      refine add_le_add ?_ ge2
      have : p.s * p.ε * p.U a = p.ε * (p.s * p.U a) := by ring
      rw [this]
      exact mul_le_mul eup hv (mul_nonneg sp.le U0) N.E
    have nn : 0 ≤ p.s * p.ε * p.U a + p.gε := add_nonneg (mul_nonneg se0 U0) P.gε0
    unfold vc2
    refine div_mono ?_ (mul_pos (by norm_num) D.th1.2)
    rw [pow_two]; exact mul_le_mul le le nn (nn.trans le)
  -- c3
  have C3 : (p.s * p.ε) ^ 2 * (p.s * C.DD.val) * ksum C.bwd p.w / (4 * C.th2.val) ≤ vc3 C h := by
    have Wfin : h.Wb.IsFin := vel_fin M (fmul M (fdiv M fc3)).2
    have wG : ksum C.bwd p.w ≤ C.t_up.val * S1 C * h.Wb.val := by
      have h1 := sum_bound' M D (fun i => (D.bwd i).1) D.XW Wb Wfin (y := p.w) (c := (1 - p.s) * p.s)
        (fun i => P.w i) (mul_nonneg (by linarith [P.t_pos]) sp.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ s1 sp.le D.t_up.2.1) N.Wb)
      linarith [P.s_lo]
    have wG0 : 0 ≤ ksum C.bwd p.w := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.w0
    unfold vc3
    refine div_mono ?_ (mul_pos (by norm_num) D.th2.2)
    have h1 : (p.s * p.ε) ^ 2 ≤ sE C h * sE C h := by rw [pow_two]; exact mul_le_mul se se se0 sE0
    have h2 : p.s * C.DD.val ≤ C.DD.val * S1 C := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left s1 D.DD.2.le
    have h3 := mul_le_mul h1 h2 (mul_nonneg sp.le D.DD.2.le) (mul_nonneg sE0 sE0)
    have h4 := mul_le_mul h3 wG wG0 (mul_nonneg (mul_nonneg sE0 sE0) (mul_nonneg D.DD.2.le S10))
    refine h4.trans (le_of_eq (by ring))
  -- gradients of omega
  have om := gq_pq' M D p P P.gω0 D.P.2 (fun c => P.gω_off c) (fun c => P.gω_first c)
  -- c4
  have C4 : 1 / 2 * p.ε * C.ell.val * p.gω ≤ vc4 C h := by
    unfold vc4
    have h1 : 1 / 2 * p.ε * C.ell.val ≤ 1 / 2 * h.eps_up.val * C.ell.val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eup (by norm_num)) D.ell.2.le
    exact mul_le_mul h1 om.1 P.gω0 (mul_nonneg (mul_nonneg (by norm_num) N.E) D.ell.2.le)
  -- inner
  have I : p.s * p.ε * (a + 1 / 2 * (1 + C.t0.val) * p.ω + 1 / 2 * C.t1.val * ksum C.bwd p.gw
      + 1 / 2 * C.t2.val * ksum C.bwd p.gg + 1 / 2 * C.t3.val * ksum C.bwd p.ow) ≤ vinner C h := by
    have br := fadd M (fmul M fi).2
    have br3 := fadd M br.1
    have br2 := fadd M br3.1
    have br1 := fadd M br2.1
    have aUf : h.a_up.IsFin := br1.1
    have e : h.a_up = aUp M C := by rw [R.held]; rfl
    have aub := aup_bound' M D Q.up (e ▸ aUf)
    rw [← e] at aub
    have al : 0 < C.a_lo.val := D.speeds.2.2.2.1
    have a0 : 0 ≤ a := le_trans (mul_nonneg (by linarith) al.le) a1
    have ah : 0 ≤ C.a_hi.val := by
      obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds; linarith
    have au : a ≤ h.a_up.val := by
      refine a2.trans (le_trans (mul_le_mul_of_nonneg_right ?_ ah) aub)
      linarith
    have gWbf : h.gWb.IsFin := area_fin M (fmul M br2.2).2
    have oWbf : h.oWb.IsFin := area_fin M (fmul M br.2).2
    have gG : ksum C.bwd p.w = ksum C.bwd p.w := rfl
    have g1 : ksum C.bwd p.gw ≤ ax C h.gWb.val :=
      (sum_bound' M D (fun i => (D.bwd i).1) D.Xg gWb gWbf (c := p.s ^ 2 / C.L0.val)
        (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)).trans
        (to_ax C rfl L0p sp.le s1 N.gWb)
    have o1 : ksum C.bwd p.ow ≤ ax C h.oWb.val :=
      (sum_bound' M D (fun i => (D.bwd i).1) D.Xo oWb oWbf (c := p.s ^ 2 / C.L0.val)
        (fun i => (P.ow i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)).trans
        (to_ax C rfl L0p sp.le s1 N.oWb)
    have wo : p.ω ≤ ax C C.omega_sup.val :=
      (P.ω.trans (le_of_eq (by ring))).trans (to_ax C rfl L0p sp.le s1 D.omega_sup.2)
    have gGf : C.t_lo.val ≠ 0 → h.gGb.IsFin := by
      intro c
      have t := (fmul M (fmul M br3.2).1).2
      have first : h.first = false := by
        have e : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
        rw [e]; simpa using c
      unfold gradF at t
      rw [first] at t
      simp only [Bool.false_eq_true, if_false] at t
      unfold gradientE at t
      exact (fmul M (fmul M (fdiv M t)).1).2
    have fl : h.flagB = flag C.bwd := by rw [R.held]; rfl
    have qG := (gg_bound' M D p P D.bwd gGb gGf).1
    rw [← fl] at qG
    have g10 : 0 ≤ ksum C.bwd p.gw := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.gw0
    have o10 : 0 ≤ ksum C.bwd p.ow := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.ow0
    have q10 : 0 ≤ ksum C.bwd p.gg := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.gg0
    have t00 := D.t0.2.le
    have t10 := D.t1.2.le
    have t20 := D.t2.2.le
    have t30 := D.t3.2.le
    unfold vinner
    have br0 : 0 ≤ a + 1 / 2 * (1 + C.t0.val) * p.ω + 1 / 2 * C.t1.val * ksum C.bwd p.gw
        + 1 / 2 * C.t2.val * ksum C.bwd p.gg + 1 / 2 * C.t3.val * ksum C.bwd p.ow := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (show (0 : ℝ) ≤ 1 + C.t0.val by linarith))
        P.ω0
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t10) g10
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t20) q10
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t30) o10
      linarith
    refine mul_le_mul se ?_ br0 sE0
    have h1 := mul_le_mul_of_nonneg_left wo
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (show (0 : ℝ) ≤ 1 + C.t0.val by linarith))
    have h2 := mul_le_mul_of_nonneg_left g1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t10)
    have h3 := mul_le_mul_of_nonneg_left qG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t20)
    have h4 := mul_le_mul_of_nonneg_left o1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t30)
    have e3 : 1 / 2 * C.t2.val * (Gq C h.gGb.val * h.flagB.val)
        = 1 / 2 * C.t2.val * Gq C h.gGb.val * h.flagB.val := by ring
    linarith
  rw [e1]
  linarith

/-- Row 2: the exact sum of the held terms is at most `AA°`. -/
lemma rowAA_le (M : ArithModel) {n : ℕ} {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p) (f : ((AAE h).ev M).IsFin) :
    (if C.member then 0 - va2 C h - va3 C h - vd1 C h - vd2 C else 0 - va2 C h - va3 C h) ≤ exactAA C p := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  have s1 : p.s ≤ S1 C := P.s_hi
  have S10 : 0 ≤ S1 C := le_trans sp.le s1
  have sE0 : 0 ≤ sE C h := mul_nonneg S10 N.E
  have hfirst : ((a2E h).ev M).IsFin ∧ ((a3E h).ev M).IsFin := by
    unfold AAE at f
    rw [hm] at f
    by_cases m : C.member = true
    · simp only [m, if_true] at f
      have t := fsub M (fsub M (fsub M f).1).1
      exact ⟨(fsub M t.1).2, t.2⟩
    · simp only [m, if_false, Bool.false_eq_true] at f
      have t := fsub M f
      exact ⟨(fsub M t.1).2, t.2⟩
  obtain ⟨fa2, fa3⟩ := hfirst
  have fa := fmul M (fdiv M fa2)
  have eup : p.ε ≤ h.eps_up.val := eps_facts' M D R p P (fmul M fa.1).2
  have se : p.s * p.ε ≤ sE C h := mul_le_mul s1 eup P.ε0 S10
  have se0 : 0 ≤ p.s * p.ε := mul_nonneg sp.le P.ε0
  have oWf : h.oWf ∈ graded M C.fwd C.Xo := R.oWf
  have Wf : h.Wf ∈ graded M C.fwd C.XW := R.Wf
  have oF : ksum C.fwd p.ow ≤ ax C h.oWf.val :=
    (sum_bound' M D (fun i => (D.fwd i).1) D.Xo oWf (area_fin M fa.2) (c := p.s ^ 2 / C.L0.val)
      (fun i => (P.ow i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)).trans
      (to_ax C rfl L0p sp.le s1 N.oWf)
  have oF0 : 0 ≤ ksum C.fwd p.ow := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.ow0
  have A2 : p.s * p.ε * ksum C.fwd p.ow / (2 * C.t3.val) ≤ va2 C h :=
    div_mono (mul_le_mul se oF oF0 sE0) (mul_pos two_pos D.t3.2)
  have A3 : p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val) ≤ va3 C h := by
    have t := fmul M (fdiv M fa3)
    have muf : h.mu_up.IsFin := (fmul M t.1).2
    have Wfin : h.Wf.IsFin := vel_fin M t.2
    have mu := mu_facts' M D R p P muf
    have wF : ksum C.fwd p.w ≤ C.t_up.val * S1 C * h.Wf.val := by
      have h1 := sum_bound' M D (fun i => (D.fwd i).1) D.XW Wf Wfin (y := p.w) (c := (1 - p.s) * p.s)
        (fun i => P.w i) (mul_nonneg (by linarith [P.t_pos]) sp.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ s1 sp.le D.t_up.2.1) N.Wf)
      linarith [P.s_lo]
    have wF0 : 0 ≤ ksum C.fwd p.w := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.w0
    unfold va3
    refine div_mono ?_ (mul_pos two_pos D.t4.2)
    have h1 : p.s ^ 2 * p.μ ≤ S1 C * S1 C * h.mu_up.val := by
      rw [pow_two]; exact mul_le_mul (mul_le_mul s1 s1 sp.le S10) mu P.μ0 (mul_nonneg S10 S10)
    exact mul_le_mul h1 wF wF0 (mul_nonneg (mul_nonneg S10 S10) N.M)
  have e1 : -(p.s * p.ε) * ksum C.fwd p.ow / (2 * C.t3.val) - p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val)
      = -(p.s * p.ε * ksum C.fwd p.ow / (2 * C.t3.val)) - p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val) := by
    ring
  unfold exactAA
  rw [e1]
  by_cases m : C.member = true
  swap
  · simp only [m, if_false, Bool.false_eq_true]
    linarith
  simp only [m, if_true]
  have D1 : p.s * p.ε * p.ω / (2 * C.t0.val) ≤ vd1 C h := by
    have wo : p.ω ≤ ax C C.omega_sup.val :=
      (P.ω.trans (le_of_eq (by ring))).trans (to_ax C rfl L0p sp.le s1 D.omega_sup.2)
    exact div_mono (mul_le_mul se wo P.ω0 sE0) (mul_pos two_pos D.t0.2)
  have D2 : C.rho.val * C.mu_on.val = vd2 C := rfl
  rw [D2]
  linarith

/-- Row 3: the exact sum of the held terms, with `1 - c_mu` put equal to `1 - c'`, is at most `B°`. -/
lemma rowB_le (M : ArithModel) {n : ℕ} {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p) (a : ℝ) (a1 : (1 - 4 * u) * C.a_lo.val ≤ a)
    (a2 : a ≤ (1 + 4 * u) * C.a_hi.val) (Q : Quiet M C h) (S2p : C.t_lo.val = 0 → 0 < S2 C)
    (f : ((BE M h).ev M).IsFin) (c' : ℝ) (c1 : c' ≤ 1) :
    (if C.member then 0 - vb1 C h - vb2 C h - vf1 C h + vf2 C h (1 - c') - vf3 C h - vf4 C h - vf5 C h
      - vf6 C h else 0 - vb1 C h - vb2 C h) ≤ exactB C p C.mF.val a c' := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have hm : h.member = C.member := by rw [R.held]; rfl
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  have s1 : p.s ≤ S1 C := P.s_hi
  have S10 : 0 ≤ S1 C := le_trans sp.le s1
  have sE0 : 0 ≤ sE C h := mul_nonneg S10 N.E
  have hfirst : ((b1E h).ev M).IsFin ∧ ((b2E h).ev M).IsFin ∧ (C.member = true → ((f1E h).ev M).IsFin ∧
      ((f2E h).ev M).IsFin ∧ ((f3E M h).ev M).IsFin ∧ ((f4E M h).ev M).IsFin ∧ ((f5E M h).ev M).IsFin ∧
      ((f6E h).ev M).IsFin) := by
    unfold BE at f
    rw [hm] at f
    by_cases m : C.member = true
    · simp only [m, if_true] at f
      obtain ⟨f7, t8⟩ := fsub M f
      obtain ⟨f6, t7⟩ := fsub M f7
      obtain ⟨f5, t6⟩ := fsub M f6
      obtain ⟨f4, t5⟩ := fsub M f5
      obtain ⟨f3, t4⟩ := fadd M f4
      obtain ⟨f2, t3⟩ := fsub M f3
      obtain ⟨f1, t2⟩ := fsub M f2
      exact ⟨(fsub M f1).2, t2, fun _ => ⟨t3, t4, t5, t6, t7, t8⟩⟩
    · simp only [m, if_false, Bool.false_eq_true] at f
      have t := fsub M f
      exact ⟨(fsub M t.1).2, t.2, fun c => absurd c m⟩
  obtain ⟨fb1, fb2, fmem⟩ := hfirst
  have fb := fmul M (fmul M (fdiv M fb1)).1
  have eup : p.ε ≤ h.eps_up.val := eps_facts' M D R p P (fmul M fb.1).2
  have se : p.s * p.ε ≤ sE C h := mul_le_mul s1 eup P.ε0 S10
  have se0 : 0 ≤ p.s * p.ε := mul_nonneg sp.le P.ε0
  set K := C.L0.val ^ 2 / p.s ^ 2 with hK
  have K0 : 0 ≤ K := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have gGf : h.gGf ∈ graded M C.fwd C.XG := R.gGf
  have gWf : h.gWf ∈ graded M C.fwd C.Xg := R.gWf
  have gAll : h.gAll ∈ graded M C.conj C.Xg := R.gAll
  have firstf : h.first = false ↔ C.t_lo.val ≠ 0 := by
    have e : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
    rw [e]; simp
  have B1 : K * (p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val)) ≤ vb1 C h := by
    have vf : C.t_lo.val ≠ 0 → h.gGf.IsFin := by
      intro c
      have t := fb.2
      have first := firstf.2 c
      unfold scaledF scaledE at t
      rw [first] at t
      simp only [Bool.false_eq_true, if_false] at t
      exact (fmul M (fmul M t).1).2
    have fl : h.flagF = flag C.fwd := by rw [R.held]; rfl
    have qF := (gg_bound' M D p P D.fwd gGf vf).2 S2p
    rw [← fl] at qF
    have q0 : 0 ≤ ksum C.fwd p.gg := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.gg0
    have h1 := mul_le_mul se qF (mul_nonneg K0 q0) sE0
    have h2 := div_mono h1 (mul_pos two_pos D.t2.2)
    unfold vb1
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  have gF0 : 0 ≤ ksum C.fwd p.gw := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.gw0
  have gA0 : 0 ≤ ksum C.conj p.gw := ksum_nonneg (fun i => factor_nonneg (D.conj i)) P.gw0
  have gAf : h.gAll.IsFin := (fmul M (fmul M (fdiv M fb2)).1).2
  have gA : ksum C.conj p.gw ≤ p.s ^ 2 / C.L0.val * h.gAll.val :=
    sum_bound' M D D.conj D.Xg gAll gAf (c := p.s ^ 2 / C.L0.val)
      (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)
  have ss : p.s ^ 2 ≤ S1 C * S1 C := by rw [pow_two]; exact mul_le_mul s1 s1 sp.le S10
  have B2 : K * (ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val)) ≤ vb2 C h := by
    have gff : h.gWf.IsFin := (fmul M (fdiv M fb2)).2
    have gF : ksum C.fwd p.gw ≤ p.s ^ 2 / C.L0.val * h.gWf.val :=
      sum_bound' M D (fun i => (D.fwd i).1) D.Xg gWf gff (c := p.s ^ 2 / C.L0.val)
        (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)
    have h1 := mul_le_mul gA gF gF0 (mul_nonneg (div_nonneg (sq_nonneg _) L0p.le) N.gAll)
    have h2 := mul_le_mul_of_nonneg_left h1 K0
    have e : K * (p.s ^ 2 / C.L0.val * h.gAll.val * (p.s ^ 2 / C.L0.val * h.gWf.val))
        = p.s ^ 2 * (h.gAll.val * h.gWf.val) := by
      rw [hK]; field_simp
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_right ss (mul_nonneg N.gAll N.gWf)
    have h4 := div_mono (h2.trans h3) (mul_pos two_pos D.eta.2)
    unfold vb2
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq (by ring)))
  have e1 : -(p.s * p.ε) * ksum C.fwd p.gg / (2 * C.t2.val)
      - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val)
      = -(p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val))
        - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val) := by ring
  unfold exactB
  rw [← hK, e1]
  by_cases m : C.member = true
  swap
  · simp only [m, if_false, Bool.false_eq_true, add_zero]
    have e : K * (-(p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val))
          - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val))
        = -(K * (p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val)))
          - K * (ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val)) := by ring
    rw [e]; linarith
  simp only [m, if_true]
  obtain ⟨ff1, ff2, ff3, ff4, ff5, ff6⟩ := fmem m
  have s2 : S2 C ≤ p.s := P.s_lo
  have s3 := fdiv M ff3
  have t3 := fadd M (fmul M s3).1
  have t31 := fmul M t3.1
  have muf : h.mu_up.IsFin := (fmul M t31.1).2
  have ff : h.frame.IsFin := t31.2
  have mu := mu_facts' M D R p P muf
  have Vle : p.s * p.U a ≤ Vf h := by
    have e : h.frame = frameOf M C := by rw [R.held]; rfl
    have fb := (frame_bound' M D Q.sh1 Q.sh2 (e ▸ ff)).2 p P a a1 a2
    unfold Vf; rw [e]; exact fb
  have onf : h.OmegaN.IsFin := (fmul M ff2).2
  have eO : h.OmegaN = omegaN M C := by rw [R.held]; rfl
  have onb := omegaN_bound' M D Q.om1 Q.om2 Q.omN (eO ▸ onf) a a1
  rw [← eO] at onb
  have ml : h.mu_lo.val ≤ p.μ := by
    have e : h.mu_lo = max0 (weights.functions.real_lower M C.mu) := by rw [R.held]; rfl
    rw [e]; exact (lo_bound M D.mu_rad P.μ_pair P.μ0).2
  have aUf : h.a_up.IsFin := (fadd M (fmul M ff4).2).1
  have eA : h.a_up = aUp M C := by rw [R.held]; rfl
  have aub := aup_bound' M D Q.up (eA ▸ aUf)
  rw [← eA] at aub
  have al : 0 < C.a_lo.val := D.speeds.2.2.2.1
  have a0 : 0 ≤ a := le_trans (mul_nonneg (by linarith) al.le) a1
  have ah : 0 ≤ C.a_hi.val := by
    obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds; linarith
  have au : a ≤ h.a_up.val := by
    refine a2.trans (le_trans (mul_le_mul_of_nonneg_right ?_ ah) aub)
    linarith
  have F1 : K * (p.s * p.ε * p.gω / (2 * (C.ell.val / p.s))) ≤ vf1 C h := by
    have om := (gq_pq' M D p P P.gω0 D.P.2 (fun c => P.gω_off c) (fun c => P.gω_first c)).2 S2p
    rw [← hK] at om
    have h1 := mul_le_mul (mul_le_mul se s1 sp.le sE0) om (mul_nonneg K0 P.gω0) (mul_nonneg sE0 S10)
    have h2 := div_mono h1 (mul_pos two_pos D.ell.2)
    have l0 : C.ell.val ≠ 0 := ne_of_gt D.ell.2
    have e : K * (p.s * p.ε * p.gω / (2 * (C.ell.val / p.s))) = p.s * p.ε * p.s * (K * p.gω) / (2 * C.ell.val) := by
      field_simp
    rw [e]; exact h2
  have F2 : vf2 C h (1 - c') ≤ K * ((1 - c') * C.N.val * (C.mF.val * a) * (p.s ^ 2 * p.μ)) := by
    have e : K * ((1 - c') * C.N.val * (C.mF.val * a) * (p.s ^ 2 * p.μ))
        = (1 - c') * C.L0.val ^ 2 * (p.μ * (C.N.val * (C.mF.val * a))) := by
      rw [hK]; field_simp
    rw [e]
    unfold vf2
    have h1 := mul_le_mul ml onb.2 N.ON P.μ0
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (show (0 : ℝ) ≤ 1 - c' by linarith) (sq_nonneg C.L0.val))
    refine le_trans (le_of_eq (by ring)) h2
  have U0 := P.U0 a
  have F3 : K * ((p.s ^ 2 * p.μ * p.U a + p.gμ) ^ 2 / (4 * C.rho.val)) ≤ vf3 C h := by
    have gf : h.gradM.IsFin := (fmul M t3.2).2
    have e : h.gradM = M.mul_rn C.G' C.mu_on := by rw [R.held]; rfl
    have gm : p.gμ ≤ p.s ^ 3 * h.gradM.val / C.L0.val := by
      rw [e]
      exact grad_bound M D.G' D.mu_on (fun c => (P.μ_off c).2) P.gμ (e ▸ gf)
    have le : C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ) ≤ vf3s C h := by
      have e1 : C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ)
          = C.L0.val * p.μ * (p.s * p.U a) + C.L0.val / p.s * p.gμ := by field_simp
      rw [e1]
      unfold vf3s
      refine add_le_add ?_ ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left mu L0p.le) Vle (mul_nonneg sp.le U0)
          (mul_nonneg L0p.le N.M)
      · have h1 := mul_le_mul_of_nonneg_left gm (div_nonneg L0p.le sp.le)
        have e2 : C.L0.val / p.s * (p.s ^ 3 * h.gradM.val / C.L0.val) = p.s ^ 2 * h.gradM.val := by
          field_simp
        rw [e2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ss N.G')
    have nn : 0 ≤ C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ) :=
      mul_nonneg (div_nonneg L0p.le sp.le)
        (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) P.μ0) U0) P.gμ0)
    have h1 := mul_le_mul le le nn (nn.trans le)
    have h2 := div_mono h1 (mul_pos (by norm_num : (0 : ℝ) < 4) D.rho.2)
    have e3 : K * ((p.s ^ 2 * p.μ * p.U a + p.gμ) ^ 2 / (4 * C.rho.val))
        = C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ) * (C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ))
          / (4 * C.rho.val) := by
      rw [hK]; ring
    rw [e3]; exact h2
  have F4 : K * (p.s ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w)) ≤ vf4 C h := by
    have Wb : h.Wb ∈ graded M C.bwd C.XW := R.Wb
    have Wfin : h.Wb.IsFin := vel_fin M (fmul M (fadd M (fmul M ff4).2).2).2
    have wG : ksum C.bwd p.w ≤ C.t_up.val * S1 C * h.Wb.val := by
      have h1 := sum_bound' M D (fun i => (D.bwd i).1) D.XW Wb Wfin (y := p.w) (c := (1 - p.s) * p.s)
        (fun i => P.w i) (mul_nonneg (by linarith [P.t_pos]) sp.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ s1 sp.le D.t_up.2.1) N.Wb)
      linarith [P.s_lo]
    have wG0 : 0 ≤ ksum C.bwd p.w := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.w0
    have e : K * (p.s ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w))
        = C.L0.val ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w) := by
      rw [hK]; field_simp
    rw [e]
    unfold vf4
    have h1 := mul_le_mul_of_nonneg_left wG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) D.t4.2.le)
    refine mul_le_mul (mul_le_mul_of_nonneg_left mu (sq_nonneg _)) (add_le_add au h1) ?_
      (mul_nonneg (sq_nonneg _) N.M)
    exact add_nonneg a0 (mul_nonneg (mul_nonneg (by norm_num) D.t4.2.le) wG0)
  have F5 : K * (1 / 2 * C.eta.val * (p.s ^ 2 * p.μ) ^ 2) ≤ vf5 C h := by
    have e : K * (1 / 2 * C.eta.val * (p.s ^ 2 * p.μ) ^ 2)
        = 1 / 2 * C.eta.val * C.L0.val ^ 2 * p.s ^ 2 * (p.μ * p.μ) := by
      rw [hK]; field_simp
    rw [e]
    unfold vf5
    have c0 : 0 ≤ 1 / 2 * C.eta.val * C.L0.val ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) D.eta.2.le) (sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ss c0) (mul_le_mul mu mu P.μ0 N.M) (mul_nonneg P.μ0 P.μ0)
      (mul_nonneg c0 (mul_nonneg S10 S10))
  have F6 : K * (ksum C.conj p.gw ^ 2 / (2 * C.eta.val)) ≤ vf6 C h := by
    have h1 := mul_le_mul gA gA gA0 (mul_nonneg (div_nonneg (sq_nonneg _) L0p.le) N.gAll)
    have h2 := mul_le_mul_of_nonneg_left h1 K0
    have e : K * (p.s ^ 2 / C.L0.val * h.gAll.val * (p.s ^ 2 / C.L0.val * h.gAll.val))
        = p.s ^ 2 * (h.gAll.val * h.gAll.val) := by
      rw [hK]; field_simp
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_right ss (mul_nonneg N.gAll N.gAll)
    have h4 := div_mono (h2.trans h3) (mul_pos two_pos D.eta.2)
    unfold vf6
    refine le_trans (le_of_eq (by ring)) h4
  have split : ∀ x y z w v q r s : ℝ, K * (-x - y + (z - w - v - q - r - s))
      = -(K * x) - K * y + (K * z - K * w - K * v - K * q - K * r - K * s) := fun _ _ _ _ _ _ _ _ => by ring
  rw [split]
  linarith

/-- The values of a run at a point of the cell are not negative. -/
lemma nonneg_of (M : ArithModel) {n : ℕ} {C : Cell n} (D : PageData M C) {h : Held} (R : Run M C h)
    (Q : Quiet M C h) (p : Point n) (P : AtPoint C p) (a : ℝ) (a1 : (1 - 4 * u) * C.a_lo.val ≤ a) : Nonneg h := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have on0 : 0 ≤ C.eps_on.val := by rcases D.eps_on.2 with c | c <;> rw [c] <;> norm_num
  have mon0 : 0 ≤ C.mu_on.val := by rcases D.mu_on.2 with c | c <;> rw [c] <;> norm_num
  have eE : h.eps_up = M.mul_rn (weights.functions.real_upper M C.eps) C.eps_on := by rw [R.held]; rfl
  have eM : h.mu_up = M.mul_rn (weights.functions.real_upper M C.mu) C.mu_on := by rw [R.held]; rfl
  have eEl : h.eps_lo = max0 (weights.functions.real_lower M C.eps) := by rw [R.held]; rfl
  have eMl : h.mu_lo = max0 (weights.functions.real_lower M C.mu) := by rw [R.held]; rfl
  have eG : h.gradE = M.mul_rn C.G C.eps_on := by rw [R.held]; rfl
  have eG' : h.gradM = M.mul_rn C.G' C.mu_on := by rw [R.held]; rfl
  have ea : h.a_up = aUp M C := by rw [R.held]; rfl
  have eO : h.OmegaN = omegaN M C := by rw [R.held]; rfl
  have ef : h.frame = frameOf M C := by rw [R.held]; rfl
  have eF : h.flagF = flag C.fwd := by rw [R.held]; rfl
  have eB : h.flagB = flag C.bwd := by rw [R.held]; rfl
  have fw := fun i => (D.fwd i).1
  have bw := fun i => (D.bwd i).1
  refine
    { E := val_nonneg_of fun f => le_trans P.ε0 (eps_facts' M D R p P f)
      M := val_nonneg_of fun f => le_trans P.μ0 (mu_facts' M D R p P f)
      El := by rw [eEl]; exact (lo_bound M D.eps_rad P.ε_pair P.ε0).1
      Ml := by rw [eMl]; exact (lo_bound M D.mu_rad P.μ_pair P.μ0).1
      G := by rw [eG]; exact mul_nonneg_val M D.G on0
      G' := by rw [eG']; exact mul_nonneg_val M D.G' mon0
      aU := val_nonneg_of fun f => ?_
      ON := val_nonneg_of fun f => ?_
      frame := val_nonneg_of fun f => ?_
      Wf := (graded_facts' M D fw D.XW R.Wf).1
      gWf := (graded_facts' M D fw D.Xg R.gWf).1
      oWf := (graded_facts' M D fw D.Xo R.oWf).1
      gGf := (graded_facts' M D fw D.XG R.gGf).1
      Wb := (graded_facts' M D bw D.XW R.Wb).1
      gWb := (graded_facts' M D bw D.Xg R.gWb).1
      oWb := (graded_facts' M D bw D.Xo R.oWb).1
      gGb := (graded_facts' M D bw D.XG R.gGb).1
      gAll := (graded_facts' M D D.conj D.Xg R.gAll).1
      flagF := by rw [eF]; exact flag_nonneg _
      flagB := by rw [eB]; exact flag_nonneg _ }
  · have ah : 0 ≤ C.a_hi.val := by
      obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds; linarith
    rw [ea] at f ⊢
    exact le_trans (mul_nonneg (by linarith) ah) (aup_bound' M D Q.up f)
  · rw [eO] at f ⊢
    exact (omegaN_bound' M D Q.om1 Q.om2 Q.omN f a a1).1
  · rw [ef] at f ⊢
    exact (frame_bound' M D Q.sh1 Q.sh2 f).1

end Step1a

end weights.tail
