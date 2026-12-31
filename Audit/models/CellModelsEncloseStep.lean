import Audit.models.CellModelsEncloseFactor
import Audit.models.CellModelsEncloseKept

/-!
# `models/cell_models.py`, `enclose`: the one step (lines 618-619, 664, 695-716, 723-725, 729-731)

Lines 723-731, and the theorem `enclose.step` for `enclose.Contract` of `CellModelsEncloseStmt.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-! ### Lines 723-725 -/

theorem enclose.sums_proof : enclose.sums := by
  intro M H x y w1 w2 hH hx hy h1 h2 out hm
  simp only [enclose_sums, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨s1, hs1, s2, hs2, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  have eta0 := eta_nonneg
  have one : ∀ (z w : Fin H → Float64Val) (s : Float64Val), (∀ h, NonNegOrInf (z h)) →
      (∀ h, (w h).IsFin ∧ ((w h).val = 0 ∨ (w h).val = 1 ∨ (w h).val = 2)) →
      s ∈ card_dot M z w →
      NonNegOrInf s ∧ (s.IsFin → (∀ h, (z h).IsFin) ∧
        (1 - 4001 * u) * (∑ h, (w h).val * (z h).val) - 16000 * eta ≤ s.val) := by
    intro z w s hz hw hs
    have w0 : ∀ h, 0 ≤ (w h).val := fun h => by rcases (hw h).2 with e | e | e <;> rw [e] <;> norm_num
    have wnn : ∀ h, NonNegOrInf (w h) := fun h => nonNegOrInf_of_fin (hw h).1 (w0 h)
    have c : CheckedSigned z w s := Prog.mem_any.1 hs
    refine ⟨c.nni hz wnn, fun sf => ?_⟩
    have fin := c.checked.finite sf
    have z0 : ∀ h, 0 ≤ (z h).val := fun h => (hz h).2 (fin h).1
    have low := (c.checked.bounds sf z0 w0).1
    refine ⟨fun h => (fin h).1, ?_⟩
    have eS : ∑ h, (z h).val * (w h).val = ∑ h, (w h).val * (z h).val :=
      Finset.sum_congr rfl fun h _ => mul_comm _ _
    rw [eS] at low
    set S := ∑ h, (w h).val * (z h).val with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun h _ => mul_nonneg (w0 h) (z0 h)
    have Hr : (H : ℝ) ≤ 4000 := by exact_mod_cast hH
    have rel : ((H : ℝ) + 1 / 20) * u * S ≤ 4001 * u * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu) S0
    have p2 : (1 + u) ^ H ≤ 2 := (growth_10201 (show H ≤ 10201 by omega)).2
    have loss : (H : ℝ) * etaMin * (1 + u) ^ H ≤ 16000 * eta := by
      have e0 := etaMin_pos.le
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right Hr e0) p2 (pow_nonneg (by linarith) _)
        (mul_nonneg (by norm_num) e0)
      have e : 16000 * eta = 4000 * etaMin * 2 := by unfold eta; ring
      linarith
    have e : (1 - 4001 * u) * S = S - 4001 * u * S := by ring
    linarith
  have A := one x w1 s1 hx h1 hs1
  have B := one y w2 s2 hy h2 hs2
  have s12 : NonNegOrInf (M.add_rn s1 s2) := nonNegOrInf_add_rn M A.1 B.1
  have each : ∀ k : Fin 3, NonNegOrInf (![s1, s2, M.add_rn s1 s2] k) := by
    intro k; fin_cases k
    · exact A.1
    · exact B.1
    · exact s12
  refine ⟨fun k => nonNegOrInf_mul_rn M (each k) (one_plus_nni M (by norm_num)), ?_, ?_, ?_⟩
  all_goals intro hf
  all_goals
    have tiny : 2 * (40000 * eta) + eta ≤ 2 ^ (-1000 : ℤ) := by
      have e1 : 2 * (40000 * eta) + eta = 80001 * eta := by ring
      have k : (80001 : ℝ) * (1 / 10 ^ 320) ≤ 1 / 10 ^ 302 := ten_mul (d := 18) rfl (by norm_num)
      rw [e1]
      exact (mul_le_mul_of_nonneg_left eta_small (by norm_num)).trans (k.trans two_pow_1000)
  all_goals have w10 : ∀ h, 0 ≤ (w1 h).val := fun h => by rcases (h1 h).2 with e | e | e <;> rw [e] <;> norm_num
  all_goals have w20 : ∀ h, 0 ≤ (w2 h).val := fun h => by rcases (h2 h).2 with e | e | e <;> rw [e] <;> norm_num
  · change (M.mul_rn s1 (one_plus M (1 / 10 ^ 12))).IsFin at hf
    show _ ≤ (M.mul_rn s1 (one_plus M (1 / 10 ^ 12))).val + _
    have sf := (mul_rn_isFin_args M hf).1
    have S0 : 0 ≤ ∑ h, (w1 h).val * (x h).val := Finset.sum_nonneg fun h _ =>
      mul_nonneg (w10 h) ((hx h).2 ((A.2 sf).1 h))
    have r := raise12 M A.1 hf S0 (show 0 ≤ 16000 * eta by linarith) (fun f => by
      refine le_trans ?_ (A.2 f).2
      have := mul_le_mul_of_nonneg_right (show 1 - 5000 * u ≤ 1 - 4001 * u by linarith) S0
      linarith)
    linarith [r.2]
  · change (M.mul_rn s2 (one_plus M (1 / 10 ^ 12))).IsFin at hf
    show _ ≤ (M.mul_rn s2 (one_plus M (1 / 10 ^ 12))).val + _
    have sf := (mul_rn_isFin_args M hf).1
    have S0 : 0 ≤ ∑ h, (w2 h).val * (y h).val := Finset.sum_nonneg fun h _ =>
      mul_nonneg (w20 h) ((hy h).2 ((B.2 sf).1 h))
    have r := raise12 M B.1 hf S0 (show 0 ≤ 16000 * eta by linarith) (fun f => by
      refine le_trans ?_ (B.2 f).2
      have := mul_le_mul_of_nonneg_right (show 1 - 5000 * u ≤ 1 - 4001 * u by linarith) S0
      linarith)
    linarith [r.2]
  · change (M.mul_rn (M.add_rn s1 s2) (one_plus M (1 / 10 ^ 12))).IsFin at hf
    show _ ≤ (M.mul_rn (M.add_rn s1 s2) (one_plus M (1 / 10 ^ 12))).val + _
    have sf := (mul_rn_isFin_args M hf).1
    have args := add_rn_isFin_args M sf
    set S := ∑ h, (w1 h).val * (x h).val with hS
    set T := ∑ h, (w2 h).val * (y h).val with hT
    have S0 : 0 ≤ S := Finset.sum_nonneg fun h _ =>
      mul_nonneg (w10 h) ((hx h).2 ((A.2 args.1).1 h))
    have T0 : 0 ≤ T := Finset.sum_nonneg fun h _ =>
      mul_nonneg (w20 h) ((hy h).2 ((B.2 args.2).1 h))
    have a := add_low M A.1 B.1 sf
    have r := raise12 M s12 hf (add_nonneg S0 T0) (show 0 ≤ 32000 * eta by linarith) (fun _ => by
      refine le_trans ?_ a.2.2.2.2
      have k := mul_le_mul_of_nonneg_left (add_le_add (A.2 args.1).2 (B.2 args.2).2) q0
      refine le_trans ?_ k
      have h6 : 1 - 5000 * u ≤ (1 - u) * (1 - 4001 * u) := by
        rw [show (1 - u) * (1 - 4001 * u) = 1 - 4002 * u + 4001 * (u * u) by ring]
        linarith [mul_nonneg hu hu]
      have h7 := mul_le_mul_of_nonneg_right h6 (add_nonneg S0 T0)
      have h8 : (1 - u) * (32000 * eta) ≤ 1 * (32000 * eta) := mul_le_mul_of_nonneg_right q1 (by linarith)
      have e : (1 - u) * ((1 - 4001 * u) * S - 16000 * eta + ((1 - 4001 * u) * T - 16000 * eta))
          = (1 - u) * (1 - 4001 * u) * (S + T) - (1 - u) * (32000 * eta) := by ring
      linarith)
    linarith [r.2]

/-! ### Lines 729-731 -/

/-- A value that is at most a finite value of the card, and is not negative, is finite. -/
lemma fin_le_of {a out : Float64Val} (ha : NonNegOrInf a) (hf : out.IsFin) (h : Float64Val.le a out) :
    a.IsFin ∧ a.val ≤ out.val := by
  cases out with
  | finite y hy =>
    cases a with
    | finite x hx => exact ⟨trivial, h⟩
    | posInf => exact False.elim h
    | negInf => exact absurd rfl ha.1
    | nan => exact False.elim h
  | posInf => exact False.elim hf
  | negInf => exact False.elim hf
  | nan => exact False.elim hf

theorem enclose.piece_proof : enclose.piece := by
  intro M n prev F T V hp hF F1 hT hV out hm
  simp only [enclose_piece, Prog.mem_bind] at hm
  obtain ⟨top, htop, hout⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  have eta0 := eta_nonneg
  obtain ⟨⟨k0, hk0⟩, tmax⟩ := htop
  have topnn : NonNegOrInf top := hk0 ▸ hV k0
  set q1' := M.add_rn top T with hq1
  set p := M.mul_rn F q1' with hpdef
  set s := M.add_rn p T with hs
  set Q := M.mul_rn s (one_plus M (1 / 10 ^ 12)) with hQ
  have q1nn : NonNegOrInf q1' := nonNegOrInf_add_rn M topnn hT
  have pnn : NonNegOrInf p := nonNegOrInf_mul_rn M hF q1nn
  have snn : NonNegOrInf s := nonNegOrInf_add_rn M pnn hT
  have Qnn : NonNegOrInf Q := nonNegOrInf_mul_rn M snn (one_plus_nni M (by norm_num))
  obtain ⟨⟨i, hi⟩, omax⟩ := hout
  have onn : NonNegOrInf out := by
    rw [hi]
    fin_cases i
    · exact hp
    · exact Qnn
  refine ⟨Or.inr onn, fun hf => ?_⟩
  have nn : out ≠ .nan := by intro h; rw [h] at hf; exact hf
  have le_all := omax.resolve_left nn
  have P : prev.IsFin ∧ prev.val ≤ out.val := fin_le_of hp hf (le_all 0)
  have Qo : Q.IsFin ∧ Q.val ≤ out.val := fin_le_of Qnn hf (le_all 1)
  have sf := (mul_rn_isFin_args M Qo.1).1
  have a1 := add_low M pnn hT sf
  have m1 := mul_low M hF q1nn a1.1
  have a2 := add_low M topnn hT m1.2.1
  have Ff := m1.1
  have Tf := a1.2.1
  have topf := a2.1
  refine ⟨P.1, P.2, Ff, Tf, fun k => ?_⟩
  have tn : top ≠ .nan := by intro h; rw [h] at topf; exact topf
  have vk := tmax.resolve_left tn k
  have V' : (V k).IsFin ∧ (V k).val ≤ top.val := fin_le_of (hV k) topf vk
  refine ⟨V'.1, ?_⟩
  have F0 := m1.2.2.1
  have F11 := F1 Ff
  have t0 := a2.2.2.1
  have T0 := a2.2.2.2.1
  set Z := F.val * (top.val + T.val) + T.val with hZ
  have B0 : 0 ≤ F.val * (top.val + T.val) := mul_nonneg F0 (add_nonneg t0 T0)
  have Z0 : 0 ≤ Z := by linarith
  have plow : (1 - 2 * u) * (F.val * (top.val + T.val)) - (F.val * eta * 0 + eta) ≤ p.val := by
    refine le_trans ?_ m1.2.2.2.2
    have a2' : (1 - u) * (top.val + T.val) ≤ q1'.val := a2.2.2.2.2
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2' F0) q0
    have h2 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
      rw [show (1 - u) * (1 - u) = 1 - 2 * u + u * u by ring]
      linarith [mul_nonneg hu hu]
    have h3 := mul_le_mul_of_nonneg_right h2 B0
    have e : (1 - u) * (F.val * ((1 - u) * (top.val + T.val)))
        = (1 - u) * (1 - u) * (F.val * (top.val + T.val)) := by ring
    linarith
  have slow : (1 - 5000 * u) * Z - eta ≤ s.val := by
    refine le_trans ?_ a1.2.2.2.2
    have h1 : (1 - 2 * u) * (F.val * (top.val + T.val)) - eta + T.val ≤ p.val + T.val := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 q0
    refine le_trans ?_ h2
    have h3 : (1 - 5000 * u) * (F.val * (top.val + T.val))
        ≤ (1 - u) * (1 - 2 * u) * (F.val * (top.val + T.val)) := by
      refine mul_le_mul_of_nonneg_right ?_ B0
      rw [show (1 - u) * (1 - 2 * u) = 1 - 3 * u + 2 * (u * u) by ring]
      linarith [mul_nonneg hu hu]
    have h4 : (1 - 5000 * u) * T.val ≤ (1 - u) * T.val := mul_le_mul_of_nonneg_right (by linarith) T0
    have h5 : (1 - u) * eta ≤ 1 * eta := mul_le_mul_of_nonneg_right q1 eta0
    have e : (1 - u) * ((1 - 2 * u) * (F.val * (top.val + T.val)) - eta + T.val)
        = (1 - u) * (1 - 2 * u) * (F.val * (top.val + T.val)) + (1 - u) * T.val - (1 - u) * eta := by ring
    have e2 : (1 - 5000 * u) * Z = (1 - 5000 * u) * (F.val * (top.val + T.val)) + (1 - 5000 * u) * T.val := by
      rw [hZ]; ring
    linarith
  have r := raise12 M snn Qo.1 Z0 eta0 (fun _ => slow)
  have tiny : 2 * eta + eta ≤ 2 ^ (-1000 : ℤ) := by
    have e1 : 2 * eta + eta = 3 * eta := by ring
    have k : (3 : ℝ) * (1 / 10 ^ 320) ≤ 1 / 10 ^ 302 := ten_mul (d := 18) rfl (by norm_num)
    rw [e1]
    exact (mul_le_mul_of_nonneg_left eta_small (by norm_num)).trans (k.trans two_pow_1000)
  have mono : F.val * ((V k).val + T.val) + T.val ≤ Z := by
    have := mul_le_mul_of_nonneg_left (add_le_add V'.2 (le_refl T.val)) F0
    linarith
  have r2 : Z - (2 * eta + eta) ≤ Q.val := r.2
  linarith [r2, Qo.2]

theorem enclose.contract : enclose.Contract :=
  ⟨enclose.tail_proof, enclose.factor_proof, enclose.node_drop_proof, enclose.node_kept_proof,
    enclose.node_model_proof, enclose.sums_proof, enclose.piece_proof⟩

#print axioms enclose.contract

end models.cell_models
