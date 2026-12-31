import NSOrbit.Statements.Rnd2bDefsB
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main

open scoped BigOperators
open NSOrbit.Rnd2bDefs
open NSOrbit.Rnd2aDefs (f64)

namespace NSOrbit.LapRnd147Aux1

lemma rv_fin (M : ArithModel) (x : ℝ) (h : (roundRNVal M.rn M.rn_mem x).IsFin) :
    (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  unfold roundRNVal at h ⊢
  split_ifs at h ⊢ <;> simp_all [Float64Val.IsFin, Float64Val.val]

lemma add_fin (M : ArithModel) (a b : Float64Val) (h : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at h ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact ⟨trivial, trivial, rv_fin M _ h⟩
    | posInf => exact absurd h (by simp [ieeeAdd, Float64Val.IsFin])
    | negInf => exact absurd h (by simp [ieeeAdd, Float64Val.IsFin])
    | nan => exact absurd h (by simp [ieeeAdd, Float64Val.IsFin])
  | posInf => cases b <;> exact absurd h (by simp [ieeeAdd, Float64Val.IsFin])
  | negInf => cases b <;> exact absurd h (by simp [ieeeAdd, Float64Val.IsFin])
  | nan => cases b <;> exact absurd h (by simp [ieeeAdd, Float64Val.IsFin])

lemma rn_add_err (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) :
    |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  obtain ⟨_, _, _, _, htwo⟩ := NSOrbit.rnd_01 M
  have h := (htwo a b ha.1 hb.1).2.2.1
  rw [abs_sub_comm]
  exact h

lemma val_float64 {a : Float64Val} (h : a.IsFin) : IsFloat64 a.val := by
  cases a with
  | finite x hx => exact hx
  | posInf => exact h.elim
  | negInf => exact h.elim
  | nan => exact h.elim

lemma sum_fin (M : ArithModel) (a b : Float64Val) (h1 : (sumExact M a b).1.IsFin)
    (h2 : (sumExact M a b).2.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (sumExact M a b).1.val = M.rn (a.val + b.val) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val ∧
      |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| := by
  have hB := (NSOrbit.rnd_04 M a b).1.2.1
  rcases hp : sumExact M a b with ⟨s, e⟩
  rw [hp] at h1 h2
  cases s with
  | finite s hs =>
    cases e with
    | finite e he =>
      obtain ⟨av, ha, bv, hb, rfl, rfl, h3, h4, h5⟩ := hB s hs e he hp
      exact ⟨trivial, trivial, h3, h4, h5⟩
    | posInf => exact h2.elim
    | negInf => exact h2.elim
    | nan => exact h2.elim
  | posInf => exact h1.elim
  | negInf => exact h1.elim
  | nan => exact h1.elim

lemma step_algebra {h l x xl s t w v s' t' : ℝ}
    (hl : |l| ≤ u * |h|) (hxl : |xl| ≤ 2 * u * |x|)
    (hs1 : |s - (h + x)| ≤ u * |h + x|) (hst : s + t = h + x)
    (hw : |w - (l + xl)| ≤ u * |l + xl|) (hv : |v - (t + w)| ≤ u * |t + w|)
    (hs2 : |s' - (s + v)| ≤ u * |s + v|) (hst' : s' + t' = s + v) :
    |s' + t' - (h + l + x + xl)| ≤ 5 * u ^ 2 * (1 + u) * (|h| + |x|) ∧
      |s'| ≤ (1 + 6 * u) * (|h| + |x|) := by
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have h5 : (1 + u) * (1 + u) * (1 + 3 * u + 2 * u ^ 2) ≤ 1 + 6 * u := by unfold u; norm_num
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |h| + |x| := ⟨_, rfl⟩
  rw [← hT]
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hlxl : |l + xl| ≤ 2 * u * T := by
    have h1 := abs_add_le l xl
    have h2 : 0 ≤ u * |h| := mul_nonneg hu0.le (abs_nonneg h)
    rw [hT]; linarith
  have hwerr : |w - (l + xl)| ≤ 2 * u ^ 2 * T := by
    have h1 := mul_le_mul_of_nonneg_left hlxl hu0.le
    have h2 : u * (2 * u * T) = 2 * u ^ 2 * T := by ring
    linarith
  have hwabs : |w| ≤ 2 * u * T + 2 * u ^ 2 * T := by
    have h1 := abs_add_le (w - (l + xl)) (l + xl)
    rw [sub_add_cancel] at h1
    linarith
  have hhx : |h + x| ≤ T := by rw [hT]; exact abs_add_le h x
  have huhx : u * |h + x| ≤ u * T := mul_le_mul_of_nonneg_left hhx hu0.le
  have htabs : |t| ≤ u * T := by
    have h1 : t = -(s - (h + x)) := by linarith
    rw [h1, abs_neg]
    exact hs1.trans huhx
  have htw : |t + w| ≤ 3 * (u * T) + 2 * (u ^ 2 * T) := by
    have h1 := abs_add_le t w
    linarith
  have hverr : |v - (t + w)| ≤ 3 * (u ^ 2 * T) + 2 * (u ^ 3 * T) := by
    have h1 := mul_le_mul_of_nonneg_left htw hu0.le
    have h2 : u * (3 * (u * T) + 2 * (u ^ 2 * T)) = 3 * (u ^ 2 * T) + 2 * (u ^ 3 * T) := by ring
    linarith
  constructor
  · have h1 : s' + t' - (h + l + x + xl) = (v - (t + w)) + (w - (l + xl)) := by linarith
    rw [h1]
    have h2 := abs_add_le (v - (t + w)) (w - (l + xl))
    have h3 : 0 ≤ u ^ 3 * T := mul_nonneg (pow_nonneg hu0.le 3) hT0
    have h4 : 5 * u ^ 2 * (1 + u) * T = 5 * (u ^ 2 * T) + 5 * (u ^ 3 * T) := by ring
    linarith
  · have hsabs : |s| ≤ (1 + u) * T := by
      have h1 := abs_add_le (s - (h + x)) (h + x)
      rw [sub_add_cancel] at h1
      have h2 : (1 + u) * T = T + u * T := by ring
      linarith
    have hvabs : |v| ≤ (1 + u) * (3 * (u * T) + 2 * (u ^ 2 * T)) := by
      have h1 := abs_add_le (v - (t + w)) (t + w)
      rw [sub_add_cancel] at h1
      have h2 : (1 + u) * (3 * (u * T) + 2 * (u ^ 2 * T)) =
          (3 * (u * T) + 2 * (u ^ 2 * T)) + (3 * (u ^ 2 * T) + 2 * (u ^ 3 * T)) := by ring
      linarith
    have hsv : |s + v| ≤ (1 + u) * T + (1 + u) * (3 * (u * T) + 2 * (u ^ 2 * T)) :=
      (abs_add_le s v).trans (add_le_add hsabs hvabs)
    have hs'abs : |s'| ≤ (1 + u) * |s + v| := by
      have h1 := abs_add_le (s' - (s + v)) (s + v)
      rw [sub_add_cancel] at h1
      have h2 : (1 + u) * |s + v| = |s + v| + u * |s + v| := by ring
      linarith
    have h1u : (0 : ℝ) ≤ 1 + u := by linarith
    refine hs'abs.trans ((mul_le_mul_of_nonneg_left hsv h1u).trans ?_)
    have h6 : (1 + u) * ((1 + u) * T + (1 + u) * (3 * (u * T) + 2 * (u ^ 2 * T))) =
        (1 + u) * (1 + u) * (1 + 3 * u + 2 * u ^ 2) * T := by ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right h5 hT0

lemma pairSum_step (M : ArithModel) (ah al bh bl : Float64Val)
    (h1 : (pairSum M ah al bh bl).1.IsFin) (h2 : (pairSum M ah al bh bl).2.IsFin)
    (hal : |al.val| ≤ u * |ah.val|) (hbl : |bl.val| ≤ 2 * u * |bh.val|) :
    ah.IsFin ∧ al.IsFin ∧
      |(pairSum M ah al bh bl).1.val + (pairSum M ah al bh bl).2.val -
          (ah.val + al.val + bh.val + bl.val)| ≤ 5 * u ^ 2 * (1 + u) * (|ah.val| + |bh.val|) ∧
      |(pairSum M ah al bh bl).1.val| ≤ (1 + 6 * u) * (|ah.val| + |bh.val|) ∧
      |(pairSum M ah al bh bl).2.val| ≤ u * |(pairSum M ah al bh bl).1.val| := by
  have heq : pairSum M ah al bh bl = sumExact M (sumExact M ah bh).1
      (M.add_rn (sumExact M ah bh).2 (M.add_rn al bl)) := rfl
  rw [heq] at h1 h2 ⊢
  obtain ⟨hs_fin, he_fin, hs'val, hs't', ht'⟩ := sum_fin M _ _ h1 h2
  obtain ⟨ht_fin, hw_fin, hvval⟩ := add_fin M _ _ he_fin
  obtain ⟨hal_fin, hbl_fin, hwval⟩ := add_fin M _ _ hw_fin
  obtain ⟨hah, hbh, hsval, hst, _⟩ := sum_fin M ah bh hs_fin ht_fin
  have e1 : |(sumExact M ah bh).1.val - (ah.val + bh.val)| ≤ u * |ah.val + bh.val| := by
    rw [hsval]; exact rn_add_err M (val_float64 hah) (val_float64 hbh)
  have e2 : |(M.add_rn al bl).val - (al.val + bl.val)| ≤ u * |al.val + bl.val| := by
    rw [hwval]; exact rn_add_err M (val_float64 hal_fin) (val_float64 hbl_fin)
  have e3 : |(M.add_rn (sumExact M ah bh).2 (M.add_rn al bl)).val -
      ((sumExact M ah bh).2.val + (M.add_rn al bl).val)| ≤
      u * |(sumExact M ah bh).2.val + (M.add_rn al bl).val| := by
    rw [hvval]; exact rn_add_err M (val_float64 ht_fin) (val_float64 hw_fin)
  have e4 : |(sumExact M (sumExact M ah bh).1
      (M.add_rn (sumExact M ah bh).2 (M.add_rn al bl))).1.val -
      ((sumExact M ah bh).1.val + (M.add_rn (sumExact M ah bh).2 (M.add_rn al bl)).val)| ≤
      u * |(sumExact M ah bh).1.val + (M.add_rn (sumExact M ah bh).2 (M.add_rn al bl)).val| := by
    rw [hs'val]; exact rn_add_err M (val_float64 hs_fin) (val_float64 he_fin)
  have key := step_algebra hal hbl e1 hst e2 e3 e4 hs't'
  exact ⟨hah, hal_fin, key.1, key.2, ht'⟩

noncomputable def chain (M : ArithModel) (L : List (Float64Val × Float64Val)) : Float64Val × Float64Val :=
  L.foldl (fun acc x => pairSum M acc.1 acc.2 x.1 x.2) (float64Zero, float64Zero)

lemma chain_snoc (M : ArithModel) (L : List (Float64Val × Float64Val)) (x : Float64Val × Float64Val) :
    chain M (L ++ [x]) = pairSum M (chain M L).1 (chain M L).2 x.1 x.2 := by
  simp [chain, List.foldl_append]

lemma chain_bound (M : ArithModel) (L : List (Float64Val × Float64Val))
    (hL : ∀ x ∈ L, |x.2.val| ≤ 2 * u * |x.1.val|)
    (h1 : (chain M L).1.IsFin) (h2 : (chain M L).2.IsFin) :
    |(chain M L).2.val| ≤ u * |(chain M L).1.val| ∧
      |(chain M L).1.val| ≤ (1 + 6 * u) ^ L.length * (L.map fun x => |x.1.val|).sum ∧
      |(chain M L).1.val + (chain M L).2.val - (L.map fun x => x.1.val + x.2.val).sum| ≤
        5 * u ^ 2 * (1 + u) * L.length * (1 + 6 * u) ^ L.length * (L.map fun x => |x.1.val|).sum := by
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  induction L using List.reverseRecOn with
  | nil => simp [chain, float64Zero, Float64Val.val]
  | append_singleton L x ih =>
    rw [chain_snoc] at h1 h2 ⊢
    have hx : |x.2.val| ≤ 2 * u * |x.1.val| := hL x (by simp)
    have hL' : ∀ y ∈ L, |y.2.val| ≤ 2 * u * |y.1.val| := fun y hy => hL y (by simp [hy])

    have hprev : (chain M L).1.IsFin ∧ (chain M L).2.IsFin := by
      have heq : pairSum M (chain M L).1 (chain M L).2 x.1 x.2 =
          sumExact M (sumExact M (chain M L).1 x.1).1
            (M.add_rn (sumExact M (chain M L).1 x.1).2 (M.add_rn (chain M L).2 x.2)) := rfl
      rw [heq] at h1 h2
      obtain ⟨hs_fin, he_fin, _, _, _⟩ := sum_fin M _ _ h1 h2
      obtain ⟨ht_fin, hw_fin, _⟩ := add_fin M _ _ he_fin
      obtain ⟨hal_fin, _, _⟩ := add_fin M _ _ hw_fin
      obtain ⟨hah, _, _, _, _⟩ := sum_fin M _ _ hs_fin ht_fin
      exact ⟨hah, hal_fin⟩
    obtain ⟨i1, i2, i3⟩ := ih hL' hprev.1 hprev.2
    obtain ⟨_, _, s1, s2, s3⟩ := pairSum_step M _ _ _ _ h1 h2 i1 hx
    set n := L.length with hn
    set S := (L.map fun y => |y.1.val|).sum with hS
    set E := (L.map fun y => y.1.val + y.2.val).sum with hE
    have hS0 : 0 ≤ S := List.sum_nonneg (by
      intro a ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      exact abs_nonneg _)
    have hlen : (L ++ [x]).length = n + 1 := by simp [hn]
    have hsumA : ((L ++ [x]).map fun y => |y.1.val|).sum = S + |x.1.val| := by
      simp [hS]
    have hsumE : ((L ++ [x]).map fun y => y.1.val + y.2.val).sum = E + (x.1.val + x.2.val) := by
      simp [hE]
    rw [hlen, hsumA, hsumE]
    set g : ℝ := 1 + 6 * u with hg
    have hg1 : 1 ≤ g := by rw [hg]; linarith
    have hgn : 1 ≤ g ^ n := one_le_pow₀ hg1
    have hx0 : 0 ≤ |x.1.val| := abs_nonneg _
    have hbase : |(chain M L).1.val| + |x.1.val| ≤ g ^ n * (S + |x.1.val|) := by
      have h5 : |x.1.val| ≤ g ^ n * |x.1.val| := le_mul_of_one_le_left hx0 hgn
      rw [mul_add]
      exact add_le_add i2 h5
    have hmono : g ^ n * (S + |x.1.val|) ≤ g ^ (n + 1) * (S + |x.1.val|) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg1 (Nat.le_succ n)) (by positivity)
    refine ⟨s3, ?_, ?_⟩
    · refine s2.trans ?_
      have h6 := mul_le_mul_of_nonneg_left hbase (show (0 : ℝ) ≤ g by linarith)
      rw [pow_succ]
      nlinarith [h6]
    · have hc : 0 ≤ 5 * u ^ 2 * (1 + u) := by positivity
      have hstep : |(chain M L).1.val + (chain M L).2.val - E| ≤
          5 * u ^ 2 * (1 + u) * n * (g ^ (n + 1) * (S + |x.1.val|)) := by
        refine i3.trans ?_
        have h7 : g ^ n * S ≤ g ^ (n + 1) * (S + |x.1.val|) := by
          refine le_trans ?_ hmono
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx0) (by positivity)
        have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hc (Nat.cast_nonneg n))
        nlinarith [h8]
      have hnew : 5 * u ^ 2 * (1 + u) * (|(chain M L).1.val| + |x.1.val|) ≤
          5 * u ^ 2 * (1 + u) * (g ^ (n + 1) * (S + |x.1.val|)) :=
        mul_le_mul_of_nonneg_left (hbase.trans hmono) hc
      have htri := abs_add_le
        ((pairSum M (chain M L).1 (chain M L).2 x.1 x.2).1.val +
          (pairSum M (chain M L).1 (chain M L).2 x.1 x.2).2.val -
          ((chain M L).1.val + (chain M L).2.val + x.1.val + x.2.val))
        ((chain M L).1.val + (chain M L).2.val - E)
      have hid : (pairSum M (chain M L).1 (chain M L).2 x.1 x.2).1.val +
          (pairSum M (chain M L).1 (chain M L).2 x.1 x.2).2.val - (E + (x.1.val + x.2.val)) =
          ((pairSum M (chain M L).1 (chain M L).2 x.1 x.2).1.val +
          (pairSum M (chain M L).1 (chain M L).2 x.1 x.2).2.val -
          ((chain M L).1.val + (chain M L).2.val + x.1.val + x.2.val)) +
          ((chain M L).1.val + (chain M L).2.val - E) := by ring
      rw [hid]
      refine htri.trans ((add_le_add (s1.trans hnew) hstep).trans (le_of_eq ?_))
      push_cast
      ring

lemma chain_err (M : ArithModel) (L : List (Float64Val × Float64Val))
    (hL : ∀ x ∈ L, |x.2.val| ≤ 2 * u * |x.1.val|) (hlen : L.length ≤ 8)
    (h1 : (chain M L).1.IsFin) (h2 : (chain M L).2.IsFin) :
    |(chain M L).1.val + (chain M L).2.val - (L.map fun x => x.1.val + x.2.val).sum| ≤
      41 * u ^ 2 * (L.map fun x => |x.1.val|).sum := by
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  refine (chain_bound M L hL h1 h2).2.2.trans ?_
  have hS0 : 0 ≤ (L.map fun y => |y.1.val|).sum := List.sum_nonneg (by
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact abs_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hS0
  have h3 : (L.length : ℝ) ≤ 8 := by exact_mod_cast hlen
  have h4 : (1 + 6 * u) ^ L.length ≤ (1 + 6 * u) ^ 8 := pow_le_pow_right₀ (by linarith) hlen
  have h5 : 5 * (1 + u) * 8 * (1 + 6 * u) ^ 8 ≤ 41 := by unfold u; norm_num
  have h6 : 5 * u ^ 2 * (1 + u) * L.length * (1 + 6 * u) ^ L.length ≤
      5 * u ^ 2 * (1 + u) * 8 * (1 + 6 * u) ^ 8 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4 (by positivity) (by positivity)
  have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg u)
  nlinarith [h6, h7]

lemma isF_one : IsFloat64 (1 : ℝ) := by
  have h := RoundingBallsAux.isFloat64_zpow 0 (by norm_num) (by norm_num)
  simpa using h

lemma isF_neg_one : IsFloat64 (-1 : ℝ) := by
  refine ⟨⟨-1, 0, by norm_num, by norm_num, by simp⟩, ?_⟩
  rw [abs_neg]
  exact isF_one.2

lemma pairProd_unit (M : ArithModel) (c : ℝ) (hc : c = 1 ∨ c = -1) (sh sl : Float64Val)
    (h1 : sh.IsFin) (h2 : sl.IsFin) :
    (pairProd M (f64 c) float64Zero sh sl).1.IsFin ∧ (pairProd M (f64 c) float64Zero sh sl).2.IsFin ∧
      (pairProd M (f64 c) float64Zero sh sl).1.val = c * sh.val ∧
      (pairProd M (f64 c) float64Zero sh sl).2.val = c * sl.val := by
  obtain ⟨⟨_, _, hexact, _⟩, _⟩ := NSOrbit.rnd_01 M
  have hcF : IsFloat64 c := by
    rcases hc with rfl | rfl
    · exact isF_one
    · exact isF_neg_one
  have hrv : ∀ (y : ℝ), IsFloat64 y → ∀ z : ℝ, z = y →
      (roundRNVal M.rn M.rn_mem z).IsFin ∧ (roundRNVal M.rn M.rn_mem z).val = y := by
    intro y hy z hz
    subst hz
    have h3 : M.rn z = z := hexact z hy.1
    have h4 : |M.rn z| ≤ omegaMax := by rw [h3]; exact hy.2
    unfold roundRNVal
    rw [dif_pos h4]
    exact ⟨trivial, h3⟩
  have hcF' : ∀ {y : ℝ}, IsFloat64 y → IsFloat64 (c * y) := by
    intro y hy
    rcases hc with rfl | rfl
    · simpa using hy
    · refine ⟨?_, by simpa using hy.2⟩
      obtain ⟨m, e, hm, he, rfl⟩ := hy.1
      exact ⟨-m, e, by simpa using hm, he, by push_cast; ring⟩
  have hf : f64 c = .finite c hcF := dif_pos hcF
  cases sh with
  | posInf => exact h1.elim
  | negInf => exact h1.elim
  | nan => exact h1.elim
  | finite x hx =>
  cases sl with
  | posInf => exact h2.elim
  | negInf => exact h2.elim
  | nan => exact h2.elim
  | finite y hy =>
  have htop : M.mul_rn (f64 c) (.finite x hx) = .finite (c * x) (hcF' hx) := by
    rw [M.mul_rn_eq, hf]
    show roundRNVal M.rn M.rn_mem (c * x) = _
    have h3 : M.rn (c * x) = c * x := hexact _ (hcF' hx).1
    have h4 : |M.rn (c * x)| ≤ omegaMax := by rw [h3]; exact (hcF' hx).2
    unfold roundRNVal
    rw [dif_pos h4]
    congr 1
  have h0F : IsFloat64 (0 : ℝ) := RoundingBallsAux.isFloat64_zero
  have h0 : ∀ z : ℝ, z = 0 → roundRNVal M.rn M.rn_mem z = float64Zero := by
    intro z hz
    subst hz
    have h3 : M.rn 0 = 0 := hexact _ h0F.1
    have h4 : |M.rn (0 : ℝ)| ≤ omegaMax := by rw [h3]; exact h0F.2
    unfold roundRNVal float64Zero
    rw [dif_pos h4]
    congr 1
  have herr : M.fma_rn (f64 c) (.finite x hx) (Float64Val.neg (.finite (c * x) (hcF' hx))) =
      float64Zero := by
    rw [M.fma_rn_eq, hf]
    exact h0 _ (by ring)
  have hcross : M.fma_rn float64Zero (.finite x hx) float64Zero = float64Zero := by
    rw [M.fma_rn_eq]
    exact h0 _ (by ring)
  have he : M.fma_rn (f64 c) (.finite y hy) float64Zero = roundRNVal M.rn M.rn_mem (c * y + 0) := by
    rw [M.fma_rn_eq, hf]; rfl
  have heq : pairProd M (f64 c) float64Zero (.finite x hx) (.finite y hy) =
      (.finite (c * x) (hcF' hx), roundRNVal M.rn M.rn_mem (c * y + 0)) := by
    unfold pairProd
    simp only [htop, herr, hcross, he]
  rw [heq]
  have h5 := hrv (c * y) (hcF' hy) (c * y + 0) (add_zero _)
  exact ⟨trivial, h5.1, rfl, h5.2⟩

end NSOrbit.LapRnd147Aux1
