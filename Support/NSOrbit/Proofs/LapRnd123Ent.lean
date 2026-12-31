import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd123Asm

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le)
open NSOrbit.LapRnd118A (tw tw_le tw_nn tw_pos tw_add)
open NSOrbit.LapRnd123Asm

namespace NSOrbit.LapRnd123Ent

lemma step_entry (M : ArithModel) (cx : Bool) (V t : PairEntry) {K : ℝ} (hK : K ≤ tw 719)
    (hV : ∀ c < nParts cx, (V c).1.IsFin ∧ (V c).2.IsFin ∧ |(V c).2.val| ≤ u * |(V c).1.val| ∧
      |(V c).1.val| ≤ K)
    (ht : ∀ c < nParts cx, (t c).1.IsFin ∧ (t c).2.IsFin ∧ |(t c).2.val| ≤ u * |(t c).1.val| ∧
      |(t c).1.val| ≤ tw 697) :
    (∀ c < nParts cx, (((addTerm M cx V t).1) c).1.IsFin ∧ (((addTerm M cx V t).1) c).2.IsFin ∧
      |(((addTerm M cx V t).1) c).2.val| ≤ u * |(((addTerm M cx V t).1) c).1.val| ∧
      |(((addTerm M cx V t).1) c).1.val| ≤ (K + tw 697) * (1 + 3 * u) ∧
      |(((addTerm M cx V t).1) c).1.val + (((addTerm M cx V t).1) c).2.val -
          (((V c).1.val + (V c).2.val) + ((t c).1.val + (t c).2.val))| ≤
        3 * u ^ 2 * (1 + 2 * u) * (|(V c).1.val| + |(t c).1.val|) ∧
      |(((addTerm M cx V t).1) c).1.val + (((addTerm M cx V t).1) c).2.val| ≤
        (1 + 2 * u) * (|(V c).1.val| + |(t c).1.val|)) ∧
    (addTerm M cx V t).2.IsFin ∧ 0 ≤ (addTerm M cx V t).2.val ∧
    ∑ c ∈ Finset.range (nParts cx), (|(V c).1.val| + |(t c).1.val|) ≤ (addTerm M cx V t).2.val := by
  have hu := u_le
  have hu0 := u_pos
  have h719 : tw 719 ≤ tw 800 := tw_le (by norm_num)
  have h697 : tw 697 ≤ tw 800 := tw_le (by norm_num)
  constructor
  · intro c hc
    obtain ⟨v1, v2, vu, vb⟩ := hV c hc
    obtain ⟨t1, t2, tu, tb⟩ := ht c hc
    have h := extend_mod M v1 v2 t1 t2 vu tu (by linarith) (by linarith)
    have e : (addTerm M cx V t).1 c = extendAdd M (V c).1 (V c).2 (t c).1 (t c).2 := rfl
    rw [e]
    obtain ⟨f1, f2, herr, hn⟩ := h
    set o := extendAdd M (V c).1 (V c).2 (t c).1 (t c).2 with ho
    set a := |(V c).1.val| with ha
    set b := |(t c).1.val| with hb
    have a0 : 0 ≤ a := abs_nonneg _
    have b0 : 0 ≤ b := abs_nonneg _
    have hsum : |(V c).1.val + (V c).2.val + (t c).1.val + (t c).2.val| ≤ (1 + u) * (a + b) := by
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl)
        (le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_))
      rw [← ha, ← hb]
      linarith
    have hκ : 3 * u ^ 2 * (1 + 2 * u) ≤ u / 2 := by nlinarith
    have hκ0 : 0 ≤ 3 * u ^ 2 * (1 + 2 * u) := by positivity
    have hκab : 3 * u ^ 2 * (1 + 2 * u) * (a + b) ≤ (u / 2) * (a + b) :=
      mul_le_mul_of_nonneg_right hκ (by positivity)
    have hval : |o.1.val + o.2.val| ≤ (1 + (3 / 2) * u) * (a + b) := by
      have h1 := abs_add_le (o.1.val + o.2.val - ((V c).1.val + (V c).2.val + (t c).1.val + (t c).2.val))
        ((V c).1.val + (V c).2.val + (t c).1.val + (t c).2.val)
      rw [sub_add_cancel] at h1
      nlinarith
    have h1 : |o.1.val| * (1 - u) ≤ |o.1.val + o.2.val| := by
      have h2 := abs_add_le (o.1.val + o.2.val) (-o.2.val)
      rw [add_neg_cancel_right, abs_neg] at h2
      nlinarith
    refine ⟨f1, f2, hn, ?_, ?_, ?_⟩
    · have h3 : |o.1.val| * (1 - u) ≤ (1 + (3 / 2) * u) * (a + b) := le_trans h1 hval
      have h4 : (1 + (3 / 2) * u) ≤ (1 + 3 * u) * (1 - u) := by nlinarith
      have h5 : |o.1.val| * (1 - u) ≤ ((a + b) * (1 + 3 * u)) * (1 - u) := by
        refine le_trans h3 ?_
        have : (1 + (3 / 2) * u) * (a + b) ≤ ((1 + 3 * u) * (1 - u)) * (a + b) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        linarith
      have h6 := le_of_mul_le_mul_right h5 (by linarith)
      exact le_trans h6 (mul_le_mul_of_nonneg_right (add_le_add vb tb) (by positivity))
    · have e2 : o.1.val + o.2.val - (((V c).1.val + (V c).2.val) + ((t c).1.val + (t c).2.val)) =
          o.1.val + o.2.val - ((V c).1.val + (V c).2.val + (t c).1.val + (t c).2.val) := by ring
      rw [e2]; exact herr
    · refine le_trans hval (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  ·
    have hw : ∀ c < nParts cx, (M.add_ru (V c).1.abs (t c).1.abs).IsFin ∧
        |(V c).1.val| + |(t c).1.val| ≤ (M.add_ru (V c).1.abs (t c).1.abs).val ∧
        (M.add_ru (V c).1.abs (t c).1.abs).val ≤ tw 721 := by
      intro c hc
      obtain ⟨v1, v2, vu, vb⟩ := hV c hc
      obtain ⟨t1, t2, tu, tb⟩ := ht c hc
      have a1 : (V c).1.abs.IsFin := (LapRnd118F.abs_isFin _).mpr v1
      have a2 : (t c).1.abs.IsFin := (LapRnd118F.abs_isFin _).mpr t1
      have e1 : (V c).1.abs.val = |(V c).1.val| := by
        cases h : (V c).1 <;> simp [h, Float64Val.IsFin] at v1 <;> rfl
      have e2 : (t c).1.abs.val = |(t c).1.val| := by
        cases h : (t c).1 <;> simp [h, Float64Val.IsFin] at t1 <;> rfl
      have hs : (V c).1.abs.val + (t c).1.abs.val ≤ tw 721 := by
        have h1 := LapRnd118A.tw_double 719
        have h2 : tw (719 + 1) ≤ tw 721 := tw_le (by norm_num)
        have h3 : tw 697 ≤ tw 719 := tw_le (by norm_num)
        rw [e1, e2]; linarith
      have h := add_ru_mod M a1 a2 (by rw [e1]; exact abs_nonneg _) (by rw [e2]; exact abs_nonneg _)
        (k := 721) (by norm_num) (by norm_num) hs
      rw [e1, e2] at h
      exact h
    have hz : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, rfl⟩
    have step1 : ∀ (s w : Float64Val), s.IsFin → w.IsFin → 0 ≤ s.val → 0 ≤ w.val →
        s.val ≤ tw 721 → w.val ≤ tw 721 →
        (M.add_ru s w).IsFin ∧ s.val + w.val ≤ (M.add_ru s w).val ∧ (M.add_ru s w).val ≤ tw 722 := by
      intro s w s1 w1 s0 w0 sb wb
      have h := LapRnd118A.tw_double 721
      rw [show (721 : ℤ) + 1 = 722 by norm_num] at h
      exact add_ru_mod M s1 w1 s0 w0 (k := 722) (by norm_num) (by norm_num) (by linarith)
    have e : (addTerm M cx V t).2 = (List.range (nParts cx)).foldl
        (fun s c => M.add_ru s (M.add_ru (V c).1.abs (t c).1.abs)) float64Zero := rfl
    rw [e]
    have h721 := tw_nn 721
    cases cx with
    | false =>
      have hw0 := hw 0 (by simp [nParts])
      have r : (List.range (nParts false)) = [0] := by simp [nParts, List.range_succ]
      rw [r, Finset.sum_congr rfl (fun _ _ => rfl)]
      simp only [List.foldl_cons, List.foldl_nil, nParts, Bool.false_eq_true, if_false,
        Finset.sum_range_one]
      have h0 : 0 ≤ (M.add_ru (V 0).1.abs (t 0).1.abs).val :=
        le_trans (by positivity) hw0.2.1
      obtain ⟨p, q, _⟩ := step1 float64Zero _ hz.1 hw0.1 (by rw [hz.2]) h0 (by rw [hz.2]; exact h721)
        hw0.2.2
      rw [hz.2, zero_add] at q
      exact ⟨p, le_trans h0 q, le_trans hw0.2.1 q⟩
    | true =>
      have hw0 := hw 0 (by simp [nParts])
      have hw1 := hw 1 (by simp [nParts])
      have r : (List.range (nParts true)) = [0, 1] := by simp [nParts, List.range_succ]
      have r2 : nParts true = 2 := rfl
      rw [r, r2]
      simp only [List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add]
      have h0 : 0 ≤ (M.add_ru (V 0).1.abs (t 0).1.abs).val :=
        le_trans (by positivity) hw0.2.1
      have h1 : 0 ≤ (M.add_ru (V 1).1.abs (t 1).1.abs).val :=
        le_trans (by positivity) hw1.2.1
      obtain ⟨p, q, _⟩ := step1 float64Zero _ hz.1 hw0.1 (by rw [hz.2]) h0 (by rw [hz.2]; exact h721)
        hw0.2.2
      rw [hz.2, zero_add] at q
      have hs : (M.add_ru float64Zero (M.add_ru (V 0).1.abs (t 0).1.abs)).val ≤ tw 721 := by
        have h := add_ru_mod M hz.1 hw0.1 (by rw [hz.2]) h0 (k := 721) (by norm_num) (by norm_num)
          (by rw [hz.2, zero_add]; exact hw0.2.2)
        exact h.2.2
      obtain ⟨p', q', _⟩ := step1 _ _ p hw1.1 (le_trans h0 q) h1 hs hw1.2.2
      refine ⟨p', le_trans (add_nonneg (le_trans h0 q) h1) q', ?_⟩
      exact le_trans (add_le_add (le_trans hw0.2.1 q) hw1.2.1) q'

lemma place_inj {m : ℕ} {place : ℕ → ℕ} (h : ∀ r < m, ∀ s < r, place s < place r) {r r' : ℕ}
    (hr : r < m) (hr' : r' < m) (e : place r = place r') : r = r' := by
  rcases lt_trichotomy r r' with hl | he | hg
  · have := h r' hr' r hl; omega
  · exact he
  · have := h r hr r' hg; omega

lemma place_le {m : ℕ} {place : ℕ → ℕ} (h : ∀ r < m, ∀ s < r, place s < place r) {r s : ℕ}
    (hr : r < m) (e : place s ≤ place r) (hs : s < m) : s ≤ r := by
  by_contra hc
  have := h s hs r (by omega); omega

lemma eq_singleton_of {α : Type*} {l : List α} {a : α} (hn : l.Nodup) (h : ∀ x, x ∈ l ↔ x = a) :
    l = [a] := by
  have ha : a ∈ l := (h a).mpr rfl
  match l, hn, h, ha with
  | [b], _, h, _ => rw [(h b).mp (by simp)]
  | b :: c :: l', hn, h, _ =>
    have hb := (h b).mp (by simp)
    have hc := (h c).mp (by simp)
    rw [List.nodup_cons] at hn
    exact absurd (by rw [hb, ← hc]; simp) hn.1

lemma pairs_nodup (m : ℕ) :
    ((List.range m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.Nodup.append ih (List.nodup_range.map fun a b h => by simpa using h) ?_
    intro x hx hy
    rw [List.mem_flatMap] at hx
    obtain ⟨r, hr, hx⟩ := hx
    rw [List.mem_map] at hx hy
    obtain ⟨s, -, rfl⟩ := hx
    obtain ⟨s', -, h⟩ := hy
    simp only [Prod.mk.injEq] at h
    rw [List.mem_range] at hr
    omega

lemma mem_pairs (m : ℕ) (x : ℕ × ℕ) :
    x ∈ ((List.range m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)) ↔
      x.1 < m ∧ x.2 ≤ x.1 := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hx⟩
    rw [List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [List.mem_range] at hr hs
    exact ⟨hr, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x.1, List.mem_range.mpr h1, List.mem_map.mpr ⟨x.2, List.mem_range.mpr (by omega), rfl⟩⟩

noncomputable def xForm (cx : Bool) (e : ℕ → ℤ) (i j : ℕ) (S : StoredForm) : ℂ :=
  ∑ r ∈ Finset.range S.m, ∑ s ∈ Finset.range S.m,
    if S.place r = i ∧ S.place s = j then
      (FrontPart.form S).herm cx r s *
        (((2 : ℝ) ^ (S.expo r - e i) * (2 : ℝ) ^ (S.expo s - e j) : ℝ) : ℂ) else 0

lemma assembled_exact_forms (cx : Bool) (forms : List StoredForm) (e : ℕ → ℤ) (i j : ℕ) :
    assembledExact cx (forms.map FrontPart.form) e i j = (forms.map (xForm cx e i j)).sum := by
  unfold assembledExact
  rw [List.map_map]
  rfl

lemma terms_cases (M : ArithModel) (cx : Bool) (S : StoredForm) (e : ℕ → ℤ) (i j : ℕ) (hji : j ≤ i)
    (hinc : ∀ r < S.m, ∀ s < r, S.place s < S.place r) :
    (∃ r s, s ≤ r ∧ r < S.m ∧ S.place r = i ∧ S.place s = j ∧
      (FrontPart.form S).terms M e i j = [fun c => S.pair M e r s c] ∧
      xForm cx e i j S =
        ⟨(S.N r s 0 : ℝ) * (2 : ℝ) ^ (S.exponent e r s),
          if cx then (S.N r s 1 : ℝ) * (2 : ℝ) ^ (S.exponent e r s) else 0⟩) ∨
    ((FrontPart.form S).terms M e i j = [] ∧ xForm cx e i j S = 0) := by
  set L := ((List.range S.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)) with hL
  have hterms : (FrontPart.form S).terms M e i j =
      (L.filter fun rs => S.place rs.1 = i ∧ S.place rs.2 = j).map
        fun rs c => S.pair M e rs.1 rs.2 c := rfl
  by_cases h : ∃ r s, s ≤ r ∧ r < S.m ∧ S.place r = i ∧ S.place s = j
  · obtain ⟨r, s, hsr, hr, hpr, hps⟩ := h
    have hs : s < S.m := lt_of_le_of_lt hsr hr
    left
    have huniq : ∀ r' < S.m, ∀ s' < S.m, S.place r' = i → S.place s' = j → r' = r ∧ s' = s :=
      fun r' hr' s' hs' a b => ⟨place_inj hinc hr' hr (by rw [a, hpr]),
        place_inj hinc hs' hs (by rw [b, hps])⟩
    refine ⟨r, s, hsr, hr, hpr, hps, ?_, ?_⟩
    · have hf : (L.filter fun rs => S.place rs.1 = i ∧ S.place rs.2 = j) = [(r, s)] := by
        refine eq_singleton_of ((pairs_nodup S.m).filter _) (fun x => ?_)
        rw [List.mem_filter, hL, mem_pairs, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          obtain ⟨a, b⟩ := huniq x.1 h1 x.2 (lt_of_le_of_lt h2 h1) h3 h4
          exact Prod.ext a b
        · rintro rfl
          exact ⟨⟨hr, hsr⟩, hpr, hps⟩
      rw [hterms, hf]; rfl
    · unfold xForm
      rw [Finset.sum_eq_single r, Finset.sum_eq_single s,
        if_pos (show S.place r = i ∧ S.place s = j from ⟨hpr, hps⟩)]
      · have hE : (2 : ℝ) ^ (S.expo r - e i) * (2 : ℝ) ^ (S.expo s - e j) =
            (2 : ℝ) ^ (S.exponent e r s) * 2 ^ 92 := by
          have e92 : (2 : ℝ) ^ 92 = (2 : ℝ) ^ (92 : ℤ) := by norm_num
          rw [e92, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          congr 1
          unfold StoredForm.exponent
          rw [hpr, hps]; ring
        have hh : (FrontPart.form S).herm cx r s = (FrontPart.form S).value cx r s := by
          unfold FrontPart.herm; rw [if_pos hsr]
        rw [hh, hE]
        simp only [FrontPart.value]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          field_simp
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
          split_ifs
          · field_simp
          · simp
      · intro s' hs' hne
        rw [if_neg]
        intro hc
        exact hne (huniq r hr s' (Finset.mem_range.mp hs') hc.1 hc.2).2
      · intro hn; exact absurd (Finset.mem_range.mpr hs) hn
      · intro r' hr' hne
        refine Finset.sum_eq_zero fun s' hs' => ?_
        rw [if_neg]
        intro hc
        exact hne (huniq r' (Finset.mem_range.mp hr') s' (Finset.mem_range.mp hs') hc.1 hc.2).1
      · intro hn; exact absurd (Finset.mem_range.mpr hr) hn
  · right
    have hno : ∀ r < S.m, ∀ s < S.m, ¬(S.place r = i ∧ S.place s = j) := by
      intro r hr s hs hc
      exact h ⟨r, s, place_le hinc hr (by rw [hc.1, hc.2]; exact hji) hs, hr, hc.1, hc.2⟩
    constructor
    · rw [hterms, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro x hx hc
      rw [hL, mem_pairs] at hx
      rw [decide_eq_true_eq] at hc
      exact hno x.1 hx.1 x.2 (lt_of_le_of_lt hx.2 hx.1) hc
    · unfold xForm
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
      rw [if_neg (hno r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs))]

def Inv (cx : Bool) (i j m : ℕ) (st : PairEntry × List Float64Val) (X : ℂ) : Prop :=
  (∀ v ∈ st.2, v.IsFin ∧ 0 ≤ v.val) ∧
  (∀ c < nParts cx, (st.1 c).1.IsFin ∧ (st.1 c).2.IsFin ∧
    |(st.1 c).2.val| ≤ u * |(st.1 c).1.val| ∧ |(st.1 c).1.val| ≤ (m : ℝ) * tw 698) ∧
  (i = j → cx = true → (st.1 1).1.val = 0 ∧ (st.1 1).2.val = 0) ∧
  (cx = false → X.im = 0) ∧ (i = j → X.im = 0) ∧
  (∀ A : ℝ, 0 ≤ A → (∀ v ∈ st.2, v.val ≤ A) →
    ‖entryValue cx st.1 - X‖ ≤ (m : ℝ) * (3 * u ^ 2 * (1 + 2 * u) * A) ∧
    ∑ c ∈ Finset.range (nParts cx), |(st.1 c).1.val + (st.1 c).2.val| ≤ (1 + 2 * u) * A)

lemma inv_zero (cx : Bool) (i j : ℕ) : Inv cx i j 0 (zeroEntry, []) 0 := by
  have z : float64Zero.val = 0 := rfl
  refine ⟨fun v hv => by simp at hv, fun c _ => ⟨trivial, trivial, ?_, ?_⟩, fun _ _ => ⟨z, z⟩,
    fun _ => rfl, fun _ => rfl, fun A hA _ => ⟨?_, ?_⟩⟩
  · simp [zeroEntry, z]
  · simp [zeroEntry, z]
  · have e : entryValue cx zeroEntry = 0 := by
      apply Complex.ext
      · simp [entryValue, zeroEntry, z]
      · simp [entryValue, zeroEntry, z]
    rw [e]; simp
  · have h0 : ∑ c ∈ Finset.range (nParts cx),
        |(zeroEntry c).1.val + (zeroEntry c).2.val| = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [zeroEntry, z]
    rw [h0]
    have := u_pos
    positivity

lemma sum_parts (cx : Bool) (f : ℕ → ℝ) :
    ∑ c ∈ Finset.range (nParts cx), f c = f 0 + (if cx then f 1 else 0) := by
  cases cx <;> simp [nParts, Finset.sum_range_succ]

lemma norm_le_parts (cx : Bool) (V : PairEntry) (X : ℂ) (hX : cx = false → X.im = 0) :
    ‖entryValue cx V - X‖ ≤ ∑ c ∈ Finset.range (nParts cx),
      |(V c).1.val + (V c).2.val - (if c = 0 then X.re else X.im)| := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  rw [sum_parts]
  cases cx with
  | false => simp [entryValue, hX rfl]
  | true => simp [entryValue]

lemma inv_step (M : ArithModel) (cx : Bool) (S : StoredForm) (e : ℕ → ℤ) (i j m : ℕ) (hji : j ≤ i)
    (hm : m < 2 ^ 20) (hinc : ∀ r < S.m, ∀ s < r, S.place s < S.place r)
    (hN : ∀ r < S.m, ∀ s ≤ r, ∀ c < nParts cx, |S.N r s c| ≤ (2 : ℤ) ^ 95)
    (hd : ∀ r < S.m, S.N r r 1 = 0)
    (hE : ∀ r s, s ≤ r → r < S.m → S.place r = i → S.place s = j →
      (∃ c < nParts cx, S.N r s c ≠ 0) → -700 ≤ S.exponent e r s ∧ S.exponent e r s ≤ 600)
    (st : PairEntry × List Float64Val) (X : ℂ) (h : Inv cx i j m st X) :
    Inv cx i j (m + 1)
      (((FrontPart.form S).terms M e i j).foldl
        (fun st t => ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) st)
      (X + xForm cx e i j S) := by
  have hu := u_le
  have hu0 := u_pos
  obtain ⟨hv, hw, hd0, hx1, hx2, hA⟩ := h
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rcases terms_cases M cx S e i j hji hinc with ⟨r, s, hsr, hr, hpr, hps, ht, hx⟩ | ⟨ht, hx⟩
  swap
  · rw [ht, hx, add_zero, List.foldl_nil]
    refine ⟨hv, fun c hc => ?_, hd0, hx1, hx2, fun A a0 ha => ?_⟩
    · obtain ⟨a, b, cc, d⟩ := hw c hc
      refine ⟨a, b, cc, le_trans d (mul_le_mul_of_nonneg_right ?_ (tw_nn _))⟩
      rw [hm1]; linarith
    · obtain ⟨p, q⟩ := hA A a0 ha
      refine ⟨le_trans p (mul_le_mul_of_nonneg_right ?_ (by positivity)), q⟩
      rw [hm1]; linarith
  rw [ht, hx]
  simp only [List.foldl_cons, List.foldl_nil]
  set t : PairEntry := fun c => S.pair M e r s c with htdef
  have htc : ∀ c < nParts cx, (t c).1.IsFin ∧ (t c).2.IsFin ∧ |(t c).2.val| ≤ u * |(t c).1.val| ∧
      |(t c).1.val| ≤ tw 697 := by
    intro c hc
    obtain ⟨a, b, cc, d, -, -⟩ := pair_spec M S e r s c (hN r hr s hsr c hc)
    exact ⟨a, b, d, le_trans cc (tw_le (by norm_num))⟩
  have htval : ∀ c < nParts cx, (t c).1.val + (t c).2.val =
      (S.N r s c : ℝ) * (2 : ℝ) ^ (S.exponent e r s) := by
    intro c hc
    obtain ⟨-, -, -, -, -, f⟩ := pair_spec M S e r s c (hN r hr s hsr c hc)
    exact f fun h0 => hE r s hsr hr hpr hps ⟨c, hc, h0⟩
  have hK : (m : ℝ) * tw 698 ≤ tw 719 := by
    have h1 : (m : ℝ) ≤ tw 20 := by
      have h2 : (m : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast hm.le
      refine le_trans h2 (le_of_eq ?_)
      unfold tw; norm_num
    refine le_trans (mul_le_mul_of_nonneg_right h1 (tw_nn _)) ?_
    rw [← tw_add]; exact tw_le (by norm_num)
  have hstep := step_entry M cx st.1 t hK hw htc
  obtain ⟨s1, n1, n2, n3⟩ := hstep
  have hij : i = j → r = s := fun hh =>
    place_inj hinc hr (lt_of_le_of_lt hsr hr) (by rw [hpr, hps, hh])
  have hX' : cx = false → (X + (⟨(S.N r s 0 : ℝ) * (2 : ℝ) ^ (S.exponent e r s),
      if cx then (S.N r s 1 : ℝ) * (2 : ℝ) ^ (S.exponent e r s) else 0⟩ : ℂ)).im = 0 := by
    intro hc
    simp [hc, hx1 hc]
  refine ⟨?_, fun c hc => ?_, fun hh hc => ?_, hX', fun hh => ?_, fun A a0 ha => ?_⟩
  · intro v hv'
    simp only [List.mem_append, List.mem_singleton] at hv'
    rcases hv' with hv' | rfl
    · exact hv v hv'
    · exact ⟨n1, n2⟩
  · obtain ⟨a, b, cc, d, -, -⟩ := s1 c hc
    refine ⟨a, b, cc, le_trans d ?_⟩
    have h1 : tw 697 * 2 = tw 698 := by
      have h := LapRnd118A.tw_double 697
      rw [show (697 : ℤ) + 1 = 698 by norm_num] at h
      linarith
    have h2 : (1 + 3 * u) ≤ 1 + 1 / 2 ^ 30 := by unfold u; norm_num
    rw [hm1]
    have h3 : ((m : ℝ) * tw 698 + tw 697) * (1 + 3 * u) ≤
        ((m : ℝ) * tw 698 + tw 697) * (1 + 1 / 2 ^ 30) :=
      mul_le_mul_of_nonneg_left h2 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (tw_nn _)) (tw_nn _))
    refine le_trans h3 ?_
    have hm' : (m : ℝ) ≤ 1048576 := by
      have h2 : (m : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast hm.le
      exact le_trans h2 (le_of_eq (by norm_num))
    have h4 : ((m : ℝ) * tw 698 + tw 697) * (1 + 1 / 2 ^ 30) =
        tw 697 * ((2 * (m : ℝ) + 1) * (1 + 1 / 2 ^ 30)) := by rw [← h1]; ring
    have h5 : ((m : ℝ) + 1) * tw 698 = tw 697 * (2 * (m : ℝ) + 2) := by rw [← h1]; ring
    rw [h4, h5]
    refine mul_le_mul_of_nonneg_left ?_ (tw_nn _)
    have h6 : (2 * (m : ℝ) + 1) * (1 / 2 ^ 30) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  · have h1 : (1 : ℕ) < nParts cx := by simp [nParts, hc]
    have hrs := hij hh
    subst hrs
    have hz : S.N r r 1 = 0 := hd r hr
    obtain ⟨-, -, -, -, f, -⟩ := pair_spec M S e r r 1 (hN r hr r le_rfl 1 h1)
    obtain ⟨z1, z2⟩ := f hz
    change (t 1).1.val = 0 at z1
    change (t 1).2.val = 0 at z2
    obtain ⟨o1, o2⟩ := hd0 hh hc
    obtain ⟨a, b, cc, d, err, -⟩ := s1 1 h1
    rw [o1, o2, z1, z2] at err
    simp only [add_zero, sub_zero, abs_zero] at err
    rw [mul_zero] at err
    have h0 := abs_nonpos_iff.mp err
    set o := (addTerm M cx st.1 t).1 1 with ho
    have h2 : |o.1.val| = |o.2.val| := by
      have : o.1.val = -o.2.val := by linarith
      rw [this, abs_neg]
    have h3 : u * |o.1.val| ≤ (1 / 1000000) * |o.1.val| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    have h4 : |o.1.val| = 0 := by
      have := abs_nonneg o.1.val
      linarith
    have h5 := abs_eq_zero.mp h4
    exact ⟨h5, by linarith⟩
  · have hrs := hij hh
    subst hrs
    simp [hx2 hh, hd r hr]
  · have hmem : (addTerm M cx st.1 t).2 ∈ st.2 ++ [(addTerm M cx st.1 t).2] := by simp
    have hnA : (addTerm M cx st.1 t).2.val ≤ A := ha _ hmem
    obtain ⟨p, q⟩ := hA A a0 (fun v hv' => ha v (List.mem_append_left _ hv'))
    have hsumA : ∑ c ∈ Finset.range (nParts cx), (|(st.1 c).1.val| + |(t c).1.val|) ≤ A :=
      le_trans n3 hnA
    refine ⟨?_, ?_⟩
    · set z : ℂ := ⟨(S.N r s 0 : ℝ) * (2 : ℝ) ^ (S.exponent e r s),
        if cx then (S.N r s 1 : ℝ) * (2 : ℝ) ^ (S.exponent e r s) else 0⟩ with hz
      have hd1 : ‖entryValue cx (addTerm M cx st.1 t).1 - entryValue cx st.1 - z‖ ≤
          3 * u ^ 2 * (1 + 2 * u) * A := by
        have key : ‖entryValue cx (addTerm M cx st.1 t).1 - entryValue cx st.1 - z‖ ≤
            ∑ c ∈ Finset.range (nParts cx),
              |(((addTerm M cx st.1 t).1) c).1.val + (((addTerm M cx st.1 t).1) c).2.val -
                (((st.1 c).1.val + (st.1 c).2.val) + ((t c).1.val + (t c).2.val))| := by
          refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
          rw [sum_parts]
          have v0 := htval 0 (by cases cx <;> simp [nParts])
          cases cx with
          | false =>
            simp [entryValue, hz, v0, sub_sub]
          | true =>
            have v1 := htval 1 (by simp [nParts])
            simp [entryValue, hz, v0, v1, sub_sub]
        refine le_trans key ?_
        refine le_trans (Finset.sum_le_sum fun c hc => (s1 c (Finset.mem_range.mp hc)).2.2.2.2.1) ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsumA (by positivity)
      have e3 : entryValue cx (addTerm M cx st.1 t).1 - (X + z) =
          (entryValue cx st.1 - X) + (entryValue cx (addTerm M cx st.1 t).1 - entryValue cx st.1 - z) := by
        ring
      rw [e3, hm1]
      refine le_trans (norm_add_le _ _) ?_
      have := add_le_add p hd1
      linarith
    · refine le_trans (Finset.sum_le_sum fun c hc => (s1 c (Finset.mem_range.mp hc)).2.2.2.2.2) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsumA (by linarith)

lemma entry_spec (M : ArithModel) (cx : Bool) (forms : List StoredForm) (e : ℕ → ℤ) (n i j : ℕ)
    (hP : PartsOK cx n (forms.map FrontPart.form)) (hlen : forms.length ≤ 2 ^ 20) (hji : j ≤ i)
    (hE : ∀ S ∈ forms, ∀ r s, s ≤ r → r < S.m → S.place r = i → S.place s = j →
      (∃ c < nParts cx, S.N r s c ≠ 0) → -700 ≤ S.exponent e r s ∧ S.exponent e r s ≤ 600) :
    Inv cx i j forms.length (assembleEntry M cx (forms.map FrontPart.form) e i j)
      (assembledExact cx (forms.map FrontPart.form) e i j) := by
  have hP' : ∀ S ∈ forms, (∀ r < S.m, ∀ s < r, S.place s < S.place r) ∧
      (∀ r < S.m, ∀ s ≤ r, ∀ c < nParts cx, |S.N r s c| ≤ (2 : ℤ) ^ 95) ∧
      (∀ r < S.m, S.N r r 1 = 0) := by
    intro S hS
    have h := hP (FrontPart.form S) (List.mem_map_of_mem hS)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have gen : ∀ l : List StoredForm, (∀ S ∈ l, S ∈ forms) → ∀ (m : ℕ) st X, Inv cx i j m st X →
      m + l.length ≤ 2 ^ 20 →
      Inv cx i j (m + l.length)
        (l.foldl (fun st S => ((FrontPart.form S).terms M e i j).foldl
          (fun st t => ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) st) st)
        (X + (l.map (xForm cx e i j)).sum) := by
    intro l
    induction l with
    | nil => intro _ m st X h _; simpa using h
    | cons S l ih =>
      intro hsub m st X h hb
      rw [List.length_cons] at hb
      have hS := hsub S (by simp)
      obtain ⟨a, b, c⟩ := hP' S hS
      have h1 := inv_step M cx S e i j m hji (by omega) a b c
        (fun r s x y z w v => hE S hS r s x y z w v) st X h
      have h2 := ih (fun T hT => hsub T (List.mem_cons_of_mem _ hT)) (m + 1) _ _ h1 (by omega)
      have e1 : m + (S :: l).length = m + 1 + l.length := by rw [List.length_cons]; omega
      have e2 : X + ((S :: l).map (xForm cx e i j)).sum =
          X + xForm cx e i j S + (l.map (xForm cx e i j)).sum := by
        rw [List.map_cons, List.sum_cons, add_assoc]
      rw [e1, e2, List.foldl_cons]
      exact h2
  have h := gen forms (fun _ h => h) 0 _ _ (inv_zero cx i j) (by omega)
  rw [zero_add, zero_add] at h
  have e1 : assembleEntry M cx (forms.map FrontPart.form) e i j =
      forms.foldl (fun st S => ((FrontPart.form S).terms M e i j).foldl
        (fun st t => ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) st)
        (zeroEntry, []) := by
    unfold assembleEntry
    rw [List.flatMap_map, List.foldl_flatMap]
  rw [e1, assembled_exact_forms]
  exact h

lemma raise_fold (l : List Float64Val) (hl : ∀ v ∈ l, v.IsFin ∧ 0 ≤ v.val) :
    ∀ old : Float64Val, old.IsFin → 0 ≤ old.val →
      (l.foldl raiseMax old).IsFin ∧ old.val ≤ (l.foldl raiseMax old).val ∧
        ∀ v ∈ l, v.val ≤ (l.foldl raiseMax old).val := by
  induction l with
  | nil => intro old h1 h2; exact ⟨h1, le_rfl, fun v hv => by simp at hv⟩
  | cons a l ih =>
    intro old h1 h2
    have ha := hl a (by simp)
    have hr : (raiseMax old a).IsFin ∧ old.val ≤ (raiseMax old a).val ∧ a.val ≤ (raiseMax old a).val := by
      obtain ⟨x, hx, rfl⟩ : ∃ v hv, old = .finite v hv := by
        cases old with
        | finite v hv => exact ⟨v, hv, rfl⟩
        | posInf => exact h1.elim
        | negInf => exact h1.elim
        | nan => exact h1.elim
      obtain ⟨y, hy, rfl⟩ : ∃ v hv, a = .finite v hv := by
        cases a with
        | finite v hv => exact ⟨v, hv, rfl⟩
        | posInf => exact ha.1.elim
        | negInf => exact ha.1.elim
        | nan => exact ha.1.elim
      unfold raiseMax
      split_ifs with h
      · change x < y at h
        exact ⟨trivial, h.le, le_rfl⟩
      · change ¬ x < y at h
        exact ⟨trivial, le_rfl, not_lt.mp h⟩
    obtain ⟨p, q, s⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (raiseMax old a) hr.1
      (le_trans h2 hr.2.1)
    refine ⟨p, le_trans hr.2.1 q, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_trans hr.2.2 q
    · exact s v hv

lemma amax_spec (M : ArithModel) (cx : Bool) (parts : List FrontPart) (e : ℕ → ℤ) (c0 c1 i : ℕ)
    (hv : ∀ j, j ≤ i → c0 ≤ j → j < c1 → ∀ v ∈ (assembleEntry M cx parts e i j).2,
      v.IsFin ∧ 0 ≤ v.val)
    (old : Float64Val) (ho : old.IsFin) (ho0 : 0 ≤ old.val) :
    (assembleMax M cx parts e c0 c1 i old).IsFin ∧ old.val ≤ (assembleMax M cx parts e c0 c1 i old).val ∧
      ∀ j, j ≤ i → c0 ≤ j → j < c1 → ∀ v ∈ (assembleEntry M cx parts e i j).2,
        v.val ≤ (assembleMax M cx parts e c0 c1 i old).val := by
  unfold assembleMax
  set L := (((List.range (i + 1)).filter fun j => c0 ≤ j ∧ j < c1).flatMap
    fun j => (assembleEntry M cx parts e i j).2) with hL
  have hl : ∀ v ∈ L, v.IsFin ∧ 0 ≤ v.val := by
    intro v h
    rw [hL, List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [List.mem_filter, List.mem_range] at hj
    have h01 : c0 ≤ j ∧ j < c1 := by simpa using hj.2
    exact hv j (by omega) h01.1 h01.2 v h
  obtain ⟨p, q, s⟩ := raise_fold L hl old ho ho0
  refine ⟨p, q, fun j hj h0 h1 v h => s v ?_⟩
  rw [hL, List.mem_flatMap]
  exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [h0, h1]⟩, h⟩

end NSOrbit.LapRnd123Ent
