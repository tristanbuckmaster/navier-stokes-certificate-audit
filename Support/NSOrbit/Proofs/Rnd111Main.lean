import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd101Main

open scoped BigOperators Classical
open NSOrbit NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd101Main

namespace NSOrbit.Rnd111Main

private lemma mul_ru_nn (M : ArithModel) {a b : Float64Val}
    (ha : NonnegD a) (hb : NonnegD b) : NonnegD (M.mul_ru a b) := by
  rw [M.mul_ru_eq]
  cases a <;> cases b <;> simp [NonnegD, ieeeMul] at ha hb ⊢
  · exact (roundRUVal_nonneg_ge M (mul_nonneg ha hb)).1
  · rcases lt_or_eq_of_le ha with h | h
    · simp [h, ne_of_gt h]
    · simp [← h]
  · rcases lt_or_eq_of_le hb with h | h
    · simp [h, ne_of_gt h]
    · simp [← h]

private lemma mul_ru_fin' (M : ArithModel) {a b : Float64Val}
    (ha : NonnegD a) (hb : NonnegD b) (hfin : (M.mul_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ a.val * b.val ≤ (M.mul_ru a b).val := by
  rw [M.mul_ru_eq] at hfin ⊢
  cases ea : a <;> cases eb : b <;>
    simp [ea, eb, NonnegD, ieeeMul, Float64Val.IsFin] at ha hb hfin ⊢
  · have hge := (roundRUVal_nonneg_ge M (mul_nonneg ha hb)).2
    cases er : roundRUVal M.ru M.ru_mem (_ * _) with
    | finite v hv => exact hge v hv er
    | posInf => simp [er] at hfin
    | negInf => simp [er] at hfin
    | nan => simp [er] at hfin
  · split_ifs at hfin <;> simp at hfin
  · split_ifs at hfin <;> simp at hfin

private lemma fma_ru_nn (M : ArithModel) {a b c : Float64Val}
    (ha : NonnegD a) (hb : NonnegD b) (hc : NonnegD c) : NonnegD (M.fma_ru a b c) := by
  rw [M.fma_ru_eq]
  cases a <;> cases b <;> cases c <;> simp [NonnegD, ieeeFma, ieeeAdd, ieeeMul] at ha hb hc ⊢
  · exact (roundRUVal_nonneg_ge M (add_nonneg (mul_nonneg ha hb) hc)).1
  · rcases lt_or_eq_of_le ha with h | h
    · simp [h, ne_of_gt h]
    · simp [← h]
  · rcases lt_or_eq_of_le ha with h | h
    · simp [h, ne_of_gt h]
    · simp [← h]
  · rcases lt_or_eq_of_le hb with h | h
    · simp [h, ne_of_gt h]
    · simp [← h]
  · rcases lt_or_eq_of_le hb with h | h
    · simp [h, ne_of_gt h]
    · simp [← h]

private lemma fma_ru_fin' (M : ArithModel) {a b c : Float64Val}
    (ha : NonnegD a) (hb : NonnegD b) (hc : NonnegD c) (hfin : (M.fma_ru a b c).IsFin) :
    a.IsFin ∧ b.IsFin ∧ c.IsFin ∧ a.val * b.val + c.val ≤ (M.fma_ru a b c).val := by
  rw [M.fma_ru_eq] at hfin ⊢
  cases ea : a <;> cases eb : b <;> cases ec : c <;>
    simp [ea, eb, ec, NonnegD, ieeeFma, ieeeAdd, ieeeMul, Float64Val.IsFin] at ha hb hc hfin ⊢
  · have hge := (roundRUVal_nonneg_ge M (add_nonneg (mul_nonneg ha hb) hc)).2
    cases er : roundRUVal M.ru M.ru_mem (_ * _ + _) with
    | finite v hv => exact hge v hv er
    | posInf => simp [er] at hfin
    | negInf => simp [er] at hfin
    | nan => simp [er] at hfin
  · split_ifs at hfin <;> simp at hfin
  · split_ifs at hfin <;> simp at hfin
  · split_ifs at hfin <;> simp at hfin
  · split_ifs at hfin <;> simp at hfin

private lemma foldl_add_ru_nn (M : ArithModel) {α : Type*} (l : List α)
    (f : α → Float64Val) (hf : ∀ x ∈ l, NonnegD (f x)) (init : Float64Val) (hinit : NonnegD init) :
    NonnegD (l.foldl (fun s x => M.add_ru s (f x)) init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _
      (add_ru_nonneg M hinit (hf a (by simp)))

private lemma foldl_add_ru_fin (M : ArithModel) {α : Type*} (l : List α)
    (f : α → Float64Val) (hf : ∀ x ∈ l, NonnegD (f x)) (init : Float64Val) (hinit : NonnegD init)
    (hfin : (l.foldl (fun s x => M.add_ru s (f x)) init).IsFin) :
    init.IsFin ∧ (∀ x ∈ l, (f x).IsFin) ∧
    init.val + (l.map (fun x => (f x).val)).sum ≤
      (l.foldl (fun s x => M.add_ru s (f x)) init).val := by
  induction l generalizing init with
  | nil => simpa using hfin
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hfin ⊢
    have ha_nn : NonnegD (f a) := hf a (by simp)
    have hnext_nn : NonnegD (M.add_ru init (f a)) := add_ru_nonneg M hinit ha_nn
    obtain ⟨hnext_fin, hrest_fin, hrest_le⟩ :=
      ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _ hnext_nn hfin
    obtain ⟨hinit_fin, ha_fin, hstep_le⟩ := add_ru_fin M hinit ha_nn hnext_fin
    refine ⟨hinit_fin, fun x hx => ?_, by linarith⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha_fin
    · exact hrest_fin x hx'

private lemma absEntry_nonneg (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (lower : Option ℤ) (ncol i j : ℕ) :
    NonnegD (absEntry M cx hi lo lower ncol i j) := by
  unfold absEntry
  by_cases hs : absStored lower ncol i j
  · rw [if_pos hs]
    cases cx <;> cases lo <;> dsimp only
    · exact nonnegD_abs _
    · exact add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
    · exact add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
    · exact add_ru_nonneg M (add_ru_nonneg M (add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)) (nonnegD_abs _)) (nonnegD_abs _)
  · rw [if_neg hs]
    exact nonnegD_zero

private lemma absEntry_fin (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (lower : Option ℤ) (ncol i j : ℕ) (hs : absStored lower ncol i j)
    (hfin : (absEntry M cx hi lo lower ncol i j).IsFin) :
    entryWordSum cx hi lo i j ≤ (absEntry M cx hi lo lower ncol i j).val := by
  unfold absEntry at hfin ⊢
  rw [if_pos hs] at hfin ⊢
  unfold entryWordSum
  have abs_val (d : Float64Val) : d.abs.val = |d.val| := by
    cases d <;> simp [Float64Val.abs, Float64Val.val]
  have h1_nn : NonnegD (if cx then M.add_ru (hi i j 0).abs (hi i j 1).abs else (hi i j 0).abs) := by
    split_ifs
    · exact add_ru_nonneg M (nonnegD_abs _) (nonnegD_abs _)
    · exact nonnegD_abs _
  have h1_le : (if cx then M.add_ru (hi i j 0).abs (hi i j 1).abs else (hi i j 0).abs).IsFin →
      |(hi i j 0).val| + (if cx then |(hi i j 1).val| else 0) ≤
      (if cx then M.add_ru (hi i j 0).abs (hi i j 1).abs else (hi i j 0).abs).val := by
    cases cx
    · intro _; simp [abs_val]
    · intro hf
      have h := add_ru_fin M (nonnegD_abs (hi i j 0)) (nonnegD_abs (hi i j 1)) (by simpa using hf)
      simpa [abs_val] using h.2.2
  cases lo with
  | none =>
    simp only [add_zero]
    exact h1_le hfin
  | some l =>
    cases cx
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfin h1_nn h1_le ⊢
      have h2 := add_ru_fin M h1_nn (nonnegD_abs (l i j 0)) hfin
      have := h1_le h2.1
      simp only [abs_val] at h2 ⊢
      linarith
    · simp only [↓reduceIte] at hfin h1_nn h1_le ⊢
      have h2_nn := add_ru_nonneg M h1_nn (nonnegD_abs (l i j 0))
      have h3 := add_ru_fin M h2_nn (nonnegD_abs (l i j 1)) hfin
      have h2 := add_ru_fin M h1_nn (nonnegD_abs (l i j 0)) h3.1
      have := h1_le h2.1
      simp only [abs_val] at h2 h3 ⊢
      linarith

private lemma weightOr1_nonneg {w : Option (ℕ → Float64Val)} {n j : ℕ} (hj : j < n)
    (hw : ∀ wf, w = some wf → ∀ k < n, (wf k).IsFin ∧ 0 ≤ (wf k).val) :
    NonnegD (weightOr1 w j) ∧ 0 ≤ (weightOr1 w j).val := by
  cases w with
  | none => simp [weightOr1, float64One, NonnegD, Float64Val.val]
  | some wf =>
    obtain ⟨hf, hnn⟩ := hw wf rfl j hj
    cases heq : wf j with
    | finite v hv =>
      simp only [Float64Val.val, heq] at hnn
      simp [weightOr1, heq, NonnegD, Float64Val.val, hnn]
    | posInf => simp [heq, Float64Val.IsFin] at hf
    | negInf => simp [heq, Float64Val.IsFin] at hf
    | nan => simp [heq, Float64Val.IsFin] at hf

private lemma sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private lemma u32_of_nat_lt {z : ℕ} (hz : z < 2 ^ 32) : Rnd2aDefs.u32 (z : ℤ) = z := by
  unfold Rnd2aDefs.u32
  have hmod : (z : ℤ) % (2 : ℤ) ^ 32 = (z : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg z) (by exact_mod_cast hz)
  rw [hmod]
  exact Int.toNat_natCast z

private lemma absSkip_false_of_le {n bx blkY : ℕ} (hn : n + 256 < 2 ^ 32)
    (_hbx : bx < ceilDiv n 256) (_hblk : blkY * 64 < n)
    (h : bx * 256 ≤ blkY * 64 + 63) :
    ¬ absSkip (some 0) bx blkY := by
  simp only [absSkip]
  have h1 : blkY * 64 + 63 < 2 ^ 32 := by omega
  have h2 : bx * 256 < 2 ^ 32 := by
    have : bx * 256 < n + 256 := by
      unfold ceilDiv at _hbx
      omega
    omega
  have hz1 : ((blkY : ℤ) * 64 + 63 + 0) = ((blkY * 64 + 63 : ℕ) : ℤ) := by push_cast; ring
  have hz2 : ((bx : ℤ) * 256) = ((bx * 256 : ℕ) : ℤ) := by push_cast; ring
  rw [hz1, hz2, u32_of_nat_lt h1, u32_of_nat_lt h2]
  omega

private lemma absPartRow_nonneg (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (ncol : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (bx i : ℕ)
    (hw : ∀ wf, w = some wf → ∀ j < ncol, (wf j).IsFin ∧ 0 ≤ (wf j).val) :
    NonnegD (absPartRow M cx hi lo ncol w lower bx i) := by
  unfold absPartRow
  split_ifs
  · exact nonnegD_zero
  · apply foldl_add_ru_nn M _ _ _ _ nonnegD_zero
    intro wp _
    apply warpSumRU_nonneg
    intro lane
    apply mul_ru_nn M (absEntry_nonneg M cx hi lo lower ncol i _)
    split_ifs with hj
    · exact (weightOr1_nonneg hj hw).1
    · exact nonnegD_zero

private lemma absPartRow_fin (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (ncol : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (bx i : ℕ)
    (hw : ∀ wf, w = some wf → ∀ j < ncol, (wf j).IsFin ∧ 0 ≤ (wf j).val)
    (hskip : ¬ absSkip lower bx (i / 64))
    (hfin : (absPartRow M cx hi lo ncol w lower bx i).IsFin) :
    ∑ k ∈ Finset.range 256,
      (if bx * 256 + k < ncol ∧ absStored lower ncol i (bx * 256 + k)
       then entryWordSum cx hi lo i (bx * 256 + k) * (weightOr1 w (bx * 256 + k)).val
       else 0) ≤
    (absPartRow M cx hi lo ncol w lower bx i).val := by
  unfold absPartRow at hfin ⊢
  rw [if_neg hskip] at hfin ⊢
  set g : ℕ → ℕ → Float64Val := fun wp lane =>
    let j := bx * 256 + 32 * wp + lane
    M.mul_ru (absEntry M cx hi lo lower ncol i j) (if j < ncol then weightOr1 w j else float64Zero)
  have hg_nn : ∀ wp lane, NonnegD (g wp lane) := by
    intro wp lane
    apply mul_ru_nn M (absEntry_nonneg M cx hi lo lower ncol i _)
    split_ifs with hj
    · exact (weightOr1_nonneg hj hw).1
    · exact nonnegD_zero
  obtain ⟨_, hwfin, hsum_le⟩ := foldl_add_ru_fin M (List.range 8) (fun wp => warpSumRU M (g wp) 0)
    (fun wp _ => warpSumRU_nonneg M (hg_nn wp) 0) float64Zero nonnegD_zero hfin
  have hwarp_le : ∀ wp ∈ List.range 8,
      ∑ lane ∈ Finset.range 32,
        (if bx * 256 + 32 * wp + lane < ncol ∧ absStored lower ncol i (bx * 256 + 32 * wp + lane)
         then entryWordSum cx hi lo i (bx * 256 + 32 * wp + lane) *
                (weightOr1 w (bx * 256 + 32 * wp + lane)).val
         else 0) ≤
      (warpSumRU M (g wp) 0).val := by
    intro wp hwp
    obtain ⟨hlfin, hlsum⟩ := warpSumRU_fin M (hg_nn wp) (hwfin wp hwp)
    refine le_trans (Finset.sum_le_sum fun lane hlane => ?_) hlsum
    have hlane' : lane < 32 := Finset.mem_range.mp hlane
    split_ifs with hcond
    · have hj : bx * 256 + 32 * wp + lane < ncol := hcond.1
      have hstored : absStored lower ncol i (bx * 256 + 32 * wp + lane) := hcond.2
      have hgf := hlfin lane hlane'
      have hmul := mul_ru_fin' M (absEntry_nonneg M cx hi lo lower ncol i _)
        (by rw [if_pos hj]; exact (weightOr1_nonneg hj hw).1) hgf
      rw [if_pos hj] at hmul
      have hent := absEntry_fin M cx hi lo lower ncol i _ hstored hmul.1
      have hres := le_trans (mul_le_mul_of_nonneg_right hent (weightOr1_nonneg hj hw).2) hmul.2.2
      simpa only [g, if_pos hj] using hres
    · have hnn := hg_nn wp lane
      have hfin_l := hlfin lane hlane'
      cases heq : g wp lane with
      | finite v hv => simpa [heq, NonnegD, Float64Val.val] using hnn
      | posInf => simp [heq, Float64Val.IsFin] at hfin_l
      | negInf => simp [heq, Float64Val.IsFin] at hfin_l
      | nan => simp [heq, Float64Val.IsFin] at hfin_l
  have hzero : float64Zero.val = 0 := rfl
  rw [hzero, zero_add] at hsum_le
  have hmap_sum : ∑ wp ∈ Finset.range 8, (warpSumRU M (g wp) 0).val =
      ((List.range 8).map (fun wp => (warpSumRU M (g wp) 0).val)).sum :=
    sum_range_eq_list_sum 8 _
  have hrange256 :
      ∑ k ∈ Finset.range 256,
        (if bx * 256 + k < ncol ∧ absStored lower ncol i (bx * 256 + k)
         then entryWordSum cx hi lo i (bx * 256 + k) * (weightOr1 w (bx * 256 + k)).val
         else 0) =
      ∑ wp ∈ Finset.range 8, ∑ lane ∈ Finset.range 32,
        (if bx * 256 + 32 * wp + lane < ncol ∧ absStored lower ncol i (bx * 256 + 32 * wp + lane)
         then entryWordSum cx hi lo i (bx * 256 + 32 * wp + lane) *
                (weightOr1 w (bx * 256 + 32 * wp + lane)).val
         else 0) := by
    have hsplit : ∀ (m : ℕ) (f : ℕ → ℝ),
        ∑ k ∈ Finset.range (32 * m), f k =
        ∑ wp ∈ Finset.range m, ∑ lane ∈ Finset.range 32, f (32 * wp + lane) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 32 * (m + 1) = 32 * m + 32 by ring, Finset.sum_range_add, ih]
        exact (Finset.sum_range_succ (fun wp => ∑ lane ∈ Finset.range 32, f (32 * wp + lane)) m).symm
    rw [show (256 : ℕ) = 32 * 8 by norm_num, hsplit 8]
    apply Finset.sum_congr rfl; intro wp _
    apply Finset.sum_congr rfl; intro lane _
    have hidx : bx * 256 + (32 * wp + lane) = bx * 256 + 32 * wp + lane := by ring
    simp [hidx]
  rw [hrange256]
  refine le_trans (Finset.sum_le_sum fun wp hwp => hwarp_le wp (List.mem_range.mpr (Finset.mem_range.mp hwp))) ?_
  rw [hmap_sum]
  exact hsum_le

private lemma absPartCol_nonneg (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (nrow ncol : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (blkY j : ℕ)
    (hw : ∀ wf, w = some wf → ∀ i < nrow, (wf i).IsFin ∧ 0 ≤ (wf i).val) :
    NonnegD (absPartCol M cx hi lo nrow ncol w lower blkY j) := by
  unfold absPartCol
  split_ifs
  · exact nonnegD_zero
  · have hfold : ∀ (l : List ℕ) (init : Float64Val), NonnegD init →
        (∀ t ∈ l, blkY * 64 + t < nrow) →
        NonnegD (l.foldl (fun col t =>
          let i := blkY * 64 + t
          if (match lower with | none => False | some d => (j : ℤ) = i + d) then col
          else M.fma_ru (absEntry M cx hi lo lower ncol i j) (weightOr1 w i) col) init) := by
      intro l
      induction l with
      | nil => intro init hinit _; exact hinit
      | cons t l ih =>
        intro init hinit hlt
        simp only [List.foldl_cons]
        apply ih _ _ (fun t' ht' => hlt t' (List.mem_cons_of_mem _ ht'))
        split_ifs
        · exact hinit
        · exact fma_ru_nn M (absEntry_nonneg M cx hi lo lower ncol _ j)
            (weightOr1_nonneg (hlt t (by simp)) hw).1 hinit
    exact hfold _ float64Zero nonnegD_zero (fun t ht => by
      have := List.mem_range.mp ht; omega)

private lemma absPartCol_fin (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (nrow ncol : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (blkY j : ℕ)
    (hw : ∀ wf, w = some wf → ∀ i < nrow, (wf i).IsFin ∧ 0 ≤ (wf i).val)
    (hskip : ¬ absSkip lower (j / 256) blkY)
    (hfin : (absPartCol M cx hi lo nrow ncol w lower blkY j).IsFin) :
    ∑ t ∈ Finset.range (min 64 (nrow - blkY * 64)),
      (if (match lower with | none => False | some d => (j : ℤ) = (blkY * 64 + t : ℕ) + d)
       then 0
       else if absStored lower ncol (blkY * 64 + t) j
            then entryWordSum cx hi lo (blkY * 64 + t) j * (weightOr1 w (blkY * 64 + t)).val
            else 0) ≤
    (absPartCol M cx hi lo nrow ncol w lower blkY j).val := by
  unfold absPartCol at hfin ⊢
  rw [if_neg hskip] at hfin ⊢
  have hfold : ∀ (l : List ℕ) (init : Float64Val), NonnegD init →
      (∀ t ∈ l, blkY * 64 + t < nrow) →
      let step := fun (col : Float64Val) (t : ℕ) =>
        let i := blkY * 64 + t
        if (match lower with | none => False | some d => (j : ℤ) = i + d) then col
        else M.fma_ru (absEntry M cx hi lo lower ncol i j) (weightOr1 w i) col
      (l.foldl step init).IsFin →
      init.IsFin ∧
      init.val + (l.map fun t =>
        if (match lower with | none => False | some d => (j : ℤ) = (blkY * 64 + t : ℕ) + d)
        then 0
        else if absStored lower ncol (blkY * 64 + t) j
             then entryWordSum cx hi lo (blkY * 64 + t) j * (weightOr1 w (blkY * 64 + t)).val
             else 0).sum ≤ (l.foldl step init).val := by
    intro l
    induction l with
    | nil =>
      intro init _ _ hf
      simp [hf]
    | cons t l ih =>
      intro init hinit hlt step hf
      simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hf ⊢
      have ht_lt : blkY * 64 + t < nrow := hlt t (by simp)
      have hnext_nn : NonnegD (step init t) := by
        dsimp only [step]
        split_ifs
        · exact hinit
        · exact fma_ru_nn M (absEntry_nonneg M cx hi lo lower ncol _ j)
            (weightOr1_nonneg ht_lt hw).1 hinit
      obtain ⟨hnext_fin, hrest_le⟩ := ih (step init t) hnext_nn
        (fun t' ht' => hlt t' (List.mem_cons_of_mem _ ht')) hf
      dsimp only [step] at hnext_fin hrest_le
      split_ifs at hnext_fin hrest_le ⊢ with hdiag hst
      · exact ⟨hnext_fin, by simpa only [step, if_pos hdiag, zero_add] using hrest_le⟩
      · have hfma := fma_ru_fin' M (absEntry_nonneg M cx hi lo lower ncol _ j)
          (weightOr1_nonneg ht_lt hw).1 hinit hnext_fin
        have hent := absEntry_fin M cx hi lo lower ncol _ j hst hfma.1
        have hw_nn := (weightOr1_nonneg ht_lt hw).2
        have := mul_le_mul_of_nonneg_right hent hw_nn
        exact ⟨hfma.2.2.1, by
          simp only [step, if_neg hdiag] at hrest_le ⊢
          linarith⟩
      · have hfma := fma_ru_fin' M (absEntry_nonneg M cx hi lo lower ncol _ j)
          (weightOr1_nonneg ht_lt hw).1 hinit hnext_fin
        have ha_nn := absEntry_nonneg M cx hi lo lower ncol (blkY * 64 + t) j
        have ha_val_nn : 0 ≤ (absEntry M cx hi lo lower ncol (blkY * 64 + t) j).val := by
          cases heq : absEntry M cx hi lo lower ncol (blkY * 64 + t) j with
          | finite v hv => simpa [heq, NonnegD, Float64Val.val] using ha_nn
          | posInf => simp [heq, Float64Val.IsFin] at hfma
          | negInf => simp [heq, Float64Val.IsFin] at hfma
          | nan => simp [heq, Float64Val.IsFin] at hfma
        have := mul_nonneg ha_val_nn (weightOr1_nonneg ht_lt hw).2
        exact ⟨hfma.2.2.1, by
          simp only [step, if_neg hdiag] at hrest_le ⊢
          linarith⟩
  have hres := (hfold (List.range (min 64 (nrow - blkY * 64))) float64Zero nonnegD_zero
    (fun t ht => by have := List.mem_range.mp ht; omega) hfin).2
  have hzero : float64Zero.val = 0 := rfl
  rw [hzero, zero_add] at hres
  have hmap_sum : ∑ t ∈ Finset.range (min 64 (nrow - blkY * 64)),
      (if (match lower with | none => False | some d => (j : ℤ) = (blkY * 64 + t : ℕ) + d)
       then 0
       else if absStored lower ncol (blkY * 64 + t) j
            then entryWordSum cx hi lo (blkY * 64 + t) j * (weightOr1 w (blkY * 64 + t)).val
            else 0) =
      ((List.range (min 64 (nrow - blkY * 64))).map fun t =>
        if (match lower with | none => False | some d => (j : ℤ) = (blkY * 64 + t : ℕ) + d)
        then 0
        else if absStored lower ncol (blkY * 64 + t) j
             then entryWordSum cx hi lo (blkY * 64 + t) j * (weightOr1 w (blkY * 64 + t)).val
             else 0).sum :=
    sum_range_eq_list_sum (min 64 (nrow - blkY * 64)) _
  rw [hmap_sum]
  exact hres

private lemma nonnegD_of_isFin {d : Float64Val} (hf : d.IsFin) (hnn : 0 ≤ d.val) : NonnegD d := by
  cases d with
  | finite v hv => exact hnn
  | posInf => cases hf
  | negInf => cases hf
  | nan => cases hf

private lemma sum_range_blocks (n B : ℕ) (hB : 0 < B) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.range (ceilDiv n B), ∑ k ∈ Finset.range B,
      (if b * B + k < n then f (b * B + k) else 0) =
    ∑ j ∈ Finset.range n, f j := by
  have hsplit : ∀ (m : ℕ) (g : ℕ → ℝ),
      ∑ b ∈ Finset.range m, ∑ k ∈ Finset.range B, g (b * B + k) =
      ∑ j ∈ Finset.range (m * B), g j := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show (m + 1) * B = m * B + B by ring, Finset.sum_range_add]
  rw [hsplit (ceilDiv n B) (fun j => if j < n then f j else 0)]
  have hle : n ≤ ceilDiv n B * B := by
    unfold ceilDiv
    have h1 := Nat.div_add_mod (n + B - 1) B
    have h2 := Nat.mod_lt (n + B - 1) hB
    have h3 : B * ((n + B - 1) / B) = (n + B - 1) / B * B := Nat.mul_comm _ _
    omega
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma absSumsRow_bound (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (ncol : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (old : Float64Val) (i : ℕ)
    (hw : ∀ wf, w = some wf → ∀ j < ncol, (wf j).IsFin ∧ 0 ≤ (wf j).val)
    (hold_nn : NonnegD old)
    (hskip_ok : ∀ bx < ceilDiv ncol 256, absSkip lower bx (i / 64) →
      ∀ k < 256, ¬ (bx * 256 + k < ncol ∧ absStored lower ncol i (bx * 256 + k)))
    (hfin : (absSumsRow M cx hi lo ncol w lower old i).IsFin) :
    old.val +
      ∑ j ∈ Finset.range ncol,
        (if absStored lower ncol i j then entryWordSum cx hi lo i j * (weightOr1 w j).val else 0) ≤
    (absSumsRow M cx hi lo ncol w lower old i).val := by
  unfold absSumsRow at hfin ⊢
  obtain ⟨_, hbfin, hsum_le⟩ := foldl_add_ru_fin M (List.range (ceilDiv ncol 256))
    (fun bx => absPartRow M cx hi lo ncol w lower bx i)
    (fun bx _ => absPartRow_nonneg M cx hi lo ncol w lower bx i hw) old hold_nn hfin
  have hpart : ∀ bx ∈ Finset.range (ceilDiv ncol 256),
      ∑ k ∈ Finset.range 256,
        (if bx * 256 + k < ncol ∧ absStored lower ncol i (bx * 256 + k)
         then entryWordSum cx hi lo i (bx * 256 + k) * (weightOr1 w (bx * 256 + k)).val
         else 0) ≤
      (absPartRow M cx hi lo ncol w lower bx i).val := by
    intro bx hbx
    have hbx' : bx < ceilDiv ncol 256 := Finset.mem_range.mp hbx
    by_cases hs : absSkip lower bx (i / 64)
    · have h0 : ∑ k ∈ Finset.range 256,
          (if bx * 256 + k < ncol ∧ absStored lower ncol i (bx * 256 + k)
           then entryWordSum cx hi lo i (bx * 256 + k) * (weightOr1 w (bx * 256 + k)).val
           else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        exact if_neg (hskip_ok bx hbx' hs k (Finset.mem_range.mp hk))
      rw [h0]
      simp [absPartRow, hs, float64Zero, Float64Val.val]
    · exact absPartRow_fin M cx hi lo ncol w lower bx i hw hs (hbfin bx (List.mem_range.mpr hbx'))
  have hmap_sum : ∑ bx ∈ Finset.range (ceilDiv ncol 256),
      (absPartRow M cx hi lo ncol w lower bx i).val =
      ((List.range (ceilDiv ncol 256)).map fun bx =>
        (absPartRow M cx hi lo ncol w lower bx i).val).sum :=
    sum_range_eq_list_sum (ceilDiv ncol 256) _
  have htot : ∑ j ∈ Finset.range ncol,
        (if absStored lower ncol i j then entryWordSum cx hi lo i j * (weightOr1 w j).val else 0) =
      ∑ bx ∈ Finset.range (ceilDiv ncol 256), ∑ k ∈ Finset.range 256,
        (if bx * 256 + k < ncol ∧ absStored lower ncol i (bx * 256 + k)
         then entryWordSum cx hi lo i (bx * 256 + k) * (weightOr1 w (bx * 256 + k)).val
         else 0) := by
    rw [← sum_range_blocks ncol 256 (by norm_num)]
    apply Finset.sum_congr rfl; intro bx _
    apply Finset.sum_congr rfl; intro k _
    by_cases h1 : bx * 256 + k < ncol <;> simp [h1]
  rw [htot]
  have := Finset.sum_le_sum hpart
  rw [hmap_sum] at this
  linarith

private lemma absSumsCol_bound (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (nrow ncol : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (old : Float64Val) (j : ℕ)
    (hw : ∀ wf, w = some wf → ∀ i < nrow, (wf i).IsFin ∧ 0 ≤ (wf i).val)
    (hold_nn : NonnegD old)
    (hskip_ok : ∀ b < ceilDiv nrow 64, absSkip lower (j / 256) b →
      ∀ t < min 64 (nrow - b * 64),
        (match lower with | none => False | some d => (j : ℤ) = (b * 64 + t : ℕ) + d) ∨
        ¬ absStored lower ncol (b * 64 + t) j)
    (hfin : (absSumsCol M cx hi lo nrow ncol w lower old j).IsFin) :
    old.val +
      ∑ i ∈ Finset.range nrow,
        (if (match lower with | none => False | some d => (j : ℤ) = i + d)
         then 0
         else if absStored lower ncol i j then entryWordSum cx hi lo i j * (weightOr1 w i).val else 0) ≤
    (absSumsCol M cx hi lo nrow ncol w lower old j).val := by
  unfold absSumsCol at hfin ⊢
  obtain ⟨_, hbfin, hsum_le⟩ := foldl_add_ru_fin M (List.range (ceilDiv nrow 64))
    (fun b => absPartCol M cx hi lo nrow ncol w lower b j)
    (fun b _ => absPartCol_nonneg M cx hi lo nrow ncol w lower b j hw) old hold_nn hfin
  have hpart : ∀ b ∈ Finset.range (ceilDiv nrow 64),
      ∑ t ∈ Finset.range 64,
        (if b * 64 + t < nrow
         then (if (match lower with | none => False | some d => (j : ℤ) = (b * 64 + t : ℕ) + d)
               then 0
               else if absStored lower ncol (b * 64 + t) j
                    then entryWordSum cx hi lo (b * 64 + t) j * (weightOr1 w (b * 64 + t)).val
                    else 0)
         else 0) ≤
      (absPartCol M cx hi lo nrow ncol w lower b j).val := by
    intro b hb
    have hb' : b < ceilDiv nrow 64 := Finset.mem_range.mp hb
    have htrim :
        ∑ t ∈ Finset.range 64,
          (if b * 64 + t < nrow
           then (if (match lower with | none => False | some d => (j : ℤ) = (b * 64 + t : ℕ) + d)
                 then 0
                 else if absStored lower ncol (b * 64 + t) j
                      then entryWordSum cx hi lo (b * 64 + t) j * (weightOr1 w (b * 64 + t)).val
                      else 0)
           else 0) =
        ∑ t ∈ Finset.range (min 64 (nrow - b * 64)),
          (if (match lower with | none => False | some d => (j : ℤ) = (b * 64 + t : ℕ) + d)
           then 0
           else if absStored lower ncol (b * 64 + t) j
                then entryWordSum cx hi lo (b * 64 + t) j * (weightOr1 w (b * 64 + t)).val
                else 0) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range 64).filter (fun t => b * 64 + t < nrow) =
          Finset.range (min 64 (nrow - b * 64)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hset]
    rw [htrim]
    by_cases hs : absSkip lower (j / 256) b
    · have h0 : ∑ t ∈ Finset.range (min 64 (nrow - b * 64)),
          (if (match lower with | none => False | some d => (j : ℤ) = (b * 64 + t : ℕ) + d)
           then 0
           else if absStored lower ncol (b * 64 + t) j
                then entryWordSum cx hi lo (b * 64 + t) j * (weightOr1 w (b * 64 + t)).val
                else 0) = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        rcases hskip_ok b hb' hs t (Finset.mem_range.mp ht) with hdiag | hnst
        · exact if_pos hdiag
        · simp [hnst]
      rw [h0]
      simp [absPartCol, hs, float64Zero, Float64Val.val]
    · exact absPartCol_fin M cx hi lo nrow ncol w lower b j hw hs (hbfin b (List.mem_range.mpr hb'))
  have hmap_sum : ∑ b ∈ Finset.range (ceilDiv nrow 64),
      (absPartCol M cx hi lo nrow ncol w lower b j).val =
      ((List.range (ceilDiv nrow 64)).map fun b =>
        (absPartCol M cx hi lo nrow ncol w lower b j).val).sum :=
    sum_range_eq_list_sum (ceilDiv nrow 64) _
  have htot := sum_range_blocks nrow 64 (by norm_num) (fun i =>
    if (match lower with | none => False | some d => (j : ℤ) = i + d)
    then 0
    else if absStored lower ncol i j then entryWordSum cx hi lo i j * (weightOr1 w i).val else 0)
  rw [← htot]
  have := Finset.sum_le_sum hpart
  rw [hmap_sum] at this
  linarith

end NSOrbit.Rnd111Main

namespace NSOrbit

theorem rnd_111 : RND_111 := by
  refine ⟨?_, ?_⟩
  ·
    intro M cx nrow ncol hi lo v w R C _hnr _hnc hv hw hR hC
    refine ⟨?_, ?_⟩
    · intro i hi_lt r' hr'_fin
      have hbd := Rnd111Main.absSumsRow_bound M cx hi lo ncol w none (R i) i hw
        (Rnd111Main.nonnegD_of_isFin (hR i hi_lt).1 (hR i hi_lt).2)
        (fun _ _ hs => False.elim hs) hr'_fin
      have heq : ∑ j ∈ Finset.range ncol,
          (if absStored none ncol i j then Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 w j).val else 0) =
        ∑ j ∈ Finset.range ncol, Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 w j).val := by
        apply Finset.sum_congr rfl; intro j hj
        rw [if_pos ⟨Finset.mem_range.mp hj, trivial⟩]
      rwa [heq] at hbd
    · intro j hj_lt c' hc'_fin
      have hbd := Rnd111Main.absSumsCol_bound M cx hi lo nrow ncol v none (C j) j hv
        (Rnd111Main.nonnegD_of_isFin (hC j hj_lt).1 (hC j hj_lt).2)
        (fun _ _ hs => False.elim hs) hc'_fin
      simpa [absStored, hj_lt] using hbd
  ·
    intro M cx n hi lo w r hn hw hr i hi_lt r' hr'_fin
    change (absSumsSame M cx hi lo n w (some 0) r i).IsFin at hr'_fin
    change _ ≤ (absSumsSame M cx hi lo n w (some 0) r i).val
    unfold absSumsSame at hr'_fin ⊢
    set mid := absSumsRow M cx hi lo n w (some 0) (r i) i
    have hmid_nn : NonnegD mid := by
      unfold mid absSumsRow
      exact Rnd111Main.foldl_add_ru_nn M _ _
        (fun bx _ => Rnd111Main.absPartRow_nonneg M cx hi lo n w (some 0) bx i hw)
        (r i) (Rnd111Main.nonnegD_of_isFin (hr i hi_lt).1 (hr i hi_lt).2)
    have hcol_skip : ∀ b < ceilDiv n 64, absSkip (some 0) (i / 256) b →
        ∀ t < min 64 (n - b * 64),
          (i : ℤ) = (b * 64 + t : ℕ) + 0 ∨ ¬ absStored (some 0) n (b * 64 + t) i := by
      intro b hb hs t ht
      right
      intro ⟨_, hle⟩
      have hblk : b * 64 < n := by omega
      have hbx : i / 256 < ceilDiv n 256 := by
        unfold ceilDiv; omega
      have hle_blk : (i / 256) * 256 ≤ b * 64 + 63 := by omega
      exact Rnd111Main.absSkip_false_of_le hn hbx hblk hle_blk hs
    have hcol_bd := Rnd111Main.absSumsCol_bound M cx hi lo n n w (some 0) mid i hw hmid_nn
      hcol_skip hr'_fin
    have hmid_fin : mid.IsFin := by
      unfold absSumsCol at hr'_fin
      exact (Rnd111Main.foldl_add_ru_fin M _ _
        (fun b _ => Rnd111Main.absPartCol_nonneg M cx hi lo n n w (some 0) b i hw)
        mid hmid_nn hr'_fin).1
    have hrow_skip : ∀ bx < ceilDiv n 256, absSkip (some 0) bx (i / 64) →
        ∀ k < 256, ¬ (bx * 256 + k < n ∧ absStored (some 0) n i (bx * 256 + k)) := by
      intro bx hbx hs k _ ⟨_, _, hle⟩
      have hblk : (i / 64) * 64 < n := by omega
      have hle_blk : bx * 256 ≤ (i / 64) * 64 + 63 := by omega
      exact Rnd111Main.absSkip_false_of_le hn hbx hblk hle_blk hs
    have hrow_bd := Rnd111Main.absSumsRow_bound M cx hi lo n w (some 0) (r i) i hw
      (Rnd111Main.nonnegD_of_isFin (hr i hi_lt).1 (hr i hi_lt).2)
      hrow_skip hmid_fin
    have hrow_eq : ∑ j ∈ Finset.range n,
        (if absStored (some 0) n i j then Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 w j).val else 0) =
      ∑ j ∈ (Finset.range n).filter (· ≤ i),
        Rnd2aA.entryWordSum cx hi lo i j * (weightOr1 w j).val := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      by_cases hle : j ≤ i
      · rw [if_pos ⟨hj', by omega⟩, if_pos hle]
      · rw [if_neg (by rintro ⟨_, h⟩; omega), if_neg hle]
    have hcol_eq : ∑ j ∈ Finset.range n,
        (if (match (some (0 : ℤ)) with | none => False | some d => (i : ℤ) = j + d)
         then 0
         else if absStored (some 0) n j i then Rnd2aA.entryWordSum cx hi lo j i * (weightOr1 w j).val else 0) =
      ∑ j ∈ (Finset.range n).filter (i < ·),
        Rnd2aA.entryWordSum cx hi lo j i * (weightOr1 w j).val := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      by_cases heq : i = j
      · subst heq; simp
      · by_cases hlt : i < j
        · simp [absStored, hi_lt, heq, hlt, le_of_lt hlt]
        · simp [absStored, heq, hlt, show ¬ i ≤ j by omega]
    rw [hrow_eq] at hrow_bd
    have hcol_bd' : mid.val +
        ∑ j ∈ (Finset.range n).filter (i < ·),
          Rnd2aA.entryWordSum cx hi lo j i * (weightOr1 w j).val ≤
        (absSumsCol M cx hi lo n n w (some 0) mid i).val := by
      have hcol_bd1 := by simpa [absStored, hi_lt] using hcol_bd
      have hcol_eq1 := by simpa [absStored, hi_lt] using hcol_eq
      rw [← hcol_eq1]
      exact hcol_bd1
    linarith

end NSOrbit
