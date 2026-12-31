import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd111Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA

namespace NSOrbit.LapRnd121Rows

lemma abs_isFin (x : Float64Val) : x.abs.IsFin ↔ x.IsFin := by
  cases x <;> simp [Float64Val.abs, Float64Val.IsFin]

lemma add_ru_back (M : ArithModel) {a b : Float64Val} (h : (M.add_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.add_ru_eq] at h
  cases a <;> cases b <;> simp_all [ieeeAdd, Float64Val.IsFin]

lemma mul_ru_back (M : ArithModel) {a b : Float64Val} (h : (M.mul_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.mul_ru_eq] at h
  cases a <;> cases b <;> simp only [ieeeMul] at h <;> (try split_ifs at h) <;>
    first
      | exact ⟨trivial, trivial⟩
      | exact absurd h (by simp [Float64Val.IsFin])

lemma foldl_ru_back (M : ArithModel) {α : Type*} (l : List α) (f : α → Float64Val)
    (init : Float64Val) (h : (l.foldl (fun s x => M.add_ru s (f x)) init).IsFin) :
    init.IsFin ∧ ∀ x ∈ l, (f x).IsFin := by
  induction l generalizing init with
  | nil => exact ⟨h, fun x hx => by simp at hx⟩
  | cons a l ih =>
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    have h3 := add_ru_back M h1
    refine ⟨h3.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h3.2
    · exact h2 x hx

lemma warpStep_back (M : ArithModel) {st : ℕ} {s : ℕ → Float64Val} {a b : ℕ}
    (h : (warpStep M st s a).IsFin) (hb : b = a ∨ b = a ^^^ st) : (s b).IsFin := by
  have h' := add_ru_back M h
  rcases hb with rfl | rfl
  · exact h'.1
  · exact h'.2

lemma lanes : ∀ l < 32,
    (l % 2 = 0 ∨ l % 2 = 0 ^^^ 1) ∧ (l % 4 = l % 2 ∨ l % 4 = (l % 2) ^^^ 2) ∧
    (l % 8 = l % 4 ∨ l % 8 = (l % 4) ^^^ 4) ∧ (l % 16 = l % 8 ∨ l % 16 = (l % 8) ^^^ 8) ∧
    (l = l % 16 ∨ l = (l % 16) ^^^ 16) := by decide

lemma warp_back (M : ArithModel) {s : ℕ → Float64Val} (h : (warpSumRU M s 0).IsFin) :
    ∀ l < 32, (s l).IsFin := by
  intro l hl
  obtain ⟨h1, h2, h3, h4, h5⟩ := lanes l hl
  unfold warpSumRU at h
  have a1 := warpStep_back M h h1
  have a2 := warpStep_back M a1 h2
  have a3 := warpStep_back M a2 h3
  have a4 := warpStep_back M a3 h4
  exact warpStep_back M a4 h5

def FinE (cx : Bool) (hi : Words) (lo : Option Words) (i j : ℕ) : Prop :=
  ∀ c < nParts cx, (hi i j c).IsFin ∧ ∀ l, lo = some l → (l i j c).IsFin

lemma entry_back (M : ArithModel) {cx : Bool} {hi : Words} {lo : Option Words}
    {lower : Option ℤ} {ncol i j : ℕ} (hs : absStored lower ncol i j)
    (h : (absEntry M cx hi lo lower ncol i j).IsFin) : FinE cx hi lo i j := by
  intro c hc
  unfold absEntry at h
  rw [if_pos hs] at h
  cases cx
  · have hc0 : c = 0 := by simp [nParts] at hc; omega
    subst hc0
    cases lo with
    | none =>
      simp only [Bool.false_eq_true, if_false] at h
      exact ⟨(abs_isFin _).mp h, fun l hl => by cases hl⟩
    | some l =>
      simp only [Bool.false_eq_true, if_false] at h
      have h' := add_ru_back M h
      refine ⟨(abs_isFin _).mp h'.1, fun l' hl => ?_⟩
      cases hl
      exact (abs_isFin _).mp h'.2
  · have hc2 : c = 0 ∨ c = 1 := by simp [nParts] at hc; omega
    cases lo with
    | none =>
      simp only [if_true] at h
      have h' := add_ru_back M h
      refine ⟨?_, fun l hl => by cases hl⟩
      rcases hc2 with rfl | rfl
      · exact (abs_isFin _).mp h'.1
      · exact (abs_isFin _).mp h'.2
    | some l =>
      simp only [if_true] at h
      have h1 := add_ru_back M h
      have h2 := add_ru_back M h1.1
      have h3 := add_ru_back M h2.1
      rcases hc2 with rfl | rfl
      · refine ⟨(abs_isFin _).mp h3.1, fun l' hl => ?_⟩
        cases hl
        exact (abs_isFin _).mp h2.2
      · refine ⟨(abs_isFin _).mp h3.2, fun l' hl => ?_⟩
        cases hl
        exact (abs_isFin _).mp h1.2

lemma part_back (M : ArithModel) {cx : Bool} {hi : Words} {lo : Option Words} {ncol : ℕ}
    {lower : Option ℤ} {bx i : ℕ} (hsk : ¬ absSkip lower bx (i / 64))
    (h : (absPartRow M cx hi lo ncol none lower bx i).IsFin) :
    ∀ w < 8, ∀ lane < 32,
      (absEntry M cx hi lo lower ncol i (bx * 256 + 32 * w + lane)).IsFin := by
  intro w hw lane hlane
  unfold absPartRow at h
  rw [if_neg hsk] at h
  have h1 := (foldl_ru_back M _ _ _ h).2 w (List.mem_range.mpr hw)
  have h2 := warp_back M h1 lane hlane
  exact (mul_ru_back M h2).1

lemma row_back (M : ArithModel) {cx : Bool} {hi : Words} {lo : Option Words} {ncol : ℕ}
    {lower : Option ℤ} {old : Float64Val} {i : ℕ}
    (h : (absSumsRow M cx hi lo ncol none lower old i).IsFin) :
    old.IsFin ∧ ∀ j < ncol, ¬ absSkip lower (j / 256) (i / 64) → absStored lower ncol i j →
      FinE cx hi lo i j := by
  unfold absSumsRow at h
  have h' := foldl_ru_back M _ _ _ h
  refine ⟨h'.1, fun j hj hsk hs => ?_⟩
  have hbx : j / 256 < ceilDiv ncol 256 := by unfold ceilDiv; omega
  have hp := h'.2 (j / 256) (List.mem_range.mpr hbx)
  have he := part_back M hsk hp (j % 256 / 32) (by omega) (j % 32) (by omega)
  have hj' : j / 256 * 256 + 32 * (j % 256 / 32) + j % 32 = j := by omega
  rw [hj'] at he
  exact entry_back M hs he

lemma col_back (M : ArithModel) {cx : Bool} {hi : Words} {lo : Option Words} {nrow ncol : ℕ}
    {w : Option (ℕ → Float64Val)} {lower : Option ℤ} {old : Float64Val} {j : ℕ}
    (h : (absSumsCol M cx hi lo nrow ncol w lower old j).IsFin) : old.IsFin := by
  unfold absSumsCol at h
  exact (foldl_ru_back M _ _ _ h).1

lemma not_skip_none (bx by' : ℕ) : ¬ absSkip none bx by' := fun h => h

lemma stored_none {ncol i j : ℕ} (h : j < ncol) : absStored none ncol i j := ⟨h, trivial⟩

lemma not_skip_tri {i j : ℕ} (hij : j ≤ i) (hi : i < 2 ^ 20) :
    ¬ absSkip (some 0) (j / 256) (i / 64) := by
  show ¬ (Rnd2aDefs.u32 (((i / 64 : ℕ) : ℤ) * 64 + 63 + 0) <
    Rnd2aDefs.u32 (((j / 256 : ℕ) : ℤ) * 256))
  unfold Rnd2aDefs.u32
  omega

lemma stored_tri {ncol i j : ℕ} (hij : j ≤ i) (h : j < ncol) : absStored (some 0) ncol i j :=
  ⟨h, by show (j : ℤ) ≤ i + 0; omega⟩

lemma ews_nonneg (cx : Bool) (hi : Words) (lo : Option Words) (i j : ℕ) :
    0 ≤ entryWordSum cx hi lo i j := by
  unfold entryWordSum
  refine add_nonneg (add_nonneg (abs_nonneg _) ?_) ?_
  · split_ifs
    · exact abs_nonneg _
    · exact le_refl _
  · cases lo with
    | none => exact le_refl _
    | some l =>
      refine add_nonneg (abs_nonneg _) ?_
      split_ifs
      · exact abs_nonneg _
      · exact le_refl _

lemma one_val : (weightOr1 none 0).val = 1 := by
  simp [weightOr1, float64One, Float64Val.val]

lemma one_val' (j : ℕ) : (weightOr1 none j).val = 1 := one_val

lemma row_gain (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (ncol : ℕ)
    (old : Float64Val) (i : ℕ) (hi' : i < 2 ^ 20) (hn : ncol < 2 ^ 20)
    (h : (absSumsRow M cx hi lo ncol none none old i).IsFin)
    (h0 : old.IsFin → 0 ≤ old.val) :
    old.IsFin ∧ old.val + ∑ j ∈ Finset.range ncol, entryWordSum cx hi lo i j ≤
      (absSumsRow M cx hi lo ncol none none old i).val := by
  have hf := (row_back M h).1
  refine ⟨hf, ?_⟩
  have := (rnd_111.1 M cx (i + 1) ncol hi lo none none (fun _ => old) (fun _ => float64Zero)
    (by omega) (by omega) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ => ⟨hf, h0 hf⟩) (fun _ _ => ⟨trivial, le_refl (0 : ℝ)⟩)).1 i (by omega) h
  simpa only [one_val', mul_one] using this

lemma col_gain (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (nrow ncol : ℕ)
    (old : Float64Val) (j : ℕ) (hj : j < ncol) (hr : nrow < 2 ^ 20) (hn : ncol < 2 ^ 20)
    (h : (absSumsCol M cx hi lo nrow ncol none none old j).IsFin)
    (h0 : old.IsFin → 0 ≤ old.val) :
    old.IsFin ∧ old.val + ∑ i ∈ Finset.range nrow, entryWordSum cx hi lo i j ≤
      (absSumsCol M cx hi lo nrow ncol none none old j).val := by
  have hf := col_back M h
  refine ⟨hf, ?_⟩
  have := (rnd_111.1 M cx nrow ncol hi lo none none (fun _ => float64Zero) (fun _ => old)
    (by omega) (by omega) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ => ⟨trivial, le_refl (0 : ℝ)⟩) (fun _ _ => ⟨hf, h0 hf⟩)).2 j hj h
  simpa only [one_val', mul_one] using this

lemma same_gain (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (n : ℕ)
    (r : ℕ → Float64Val) (hn : n < 2 ^ 20) (hr : ∀ i < n, (r i).IsFin ∧ 0 ≤ (r i).val)
    (i : ℕ) (hin : i < n) (h : (absSumsSame M cx hi lo n none (some 0) r i).IsFin) :
    (r i).val + (∑ j ∈ (Finset.range n).filter (· ≤ i), entryWordSum cx hi lo i j) +
        (∑ j ∈ (Finset.range n).filter (i < ·), entryWordSum cx hi lo j i) ≤
      (absSumsSame M cx hi lo n none (some 0) r i).val := by
  have := rnd_111.2 M cx n hi lo none r (by omega) (fun _ h => by cases h) hr i hin h
  simpa only [one_val', mul_one] using this

def Good (op : (ℕ → Float64Val) → (ℕ → Float64Val)) (g : ℕ → ℝ) (Q : ℕ → Prop) : Prop :=
  ∀ r x, (op r x).IsFin → ((r x).IsFin → 0 ≤ (r x).val) →
    (r x).IsFin ∧ (r x).val + g x ≤ (op r x).val ∧ Q x

lemma good_comp {o1 o2 : (ℕ → Float64Val) → (ℕ → Float64Val)} {g1 g2 : ℕ → ℝ}
    {Q1 Q2 : ℕ → Prop} (h1 : Good o1 g1 Q1) (h2 : Good o2 g2 Q2) (hg : ∀ x, 0 ≤ g1 x) :
    Good (fun r => o2 (o1 r)) (fun x => g1 x + g2 x) (fun x => Q1 x ∧ Q2 x) := by
  intro r x hfin h0
  have key : (o1 r x).IsFin → 0 ≤ (o1 r x).val := by
    intro hf
    obtain ⟨a, b, -⟩ := h1 r x hf h0
    linarith only [h0 a, b, hg x]
  obtain ⟨a, b, c⟩ := h2 (o1 r) x hfin key
  obtain ⟨d, e, f⟩ := h1 r x a h0
  exact ⟨d, by linarith only [b, e], f, c⟩

lemma good_foldl {α : Type*} (op : α → (ℕ → Float64Val) → (ℕ → Float64Val)) (g : α → ℕ → ℝ)
    (Q : α → ℕ → Prop) (l : List α) (h : ∀ a ∈ l, Good (op a) (g a) (Q a))
    (hg : ∀ a ∈ l, ∀ x, 0 ≤ g a x) :
    Good (fun r => l.foldl (fun r a => op a r) r) (fun x => (l.map fun a => g a x).sum)
      (fun x => ∀ a ∈ l, Q a x) := by
  induction l with
  | nil =>
    intro r x hf _
    exact ⟨hf, by simp, fun a ha => by simp at ha⟩
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    have hc := good_comp (h a (by simp)) ih' (hg a (by simp))
    intro r x hf h0
    obtain ⟨p, q, s, t⟩ := hc r x hf h0
    refine ⟨p, by simpa only [List.map_cons, List.sum_cons, List.foldl_cons] using q, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact s
    · exact t b hb

lemma placeOf_none {rows : List ℕ} {x : ℕ} (h : placeOf rows x = none) : x ∉ rows := by
  intro hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
  unfold placeOf at h
  rw [List.find?_eq_none] at h
  have := h t (List.mem_range.mpr ht)
  apply this
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

lemma placeOf_some {rows : List ℕ} {x t : ℕ} (h : placeOf rows x = some t) :
    t < rows.length ∧ rows.getD t 0 = x := by
  unfold placeOf at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨List.mem_range.mp h1, of_decide_eq_true h2⟩

lemma getD_mem {rows : List ℕ} {t : ℕ} (h : t < rows.length) : rows.getD t 0 ∈ rows := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

lemma sum_getD (rows : List ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range rows.length, f (rows.getD i 0) = (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

noncomputable def w1 (cx : Bool) (W : Words) (i j : ℕ) : ℝ := entryWordSum cx W none i j

lemma w1_nonneg (cx : Bool) (W : Words) (i j : ℕ) : 0 ≤ w1 cx W i j := ews_nonneg _ _ _ _ _

lemma addRow_good (M : ArithModel) (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ)
    (hlen : rows.length ≤ 2 ^ 16) (hc : c1 - c0 < 2 ^ 20) :
    Good (addRowSums M cx W rows c0 c1 none)
      (fun x => if x ∈ rows then ∑ j ∈ Finset.range (c1 - c0), w1 cx W x (c0 + j) else 0)
      (fun x => x ∈ rows → ∀ j < c1 - c0, FinE cx W none x (c0 + j)) := by
  intro r x hfin h0
  unfold addRowSums at hfin ⊢
  cases hp : placeOf rows x with
  | none =>
    simp only [hp] at hfin ⊢
    have hx := placeOf_none hp
    exact ⟨hfin, by rw [if_neg hx, add_zero], fun h => absurd h hx⟩
  | some t =>
    simp only [hp] at hfin ⊢
    obtain ⟨ht, hx⟩ := placeOf_some hp
    have hmem : x ∈ rows := hx ▸ getD_mem ht
    set W' : Words := fun i j c => W (rows.getD i 0) (c0 + j) c with hW'
    have htb : t < 2 ^ 20 := lt_of_lt_of_le ht (le_trans hlen (by norm_num))
    have he : ∀ j, entryWordSum cx W' none t j = w1 cx W x (c0 + j) := by
      intro j; unfold w1 entryWordSum; simp only [hW', hx]
    have hg := row_gain M cx W' none (c1 - c0) (r x) t htb hc hfin h0
    refine ⟨hg.1, ?_, fun _ j hj => ?_⟩
    · rw [if_pos hmem]
      have h2 := hg.2
      simp only [he] at h2
      exact h2
    · have h := (row_back M hfin).2 j hj (not_skip_none _ _) (stored_none hj)
      intro c hc'
      have := h c hc'
      simp only [hW', hx] at this
      exact ⟨this.1, fun l hl => by cases hl⟩

lemma addCol_good (M : ArithModel) (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ)
    (hlen : rows.length ≤ 2 ^ 16) (hc : c1 - c0 < 2 ^ 20) :
    Good (addColSums M cx W rows c0 c1 none)
      (fun x => if c0 ≤ x ∧ x < c1 then (rows.map fun i => w1 cx W i x).sum else 0)
      (fun _ => True) := by
  intro r x hfin h0
  unfold addColSums at hfin ⊢
  by_cases hx : c0 ≤ x ∧ x < c1
  · rw [if_pos hx] at hfin
    dsimp only
    rw [if_pos hx, if_pos hx]
    set W' : Words := fun i j c => W (rows.getD i 0) (c0 + j) c with hW'
    have hxc : c0 + (x - c0) = x := by omega
    have hg := col_gain M cx W' none rows.length (c1 - c0) (r x) (x - c0) (by omega)
      (lt_of_le_of_lt hlen (by norm_num)) hc hfin h0
    refine ⟨hg.1, ?_, trivial⟩
    have he : ∀ i, entryWordSum cx W' none i (x - c0) = w1 cx W (rows.getD i 0) x := by
      intro i; unfold w1 entryWordSum; simp only [hW', hxc]
    have h2 := hg.2
    simp only [he] at h2
    rwa [sum_getD rows (fun i => w1 cx W i x)] at h2
  · rw [if_neg hx] at hfin
    dsimp only
    rw [if_neg hx, if_neg hx]
    exact ⟨hfin, by rw [add_zero], trivial⟩

lemma toChunks_go_spec {α : Type*} (n : ℕ) (hn : 0 < n) :
    ∀ (xs : List α) (acc : Array α) (res : Array (List α)),
      1 ≤ acc.size → acc.size ≤ n →
      (∀ c ∈ res, 1 ≤ c.length ∧ c.length ≤ n) →
      (∀ c ∈ List.toChunks.go n xs acc res, 1 ≤ c.length ∧ c.length ≤ n) ∧
      (List.toChunks.go n xs acc res).flatten = res.toList.flatten ++ acc.toList ++ xs := by
  intro xs
  induction xs with
  | nil =>
    intro acc res h1 h2 hres
    unfold List.toChunks.go
    constructor
    · intro c hc
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hres c (by simpa using hc)
      · exact ⟨by simpa using h1, by simpa using h2⟩
    · simp
  | cons x xs ih =>
    intro acc res h1 h2 hres
    unfold List.toChunks.go
    split
    · next hfull =>
      have ⟨hmem, hflat⟩ := ih #[x] (res.push acc.toList) (by simp) (by simp; exact hn) (by
        intro c hc
        simp only [Array.mem_push] at hc
        rcases hc with hc | rfl
        · exact hres c hc
        · exact ⟨by simpa using h1, by simpa using h2⟩)
      exact ⟨hmem, by simpa [List.append_assoc] using hflat⟩
    · next hnf =>
      have hlt : acc.size < n := by
        simp only [beq_iff_eq] at hnf; omega
      have ⟨hmem, hflat⟩ := ih (acc.push x) res (by simp) (by simp; omega) hres
      exact ⟨hmem, by simpa [List.append_assoc] using hflat⟩

lemma toChunks_flatten {α : Type*} (l : List α) (n : ℕ) (hn : 0 < n) :
    (l.toChunks n).flatten = l := by
  unfold List.toChunks
  split
  · simp
  · exact (Nat.not_lt_zero _ hn).elim
  · next x xs _ =>
    have h := (toChunks_go_spec n hn xs #[x] #[] (by simp) (by simp; exact hn) (by simp)).2
    simpa using h

lemma le_sum_chunks (parts : List (List ℕ)) (x : ℕ) (S : ℝ) (hS : 0 ≤ S)
    (hx : x ∈ parts.flatten) :
    S ≤ (parts.map fun p => if x ∈ p then S else 0).sum := by
  obtain ⟨p, hp, hxp⟩ := List.mem_flatten.mp hx
  have hnn : ∀ y ∈ parts.map (fun p => if x ∈ p then S else 0), (0 : ℝ) ≤ y := by
    intro y hy
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    split_ifs
    · exact hS
    · exact le_refl _
  exact List.single_le_sum hnn S (List.mem_map.mpr ⟨p, hp, by rw [if_pos hxp]⟩)

lemma sum_flatten_map (parts : List (List ℕ)) (f : ℕ → ℝ) :
    (parts.flatten.map f).sum = (parts.map fun p => (p.map f).sum).sum := by
  induction parts with
  | nil => simp
  | cons p l ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

noncomputable def panelG (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 x : ℕ) : ℝ :=
  (if x ∈ rows then ∑ j ∈ Finset.range (c1 - c0), w1 cx W x (c0 + j) else 0) +
    (if c0 ≤ x ∧ x < c1 then (rows.map fun i => w1 cx W i x).sum else 0)

def panelQ (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 x : ℕ) : Prop :=
  x ∈ rows → ∀ j < c1 - c0, FinE cx W none x (c0 + j)

lemma list_sum_nonneg' {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ a, 0 ≤ f a) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    exact h a

lemma panelG_nonneg (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 x : ℕ) :
    0 ≤ panelG cx W rows c0 c1 x := by
  unfold panelG
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
    · exact le_refl _
  · split_ifs
    · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
    · exact le_refl _

lemma panel_good (M : ArithModel) (cx : Bool) (W : Words) (step : ℕ) (hstep : 0 < step)
    (rows : List ℕ) (c0 c1 : ℕ) (hlen : rows.length ≤ 2 ^ 16) (hc : c1 - c0 < 2 ^ 20) :
    Good (addPanelSame M cx W step rows c0 c1) (panelG cx W rows c0 c1)
      (panelQ cx W rows c0 c1) := by
  have hfl := toChunks_flatten rows step hstep
  have hpart : ∀ p ∈ rows.toChunks step, p.length ≤ 2 ^ 16 := by
    intro p hp
    have h : p.Sublist (rows.toChunks step).flatten := List.sublist_flatten_of_mem hp
    rw [hfl] at h
    exact le_trans h.length_le hlen
  set op : List ℕ → (ℕ → Float64Val) → (ℕ → Float64Val) := fun p r =>
    addColSums M cx W p c0 c1 none (addRowSums M cx W p c0 c1 none r) with hop
  have hg : ∀ p ∈ rows.toChunks step, Good (op p) (panelG cx W p c0 c1) (panelQ cx W p c0 c1) := by
    intro p hp
    have h := good_comp (addRow_good M cx W p c0 c1 (hpart p hp) hc)
      (addCol_good M cx W p c0 c1 (hpart p hp) hc)
      (fun x => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
        · exact le_refl _)
    intro r x hf h0
    obtain ⟨a, b, c, -⟩ := h r x hf h0
    exact ⟨a, b, c⟩
  have hall := good_foldl op (fun p x => panelG cx W p c0 c1 x) (fun p x => panelQ cx W p c0 c1 x)
    (rows.toChunks step) hg (fun p _ x => panelG_nonneg _ _ _ _ _ _)
  intro r x hf h0
  obtain ⟨a, b, c⟩ := hall r x hf h0
  refine ⟨a, le_trans (add_le_add (le_refl (r x).val) ?_) b, fun hx => ?_⟩
  · have hsplit : ((rows.toChunks step).map fun p => panelG cx W p c0 c1 x).sum =
        ((rows.toChunks step).map fun p => if x ∈ p then
            ∑ j ∈ Finset.range (c1 - c0), w1 cx W x (c0 + j) else 0).sum +
        ((rows.toChunks step).map fun p => if c0 ≤ x ∧ x < c1 then
            (p.map fun i => w1 cx W i x).sum else 0).sum := by
      unfold panelG
      exact List.sum_map_add
    dsimp only
    rw [hsplit]
    unfold panelG
    refine add_le_add ?_ ?_
    · by_cases hx : x ∈ rows
      · rw [if_pos hx]
        exact le_sum_chunks _ _ _ (Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _) (by rwa [hfl])
      · rw [if_neg hx]
        refine List.sum_nonneg fun y hy => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
        · exact le_refl _
    · by_cases hx : c0 ≤ x ∧ x < c1
      · simp only [if_pos hx]
        rw [← sum_flatten_map, hfl]
      · simp only [if_neg hx]
        simp
  · have hx' : x ∈ (rows.toChunks step).flatten := by rwa [hfl]
    obtain ⟨p, hp, hxp⟩ := List.mem_flatten.mp hx'
    exact c p hp hxp

lemma mem_rowRange {a b x : ℕ} : x ∈ rowRange a b ↔ a ≤ x ∧ x < b := by
  unfold rowRange
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    omega
  · intro h
    exact ⟨x - a, List.mem_range.mpr (by omega), by omega⟩

lemma rowRange_length (a b : ℕ) : (rowRange a b).length = b - a := by
  simp [rowRange]

lemma rowRange_getD {a b t : ℕ} (h : t < b - a) : (rowRange a b).getD t 0 = a + t := by
  unfold rowRange
  simp [List.getD_eq_getElem?_getD, h]

lemma placeOf_rowRange {a b x : ℕ} (h : a ≤ x ∧ x < b) :
    placeOf (rowRange a b) x = some (x - a) := by
  cases hp : placeOf (rowRange a b) x with
  | none => exact absurd (mem_rowRange.mpr h) (placeOf_none hp)
  | some t =>
    obtain ⟨ht, hx⟩ := placeOf_some hp
    rw [rowRange_length] at ht
    rw [rowRange_getD ht] at hx
    congr 1
    omega

noncomputable def squareG (cx : Bool) (W : Words) (c0 c1 x : ℕ) : ℝ :=
  if c0 ≤ x ∧ x < c1 then
    (∑ j ∈ Finset.Ico c0 (x + 1), w1 cx W x j) + ∑ j ∈ Finset.Ico (x + 1) c1, w1 cx W j x
  else 0

def squareQ (cx : Bool) (W : Words) (c0 c1 x : ℕ) : Prop :=
  c0 ≤ x → x < c1 → ∀ j, c0 ≤ j → j ≤ x → FinE cx W none x j

lemma squareG_nonneg (cx : Bool) (W : Words) (c0 c1 x : ℕ) : 0 ≤ squareG cx W c0 c1 x := by
  unfold squareG
  split_ifs
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _)
      (Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _)
  · exact le_refl _

lemma filter_le_range {n t : ℕ} (h : t < n) :
    (Finset.range n).filter (· ≤ t) = Finset.range (t + 1) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma filter_lt_range (n t : ℕ) : (Finset.range n).filter (t < ·) = Finset.Ico (t + 1) n := by
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

lemma square_good (M : ArithModel) (cx : Bool) (W : Words) (c0 c1 : ℕ) (hc1 : c1 ≤ 2 ^ 16) :
    Good (addSquare M cx W c0 c1) (squareG cx W c0 c1) (squareQ cx W c0 c1) := by
  intro r x hfin h0
  by_cases hx : c0 ≤ x ∧ x < c1
  swap
  · have hrow : addSquare M cx W c0 c1 r x = r x := by
      unfold addSquare addColSums addRowSums
      rw [if_neg hx]
      cases hp : placeOf (rowRange c0 c1) x with
      | none => rfl
      | some t =>
        obtain ⟨ht, he⟩ := placeOf_some hp
        exact absurd (mem_rowRange.mp (he ▸ getD_mem ht)) hx
    rw [hrow] at hfin ⊢
    refine ⟨hfin, ?_, fun a b => absurd ⟨a, b⟩ hx⟩
    unfold squareG; rw [if_neg hx, add_zero]
  set W' : Words := fun i j c => W ((rowRange c0 c1).getD i 0) (c0 + j) c with hW'
  have heq : addSquare M cx W c0 c1 r x =
      absSumsSame M cx W' none (c1 - c0) none (some 0) (fun _ => r x) (x - c0) := by
    unfold addSquare addColSums addRowSums absSumsSame
    rw [if_pos hx, rowRange_length]
    simp only [placeOf_rowRange hx]
    rfl
  rw [heq] at hfin ⊢
  have hfr : (absSumsRow M cx W' none (c1 - c0) none (some 0) (r x) (x - c0)).IsFin :=
    col_back M hfin
  have hback := row_back M hfr
  have he : ∀ i j, i < c1 - c0 → entryWordSum cx W' none i j = w1 cx W (c0 + i) (c0 + j) := by
    intro i j hi
    unfold w1 entryWordSum
    simp only [hW', rowRange_getD hi]
  have ht : x - c0 < c1 - c0 := by omega
  have hxc : c0 + (x - c0) = x := by omega
  have hg := same_gain M cx W' none (c1 - c0) (fun _ => r x) (by omega)
    (fun _ _ => ⟨hback.1, h0 hback.1⟩) (x - c0) ht hfin
  refine ⟨hback.1, ?_, fun _ _ j hj0 hjx => ?_⟩
  · refine le_trans (le_of_eq ?_) hg
    unfold squareG
    rw [if_pos hx, filter_le_range ht, filter_lt_range, ← add_assoc]
    have e1 : ∑ j ∈ Finset.range (x - c0 + 1), entryWordSum cx W' none (x - c0) j =
        ∑ j ∈ Finset.Ico c0 (x + 1), w1 cx W x j := by
      rw [Finset.sum_Ico_eq_sum_range, show x + 1 - c0 = x - c0 + 1 by omega]
      exact Finset.sum_congr rfl fun j _ => by rw [he _ _ ht, hxc]
    have e2 : ∑ j ∈ Finset.Ico (x - c0 + 1) (c1 - c0), entryWordSum cx W' none j (x - c0) =
        ∑ j ∈ Finset.Ico (x + 1) c1, w1 cx W j x := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show c1 - c0 - (x - c0 + 1) = c1 - (x + 1) by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [he _ _ (by omega), hxc, show c0 + (x - c0 + 1 + j) = x + 1 + j by omega]
    rw [e1, e2]
  · have hsk := not_skip_tri (i := x - c0) (j := j - c0) (by omega) (by omega)
    have h := hback.2 (j - c0) (by omega) hsk (stored_tri (by omega) (by omega))
    intro c hc
    have h' := (h c hc).1
    simp only [hW', rowRange_getD ht, hxc, show c0 + (j - c0) = j by omega] at h'
    exact ⟨h', fun l hl => by cases hl⟩

end NSOrbit.LapRnd121Rows
