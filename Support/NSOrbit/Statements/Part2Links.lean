import Mathlib
import NSOrbit.Statements.Rnd2aA
import NSOrbit.Statements.RoundingSec3V2

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.Part2Links

private lemma coprimeDescending_inv (cands avoid : List ℕ) (count : ℕ) :
    let r := coprimeDescending cands count avoid
    (∀ x ∈ r, x ∈ cands ∧ ∀ q ∈ avoid, Nat.Coprime x q) ∧ r.Pairwise Nat.Coprime ∧ r.length ≤ count := by
  intro r
  have key : ∀ (l kept : List ℕ), (∀ x ∈ l, x ∈ cands) →
      (∀ x ∈ kept, x ∈ cands ∧ ∀ q ∈ avoid, Nat.Coprime x q) → kept.Pairwise Nat.Coprime → kept.length ≤ count →
      let r := l.foldl (fun kept n =>
        if kept.length = count then kept
        else if (avoid.all fun q => Nat.gcd n q == 1) && (kept.all fun q => Nat.gcd n q == 1) then kept ++ [n]
        else kept) kept
      (∀ x ∈ r, x ∈ cands ∧ ∀ q ∈ avoid, Nat.Coprime x q) ∧ r.Pairwise Nat.Coprime ∧ r.length ≤ count := by
    intro l
    induction l with
    | nil => intro kept _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons n l ih =>
      intro kept hl h1 h2 h3
      simp only [List.foldl_cons]
      have hl' : ∀ x ∈ l, x ∈ cands := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      split_ifs with ha hb
      · exact ih kept hl' h1 h2 h3
      · rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hb
        refine ih (kept ++ [n]) hl' ?_ ?_ ?_
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact h1 x hx
          · rw [List.mem_singleton] at hx; subst hx
            exact ⟨hl _ List.mem_cons_self, fun q hq => by simpa [Nat.Coprime] using hb.1 q hq⟩
        · rw [List.pairwise_append]
          refine ⟨h2, List.pairwise_singleton _ _, fun a ha' b hb' => ?_⟩
          rw [List.mem_singleton] at hb'; subst hb'
          have : Nat.Coprime b a := by simpa [Nat.Coprime] using hb.2 a ha'
          exact this.symm
        · simp only [List.length_append, List.length_singleton]; omega
      · exact ih kept hl' h1 h2 h3
  exact key cands [] (fun _ h => h) (by simp) List.Pairwise.nil (by simp)

private lemma root_spec (p : ℕ) (h : hasRootOfMinusOne p = true) :
    (squareRootOfMinusOne p * squareRootOfMinusOne p + 1) % p = 0 := by
  unfold hasRootOfMinusOne at h
  unfold squareRootOfMinusOne
  cases hf : (List.range p).find? (fun x => (x * x + 1) % p == 0) with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp h
    exact absurd hx' (hf x hx)
  | some y => simpa using List.find?_some hf

private lemma real_mem : ∀ x ∈ realModuli, 2 ≤ x ∧ x ≤ 256 := by
  intro x hx
  have h := ((coprimeDescending_inv _ _ _).1 x hx).1
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi; omega

private lemma split_mem : ∀ x ∈ splitModuli, 2 ≤ x ∧ x ≤ 256 ∧ x % 2 = 1 ∧ hasRootOfMinusOne x = true := by
  intro x hx
  have h := ((coprimeDescending_inv _ _ _).1 x hx).1
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
  rw [List.mem_range] at hi
  exact ⟨by omega, by omega, by omega, h2⟩

private lemma inert_mem : ∀ x ∈ inertModuli, 2 ≤ x ∧ x ≤ 256 := by
  intro x hx
  have h := ((coprimeDescending_inv _ _ _).1 x hx).1
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi; omega

private def step (best : Option (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  match best with
  | none => some t
  | some s => if tripleLt t s then some t else some s

private lemma fold_min (l : List (ℕ × ℕ × ℕ)) : ∀ (init : Option (ℕ × ℕ × ℕ)) (r : ℕ × ℕ × ℕ),
    l.foldl step init = some r →
    (r ∈ l ∨ init = some r) ∧ (∀ t ∈ l, r.1 ≤ t.1) ∧ (∀ s, init = some s → r.1 ≤ s.1) := by
  induction l with
  | nil =>
    intro init r h
    simp only [List.foldl_nil] at h
    exact ⟨Or.inr h, by simp, fun s hs => by rw [hs] at h; injection h with h; rw [h]⟩
  | cons t l ih =>
    intro init r h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ r h
    have hstep : ∃ u, step init t = some u ∧ (u = t ∨ init = some u) ∧ u.1 ≤ t.1 ∧ (∀ s, init = some s → u.1 ≤ s.1) := by
      cases init with
      | none => exact ⟨t, rfl, Or.inl rfl, le_rfl, by simp⟩
      | some s =>
        by_cases hlt : tripleLt t s = true
        · refine ⟨t, by simp [step, hlt], Or.inl rfl, le_rfl, fun s' hs' => ?_⟩
          injection hs' with hs'; subst hs'
          simp only [tripleLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hlt
          omega
        · refine ⟨s, by simp [step, hlt], Or.inr rfl, ?_, fun s' hs' => by injection hs' with hs'; rw [hs']⟩
          simp only [tripleLt, Bool.or_eq_true, decide_eq_true_eq, not_or] at hlt
          omega
    obtain ⟨u, hu, hu1, hu2, hu3⟩ := hstep
    have hru : r.1 ≤ u.1 := h3 u hu
    refine ⟨?_, ?_, fun s hs => le_trans hru (hu3 s hs)⟩
    · rcases h1 with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · rw [hu] at h1; injection h1 with h1
        rcases hu1 with h4 | h4
        · left; rw [← h1, h4]; exact List.mem_cons_self
        · right; rw [← h1]; exact h4
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact le_trans hru hu2
      · exact h2 t' ht'

private lemma prefix_succ (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 256) (a : ℕ) :
    prefixProduct l (a + 1) ≤ 256 * prefixProduct l a := by
  unfold prefixProduct
  by_cases h : a < l.length
  · rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.prod_append, List.prod_singleton, mul_comm 256]
    exact Nat.mul_le_mul_left _ (hl _ (List.getElem_mem h))
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    omega

private lemma size_digits (P : ℕ) (bits : ℕ) (hb : bits ≤ 248)
    (h : P < 256 * (2 ^ (bits + 9) + 2 ^ (bits + 9 - 20)) ∨ P = 1) :
    max 2 (ceilDiv (Nat.size P) 38) ≤ 7 := by
  have hP : P < 2 ^ 266 := by
    rcases h with h | rfl
    · have h1 : 2 ^ (bits + 9 - 20) ≤ 2 ^ (bits + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (bits + 9) ≤ 2 ^ 257 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : ∀ n : ℕ, 256 * (2 ^ n + 2 ^ n) = 2 ^ (n + 9) := fun n => by rw [pow_add]; ring
      have h4 := h3 257
      rw [show 257 + 9 = 266 from rfl] at h4
      omega
    · exact Nat.one_lt_two_pow (by norm_num)
  have := Nat.size_le.mpr hP
  unfold ceilDiv; omega

theorem moduliPlan_kindsOK_tests (bits : ℕ) (cplx : Bool) (P : ModuliPlan) (h : moduliPlan bits cplx = some P) :
    P.KindsOK ∧ (bits ≤ 248 → P.Tests) := by
  unfold moduliPlan at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold chooseModuli at hl
  cases cplx
  · simp only [if_true] at hl
    obtain ⟨count, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
    have hsub : ∀ p ∈ realModuli.take count, 2 ≤ p ∧ p ≤ 256 := fun p hp => real_mem p (List.mem_of_mem_take hp)
    refine ⟨?_, fun hb => ?_⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hsub p hp).1, fun _ => rfl, fun h => (Bool.false_ne_true h).elim, fun h => (Nat.zero_ne_one h).elim⟩
    · have hfst : ((realModuli.take count).map fun p => (p, 0)).map Prod.fst = realModuli.take count := by
        simp [List.map_map, Function.comp_def]
      have hlen : realModuli.length ≤ 40 := (coprimeDescending_inv _ _ _).2.2
      have hlen' : (realModuli.take count).length ≤ 40 := by rw [List.length_take]; omega
      have hneed : 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤ prefixProduct realModuli count := by
        simpa using List.find?_some hf
      have hprod : (realModuli.take count).prod < 256 * (2 ^ (bits + 9) + 2 ^ (bits + 9 - 20)) ∨
          (realModuli.take count).prod = 1 := by
        cases count with
        | zero => right; simp
        | succ c =>
          left
          have hc : ¬ (2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤ prefixProduct realModuli c) := by
            intro hc
            obtain ⟨_, i, hi, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
            rw [List.getElem_range] at hget
            have := hmin c (by omega)
            rw [List.getElem_range] at this
            simp at this
            exact absurd hc (not_le.mpr this)
          have := prefix_succ realModuli (fun x hx => (real_mem x hx).2) c
          unfold prefixProduct at this hc
          omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfst]; exact (coprimeDescending_inv _ _ _).2.1.sublist (List.take_sublist _ _)
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hsub p hp).2
      · simp only [ModuliPlan.nMod, List.length_map]; omega
      · simp only [ModuliPlan.product, hfst]
        rw [show bits - 11 = bits + 9 - 20 by omega]; exact hneed
      · simp only [List.map_map, Function.comp_def]
        have := List.sum_le_card_nsmul ((realModuli.take count).map fun p => p * (0 + 1)) 256
          (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; have := (hsub p hp).2; omega)
        rw [List.length_map, smul_eq_mul] at this
        omega
      · simp only [ModuliPlan.nDigits, ModuliPlan.product, hfst]
        exact size_digits _ bits hb hprod
  · simp only [Bool.true_eq_false, if_false] at hl
    obtain ⟨t, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
    have hs : ∀ p ∈ splitModuli.take t.2.1, 2 ≤ p ∧ p ≤ 256 ∧ p % 2 = 1 ∧ hasRootOfMinusOne p = true :=
      fun p hp => split_mem p (List.mem_of_mem_take hp)
    have hi : ∀ p ∈ inertModuli.take t.2.2, 2 ≤ p ∧ p ≤ 256 := fun p hp => inert_mem p (List.mem_of_mem_take hp)
    refine ⟨?_, fun hb => ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ⟨(hs p hp).1, fun h => (Bool.false_ne_true h.symm).elim, fun _ => Or.inl rfl,
          fun _ => ⟨(hs p hp).2.2.1, root_spec p (hs p hp).2.2.2⟩⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ⟨(hi p hp).1, fun h => (Bool.false_ne_true h.symm).elim, fun _ => Or.inr rfl,
          fun h => by simp at h⟩
    · have hfst : (((splitModuli.take t.2.1).map fun p => (p, 1)) ++ ((inertModuli.take t.2.2).map fun p => (p, 2))).map Prod.fst
          = splitModuli.take t.2.1 ++ inertModuli.take t.2.2 := by
        simp [List.map_map, Function.comp_def]
      have hls : splitModuli.length ≤ 22 := (coprimeDescending_inv _ _ _).2.2
      have hli : inertModuli.length ≤ 18 := (coprimeDescending_inv _ _ _).2.2
      have hls' : (splitModuli.take t.2.1).length ≤ 22 := by rw [List.length_take]; omega
      have hli' : (inertModuli.take t.2.2).length ≤ 18 := by rw [List.length_take]; omega
      have hmin := fold_min _ none t hf
      obtain ⟨hmem, hle, _⟩ := hmin
      have hmem := hmem.resolve_right (by simp)
      obtain ⟨hmem1, hneed⟩ := List.mem_filter.mp hmem
      rw [decide_eq_true_eq] at hneed
      obtain ⟨a, ha, hmem2⟩ := List.mem_flatMap.mp hmem1
      obtain ⟨b, hb', hab⟩ := List.mem_map.mp hmem2
      have ht1 : t.1 = 2 * a + 3 * b := by rw [← hab]
      have ht2 : t.2.1 = a := by rw [← hab]
      have ht3 : t.2.2 = b := by rw [← hab]
      rw [List.mem_range] at ha hb'
      have hsmall : ∀ a' b', a' < splitModuli.length + 1 → b' < inertModuli.length + 1 → 2 * a' + 3 * b' < t.1 →
          prefixProduct splitModuli a' * prefixProduct inertModuli b' < 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) := by
        intro a' b' ha' hb'' hlt
        by_contra hc
        have h9 : t.1 ≤ 2 * a' + 3 * b' := by
          refine hle (2 * a' + 3 * b', a', b') (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a', List.mem_range.mpr ha',
            List.mem_map.mpr ⟨b', List.mem_range.mpr hb'', rfl⟩⟩, ?_⟩)
          exact decide_eq_true (not_lt.mp hc)
        omega
      have hprod : prefixProduct splitModuli a * prefixProduct inertModuli b <
          256 * (2 ^ (bits + 9) + 2 ^ (bits + 9 - 20)) ∨ prefixProduct splitModuli a * prefixProduct inertModuli b = 1 := by
        cases a with
        | succ a =>
          left
          have h1 := hsmall a b (by omega) hb' (by omega)
          have h2 := Nat.mul_le_mul_right (prefixProduct inertModuli b)
            (prefix_succ splitModuli (fun x hx => (split_mem x hx).2.1) a)
          rw [Nat.mul_assoc] at h2
          omega
        | zero =>
          cases b with
          | zero => right; simp [prefixProduct]
          | succ b =>
            left
            have h1 := hsmall 0 b (by omega) (by omega) (by omega)
            have h2 := Nat.mul_le_mul_left (prefixProduct splitModuli 0)
              (prefix_succ inertModuli (fun x hx => (inert_mem x hx).2) b)
            rw [Nat.mul_left_comm] at h2
            omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfst, List.pairwise_append]
        refine ⟨(coprimeDescending_inv _ _ _).2.1.sublist (List.take_sublist _ _),
          (coprimeDescending_inv _ _ _).2.1.sublist (List.take_sublist _ _), fun x hx y hy => ?_⟩
        exact (((coprimeDescending_inv _ _ _).1 y (List.mem_of_mem_take hy)).2 x (List.mem_of_mem_take hx)).symm
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hs p hp).2.1
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hi p hp).2
      · simp only [ModuliPlan.nMod, List.length_append, List.length_map]; omega
      · simp only [ModuliPlan.product, hfst, List.prod_append]
        rw [show bits - 11 = bits + 9 - 20 by omega, ht2, ht3]; unfold prefixProduct at hneed; rw [ht2, ht3] at hneed; exact hneed
      · simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append]
        have h1 := List.sum_le_card_nsmul ((splitModuli.take t.2.1).map fun p => p * (1 + 1)) 512
          (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; have := (hs p hp).2.1; omega)
        have h2 := List.sum_le_card_nsmul ((inertModuli.take t.2.2).map fun p => p * (2 + 1)) 768
          (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; have := (hi p hp).2; omega)
        rw [List.length_map, smul_eq_mul] at h1 h2
        omega
      · simp only [ModuliPlan.nDigits, ModuliPlan.product, hfst, List.prod_append]
        rw [ht2, ht3]
        exact size_digits _ bits hb hprod

def swizzle (G nM nN tile : ℕ) : ℕ × ℕ :=
  let perGroup := G * nN
  let first := tile / perGroup * G
  let rows := min (nM - first) G
  (first + tile % perGroup % rows, tile % perGroup / rows)

def N01_SWIZZLE : Prop :=
  ∀ G nM nN : ℕ, 0 < G → Set.BijOn (swizzle G nM nN) (Set.Iio (nM * nN)) (Set.Iio nM ×ˢ Set.Iio nN)

def lowerSkip (diag : ℤ) (tm tn : ℕ) : Prop := (tn : ℤ) * 256 > (tm : ℤ) * 128 + 128 - 1 + diag

def crtReads (nr nc : ℕ) (diag : Option ℤ) (i j : ℕ) : Prop :=
  i < nr ∧ j < nc ∧ (match diag with | none => True | some d => (j : ℤ) ≤ i + d)

def N01_TILE_COVER : Prop :=
  ∀ (nr nc : ℕ) (diag : Option ℤ) (i j : ℕ), crtReads nr nc diag i j →
    i / 128 < ceilDiv nr 128 ∧ j / 256 < ceilDiv nc 256 ∧
    (∀ d, diag = some d → ¬ lowerSkip d (i / 128) (j / 256))

def kBlockStarts (K : ℕ) : List ℕ :=
  (List.range (ceilDiv K launchStep)).flatMap fun i =>
    (List.range (ceilDiv (min launchStep (K - i * launchStep)) 128)).map fun t => i * launchStep + t * 128

def N01_KSPLIT : Prop :=
  ∀ K : ℕ, 128 ∣ K → kBlockStarts K = (List.range (K / 128)).map (· * 128)

def superTops (na : ℕ) : List ℕ := (List.range (ceilDiv na 4096)).map (· * 4096)

def superWidth (cx : Bool) : ℕ := 8192 / nParts cx

def superTiles (na nb : ℕ) (cx lower : Bool) : List (ℕ × ℕ) :=
  (superTops na).flatMap fun top =>
    let colEnd := if lower then min nb (min na (top + 4096)) else nb
    (List.range (ceilDiv colEnd (superWidth cx))).map fun t => (top, t * superWidth cx)

def superReads (na nb : ℕ) (cx lower : Bool) (p : ℕ × ℕ) (i j : ℕ) : Prop :=
  let bottom := min na (p.1 + 4096)
  let colEnd := if lower then min nb bottom else nb
  let right := min colEnd (p.2 + superWidth cx)
  let diag : Option ℤ := if lower = true ∧ p.1 < right - 1 then some ((p.1 : ℤ) - (p.2 : ℤ)) else none
  p.1 ≤ i ∧ p.2 ≤ j ∧ crtReads (bottom - p.1) (right - p.2) diag (i - p.1) (j - p.2)

def N01_SUPER_COVER : Prop :=
  ∀ (na nb : ℕ) (cx lower : Bool) (i j : ℕ),
    (i < na ∧ j < nb ∧ (lower = true → j ≤ i) →
      ((superTiles na nb cx lower).filter fun p => decide (superReads na nb cx lower p i j)).length = 1) ∧
    (∀ p ∈ superTiles na nb cx lower, superReads na nb cx lower p i j →
      i < na ∧ j < nb ∧ (lower = true → j ≤ i))

def N01_BLOCK_COVER : Prop :=
  ∀ n B : ℕ, 0 < B → ∀ i < n,
    ∃! p : ℕ × ℕ, p.1 < ceilDiv n B ∧ p.2 < B ∧ p.1 * B + p.2 = i

def N01_CRT_COVER : Prop :=
  ∀ nr nc per : ℕ, 0 < per → ∀ i < nr, ∀ j < nc,
    let groups := ceilDiv nc per
    ∃! k : ℕ, k / groups = i ∧ (k % groups) * per ≤ j ∧ j < (k % groups) * per + per

def N01_RESIDUE_ROWS : Prop :=
  ∀ nr Kpad : ℕ, 128 ∣ Kpad →
    let V : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Prop := fun ⟨bx, by_, warp, lane, seg, e⟩ =>
      bx < ceilDiv nr 4 ∧ by_ < ceilDiv Kpad 512 ∧ warp < 4 ∧ lane < 32 ∧ seg < 4 ∧ e < 4 ∧
      4 * bx + warp < nr ∧ 4 * (lane + 32 * (4 * by_ + seg)) < Kpad
    let row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun ⟨bx, _, warp, _, _, _⟩ => 4 * bx + warp
    let idx : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun ⟨_, by_, _, lane, seg, e⟩ => 4 * (lane + 32 * (4 * by_ + seg)) + e
    (∀ r < nr, ∀ a < Kpad, ∃! t, V t ∧ row t = r ∧ idx t = a) ∧ (∀ t, V t → idx t < Kpad)

def tileLimit (lim : ℕ → ℤ) (m tm : ℕ) : ℤ := lim (min (128 * tm + 127) (m - 1))

def N01_LIMIT_COVER : Prop :=
  ∀ (lim : ℕ → ℤ) (m : ℕ), (∀ i j, i ≤ j → j < m → lim i ≤ lim j) →
    ∀ col0 i jj : ℕ, 256 ∣ col0 → i < m → ((col0 + jj : ℕ) : ℤ) < lim i →
      ¬ (tileLimit lim m (i / 128) ≤ ((col0 + jj / 256 * 256 : ℕ) : ℤ))

def ntTiles (na nb rows : ℕ) (lower : Bool) : List (ℕ × ℕ) :=
  ((List.range (ceilDiv nb rows)).map (· * rows)).flatMap fun c =>
    (((List.range (ceilDiv na rows)).map (· * rows)).filter fun r => !lower || decide (c ≤ r)).map fun r => (r, c)

def N02_TILING : Prop :=
  ∀ (na nb rows : ℕ) (lower : Bool), 0 < rows → ∀ i < na, ∀ j < nb, (lower = true → j ≤ i) →
    ((ntTiles na nb rows lower).filter fun p =>
      decide (p.1 ≤ i ∧ i < p.1 + rows ∧ p.2 ≤ j ∧ j < p.2 + rows)).length = 1

noncomputable def joinRad (M : ArithModel) (r0 r1 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn r0 r1) (f64 (1 + (2 : ℝ) ^ (-51 : ℤ)))

def N02_SPLIT : Prop :=
  ∀ (M : ArithModel) (K : ℕ) (x : ℕ → ℝ) (y : ℕ → ℂ) (q0 q1 : RealBall),
    ValidRealBall q0 (∑ k ∈ Finset.range K, x k * (y k).re) →
    ValidRealBall q1 (∑ k ∈ Finset.range K, x k * (y k).im) →
    (joinRad M q0.rad q1.rad).IsFin →
    ValidComplexBall ⟨q0.hi, q0.lo, q1.hi, q1.lo, joinRad M q0.rad q1.rad⟩
      (∑ k ∈ Finset.range K, (x k : ℂ) * y k)

def N10_PADDED_ZERO : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (R : Row) (bits : ℕ) (given : Option ℤ)
    (conj : Bool) (m k : ℕ),
    OutsideFactsV5 M Lb → P.Tests → P.KindsOK → P.cplx = R.cx →
    ToIntegersNoReport M Lb R bits given → R.inner ≤ k → k < padded128 R.inner → m < P.nMod →
    ∀ z ∈ (toIntegers M Lb R bits given false conj).residues P m k, z = 0 ∨ (P.modulus m : ℤ) ∣ z

def RND_110_PADDED : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan)
    (Ra Rb : Row) (ba bb : ℕ) (ga gb : Option ℤ) (conjB cx : Bool)
    (alpha : Float64Val) (sg : ℝ) (g : ℤ) (C : PairEntry),
    OutsideFactsV5 M Lb → P.Tests → P.KindsOK → P.cplx = cx →
    Ra.cx = cx → Rb.cx = cx → padded128 Ra.inner = padded128 Rb.inner →
    Ra.innerSign = 1 → Rb.innerSign = -1 → Rb.innerExp = Ra.innerExp →
    ToIntegersNoReport M Lb Ra ba ga → ToIntegersNoReport M Lb Rb bb gb →
    (sg = 1 ∨ sg = -1) → (-21 : ℤ) ≤ g → g ≤ 19 → alpha = f64 (sg * (2 : ℝ) ^ g) →
    let A := toIntegers M Lb Ra ba ga false false
    let B := toIntegers M Lb Rb bb gb false conjB
    let xa := A.residues P
    let xb := B.residues P
    ProductRequire P A B alpha →
    let Na := Rnd2aA.intEntry cx A.n
    let Nb := Rnd2aA.intEntryConj cx conjB B.n
    (∀ c, c < nParts cx →
      let Nc := Rnd2aA.dotIntPart (min Ra.inner Rb.inner) Na Nb (decide (c = 1))
      let out := productOfIntegers M Lb P A B xa xb alpha C c
      |(Nc : ℝ)| * (2 : ℝ) ^ (-A.rowExp) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
        |(Nc : ℝ)| * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
        (C c).1.IsFin ∧ (C c).2.IsFin ∧
        |(C c).1.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧ |(C c).2.val| ≤ (2 : ℝ) ^ (1000 : ℤ) ∧
        |(C c).2.val| ≤ |(C c).1.val| ∧ ¬ out.fail) →
    let (row1, col1, row2, col2) := errorBound M A B alpha
    let out0 := productOfIntegers M Lb P A B xa xb alpha C 0
    let out1 := productOfIntegers M Lb P A B xa xb alpha C 1
    let outC : ℂ :=
      if cx then ⟨out0.outHi.val + out0.outLo.val, out1.outHi.val + out1.outLo.val⟩
      else ((out0.outHi.val + out0.outLo.val : ℝ) : ℂ)
    let outHiC : ℂ :=
      if cx then ⟨out0.outHi.val, out1.outHi.val⟩ else (out0.outHi.val : ℂ)
    let cVal : ℂ :=
      if cx then ⟨(C 0).1.val + (C 0).2.val, (C 1).1.val + (C 1).2.val⟩
      else (((C 0).1.val + (C 0).2.val : ℝ) : ℂ)
    let c1Val : ℂ :=
      if cx then ⟨(C 0).1.val, (C 1).1.val⟩ else ((C 0).1.val : ℂ)
    let exactSum : ℂ :=
      ∑ k ∈ Finset.range (min Ra.inner Rb.inner),
        Rnd2aA.exactEntry Ra false k * Rnd2aA.exactEntry Rb conjB k
    row1.IsFin ∧ col1.IsFin ∧ row2.IsFin ∧ col2.IsFin ∧
      out0.outHi.IsFin ∧ out0.outLo.IsFin ∧
      (cx = true → out1.outHi.IsFin ∧ out1.outLo.IsFin) ∧
      ‖outC - (cVal + (alpha.val : ℂ) * exactSum)‖ ≤
        row1.val * col1.val + row2.val * col2.val +
          (2 : ℝ) ^ (-105 : ℤ) * ‖outHiC‖ + (2 : ℝ) ^ (-149 : ℤ) * ‖c1Val‖

theorem toIntegers_sign_irrelevant (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (K : ℕ)
    (hi : ℕ → Float64Val) (lo : Option (ℕ → Float64Val)) (bits : ℕ) (g : Option ℤ) (q c : Bool) :
    toIntegers M Lb ⟨cx, K, hi, lo, none, 1⟩ bits g q c = toIntegers M Lb ⟨cx, K, hi, lo, none, -1⟩ bits g q c := by
  rfl

noncomputable def ballRow (cx : Bool) (K : ℕ) (a : ℕ → ComplexBall) : Row :=
  ⟨cx, K,
   fun s => if cx then (if s % 2 = 0 then (a (s / 2)).hi else (a (s / 2)).ihi) else (a s).hi,
   some fun s => if cx then (if s % 2 = 0 then (a (s / 2)).lo else (a (s / 2)).ilo) else (a s).lo,
   none, 1⟩

def plainRow (K : ℕ) (v : ℕ → Float64Val) : Row := ⟨false, K, v, none, none, 1⟩

structure RowProductOK (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (Ra Rb : Row) (ba bb : ℕ) : Prop where
  noA : ToIntegersNoReport M Lb Ra ba none
  noB : ToIntegersNoReport M Lb Rb bb none
  req : ProductRequire P (toIntegers M Lb Ra ba none false false) (toIntegers M Lb Rb bb none false false) float64One
  back : ∀ c < nParts Ra.cx,
    let A := toIntegers M Lb Ra ba none false false
    let B := toIntegers M Lb Rb bb none false false
    let Nc := Rnd2aA.dotIntPart Ra.inner (Rnd2aA.intEntry Ra.cx A.n) (Rnd2aA.intEntryConj Ra.cx false B.n) (decide (c = 1))
    |(Nc : ℝ)| * (2 : ℝ) ^ (-A.rowExp) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
    |(Nc : ℝ)| * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) ≤ (2 : ℝ) ^ (900 : ℤ) ∧
    ¬ (productOfIntegers M Lb P A B (A.residues P) (B.residues P) float64One zeroEntry c).fail

noncomputable def prodWords (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (A B : RowInts) (c : ℕ) : CrtOut :=
  productOfIntegers M Lb P A B (A.residues P) (B.residues P) float64One zeroEntry c

def N07_INEQ : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (bits : ℕ) (cx : Bool) (P : ModuliPlan) (Ra Rb : Row) (ba bb : ℕ),
    OutsideFactsV5 M Lb → moduliPlan bits cx = some P → bits ≤ 248 →
    Ra.cx = cx → Rb.cx = cx → Ra.inner = Rb.inner → Ra.innerExp = none → Rb.innerExp = none →
    Ra.innerSign = 1 → Rb.innerSign = 1 → RowProductOK M Lb P Ra Rb ba bb →
    let A := toIntegers M Lb Ra ba none false false
    let B := toIntegers M Lb Rb bb none false false
    let o0 := prodWords M Lb P A B 0
    let o1 := prodWords M Lb P A B 1
    let E := errorBound M A B float64One
    let out : ℂ := ⟨o0.outHi.val + o0.outLo.val, if cx then o1.outHi.val + o1.outLo.val else 0⟩
    let outHi : ℂ := ⟨o0.outHi.val, if cx then o1.outHi.val else 0⟩
    E.1.IsFin ∧ E.2.1.IsFin ∧ E.2.2.1.IsFin ∧ E.2.2.2.IsFin ∧
    0 ≤ E.1.val ∧ 0 ≤ E.2.1.val ∧ 0 ≤ E.2.2.1.val ∧ 0 ≤ E.2.2.2.val ∧
    PartNormU o0.outHi o0.outLo ∧ (cx = true → PartNormU o1.outHi o1.outLo) ∧
    o0.outHi.IsFin ∧ o0.outLo.IsFin ∧ (cx = true → o1.outHi.IsFin ∧ o1.outLo.IsFin) ∧
    Real.sqrt (∑ k ∈ Finset.range Rb.inner, ‖Rnd2aA.exactEntry Rb false k‖ ^ 2) ≤ E.2.1.val ∧
    Real.sqrt (∑ k ∈ Finset.range Ra.inner, ‖Rnd2aA.exactEntry Ra false k‖ ^ 2) ≤ E.2.2.1.val ∧
    ‖out - ∑ k ∈ Finset.range Ra.inner, Rnd2aA.exactEntry Ra false k * Rnd2aA.exactEntry Rb false k‖ ≤
      E.1.val * E.2.1.val + E.2.2.1.val * E.2.2.2.val + (2 : ℝ) ^ (-105 : ℤ) * ‖outHi‖

def N07_RADNORM : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (K : ℕ) (v : ℕ → Float64Val),
    OutsideFactsV5 M Lb → (∀ k < K, (v k).IsFin → 0 ≤ (v k).val) → (rowNorm M Lb (plainRow K v)).IsFin →
    (∀ k < K, (v k).IsFin) ∧ 0 ≤ (rowNorm M Lb (plainRow K v)).val ∧
    Real.sqrt (∑ k ∈ Finset.range K, (v k).val ^ 2) ≤ (rowNorm M Lb (plainRow K v)).val

def RowValid (cx : Bool) (K : ℕ) (a : ℕ → ComplexBall) (x : ℕ → ℂ) : Prop :=
  ∀ k < K, if cx then ValidComplexBall (a k) (x k)
    else ValidRealBall ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
      (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero

def N07_RND29 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (bits : ℕ) (cx : Bool) (P : ModuliPlan) (K : ℕ)
    (a b : ℕ → ComplexBall) (x y : ℕ → ℂ) (sqrt2Up : Float64Val) (sq2 : ℝ) (hsq2 : IsFloat64 sq2),
    OutsideFactsV5 M Lb → moduliPlan (2 * bits) cx = some P → bits ≤ 124 →
    sqrt2Up = .finite sq2 hsq2 → Real.sqrt 2 ≤ sq2 →
    RowValid cx K a x → RowValid cx K b y →
    RowProductOK M Lb P (ballRow cx K a) (ballRow cx K b) bits bits →
    let A := toIntegers M Lb (ballRow cx K a) bits none false false
    let B := toIntegers M Lb (ballRow cx K b) bits none false false
    let o0 := prodWords M Lb P A B 0
    let o1 := prodWords M Lb P A B 1
    let E := errorBound M A B float64One
    let out := ballProductEntry M cx o0.outHi o0.outLo
      (if cx then o1.outHi else float64Zero) (if cx then o1.outLo else float64Zero)
      E.1 E.2.1 E.2.2.1 E.2.2.2
      (rowNorm M Lb (plainRow K fun k => (a k).rad)) (rowNorm M Lb (plainRow K fun k => (b k).rad)) sqrt2Up
    let Z : ℂ := ∑ k ∈ Finset.range K, x k * y k
    (if cx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

noncomputable def aPlus (M : ArithModel) (cx : Bool) (K : ℕ) (a : ℕ → ComplexBall) : ℕ → Float64Val := fun m =>
  if m < K then floorPositive (ballModulus M cx (a m).hi (a m).ihi)
  else floorPositive (M.mul_rn (a (m - K)).rad float64Pow2Pos100)
noncomputable def bPlus (M : ArithModel) (cx : Bool) (K : ℕ) (b : ℕ → ComplexBall) : ℕ → Float64Val := fun m =>
  if m < K then floorPositive (M.mul_rn (b m).rad float64Pow2Pos100)
  else floorPositive (M.mul_rn
    (M.add_rn (ballModulus M cx (b (m - K)).hi (b (m - K)).ihi) (b (m - K)).rad)
    float64OneAddPow2Neg50)

def N07_RND30 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (bits : ℕ) (cx : Bool) (P P40 : ModuliPlan) (K : ℕ)
    (a b : ℕ → ComplexBall) (x y : ℕ → ℂ) (sqrt2Up : Float64Val) (sq2 : ℝ) (hsq2 : IsFloat64 sq2),
    OutsideFactsV5 M Lb → moduliPlan (2 * bits) cx = some P → bits ≤ 124 → moduliPlan 80 false = some P40 →
    sqrt2Up = .finite sq2 hsq2 → Real.sqrt 2 ≤ sq2 →
    RowValid cx K a x → RowValid cx K b y →
    (∀ m < 2 * K, (aPlus M cx K a m).IsFin ∧ (bPlus M cx K b m).IsFin) →
    RowProductOK M Lb P (ballRow cx K a) (ballRow cx K b) bits bits →
    RowProductOK M Lb P40 (plainRow (2 * K) (aPlus M cx K a)) (plainRow (2 * K) (bPlus M cx K b)) 40 40 →
    let A := toIntegers M Lb (ballRow cx K a) bits none false false
    let B := toIntegers M Lb (ballRow cx K b) bits none false false
    let o0 := prodWords M Lb P A B 0
    let o1 := prodWords M Lb P A B 1
    let E := errorBound M A B float64One
    let RA := toIntegers M Lb (plainRow (2 * K) (aPlus M cx K a)) 40 none false false
    let RB := toIntegers M Lb (plainRow (2 * K) (bPlus M cx K b)) 40 none false false
    let F := errorBound M RA RB float64One
    let out := ballProductSharpEntry M cx o0.outHi o0.outLo
      (if cx then o1.outHi else float64Zero) (if cx then o1.outLo else float64Zero)
      E.1 E.2.1 E.2.2.1 E.2.2.2
      (prodWords M Lb P40 RA RB 0).outHi F.1 F.2.1 F.2.2.1 F.2.2.2 sqrt2Up
    let Z : ℂ := ∑ k ∈ Finset.range K, x k * y k
    (if cx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

end NSOrbit.Part2Links
