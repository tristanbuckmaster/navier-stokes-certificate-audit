import NSOrbit.Statements.Rnd2aB

namespace NSOrbit.Rnd117Main

open NSOrbit.Rnd2aDefs

lemma middleOf_bounds (block c0 c1 : ℕ) (hb : 0 < block) (hgt : block < c1 - c0) :
    c0 < middleOf block c0 c1 ∧ middleOf block c0 c1 < c1 := by
  unfold middleOf ceilDiv
  have hq : 2 ≤ (c1 - c0 + block - 1) / block := by
    have h1 : 2 * block ≤ c1 - c0 + block - 1 := by omega
    exact (Nat.le_div_iff_mul_le hb).2 h1
  have hhalf_pos : 1 ≤ ((c1 - c0 + block - 1) / block + 1) / 2 := by omega
  have hmul_pos : 0 < ((c1 - c0 + block - 1) / block + 1) / 2 * block :=
    Nat.mul_pos (by omega) hb
  have hlt_q : ((c1 - c0 + block - 1) / block + 1) / 2 < (c1 - c0 + block - 1) / block := by
    omega
  have hdiv_lt : (c1 - c0 + block - 1) / block * block < c1 - c0 + block := by
    exact Nat.div_mul_le_self (c1 - c0 + block - 1) block |>.trans_lt (by omega)
  have hhalf_le : ((c1 - c0 + block - 1) / block + 1) / 2 + 1 ≤ (c1 - c0 + block - 1) / block := by
    omega
  have hmul_lt : ((c1 - c0 + block - 1) / block + 1) / 2 * block < c1 - c0 := by
    have h1 : (((c1 - c0 + block - 1) / block + 1) / 2 + 1) * block ≤
        (c1 - c0 + block - 1) / block * block := Nat.mul_le_mul_right block hhalf_le
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  omega

lemma piecesOf_bounds (cut : Cut) (block : ℕ) :
    ∀ (fuel c0 c1 c : ℕ), 0 < block → c0 ≤ c → c < c1 → c1 - c0 ≤ fuel →
      1 ≤ (piecesOf cut block fuel c0 c1 c).length ∧
        (piecesOf cut block fuel c0 c1 c).length ≤ roundsOf cut block fuel c0 c1
  | 0, c0, c1, _, _, hc0, hc1, hfuel => by omega
  | fuel + 1, c0, c1, c, hb, hc0, hc1, hfuel => by
    unfold piecesOf roundsOf
    by_cases hle : c1 - c0 ≤ block
    · simp [hle]
    · simp only [hle, if_false]
      have hgt : block < c1 - c0 := Nat.lt_of_not_ge hle
      have ⟨hmid1, hmid2⟩ := middleOf_bounds block c0 c1 hb hgt
      by_cases hc : c < middleOf block c0 c1
      · simp only [hc, if_true]
        have ⟨h1, h2⟩ := piecesOf_bounds cut block fuel c0 (middleOf block c0 c1) c hb hc0 hc (by omega)
        exact ⟨h1, le_max_of_le_left h2⟩
      · simp only [hc, if_false, List.length_append]
        have ⟨h1, h2⟩ := piecesOf_bounds cut block fuel (middleOf block c0 c1) c1 c hb (by omega) hc1 (by omega)
        exact ⟨by omega, le_max_of_le_right (by omega)⟩

lemma cutRange_length_pos (a b w : ℕ) (hab : a < b) (hw : 0 < w) :
    1 ≤ (cutRange a b w).length := by
  unfold cutRange ceilDiv
  simp only [List.length_map, List.length_range]
  have h1 : w ≤ b - a + w - 1 := by omega
  exact (Nat.le_div_iff_mul_le hw).2 (by simpa using h1)

end NSOrbit.Rnd117Main

namespace NSOrbit

open NSOrbit.Rnd2aDefs

theorem rnd_117 : RND_117 := by
  refine ⟨?_, ?_, ?_⟩
  · intro cut block fuel c0 c1 c hb hc0 hc1 hfuel
    exact Rnd117Main.piecesOf_bounds cut block fuel c0 c1 c hb hc0 hc1 hfuel
  · intro M I hk1 hkn hb
    have hround_ge : roundsOf (I.elim M).cut I.block I.k 0 I.k ≤ I.rounds M := by
      unfold FrontInput.rounds
      dsimp only
      split_ifs <;> omega
    constructor
    · intro j hj
      have ⟨h1, h2⟩ := Rnd117Main.piecesOf_bounds (I.elim M).cut I.block I.k 0 I.k j hb (Nat.zero_le _) hj (by omega)
      exact ⟨h1, le_trans h2 hround_ge⟩
    · intro hlt
      have hne : I.n ≠ I.k := by omega
      have hround_rr : (I.piecesRR M).length ≤ I.rounds M := by
        unfold FrontInput.rounds
        simp [hne]
      have hpos : 1 ≤ (I.piecesRR M).length := by
        unfold FrontInput.piecesRR FrontInput.elim cutFR
        exact Rnd117Main.cutRange_length_pos 0 I.k _ (by omega) (by omega)
      exact ⟨hpos, hround_rr⟩
  · intro M I hk1 hkn hb
    have hround_ge : roundsOf cutFC I.block I.k 0 I.k ≤ I.rounds M := by
      unfold DenseInput.rounds
      dsimp only
      split_ifs <;> omega
    constructor
    · intro j hj
      have ⟨h1, h2⟩ := Rnd117Main.piecesOf_bounds cutFC I.block I.k 0 I.k j hb (Nat.zero_le _) hj (by omega)
      exact ⟨h1, le_trans h2 hround_ge⟩
    · intro hlt
      have hne : I.n ≠ I.k := by omega
      have hround_rr : (I.piecesRR M).length ≤ I.rounds M := by
        unfold DenseInput.rounds
        simp [hne]
      have hpos : 1 ≤ (I.piecesRR M).length := by
        unfold DenseInput.piecesRR
        exact Rnd117Main.cutRange_length_pos 0 I.k _ (by omega) (by omega)
      exact ⟨hpos, hround_rr⟩
