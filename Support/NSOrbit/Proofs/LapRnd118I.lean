import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.Rnd103Main
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.LapRnd118D
import NSOrbit.Proofs.LapRnd118G

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA
open NSOrbit.LapRnd118G (Chain)
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd118I

lemma pieces_spec (cut : Cut) (block : ℕ) (hb : 0 < block)
    (hcut : ∀ c0 c1 a0 a1, a0 ≤ a1 → Chain a0 a1 (cut c0 c1 a0 a1)) :
    ∀ (fuel c0 c1 c : ℕ), c0 ≤ c → c < c1 → c1 - c0 ≤ fuel →
      ∃ (init : List (ℕ × ℕ)) (b : ℕ × ℕ), piecesOf cut block fuel c0 c1 c = init ++ [b] ∧
        Chain c0 b.1 init ∧ b.1 ≤ c ∧ c < b.2 ∧ b.2 ≤ c1 ∧
        (∀ c', b.1 ≤ c' → c' < b.2 → piecesOf cut block fuel c0 c1 c' = init ++ [b]) ∧
        (∀ c', b.2 ≤ c' → c' < c1 → ∀ b',
          (piecesOf cut block fuel c0 c1 c').getLast? = some b' → b.2 ≤ b'.1) := by
  intro fuel
  induction fuel with
  | zero => intro c0 c1 c h0 h1 h2; omega
  | succ fuel ih =>
    intro c0 c1 c h0 h1 h2
    by_cases hle : c1 - c0 ≤ block
    · have hp : ∀ x, piecesOf cut block (fuel + 1) c0 c1 x = [(c0, c1)] := by
        intro x
        show (if c1 - c0 ≤ block then _ else _) = _
        rw [if_pos hle]
      refine ⟨[], (c0, c1), hp c, rfl, h0, h1, le_refl _, fun c' _ _ => hp c', fun c' h h' => ?_⟩
      exact absurd (lt_of_lt_of_le h' h) (lt_irrefl _)
    · have hm := NSOrbit.Rnd117Main.middleOf_bounds block c0 c1 hb (Nat.lt_of_not_ge hle)
      set mid := middleOf block c0 c1 with hmid
      have hp : ∀ x, piecesOf cut block (fuel + 1) c0 c1 x =
          if x < mid then piecesOf cut block fuel c0 mid x
          else cut mid c1 c0 mid ++ piecesOf cut block fuel mid c1 x := by
        intro x
        show (if c1 - c0 ≤ block then _ else _) = _
        rw [if_neg hle]
      have right : ∀ x, mid ≤ x → x < c1 → ∀ b',
          (piecesOf cut block (fuel + 1) c0 c1 x).getLast? = some b' →
          (piecesOf cut block fuel mid c1 x).getLast? = some b' ∧ mid ≤ b'.1 := by
        intro x hx hx1 b' hb'
        obtain ⟨init, b, he, hch, -⟩ := ih mid c1 x hx hx1 (by omega)
        rw [hp x, if_neg (by omega), he, ← List.append_assoc, List.getLast?_concat] at hb'
        rw [he, List.getLast?_concat]
        refine ⟨hb', ?_⟩
        injection hb' with hb'
        rw [← hb']
        exact NSOrbit.LapRnd118G.chain_le hch
      by_cases hc : c < mid
      · obtain ⟨init, b, he, hch, hb1, hb2, hb3, hsame, hdis⟩ := ih c0 mid c h0 hc (by omega)
        refine ⟨init, b, by rw [hp c, if_pos hc]; exact he, hch, hb1, hb2, by omega, ?_, ?_⟩
        · intro c' h1' h2'
          rw [hp c', if_pos (by omega)]
          exact hsame c' h1' h2'
        · intro c' h1' h2' b' hb'
          by_cases hc' : c' < mid
          · rw [hp c', if_pos hc'] at hb'
            exact hdis c' h1' hc' b' hb'
          · have h := (right c' (by omega) h2' b' hb').2
            omega
      · have hc' : mid ≤ c := Nat.le_of_not_lt hc
        obtain ⟨init, b, he, hch, hb1, hb2, hb3, hsame, hdis⟩ := ih mid c1 c hc' h1 (by omega)
        have hmb := NSOrbit.LapRnd118G.chain_le hch
        refine ⟨cut mid c1 c0 mid ++ init, b, ?_, ?_, hb1, hb2, hb3, ?_, ?_⟩
        · rw [hp c, if_neg hc, he, List.append_assoc]
        · exact NSOrbit.LapRnd118G.chain_append (hcut _ _ _ _ hm.1.le) hch
        · intro c' h1' h2'
          rw [hp c', if_neg (by omega), hsame c' h1' h2', List.append_assoc]
        · intro c' h1' h2' b' hb'
          have h := (right c' (by omega) h2' b' hb').1
          exact hdis c' h1' h2' b' h

lemma cutFR_chain (M : ArithModel) (nChan block mem : ℕ) (hb : 0 < block) :
    ∀ c0 c1 a0 a1, a0 ≤ a1 → Chain a0 a1 (cutFR M nChan block mem c0 c1 a0 a1) := by
  intro c0 c1 a0 a1 h
  exact NSOrbit.LapRnd118G.chain_cutRange a0 a1 _ (lt_of_lt_of_le hb (le_max_left _ _)) h

lemma real_ok : ∀ p ∈ realModuli, 2 ≤ p := by decide +kernel

lemma inert_ok : ∀ p ∈ inertModuli, 2 ≤ p := by decide +kernel

lemma split_ok : ∀ p ∈ splitModuli, 2 ≤ p ∧ p % 2 = 1 ∧
    (squareRootOfMinusOne p * squareRootOfMinusOne p + 1) % p = 0 := by decide +kernel

lemma plan_ok (bits : ℕ) (cx : Bool) (P : ModuliPlan) (h : moduliPlan bits cx = some P) :
    P.KindsOK ∧ P.bits = bits ∧ P.cplx = cx := by
  unfold moduliPlan at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨?_, rfl, rfl⟩
  intro x hx
  change x ∈ l at hx
  show 2 ≤ x.1 ∧ (cx = false → x.2 = 0) ∧ (cx = true → x.2 = 1 ∨ x.2 = 2) ∧
    (x.2 = 1 → x.1 % 2 = 1 ∧ (squareRootOfMinusOne x.1 * squareRootOfMinusOne x.1 + 1) % x.1 = 0)
  unfold chooseModuli at hl
  cases cx
  · rw [if_pos rfl, Option.map_eq_some_iff] at hl
    obtain ⟨count, -, rfl⟩ := hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h2 := real_ok p (List.mem_of_mem_take hp)
    exact ⟨h2, fun _ => rfl, fun h => (Bool.false_ne_true h).elim,
      fun h => absurd (show (0 : ℕ) = 1 from h) (by omega)⟩
  · rw [if_neg (by decide), Option.map_eq_some_iff] at hl
    obtain ⟨t, -, rfl⟩ := hl
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have h2 := split_ok p (List.mem_of_mem_take hp)
      exact ⟨h2.1, fun h => (Bool.false_ne_true h.symm).elim, fun _ => Or.inl rfl, fun _ => h2.2⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have h2 := inert_ok p (List.mem_of_mem_take hp)
      exact ⟨h2, fun h => (Bool.false_ne_true h.symm).elim, fun _ => Or.inr rfl,
        fun h => absurd (show (2 : ℕ) = 1 from h) (by omega)⟩

lemma negate_nil (c0 inner : ℕ) (x : ResidueRow) : negateColumns [] c0 inner x = x := by
  funext m k
  simp [negateColumns]

lemma n_congr (M : ArithModel) (Lb : ArithLibsV5) (R R2 : Row) (bits bits' : ℕ) (s : ℤ)
    (q cj q' cj' : Bool) (a a2 : ℕ) (f g : ℕ → Float64Val)
    (h1 : R.innerExp = none) (h2 : R2.innerExp = none) (hhi : R.hi a = R2.hi a2)
    (hlo : R.lo = some f) (hlo2 : R2.lo = some g) (hfg : f a = g a2) :
    (toIntegers M Lb R bits (some s) q cj).n a =
      (toIntegers M Lb R2 bits' (some s) q' cj').n a2 := by
  have e : ∀ (R : Row) (bits : ℕ) (q cj : Bool) (a : ℕ),
      (toIntegers M Lb R bits (some s) q cj).n a =
        (rowNearHi M R s a).n + (rowNearLo M R s a).n := fun _ _ _ _ _ => rfl
  rw [e, e]
  unfold rowNearHi rowNearLo Row.ex Row.shift
  rw [h1, h2, hlo, hlo2, hhi]
  simp only [hfg]

def cz (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

lemma sum_pairs (n : ℕ → ℤ) (K : ℕ) (cx : Bool) :
    ∑ k ∈ Finset.range K, ((((intEntry cx n k).1 : ℤ) : ℝ) ^ 2 + (((intEntry cx n k).2 : ℤ) : ℝ) ^ 2) =
      ∑ a ∈ Finset.range (K * nParts cx), ((n a : ℝ)) ^ 2 := by
  cases cx
  · simp [intEntry, nParts]
  · induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, show (k + 1) * nParts true = k * nParts true + 2 by
        simp [nParts]; ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [intEntry, nParts, mul_comm 2 k]
      ring

lemma conj_sq (cx : Bool) (n : ℕ → ℤ) (k : ℕ) :
    ((((intEntryConj cx cx n k).1 : ℤ) : ℝ) ^ 2 + (((intEntryConj cx cx n k).2 : ℤ) : ℝ) ^ 2) =
      ((((intEntry cx n k).1 : ℤ) : ℝ) ^ 2 + (((intEntry cx n k).2 : ℤ) : ℝ) ^ 2) := by
  cases cx <;> simp [intEntry, intEntryConj]

lemma dot_eq (cx : Bool) (K : ℕ) (m n : ℕ → ℤ) :
    (⟨(dotIntPart K (intEntry cx m) (intEntryConj cx cx n) false : ℝ),
      (dotIntPart K (intEntry cx m) (intEntryConj cx cx n) true : ℝ)⟩ : ℂ) =
      ∑ k ∈ Finset.range K, cz (intEntry cx m k) * conj (cz (intEntry cx n k)) := by
  apply Complex.ext
  · rw [Complex.re_sum]
    simp only [dotIntPart, Bool.false_eq_true, if_false]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    cases cx <;> simp [cz, intEntry, intEntryConj, Complex.mul_re]
  · rw [Complex.im_sum]
    simp only [dotIntPart, if_true]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    cases cx <;> simp [cz, intEntry, intEntryConj, Complex.mul_im]

theorem step_pair (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (cx : Bool)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK) (hPc : P.cplx = cx)
    (hPb : P.bits = 180) (Xa Xb : PairMat) (a b p0 q0 : ℕ)
    (hNRa : ToIntegersNoReport M Lb (pieceRow cx Xa a p0 q0) 90 (some 90))
    (hNRb : ToIntegersNoReport M Lb (pieceRow cx Xb b p0 q0) 90 (some 90))
    (qa qb : Bool) (A B : RowInts)
    (hA : A = toIntegers M Lb (pieceRow cx Xa a p0 q0) 90 (some 90) qa false)
    (hB : B = toIntegers M Lb (pieceRow cx Xb b p0 q0) 90 (some 90) qb cx)
    (FA FB : ℕ → ℂ)
    (hFA : ∀ t < q0 - p0, FA (p0 + t) = cz (intEntry cx A.n t) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ))
    (hFB : ∀ t < q0 - p0, FB (p0 + t) = cz (intEntry cx B.n t) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ))
    (C : PairEntry) (c : ℕ) (hc : c < nParts cx)
    (hC1 : (C c).1.IsFin) (hC2 : (C c).2.IsFin)
    (hC12 : |(C c).1.val + (C c).2.val| ≤ omegaMax + tw 970 - tw 940)
    (hCs : |(C c).2.val| ≤ tw 1000 ∨ |(C c).1.val| + |(C c).2.val| ≤ omegaMax + tw 970 - tw 940)
    (o : CrtOut)
    (ho : o = productOfIntegers M Lb P A B (A.residues P) (B.residues P) minusOne C c)
    (hfail : ¬ o.fail) (z : ℂ) (hz : z = ∑ j ∈ Finset.Ico p0 q0, FA j * conj (FB j))
    (zc : ℝ) (hzc : zc = if c = 0 then z.re else z.im) :
    ‖z‖ ≤ 1 ∧ o.outHi.IsFin ∧ o.outLo.IsFin ∧
      |o.outHi.val + o.outLo.val - (((C c).1.val + (C c).2.val) - zc)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |o.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |zc| + |(C c).1.val| + |(C c).2.val|) ∧
      |o.outLo.val| ≤ u * |o.outHi.val| := by
  set Ra := pieceRow cx Xa a p0 q0 with hRa
  set Rb := pieceRow cx Xb b p0 q0 with hRb
  set A0 := toIntegers M Lb Ra 90 (some 90) false false with hA0
  set B0 := toIntegers M Lb Rb 90 (some 90) false cx with hB0
  set K := q0 - p0 with hK
  have hAn : A.n = A0.n := by rw [hA]; rfl
  have hBn : B.n = B0.n := by rw [hB]; rfl
  have ho0 : o = productOfIntegers M Lb P A0 B0 (A0.residues P) (B0.residues P) float64One.neg C c := by
    rw [ho, hA, hB]; rfl

  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-180 : ℤ) := zpow_pos (by norm_num) _
  set N : ℂ := ⟨(dotIntPart K (intEntry cx A0.n) (intEntryConj cx cx B0.n) false : ℝ),
      (dotIntPart K (intEntry cx A0.n) (intEntryConj cx cx B0.n) true : ℝ)⟩ with hN
  have hzN : z = N * ((2 : ℝ) ^ (-180 : ℤ) : ℝ) := by
    rw [hz, hN, dot_eq, Finset.sum_mul, Finset.sum_Ico_eq_sum_range, ← hK]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [hFA t ht, hFB t ht, hAn, hBn, map_mul, Complex.conj_ofReal]
    have e : (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [← e]; ring

  have h102A := rnd_102 M Lb Ra 90 (some 90) false false hO (Or.inl rfl) hNRa
  have h102B := rnd_102 M Lb Rb 90 (some 90) false cx hO (Or.inl rfl) hNRb
  dsimp only at h102A h102B
  rw [← hA0] at h102A
  rw [← hB0] at h102B
  obtain ⟨-, -, -, -, -, ha0, ha1, -, -, haSq, -, -, -, -, -⟩ := h102A
  obtain ⟨-, -, -, -, -, hb0, hb1, -, -, hbSq, -, -, -, -, -⟩ := h102B
  have hNa : Ra.nVals = K * nParts cx := rfl
  have hNb : Rb.nVals = K * nParts cx := rfl
  have hNnorm : ‖N‖ ≤ (2 : ℝ) ^ (180 : ℕ) := by
    have h := LapRnd118D.dot_norm K (intEntry cx A0.n) (intEntryConj cx cx B0.n)
      A0.intNorm.val B0.intNorm.val ha0 hb0
      (by rw [sum_pairs, ← hNa]; exact haSq)
      (by
        refine le_trans (le_of_eq ?_) hbSq
        rw [hNb, ← sum_pairs]
        exact Finset.sum_congr rfl fun k _ => conj_sq _ _ _)
    refine h.trans ?_
    have e : (2 : ℝ) ^ (180 : ℕ) = (2 : ℝ) ^ (90 : ℕ) * (2 : ℝ) ^ (90 : ℕ) := by
      rw [← pow_add]
    rw [e]
    exact mul_le_mul ha1 hb1 hb0 (by positivity)
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hzN, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
    refine (mul_le_mul_of_nonneg_right hNnorm h2.le).trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  set Z : ℝ := -((dotIntPart K (intEntry cx A0.n) (intEntryConj cx cx B0.n)
    (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) with hZ
  have hc2 : c = 0 ∨ c = 1 := by
    have : nParts cx ≤ 2 := by cases cx <;> simp [nParts]
    omega
  have hZzc : Z = -zc := by
    rw [hzc, hzN, hZ]
    rcases hc2 with rfl | rfl
    · rw [if_pos rfl, Complex.re_mul_ofReal]
      simp [hN]
    · rw [if_neg (by omega), Complex.im_mul_ofReal]
      simp [hN]
  have h := LapRnd118D.row_pair M Lb P cx cx Ra Rb K C c hO hT hKinds hPc hPb rfl rfl rfl rfl
    (Or.inl rfl) (Or.inl rfl) hNRa hNRb hc hC1 hC2 hC12 hCs A0 B0 rfl rfl o ho0 hfail Z hZ
  obtain ⟨-, hf1, hf2, hbd, hlo⟩ := h
  refine ⟨hz1, hf1, hf2, ?_, hlo⟩
  rw [hZzc, abs_neg] at hbd
  rw [show (C c).1.val + (C c).2.val - zc = (C c).1.val + (C c).2.val + -zc by ring]
  exact hbd

end NSOrbit.LapRnd118I
