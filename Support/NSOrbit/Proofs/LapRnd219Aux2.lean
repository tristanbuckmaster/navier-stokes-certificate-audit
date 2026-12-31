import NSOrbit.Proofs.LapRnd219Aux1

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1

namespace NSOrbit.LapRnd219Aux2

lemma add_rn_comm (M : ArithModel) (a b : Float64Val) : M.add_rn a b = M.add_rn b a := by
  rw [M.add_rn_eq, M.add_rn_eq]
  cases a <;> cases b <;> simp [ieeeAdd, add_comm]

lemma roundRNVal_neg (M : ArithModel) (r : ℝ) :
    roundRNVal M.rn M.rn_mem (-r) = (roundRNVal M.rn M.rn_mem r).neg := by
  have hneg_rn : M.rn (-r) = -M.rn r := (rnd_01 M).1.2.1 r
  unfold roundRNVal
  have habs : |M.rn (-r)| = |M.rn r| := by rw [hneg_rn, abs_neg]
  by_cases hbd : |M.rn r| ≤ omegaMax
  · rw [dif_pos (by rwa [habs]), dif_pos hbd]
    simp only [Float64Val.neg]
    congr 1
  · rw [dif_neg (by rwa [habs]), dif_neg hbd]
    by_cases hpos : 0 < r
    · rw [if_neg (by linarith), if_pos hpos]; rfl
    · have hne : r ≠ 0 := by
        intro h0; subst h0; rw [rn_zero M, abs_zero] at hbd
        exact hbd (by simpa using RoundingBallsAux.isFloat64_zero.2)
      have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      rw [if_pos (by linarith), if_neg hpos]; rfl

lemma add_rn_sub_rn_eq_sumExactOrdered_snd (M : ArithModel) {a b s : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hs : s.IsFin) :
    M.add_rn (M.sub_rn a s) b = M.sub_rn b (M.sub_rn s a) := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      cases s with
      | finite sv hsv =>
        rw [M.add_rn_eq, M.sub_rn_eq, M.sub_rn_eq, M.sub_rn_eq]
        simp only [ieeeAdd, Float64Val.neg]
        have hneg_eq : roundRNVal M.rn M.rn_mem (sv + -av) =
            (roundRNVal M.rn M.rn_mem (av + -sv)).neg := by
          rw [show sv + -av = -(av + -sv) by ring]
          exact roundRNVal_neg M (av + -sv)
        rw [hneg_eq]
        cases roundRNVal M.rn M.rn_mem (av + -sv) with
        | finite x hx =>
          simp only [Float64Val.neg, ieeeAdd]; congr 1; ring
        | posInf => simp [Float64Val.neg]
        | negInf => simp [Float64Val.neg]
        | nan => simp [Float64Val.neg]
      | _ => simp [Float64Val.IsFin] at hs
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma fastTwoSum_ordered (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hord : |b.val| ≤ |a.val| ∨ a.val = 0)
    (ht_fin : (M.add_rn a b).IsFin) :
    let t := M.add_rn a b
    let e := M.add_rn (M.sub_rn a t) b
    e.IsFin ∧ t.val + e.val = a.val + b.val := by
  have h4 := (rnd_04 M a b).2 (by
    intro av hav bv hbv ha_eq hb_eq
    simpa [ha_eq, hb_eq, Float64Val.val] using hord)
  cases ha_eq : a with
  | finite av hav =>
    cases hb_eq : b with
    | finite bv hbv =>
      cases ht_eq : M.add_rn a b with
      | finite tv htv =>
        have he_fin : (sumExactOrdered M a b).2.IsFin :=
          h4.2.2 av hav bv hbv tv htv ha_eq hb_eq ht_eq
        have heq_e : M.add_rn (M.sub_rn a (M.add_rn a b)) b = (sumExactOrdered M a b).2 :=
          add_rn_sub_rn_eq_sumExactOrdered_snd M ha hb ht_fin
        dsimp only
        rw [← ha_eq, ← hb_eq, heq_e]
        refine ⟨he_fin, ?_⟩
        cases he_eq : (sumExactOrdered M a b).2 with
        | finite ev hev =>
          have hpair : sumExactOrdered M a b = (.finite tv htv, .finite ev hev) := by
            apply Prod.ext
            · simpa [sumExactOrdered] using ht_eq
            · exact he_eq
          obtain ⟨av', hav', bv', hbv', h1, h2, _, hsum, _⟩ := h4.2.1 tv htv ev hev hpair
          have h1 : av' = av := by rw [ha_eq] at h1; exact (Float64Val.finite.inj h1).symm
          have h2 : bv' = bv := by rw [hb_eq] at h2; exact (Float64Val.finite.inj h2).symm
          rw [h1, h2] at hsum
          rw [ht_eq, ha_eq, hb_eq]
          exact hsum
        | _ => simp [he_eq, Float64Val.IsFin] at he_fin
      | _ => simp [ht_eq, Float64Val.IsFin] at ht_fin
    | _ => simp [hb_eq, Float64Val.IsFin] at hb
  | _ => simp [ha_eq, Float64Val.IsFin] at ha

lemma sumPlain_fold_hasLower (M : ArithModel) (L : ArithLibsV5) :
    ∀ (xs : List FloatExpr) (s : FloatExpr) (S : ℝ),
      0 ≤ S → HasLower 0 S (s.num M L) →
      (∀ x ∈ xs, 0 ≤ x.num M L) →
      (xs.foldl (fun a x => a + x) s).InRange M L →
      HasLower xs.length (S + (xs.map fun x => x.num M L).sum)
        ((xs.foldl (fun a x => a + x) s).num M L)
  | [], s, S, hS, hs, _, _ => by simpa using hs
  | x :: xs, s, S, hS, hs, hxs, hinr => by
    have hstep_inr : ∀ (ys : List FloatExpr) (a : FloatExpr),
        (ys.foldl (fun a x => a + x) a).InRange M L → a.InRange M L := by
      intro ys
      induction ys with
      | nil => intro a h; exact h
      | cons y ys ih => intro a h; exact (ih (a + y) h).1
    have hadd_inr : (s + x).InRange M L := hstep_inr xs (s + x) hinr
    have hx_nn : 0 ≤ x.num M L := hxs x (List.mem_cons_self ..)
    have h1 : HasLower 1 (S + x.num M L) ((s + x).num M L) := by
      have hS_le : S ≤ s.num M L := by simpa [HasLower] using hs
      have hs_nn : 0 ≤ s.num M L := le_trans hS hS_le
      have hfin : (M.add_rn (s.eval M L) (x.eval M L)).IsFin := hadd_inr.2.2
      have h := hasLower_add_rn M hs_nn hx_nn hfin
      have hS_le' : S ≤ (s.eval M L).val := hS_le
      have hsum_le : S + x.num M L ≤ (s.eval M L).val + (x.eval M L).val := by
        change S + (x.eval M L).val ≤ _; linarith
      unfold HasLower at h ⊢
      exact le_trans (mul_le_mul_of_nonneg_left hsum_le (one_sub_u_pow_pos 1).le) h
    have hih := sumPlain_fold_hasLower M L xs (s + x) ((s + x).num M L)
      (hasLower_nonneg (add_nonneg hS hx_nn) h1) (hasLower_zero _)
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hinr
    have hcomp := hasLower_trans
      (hasLower_add (add_nonneg hS hx_nn)
        (List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩; exact hxs z (List.mem_cons_of_mem _ hz)))
        h1 (hasLower_zero _)) hih
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    rw [show xs.length + 1 = 1 + xs.length by omega,
      show S + (x.num M L + (xs.map fun x => x.num M L).sum) =
        (S + x.num M L) + (xs.map fun x => x.num M L).sum by ring]
    exact hcomp

lemma sumPlain_hasLower (M : ArithModel) (L : ArithLibsV5) (xs : List FloatExpr)
    (hxs : ∀ x ∈ xs, 0 ≤ x.num M L)
    (hinr : (sumPlain xs).InRange M L) :
    HasLower xs.length (xs.map fun x => x.num M L).sum ((sumPlain xs).num M L) := by
  have h := sumPlain_fold_hasLower M L xs 0 0 le_rfl
    (by simp [HasLower, FloatExpr.num, FloatExpr.eval, toFloat_val_exact M RoundingBallsAux.isFloat64_zero])
    hxs hinr
  simpa [sumPlain] using h

lemma sumStep_fold_inRange_fst {M : ArithModel} {L : ArithLibsV5} :
    ∀ (xs : List FloatExpr) (st : FloatExpr × FloatExpr),
      (xs.foldl sumStep st).1.InRange M L → st.1.InRange M L
  | [], st, h => h
  | x :: xs, st, h => (sumStep_fold_inRange_fst xs (sumStep st x) h).1

lemma sumStep_fold_inRange_snd {M : ArithModel} {L : ArithLibsV5} :
    ∀ (xs : List FloatExpr) (st : FloatExpr × FloatExpr),
      (xs.foldl sumStep st).2.InRange M L → st.2.InRange M L
  | [], st, h => h
  | x :: xs, st, h => (sumStep_fold_inRange_snd xs (sumStep st x) h).1

lemma sumCompensated_fold_inv (M : ArithModel) (L : ArithLibsV5) :
    ∀ (xs : List FloatExpr) (st : FloatExpr × FloatExpr) (k : ℕ) (S : ℝ),
      k + xs.length ≤ 2000 →
      0 ≤ S →
      0 ≤ st.1.num M L →
      st.1.num M L ≤ 2 * S →
      |st.2.num M L| ≤ 3 * (k : ℝ) * u * S →
      |st.1.num M L + st.2.num M L - S| ≤ 4 * (k : ℝ) ^ 2 * u ^ 2 * S →
      (∀ x ∈ xs, 0 ≤ x.num M L) →
      (xs.foldl sumStep st).1.InRange M L →
      (xs.foldl sumStep st).2.InRange M L →
      let st' := xs.foldl sumStep st
      let S' := S + (xs.map fun x => x.num M L).sum
      let k' := k + xs.length
      0 ≤ st'.1.num M L ∧
        st'.1.num M L ≤ 2 * S' ∧
        |st'.2.num M L| ≤ 3 * (k' : ℝ) * u * S' ∧
        |st'.1.num M L + st'.2.num M L - S'| ≤ 4 * (k' : ℝ) ^ 2 * u ^ 2 * S'
  | [], st, k, S, _, _, hs0, hs2, hc, herr, _, _, _ => by
    simpa using ⟨hs0, hs2, hc, herr⟩
  | x :: xs, st, k, S, hlen, hS, hs0, hs2, hc, herr, hxs, h1_inr, h2_inr => by
    simp only [List.length_cons] at hlen
    have hstep1_inr : (sumStep st x).1.InRange M L := sumStep_fold_inRange_fst xs (sumStep st x) h1_inr
    have hstep2_inr : (sumStep st x).2.InRange M L := sumStep_fold_inRange_snd xs (sumStep st x) h2_inr
    have hs_fin : (st.1.eval M L).IsFin := eval_isFin_of_inRange hstep1_inr.1
    have hx_fin : (x.eval M L).IsFin := eval_isFin_of_inRange hstep1_inr.2.1
    have ht_fin : ((sumStep st x).1.eval M L).IsFin := hstep1_inr.2.2
    have hc_fin : (st.2.eval M L).IsFin := eval_isFin_of_inRange hstep2_inr.1
    have hc'_fin : ((sumStep st x).2.eval M L).IsFin := hstep2_inr.2.2
    have hx_nn : 0 ≤ x.num M L := hxs x (List.mem_cons_self ..)
    set s := st.1.num M L
    set c := st.2.num M L
    set xv := x.num M L
    set t := (sumStep st x).1.num M L
    set c' := (sumStep st x).2.num M L
    set e := (FloatExpr.ifAbsGe st.1 x (st.1 - (st.1 + x) + x) (x - (st.1 + x) + st.1)).num M L
    have ht_eq : t = M.rn (s + xv) := add_rn_val M ht_fin
    have ht_nn : 0 ≤ t := by rw [ht_eq]; exact rn_nonneg M (add_nonneg hs0 hx_nn)
    have hsum_exact : t + e = s + xv := by
      change (M.add_rn (st.1.eval M L) (x.eval M L)).val +
        (if fle (x.eval M L).abs (st.1.eval M L).abs then
          M.add_rn (M.sub_rn (st.1.eval M L) (M.add_rn (st.1.eval M L) (x.eval M L))) (x.eval M L)
        else
          M.add_rn (M.sub_rn (x.eval M L) (M.add_rn (st.1.eval M L) (x.eval M L))) (st.1.eval M L)).val = s + xv
      split_ifs with hge
      · have hord : |(x.eval M L).val| ≤ |(st.1.eval M L).val| ∨ (st.1.eval M L).val = 0 := by
          left
          cases hx_eq : x.eval M L with
          | finite xv' hxv' =>
            cases hs_eq : st.1.eval M L with
            | finite sv' hsv' =>
              simp only [hx_eq, hs_eq, Float64Val.abs, fle, flt] at hge
              simp only [Float64Val.val]
              rcases hge with hlt | ⟨heq, _⟩
              · exact le_of_lt hlt
              · exact le_of_eq (Float64Val.finite.inj heq)
            | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
          | _ => simp [hx_eq, Float64Val.IsFin] at hx_fin
        exact (fastTwoSum_ordered M hs_fin hx_fin hord ht_fin).2
      · have hord : |(st.1.eval M L).val| ≤ |(x.eval M L).val| ∨ (x.eval M L).val = 0 := by
          left
          cases hx_eq : x.eval M L with
          | finite xv' hxv' =>
            cases hs_eq : st.1.eval M L with
            | finite sv' hsv' =>
              simp only [hx_eq, hs_eq, Float64Val.abs, fle, flt, not_or, not_lt] at hge
              exact hge.1
            | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
          | _ => simp [hx_eq, Float64Val.IsFin] at hx_fin
        have hcomm : M.add_rn (st.1.eval M L) (x.eval M L) = M.add_rn (x.eval M L) (st.1.eval M L) :=
          add_rn_comm M _ _
        rw [hcomm]
        have hf := (fastTwoSum_ordered M hx_fin hs_fin hord (by rwa [← hcomm])).2
        change (M.add_rn (x.eval M L) (st.1.eval M L)).val +
            (M.add_rn (M.sub_rn (x.eval M L) (M.add_rn (x.eval M L) (st.1.eval M L))) (st.1.eval M L)).val =
          (st.1.eval M L).val + (x.eval M L).val
        linarith
    have he_bd : |e| ≤ 2 * u * (S + xv) := by
      have he_eq : e = -(M.rn (s + xv) - (s + xv)) := by linarith
      rw [he_eq, abs_neg]
      cases hs_eq : st.1.eval M L with
      | finite sv' hsv' =>
        cases hx_eq : x.eval M L with
        | finite xv' hxv' =>
          have hrel := rn_add_rel_err M hsv'.1 hxv'.1
          have h1 : |M.rn (s + xv) - (s + xv)| ≤ u * |s + xv| := by
            simpa [s, xv, FloatExpr.num, hs_eq, hx_eq, Float64Val.val] using hrel
          rw [abs_of_nonneg (add_nonneg hs0 hx_nn)] at h1
          have h2 : s + xv ≤ 2 * (S + xv) := by linarith
          nlinarith [u_pos]
        | _ => simp [hx_eq, Float64Val.IsFin] at hx_fin
      | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
    have hc'_eq : c' = M.rn (c + e) := add_rn_val M hc'_fin
    have hc'_err : |c' - (c + e)| ≤ u * |c + e| := by
      rw [hc'_eq]
      have he_fin : (FloatExpr.ifAbsGe st.1 x (st.1 - (st.1 + x) + x) (x - (st.1 + x) + st.1)).eval M L |>.IsFin :=
        eval_isFin_of_inRange hstep2_inr.2.1
      cases hc_eq : st.2.eval M L with
      | finite cv' hcv' =>
        cases he_eq : (FloatExpr.ifAbsGe st.1 x (st.1 - (st.1 + x) + x) (x - (st.1 + x) + st.1)).eval M L with
        | finite ev' hev' =>
          have := rn_add_rel_err M hcv'.1 hev'.1
          simpa [c, e, FloatExpr.num, hc_eq, he_eq, Float64Val.val] using this
        | _ => simp [he_eq, Float64Val.IsFin] at he_fin
      | _ => simp [hc_eq, Float64Val.IsFin] at hc_fin
    have hce_abs : |c + e| ≤ (3 * (k : ℝ) + 2) * u * (S + xv) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hS_le : 3 * (k : ℝ) * u * S ≤ 3 * (k : ℝ) * u * (S + xv) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) u_pos.le)
      calc |c + e| ≤ |c| + |e| := abs_add_le c e
        _ ≤ 3 * (k : ℝ) * u * S + 2 * u * (S + xv) := add_le_add hc he_bd
        _ ≤ 3 * (k : ℝ) * u * (S + xv) + 2 * u * (S + xv) := add_le_add hS_le le_rfl
        _ = (3 * (k : ℝ) + 2) * u * (S + xv) := by ring
    have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
    have hk_le : (k : ℝ) ≤ 2000 := by exact_mod_cast (by omega : k ≤ 2000)
    have hS'_nn : 0 ≤ S + xv := add_nonneg hS hx_nn
    have hc'_bd : |c'| ≤ 3 * ((k + 1 : ℕ) : ℝ) * u * (S + xv) := by
      have h1 : |c'| ≤ (1 + u) * |c + e| := by
        have := abs_sub_abs_le_abs_sub c' (c + e)
        linarith
      have h2 : (1 + u) * (3 * (k : ℝ) + 2) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc |c'| ≤ (1 + u) * |c + e| := h1
        _ ≤ (1 + u) * ((3 * (k : ℝ) + 2) * u * (S + xv)) :=
            mul_le_mul_of_nonneg_left hce_abs (by linarith [u_pos])
        _ = ((1 + u) * (3 * (k : ℝ) + 2)) * (u * (S + xv)) := by ring
        _ ≤ (3 * ((k + 1 : ℕ) : ℝ)) * (u * (S + xv)) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg u_pos.le hS'_nn)
        _ = 3 * ((k + 1 : ℕ) : ℝ) * u * (S + xv) := by ring
    have herr'_bd : |t + c' - (S + xv)| ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 * (S + xv) := by
      have hsplit : t + c' - (S + xv) = (s + c - S) + (c' - (c + e)) := by linarith
      rw [hsplit]
      have h1 : |s + c - S| + |c' - (c + e)| ≤
          4 * (k : ℝ) ^ 2 * u ^ 2 * (S + xv) + (3 * (k : ℝ) + 2) * u ^ 2 * (S + xv) := by
        have hstep1 : 4 * (k : ℝ) ^ 2 * u ^ 2 * S ≤ 4 * (k : ℝ) ^ 2 * u ^ 2 * (S + xv) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hstep2 : u * |c + e| ≤ (3 * (k : ℝ) + 2) * u ^ 2 * (S + xv) := by
          have := mul_le_mul_of_nonneg_left hce_abs u_pos.le
          linarith
        linarith
      have h2 : 4 * (k : ℝ) ^ 2 + (3 * (k : ℝ) + 2) ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : (4 * (k : ℝ) ^ 2 + (3 * (k : ℝ) + 2)) * (u ^ 2 * (S + xv)) ≤
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (u ^ 2 * (S + xv)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg u) hS'_nn)
      calc |(s + c - S) + (c' - (c + e))|
          ≤ |s + c - S| + |c' - (c + e)| := abs_add_le _ _
        _ ≤ _ := h1
        _ = (4 * (k : ℝ) ^ 2 + (3 * (k : ℝ) + 2)) * (u ^ 2 * (S + xv)) := by ring
        _ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (u ^ 2 * (S + xv)) := h3
        _ = 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 * (S + xv) := by ring
    have ht_le_2 : t ≤ 2 * (S + xv) := by
      have h1 : t ≤ (S + xv) + |t + c' - (S + xv)| + |c'| := by
        have := le_abs_self (t + c' - (S + xv))
        have := neg_le_abs c'
        linarith
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2000 := by exact_mod_cast (by omega : k + 1 ≤ 2000)
      have hc_sm : 3 * ((k + 1 : ℕ) : ℝ) * u + 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 ≤ 1 := by
        have h1' : ((k + 1 : ℕ) : ℝ) * u ≤ 2000 * ((1 : ℝ) / 10 ^ 10) :=
          mul_le_mul hk1 hu_sm u_pos.le (by norm_num)
        have h2' : 0 ≤ ((k + 1 : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg (k + 1)) u_pos.le
        nlinarith
      have : (3 * ((k + 1 : ℕ) : ℝ) * u + 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2) * (S + xv) ≤
          1 * (S + xv) := mul_le_mul_of_nonneg_right hc_sm hS'_nn
      linarith
    have hih := sumCompensated_fold_inv M L xs (sumStep st x) (k + 1) (S + xv)
      (by omega) hS'_nn ht_nn ht_le_2 hc'_bd herr'_bd
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) h1_inr h2_inr
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    have hkeq : k + 1 + xs.length = k + (xs.length + 1) := by omega
    have hSeq : S + xv + (xs.map fun x => x.num M L).sum =
        S + (xv + (xs.map fun x => x.num M L).sum) := by ring
    rwa [hkeq, hSeq] at hih

lemma sumCompensated_hasLower (M : ArithModel) (L : ArithLibsV5) (xs : List FloatExpr)
    (hlen : xs.length ≤ 2000)
    (hxs : ∀ x ∈ xs, 0 ≤ x.num M L)
    (hinr : (sumCompensated xs).InRange M L) :
    HasLower 3 (xs.map fun x => x.num M L).sum ((sumCompensated xs).num M L) := by
  set st := xs.foldl sumStep (0, 0)
  have hS_nn : 0 ≤ (xs.map fun x => x.num M L).sum :=
    List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩; exact hxs z hz)
  set S := (xs.map fun x => x.num M L).sum
  have h0_eq : ((0 : FloatExpr).num M L) = 0 := by
    change (toFloat M ((0 : ℕ) : ℝ)).val = 0
    rw [Nat.cast_zero, toFloat_val_exact M RoundingBallsAux.isFloat64_zero]
  have hc_inr : st.2.InRange M L := hinr.1
  have hbranch := hinr.2
  have hfin_s : st.1.InRange M L := by
    split_ifs at hbranch with ht
    · exact hbranch.1
    · exact hbranch
  have hinv := sumCompensated_fold_inv M L xs (0, 0) 0 0 (by omega) le_rfl
    (by rw [h0_eq]) (by rw [h0_eq]; norm_num) (by simp [h0_eq]) (by simp [h0_eq])
    hxs hfin_s hc_inr
  simp only [zero_add] at hinv
  have ⟨_, _, _, herr⟩ := hinv
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have hn_le : (xs.length : ℝ) ≤ 2000 := by exact_mod_cast hlen
  have hnu_sm : 4 * (xs.length : ℝ) ^ 2 * u ≤ (1 : ℝ) / 2 := by
    have h1 : (xs.length : ℝ) ^ 2 * u ≤ 2000 ^ 2 * ((1 : ℝ) / 10 ^ 10) := by
      have : (xs.length : ℝ) ^ 2 ≤ 2000 ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) xs.length]
      nlinarith [u_pos]
    linarith
  have h1_3u : (1 - u) ^ 3 ≤ 1 - 2 * u := by
    have h3 : (1 - u) ^ 3 = 1 - 3 * u + 3 * u ^ 2 - u ^ 3 := by ring
    have hsq : 3 * u ^ 2 ≤ u := by nlinarith [u_pos, hu_sm]
    rw [h3]; linarith [pow_nonneg u_pos.le 3]
  have hfinal_err : |(sumCompensated xs).num M L - S| ≤ 2 * u * S := by
    change |(if truthy (st.2.eval M L) then M.add_rn (st.1.eval M L) (st.2.eval M L) else st.1.eval M L).val - S| ≤ _
    have h4n2 : 4 * (xs.length : ℝ) ^ 2 * u ^ 2 * S ≤ (u / 2) * S := by
      have hm := mul_le_mul_of_nonneg_right hnu_sm (mul_nonneg u_pos.le hS_nn)
      linarith
    split_ifs with ht
    · have hadd_fin : (M.add_rn (st.1.eval M L) (st.2.eval M L)).IsFin := by
        rw [if_pos ht] at hbranch; exact hbranch.2.2
      rw [add_rn_val M hadd_fin]
      have hs_fin := eval_isFin_of_inRange hfin_s
      have hc_fin := eval_isFin_of_inRange hc_inr
      cases hs_eq : st.1.eval M L with
      | finite sv hsv =>
        cases hc_eq : st.2.eval M L with
        | finite cv hcv =>
          have hrel := rn_add_rel_err M hsv.1 hcv.1
          have hrel' : |M.rn (st.1.num M L + st.2.num M L) - (st.1.num M L + st.2.num M L)| ≤
              u * |st.1.num M L + st.2.num M L| := by
            simpa [FloatExpr.num, hs_eq, hc_eq, Float64Val.val] using hrel
          have hsc_abs : |st.1.num M L + st.2.num M L| ≤ (1 + u / 2) * S := by
            have := abs_sub_abs_le_abs_sub (st.1.num M L + st.2.num M L) S
            rw [abs_of_nonneg hS_nn] at this
            linarith
          have herr' : |sv + cv - S| ≤ 4 * (xs.length : ℝ) ^ 2 * u ^ 2 * S := by
            have h := herr
            change |((st.1.eval M L).val + (st.2.eval M L).val) - S| ≤ _ at h
            rw [hs_eq, hc_eq] at h; exact h
          have hsc_abs' : |sv + cv| ≤ (1 + u / 2) * S := by
            have h := hsc_abs
            change |(st.1.eval M L).val + (st.2.eval M L).val| ≤ _ at h
            rw [hs_eq, hc_eq] at h; exact h
          have hsum_bd : |M.rn (sv + cv) - S| ≤ u * |sv + cv| + |sv + cv - S| := by
            have htri := abs_sub_le (M.rn (sv + cv)) (sv + cv) S
            linarith [hrel]
          have h1 : u * |sv + cv| ≤ u * (1 + u / 2) * S := by
            have := mul_le_mul_of_nonneg_left hsc_abs' u_pos.le
            linarith
          have h3 : u * (1 + u / 2) + u / 2 ≤ 2 * u := by
            have : u ^ 2 ≤ u := by nlinarith [u_pos, hu_sm]
            linarith
          have h3S : (u * (1 + u / 2) + u / 2) * S ≤ 2 * u * S :=
            mul_le_mul_of_nonneg_right h3 hS_nn
          have hgoal : |M.rn (sv + cv) - S| ≤ 2 * u * S := by linarith
          exact hgoal
        | _ => simp [hc_eq, Float64Val.IsFin] at hc_fin
      | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
    · have hc0 : st.2.num M L = 0 := by
        have hc_fin := eval_isFin_of_inRange hc_inr
        by_contra hne
        exact ht ((truthy_iff_ne_zero hc_fin).mpr hne)
      rw [hc0, add_zero] at herr
      have : (u / 2) * S ≤ 2 * u * S := mul_le_mul_of_nonneg_right (by linarith [u_pos]) hS_nn
      exact le_trans herr (le_trans h4n2 this)
  unfold HasLower
  have : (1 - 2 * u) * S ≤ (sumCompensated xs).num M L := by linarith [(abs_le.mp hfinal_err).1]
  exact le_trans (mul_le_mul_of_nonneg_right h1_3u hS_nn) this

lemma pySum_hasLower (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (xs : List FloatExpr)
    (hlen : xs.length ≤ 2000)
    (hxs : ∀ x ∈ xs, 0 ≤ x.num M L)
    (hinr : (pySum cs xs).InRange M L) :
    HasLower (max xs.length 3) (xs.map fun x => x.num M L).sum ((pySum cs xs).num M L) := by
  have hS_nn : 0 ≤ (xs.map fun x => x.num M L).sum :=
    List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩; exact hxs z hz)
  cases cs with
  | false =>
    exact hasLower_mono hS_nn (le_max_left _ _) (sumPlain_hasLower M L xs hxs hinr)
  | true =>
    exact hasLower_mono hS_nn (le_max_right _ _) (sumCompensated_hasLower M L xs hlen hxs hinr)

lemma pySum_inRange_elems {M : ArithModel} {L : ArithLibsV5} {cs : Bool}
    {xs : List FloatExpr} (hinr : (pySum cs xs).InRange M L) :
    ∀ x ∈ xs, x.InRange M L := by
  intro x hx
  cases cs with
  | false =>
    have haux : ∀ (ys : List FloatExpr) (s : FloatExpr),
        (ys.foldl (fun a y => a + y) s).InRange M L → ∀ y ∈ ys, y.InRange M L := by
      intro ys
      induction ys with
      | nil => intro _ _ _ h; cases h
      | cons z zs ih =>
        intro s h y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · have hstep : ∀ (ws : List FloatExpr) (a : FloatExpr),
              (ws.foldl (fun a y => a + y) a).InRange M L → a.InRange M L := by
            intro ws
            induction ws with
            | nil => intro a ha; exact ha
            | cons w ws ihw => intro a ha; exact (ihw (a + w) ha).1
          exact (hstep zs (s + y) h).2.1
        · exact ih (s + z) h y hmem
    exact haux xs 0 hinr x hx
  | true =>
    have hfin_s : (xs.foldl sumStep (0, 0)).1.InRange M L := by
      have hbranch := hinr.2
      split_ifs at hbranch with ht
      · exact hbranch.1
      · exact hbranch
    have haux : ∀ (ys : List FloatExpr) (st : FloatExpr × FloatExpr),
        (ys.foldl sumStep st).1.InRange M L → ∀ y ∈ ys, y.InRange M L := by
      intro ys
      induction ys with
      | nil => intro _ _ _ h; cases h
      | cons z zs ih =>
        intro st h y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact (sumStep_fold_inRange_fst zs (sumStep st y) h).2.1
        · exact ih (sumStep st z) h y hmem
    exact haux xs (0, 0) hfin_s x hx

end NSOrbit.LapRnd219Aux2
