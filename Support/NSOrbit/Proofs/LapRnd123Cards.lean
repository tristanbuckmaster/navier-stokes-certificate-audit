import NSOrbit.Proofs.LapRnd123Sums
import NSOrbit.Proofs.LapRnd123Total

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.Rnd141Aux
open NSOrbit.LapRnd121Float (u_pos u_le)
open NSOrbit.LapRnd118F (w1 w1_nonneg toChunks_flatten le_sum_chunks sum_flatten_map
  rowRange_length list_sum_nonneg')
open NSOrbit.LapRnd123Chain (LGood one_sub_nn one_sub_le of_good lg_comp lg_foldl lg_mono cardSum_nz)
open NSOrbit.Rnd2aDefs.PackedInput (addAtRows)
open NSOrbit.LapRnd123Sums NSOrbit.LapRnd123Total

namespace NSOrbit.LapRnd123Cards

variable (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput)

noncomputable def vW (J a c : ℕ) : ℝ := w1 I.cx (I.residual M Lb J) a c

lemma vW_nonneg (J a c : ℕ) : 0 ≤ vW M Lb I J a c := w1_nonneg _ _ _ _

lemma foldl_pair {α β γ : Type*} (f : β → α → β) (g : γ → α → γ) :
    ∀ (l : List α) (p : β × γ),
      l.foldl (fun p x => (f p.1 x, g p.2 x)) p = (l.foldl f p.1, l.foldl g p.2) := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons a l ih =>
    intro p
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    exact ih _

lemma chunk_lg (hS : Sizes I) (g J : ℕ) (hJ : J < I.nChunks) (hrp : 0 < I.rowsPivot) :
    LGood (fun _ => 1)
      (fun r => (I.pivotPasses g J).foldl (fun r pass =>
        let rows := pass.filter fun i => I.hi J ≤ i
        if rows = [] then r
        else let rs := I.addPass M Lb rows J (zeroVec, r); addAtRows M rows rs.2 rs.1)
        (if g = 0 then sumsFirst M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) r else r))
      (fun x => (if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x) (fun _ => True) := by
  have hlh := lo_hi I hS hJ
  have hk : I.k ≤ 2 ^ 21 := le_trans hS.kn hS.n
  have hw := hS.w1'
  set W := I.residual M Lb J with hW
  set parts := (I.pivotPasses g J).map fun pass => pass.filter fun i => I.hi J ≤ i with hparts
  have hfl : parts.flatten = own I g (I.hi J) I.k := by
    have h1 : (I.pivotPasses g J).flatten = own I g (I.lo J) I.k :=
      toChunks_flatten _ _ hrp
    have h2 : parts.flatten = (I.pivotPasses g J).flatten.filter fun i => I.hi J ≤ i := by
      rw [hparts, List.filter_flatten]
    rw [h2, h1]
    unfold own rowRange
    rw [List.filter_filter]
    have e1 : I.k - I.lo J = (I.hi J - I.lo J) + (I.k - I.hi J) := by omega
    rw [e1, List.range_add, List.map_append, List.filter_append]
    have z : ((List.range (I.hi J - I.lo J)).map fun t => I.lo J + t).filter
        (fun i => decide (I.hi J ≤ i) && decide (I.owner i = g)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at ht
      have : ¬ I.hi J ≤ I.lo J + t := by omega
      simp [this]
    rw [z, List.nil_append, List.map_map]
    have e2 : ((fun t => I.lo J + t) ∘ fun x => I.hi J - I.lo J + x) = fun t => I.hi J + t := by
      funext t; simp only [Function.comp]; omega
    rw [e2]
    refine List.filter_congr fun a ha => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
    simp
  have hnd : parts.flatten.Nodup := by rw [hfl]; exact own_nodup _ _ _ _
  have hlen : ∀ rows ∈ parts, rows.length ≤ 2 ^ 24 := by
    intro rows h
    have hs : rows.Sublist parts.flatten := List.sublist_flatten_of_mem h
    rw [hfl] at hs
    refine le_trans hs.length_le (le_trans (own_length _ _ _ _) ?_)
    omega
  have hmemR : ∀ rows ∈ parts, ∀ i ∈ rows, I.hi J ≤ i ∧ i < I.k := by
    intro rows h i hi
    have : i ∈ parts.flatten := List.mem_flatten.mpr ⟨rows, h, hi⟩
    rw [hfl, mem_own] at this
    exact this.1
  set gp : List ℕ → ℕ → ℝ := fun rows x =>
    (if x ∈ rows then ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), w1 I.cx W x j else 0) +
    (if I.lo J ≤ x ∧ x < I.hi J then (rows.map fun i => w1 I.cx W i x).sum else 0) with hgp
  have gp0 : ∀ rows x, 0 ≤ gp rows x := by
    intro rows x
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
      · exact le_refl _
    · split_ifs
      · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
      · exact le_refl _
  set op : List ℕ → (ℕ → Float64Val) → (ℕ → Float64Val) := fun rows r =>
    if rows = [] then r
    else let rs := I.addPass M Lb rows J (zeroVec, r); addAtRows M rows rs.2 rs.1 with hop
  have hone : ∀ rows ∈ parts, LGood (fun x => if x ∈ rows then 1 else 0) (op rows) (gp rows)
      (fun _ => True) := by
    intro rows hr
    by_cases h : rows = []
    · have e : op rows = fun r => r := by funext r; simp only [hop, if_pos h]
      intro r x hf h0
      rw [e] at hf ⊢
      refine ⟨hf, ?_, trivial⟩
      have z : gp rows x = 0 := by
        rw [h]; simp only [hgp, List.not_mem_nil, if_false, List.map_nil, List.sum_nil, ite_self,
          add_zero]
      rw [z, h]
      simp
    · have e : op rows = fun r => addAtRows M rows
          ([J].foldl (fun r J => colOp M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J)
            rows r) r)
          ([J].foldl (fun r J => rowOp M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J)
            rows r) zeroVec) := by
        funext r
        simp only [hop, if_neg h, PackedInput.addPass, sumsRows_eq, List.foldl_cons, List.foldl_nil]
      rw [e]
      have hl := hlen rows hr
      have k := pass_lg M rows [J]
        (fun J r => rowOp M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) rows r)
        (fun J r => colOp M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) rows r)
        (fun _ x => if x ∈ rows then ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), w1 I.cx W x j else 0)
        (fun _ x => if I.lo J ≤ x ∧ x < I.hi J then (rows.map fun i => w1 I.cx W i x).sum else 0)
        (fun J' h' => by
          rw [List.mem_singleton] at h'; subst h'
          exact rowOp_good M I.cx _ I.block 16384 _ _ rows hS.block (by norm_num) hl hlh.1.le
            (by omega))
        (fun J' h' => by
          rw [List.mem_singleton] at h'; subst h'
          exact colOp_good M I.cx _ I.block 16384 _ _ rows hS.block (by norm_num) hl hlh.1.le
            (by omega))
        (fun _ _ x => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
          · exact le_refl _)
        (fun _ _ x => by
          split_ifs
          · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
          · exact le_refl _)
        (fun _ _ x hx => if_neg hx)
      refine lg_mono k (fun _ => le_rfl) (fun x => ?_) (fun x => ?_) (fun _ h => h)
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hgp, le_refl]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact gp0 rows x
  have hfold := lg_foldl op (fun rows x => if x ∈ rows then 1 else 0) gp (fun _ _ => True) parts
    hone (fun rows _ x => gp0 rows x)
  have hfold' : LGood (fun _ => 1) (fun r => parts.foldl (fun r a => op a r) r)
      (pivG I (vW M Lb I) g J) (fun _ => True) := by
    refine lg_mono hfold (fun x => ind_sum_le parts x hnd) (fun x => ?_) (fun x => ?_)
      (fun _ _ => trivial)
    · have hsplit : (parts.map fun rows => gp rows x).sum =
          (parts.map fun rows => if x ∈ rows then
            ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), w1 I.cx W x j else 0).sum +
          (parts.map fun rows => if I.lo J ≤ x ∧ x < I.hi J then
            (rows.map fun i => w1 I.cx W i x).sum else 0).sum := by
        simp only [hgp]
        exact List.sum_map_add
      rw [hsplit]
      unfold pivG vW
      rw [← hW]
      refine add_le_add ?_ ?_
      · by_cases hx : x ∈ own I g (I.hi J) I.k
        · rw [if_pos hx]
          exact le_sum_chunks _ _ _ (Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _)
            (by rwa [hfl])
        · rw [if_neg hx]
          refine List.sum_nonneg fun y hy => ?_
          obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
          · exact le_refl _
      · by_cases hx : I.lo J ≤ x ∧ x < I.hi J
        · simp only [if_pos hx]
          rw [← sum_flatten_map, hfl]
        · simp only [if_neg hx]
          simp
    · exact List.sum_nonneg fun y hy => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
        exact gp0 p x
  have efold : ∀ r, (I.pivotPasses g J).foldl (fun r pass =>
        let rows := pass.filter fun i => I.hi J ≤ i
        if rows = [] then r
        else let rs := I.addPass M Lb rows J (zeroVec, r); addAtRows M rows rs.2 rs.1) r =
      parts.foldl (fun r a => op a r) r := by
    intro r
    rw [hparts, List.foldl_map]
  have hfirst : LGood (fun _ => 0)
      (fun r => if g = 0 then sumsFirst M I.cx W I.block 16384 (I.lo J) (I.hi J) r else r)
      (fun x => if g = 0 then sqG I (vW M Lb I) J x else 0) (fun _ => True) := by
    by_cases hg : g = 0
    · simp only [if_pos hg]
      exact of_good (first_good M I.cx W I.block 16384 (I.lo J) (I.hi J) hS.block (by norm_num)
        hlh.1.le (by omega))
    · simp only [if_neg hg]
      intro r x hf h0
      exact ⟨hf, by simp, trivial⟩
  have hc := lg_comp hfirst hfold' (fun x => by
      split_ifs
      · exact sqG_nonneg I _ (vW_nonneg M Lb I) _ _
      · exact le_refl _) (fun x => pivG_nonneg I _ (vW_nonneg M Lb I) _ _ _)
  intro r x hf h0
  simp only [efold] at hf ⊢
  obtain ⟨a, b, -⟩ := hc r x hf h0
  rw [zero_add] at b
  exact ⟨a, b, trivial⟩

lemma card_lg (hS : Sizes I) (g : ℕ) (hrp : 0 < I.rowsPivot) (hrx : 0 < I.rowsX) (x : ℕ)
    (hf : (I.rCard M Lb g x).IsFin) :
    (1 - u) ^ (I.nChunks + 1) *
      ((∑ J ∈ Finset.range I.nChunks, ((if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x)) +
        restG I (vW M Lb I) g x) ≤ (I.rCard M Lb g x).val := by
  have hk : I.k ≤ 2 ^ 21 := le_trans hS.kn hS.n
  have hn := hS.n
  have hw := hS.w1'

  set opJ : ℕ → (ℕ → Float64Val) → (ℕ → Float64Val) := fun J r =>
    (I.pivotPasses g J).foldl (fun r pass =>
        let rows := pass.filter fun i => I.hi J ≤ i
        if rows = [] then r
        else let rs := I.addPass M Lb rows J (zeroVec, r); addAtRows M rows rs.2 rs.1)
        (if g = 0 then sumsFirst M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) r else r)
    with hopJ
  have nnJ : ∀ J x, 0 ≤ (if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x := by
    intro J x
    refine add_nonneg ?_ (pivG_nonneg I _ (vW_nonneg M Lb I) _ _ _)
    split_ifs
    · exact sqG_nonneg I _ (vW_nonneg M Lb I) _ _
    · exact le_refl _
  have hP := lg_foldl opJ (fun _ _ => 1)
    (fun J x => (if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x) (fun _ _ => True)
    (List.range I.nChunks)
    (fun J hJ => chunk_lg M Lb I hS g J (List.mem_range.mp hJ) hrp) (fun J _ x => nnJ J x)

  set parts := I.restPasses g with hparts
  have hfl : parts.flatten = own I g I.k I.n := toChunks_flatten _ _ hrx
  have hnd : parts.flatten.Nodup := by rw [hfl]; exact own_nodup _ _ _ _
  have hlen : ∀ rows ∈ parts, rows.length ≤ 2 ^ 24 := by
    intro rows h
    have hs : rows.Sublist parts.flatten := List.sublist_flatten_of_mem h
    rw [hfl] at hs
    refine le_trans hs.length_le (le_trans (own_length _ _ _ _) ?_)
    omega
  set G1 : List ℕ → ℕ → ℝ := fun rows x => ((List.range I.nChunks).map fun J =>
    if x ∈ rows then ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), w1 I.cx (I.residual M Lb J) x j
      else 0).sum with hG1
  set G2 : List ℕ → ℕ → ℝ := fun rows x => ((List.range I.nChunks).map fun J =>
    if I.lo J ≤ x ∧ x < I.hi J then (rows.map fun i => w1 I.cx (I.residual M Lb J) i x).sum
      else 0).sum with hG2
  have G10 : ∀ rows x, 0 ≤ G1 rows x := fun rows x => list_sum_nonneg' _ _ fun _ => by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
    · exact le_refl _
  have G20 : ∀ rows x, 0 ≤ G2 rows x := fun rows x => list_sum_nonneg' _ _ fun _ => by
    split_ifs
    · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
    · exact le_refl _
  set opR : List ℕ → (ℕ → Float64Val) → (ℕ → Float64Val) := fun rows r =>
    let rs := (List.range I.nChunks).foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)
    addAtRows M rows rs.2 rs.1 with hopR
  have hone : ∀ rows ∈ parts, LGood (fun x => if x ∈ rows then 1 else 0) (opR rows)
      (fun x => G1 rows x + G2 rows x) (fun _ => True) := by
    intro rows hr
    have e : opR rows = fun r => addAtRows M rows
        ((List.range I.nChunks).foldl (fun r J => colOp M I.cx (I.residual M Lb J) I.block 16384
          (I.lo J) (I.hi J) rows r) r)
        ((List.range I.nChunks).foldl (fun r J => rowOp M I.cx (I.residual M Lb J) I.block 16384
          (I.lo J) (I.hi J) rows r) zeroVec) := by
      funext r
      have efn : (fun (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) J => I.addPass M Lb rows J rs) =
          fun p J => ((fun r J => rowOp M I.cx (I.residual M Lb J) I.block 16384
              (I.lo J) (I.hi J) rows r) p.1 J,
            (fun r J => colOp M I.cx (I.residual M Lb J) I.block 16384
              (I.lo J) (I.hi J) rows r) p.2 J) := by
        funext p J
        simp only [PackedInput.addPass, sumsRows_eq]
      simp only [hopR]
      rw [efn, foldl_pair (fun r J => rowOp M I.cx (I.residual M Lb J) I.block 16384
              (I.lo J) (I.hi J) rows r) (fun r J => colOp M I.cx (I.residual M Lb J) I.block 16384
              (I.lo J) (I.hi J) rows r)]
    rw [e]
    have hl := hlen rows hr
    exact pass_lg M rows (List.range I.nChunks)
      (fun J r => rowOp M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) rows r)
      (fun J r => colOp M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) rows r)
      (fun J x => if x ∈ rows then
        ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), w1 I.cx (I.residual M Lb J) x j else 0)
      (fun J x => if I.lo J ≤ x ∧ x < I.hi J then
        (rows.map fun i => w1 I.cx (I.residual M Lb J) i x).sum else 0)
      (fun J hJ => by
        have h := lo_hi I hS (List.mem_range.mp hJ)
        exact rowOp_good M I.cx _ I.block 16384 _ _ rows hS.block (by norm_num) hl h.1.le (by omega))
      (fun J hJ => by
        have h := lo_hi I hS (List.mem_range.mp hJ)
        exact colOp_good M I.cx _ I.block 16384 _ _ rows hS.block (by norm_num) hl h.1.le (by omega))
      (fun _ _ x => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
        · exact le_refl _)
      (fun _ _ x => by
        split_ifs
        · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
        · exact le_refl _)
      (fun _ _ x hx => if_neg hx)
  have hfold := lg_foldl opR (fun rows x => if x ∈ rows then 1 else 0)
    (fun rows x => G1 rows x + G2 rows x) (fun _ _ => True) parts hone
    (fun rows _ x => add_nonneg (G10 rows x) (G20 rows x))
  have hR : LGood (fun _ => 1) (fun r => parts.foldl (fun r a => opR a r) r) (restG I (vW M Lb I) g)
      (fun _ => True) := by
    refine lg_mono hfold (fun x => ind_sum_le parts x hnd) (fun x => ?_) (fun x => ?_)
      (fun _ _ => trivial)
    swap
    · exact list_sum_nonneg' _ _ fun rows => add_nonneg (G10 rows x) (G20 rows x)
    have hsplit : (parts.map fun rows => G1 rows x + G2 rows x).sum =
        (parts.map fun rows => G1 rows x).sum + (parts.map fun rows => G2 rows x).sum :=
      List.sum_map_add
    rw [hsplit]
    unfold restG vW
    refine add_le_add ?_ ?_
    · by_cases hx : x ∈ own I g I.k I.n
      · rw [if_pos hx]
        obtain ⟨p, hp, hxp⟩ := List.mem_flatten.mp (by rw [hfl]; exact hx : x ∈ parts.flatten)
        have e : G1 p x = ((List.range I.nChunks).map fun J =>
            ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), w1 I.cx (I.residual M Lb J) x j).sum := by
          simp only [hG1, if_pos hxp]
        rw [← e]
        refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
        exact G10 q x
      · rw [if_neg hx]
        exact list_sum_nonneg' _ _ fun rows => G10 rows x
    · have swap : ∀ (l : List (List ℕ)), (l.map fun rows => G2 rows x).sum =
          ((List.range I.nChunks).map fun J => if I.lo J ≤ x ∧ x < I.hi J then
            (l.flatten.map fun i => w1 I.cx (I.residual M Lb J) i x).sum else 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih =>
          rw [List.map_cons, List.sum_cons, ih]
          simp only [hG2]
          rw [← List.sum_map_add]
          refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
          split_ifs
          · rw [List.flatten_cons, List.map_append, List.sum_append]
          · rw [add_zero]
      rw [swap, hfl]
  have hc := lg_comp hP hR (fun x => list_sum_nonneg' _ _ fun J => nnJ J x)
    (fun x => restG_nonneg I _ (vW_nonneg M Lb I) _ _)
  have erc : I.rCard M Lb g = parts.foldl (fun r a => opR a r)
      ((List.range I.nChunks).foldl (fun r J => opJ J r) zeroVec) := rfl
  rw [erc] at hf ⊢
  obtain ⟨-, b, -⟩ := hc zeroVec x hf (fun _ => le_refl (0 : ℝ))
  have e1 : ((List.range I.nChunks).map fun _ => 1).sum = I.nChunks := by simp
  have e2 : ((List.range I.nChunks).map fun J =>
      (if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x).sum =
      ∑ J ∈ Finset.range I.nChunks, ((if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x) := by
    have h : ∀ (n : ℕ) (f : ℕ → ℝ), ((List.range n).map f).sum = ∑ J ∈ Finset.range n, f J := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    exact h _ _
  have z : (zeroVec x).val = 0 := rfl
  dsimp only at b
  rw [z, zero_add, e1, e2] at b
  exact b

theorem rAll_lower (hO : OutsideFactsV5 M Lb) (hS : Sizes I) (hrp : 0 < I.rowsPivot)
    (hrx : 0 < I.rowsX) (site x : ℕ) (hx : x < I.n) (hf : (I.rAll M Lb site x).IsFin) :
    (1 - u) ^ (2 ^ 22 + 3) *
      (∑ j ∈ Finset.range I.n, (if min x j < I.k then ww I (vW M Lb I) (max x j) (min x j) else 0)) ≤
      (I.rAll M Lb site x).val := by
  have hk : I.k ≤ 2 ^ 21 := le_trans hS.kn hS.n
  have hn := hS.n
  have hnc := le_trans (nChunks_le I hS) hk
  set V : ℕ → ℝ := fun g =>
    (∑ J ∈ Finset.range I.nChunks, ((if g = 0 then sqG I (vW M Lb I) J x else 0) + pivG I (vW M Lb I) g J x)) +
      restG I (vW M Lb I) g x with hV
  have V0 : ∀ g, 0 ≤ V g := by
    intro g
    refine add_nonneg (Finset.sum_nonneg fun J _ => add_nonneg ?_ (pivG_nonneg I _ (vW_nonneg M Lb I) _ _ _))
      (restG_nonneg I _ (vW_nonneg M Lb I) _ _)
    split_ifs
    · exact sqG_nonneg I _ (vW_nonneg M Lb I) _ _
    · exact le_refl _
  have htot : ∑ g ∈ Finset.range I.cards, V g =
      ∑ j ∈ Finset.range I.n, (if min x j < I.k then ww I (vW M Lb I) (max x j) (min x j) else 0) :=
    total I hS (vW M Lb I) x hx
  have Sn : 0 ≤ ∑ j ∈ Finset.range I.n,
      (if min x j < I.k then ww I (vW M Lb I) (max x j) (min x j) else 0) := by
    rw [← htot]; exact Finset.sum_nonneg fun g _ => V0 g
  unfold PackedInput.rAll at hf ⊢
  split_ifs at hf ⊢ with h1
  · have h := card_lg M Lb I hS 0 hrp hrx x hf
    have e : ∑ g ∈ Finset.range I.cards, V g = V 0 := by rw [h1]; simp
    rw [htot] at e
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (V0 0)) h
    exact pow_le_pow_of_le_one one_sub_nn one_sub_le (by omega)
  · have hfin := cardSum_fin M Lb hO site I.cards _ hf
    have hlb : ∀ g < I.cards, (1 - u) ^ (I.nChunks + 1) * V g ≤ (I.rCard M Lb g x).val :=
      fun g hg => card_lg M Lb I hS g hrp hrx x (hfin g hg)
    have hnn : ∀ g < I.cards, NonNegOrInf (I.rCard M Lb g x) := fun g hg =>
      nonNegOrInf_of_fin_nonneg (hfin g hg)
        (le_trans (mul_nonneg (pow_nonneg one_sub_nn _) (V0 g)) (hlb g hg))

    set s : Finset ℕ := insert 0 ((Finset.range I.n).image fun i => I.owner i) with hs
    have hsm : s.card ≤ 2 ^ 21 + 1 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      have := Finset.card_image_le (s := Finset.range I.n) (f := fun i => I.owner i)
      rw [Finset.card_range] at this
      omega
    have hz : ∀ g < I.cards, g ∉ s → (I.rCard M Lb g x).val = 0 := by
      intro g _ hg
      rw [hs, Finset.mem_insert, not_or] at hg
      obtain ⟨g0, gm⟩ := hg
      have noown : ∀ a b, b ≤ I.n → own I g a b = [] := by
        intro a b hb
        rw [List.eq_nil_iff_forall_not_mem]
        intro i hi
        rw [mem_own] at hi
        exact gm (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi.2⟩)
      have e : I.rCard M Lb g = zeroVec := by
        have r1 : I.restPasses g = [] := by
          change (own I g I.k I.n).toChunks I.rowsX = []
          rw [noown _ _ le_rfl]; rfl
        have r2 : ∀ J, I.pivotPasses g J = [] := by
          intro J
          change (own I g (I.lo J) I.k).toChunks I.rowsPivot = []
          rw [noown _ _ hS.kn]; rfl
        have r3 : ∀ (l : List ℕ), l.foldl (fun r J =>
            let r := if g = 0 then
              sumsFirst M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) r else r
            (I.pivotPasses g J).foldl (fun r pass =>
              let rows := pass.filter fun i => I.hi J ≤ i
              if rows = [] then r
              else let rs := I.addPass M Lb rows J (zeroVec, r); addAtRows M rows rs.2 rs.1) r)
            zeroVec = zeroVec := by
          intro l
          induction l with
          | nil => rfl
          | cons J l ih =>
            rw [List.foldl_cons]
            simp only [if_neg g0, r2, List.foldl_nil]
            simpa only [if_neg g0, r2, List.foldl_nil] using ih
        unfold PackedInput.rCard
        rw [r1]
        exact r3 _
      rw [e]; rfl
    obtain ⟨-, hsum⟩ := cardSum_nz M Lb hO site I.cards (2 ^ 21 + 1) _ hnn hf s hz hsm
    refine le_trans ?_ hsum
    rw [← htot]
    have e : (1 - u) ^ (2 ^ 22 + 3) * ∑ g ∈ Finset.range I.cards, V g ≤
        (1 - u) ^ (2 ^ 21 + 1) * ((1 - u) ^ (I.nChunks + 1) * ∑ g ∈ Finset.range I.cards, V g) := by
      rw [← mul_assoc, ← pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun g _ => V0 g)
      exact pow_le_pow_of_le_one one_sub_nn one_sub_le (by omega)
    refine le_trans e (mul_le_mul_of_nonneg_left ?_ (pow_nonneg one_sub_nn _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun g hg => hlb g (Finset.mem_range.mp hg)

end NSOrbit.LapRnd123Cards
