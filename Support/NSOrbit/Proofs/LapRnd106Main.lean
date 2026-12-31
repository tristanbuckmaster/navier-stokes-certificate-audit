import NSOrbit.Statements.Rnd2aA

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit

namespace LapRnd106Main

lemma int_emod_modEq (a b : ℤ) : a % b ≡ a [ZMOD b] := by
  unfold Int.ModEq; simp

lemma mul_ceilDiv_bounds {a p : ℕ} (hp : 0 < p) :
    a ≤ p * ceilDiv a p ∧ p * ceilDiv a p ≤ a + p - 1 := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + p - 1) p
  have hrem := Nat.mod_lt (a + p - 1) hp
  exact ⟨by omega, by omega⟩

lemma min_sub_u32_eq_mod {r p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hr : r < 2 * p) :
    min r (Rnd2aDefs.u32 ((r : ℤ) - (p : ℤ))) = r % p := by
  unfold Rnd2aDefs.u32
  by_cases hlt : r < p
  · have hmod : ((r : ℤ) - (p : ℤ)) % (2 : ℤ) ^ 32 = (r : ℤ) - (p : ℤ) + (2 : ℤ) ^ 32 := by
      have hadd : ((r : ℤ) - (p : ℤ)) % (2 : ℤ) ^ 32 = ((r : ℤ) - (p : ℤ) + (2 : ℤ) ^ 32) % (2 : ℤ) ^ 32 := by
        simp
      rw [hadd]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Nat.mod_eq_of_lt hlt]
    omega
  · have hmod : ((r : ℤ) - (p : ℤ)) % (2 : ℤ) ^ 32 = (r : ℤ) - (p : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hrm : r % p = r - p := by
      have h1 : r - p < p := by omega
      have h2 := Nat.mod_eq_sub_mod (by omega : p ≤ r)
      rw [h2, Nat.mod_eq_of_lt h1]
    rw [hrm]
    omega

lemma residueLaunch_spec {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    (prev : Option ℕ) (hprev : ∀ c, prev = some c → c < p)
    (terms : List (ℤ × ℤ)) (hlen : terms.length ≤ 130944)
    (hb : ∀ t ∈ terms, |t.1| ≤ 128 ∧ |t.2| ≤ 128) :
    let res := residueLaunch p prev terms
    res < p ∧
    (res : ℤ) ≡ (prev.getD 0 : ℤ) + (terms.map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
  unfold residueLaunch
  dsimp only
  set s : ℤ := (terms.map fun t => t.1 * t.2).sum
  have hs_abs : |s| ≤ 130944 * 128 * 128 := by
    have hsum : ∀ L : List (ℤ × ℤ), (∀ t ∈ L, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
        |(L.map fun t => t.1 * t.2).sum| ≤ (L.length : ℤ) * (128 * 128) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hL a (by simp)
        have hmul : |a.1 * a.2| ≤ 128 * 128 := by
          rw [abs_mul]; nlinarith [abs_nonneg a.1, abs_nonneg a.2]
        have hrest := ih fun t ht => hL t (by simp [ht])
        calc |a.1 * a.2 + (rest.map fun t => t.1 * t.2).sum|
            ≤ |a.1 * a.2| + |(rest.map fun t => t.1 * t.2).sum| := abs_add_le _ _
          _ ≤ 128 * 128 + (rest.length : ℤ) * (128 * 128) := by linarith
          _ = ((rest.length + 1 : ℕ) : ℤ) * (128 * 128) := by push_cast; ring
    have := hsum terms hb
    have hlen' : (terms.length : ℤ) ≤ 130944 := by exact_mod_cast hlen
    nlinarith
  have hlift_lo : 2 ^ 31 - 256 ≤ lift p := by
    unfold lift; rw [mul_comm]
    exact (mul_ceilDiv_bounds (a := 2 ^ 31 - 256) (by omega : 0 < p)).1
  have hlift_hi : lift p ≤ 2 ^ 31 - 1 := by
    unfold lift; rw [mul_comm]
    have h := (mul_ceilDiv_bounds (a := 2 ^ 31 - 256) (by omega : 0 < p)).2
    omega
  have hx_ge : 0 ≤ s + (lift p : ℤ) := by
    have : (2 : ℤ) ^ 31 - 256 ≤ (lift p : ℤ) := by omega
    norm_num at hs_abs this ⊢
    linarith [neg_abs_le s]
  have hx_lt_z : s + (lift p : ℤ) < (2 : ℤ) ^ 32 := by
    have : (lift p : ℤ) ≤ 2 ^ 31 - 1 := by omega
    norm_num at hs_abs this ⊢
    linarith [le_abs_self s]
  set x : ℕ := Rnd2aDefs.u32 (s + (lift p : ℤ))
  have hx_eq : (x : ℤ) = s + (lift p : ℤ) := by
    unfold x Rnd2aDefs.u32
    rw [Int.emod_eq_of_lt hx_ge hx_lt_z, Int.toNat_of_nonneg hx_ge]
  have hx_lt : x < 2 ^ 32 := by omega

  set m := 2 ^ 32 / p
  set q := umulhi x m
  have hm_hi : p * m ≤ 2 ^ 32 := Nat.mul_div_le (2 ^ 32) p
  have hm_lo : 2 ^ 32 ≤ p * m + p - 1 := by
    have hmod := Nat.div_add_mod (2 ^ 32) p
    have hrem : 2 ^ 32 % p ≤ p - 1 := by have := Nat.mod_lt (2 ^ 32) (by omega : 0 < p); omega
    calc 2 ^ 32 = p * m + 2 ^ 32 % p := hmod.symm
      _ ≤ p * m + (p - 1) := Nat.add_le_add_left hrem _
      _ = p * m + p - 1 := by omega
  have hqp_le : q * p ≤ x := by
    have h1 : q * 2 ^ 32 ≤ x * m := Nat.div_mul_le_self (x * m) (2 ^ 32)
    have h2 : p * (q * 2 ^ 32) ≤ x * 2 ^ 32 := by
      calc p * (q * 2 ^ 32) ≤ p * (x * m) := Nat.mul_le_mul_left _ h1
        _ = x * (p * m) := by ring
        _ ≤ x * 2 ^ 32 := Nat.mul_le_mul_left _ hm_hi
    have h3 : q * p * 2 ^ 32 ≤ x * 2 ^ 32 := by linarith
    exact Nat.le_of_mul_le_mul_right h3 (by norm_num)
  have hrem_lt_2p : x - q * p < 2 * p := by
    have h1 : x * m < (q + 1) * 2 ^ 32 := by
      have hdiv := Nat.div_add_mod (x * m) (2 ^ 32)
      have hrem : x * m % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
      dsimp only [q, umulhi]
      omega
    have hm_lo_z : (2 : ℤ) ^ 32 - (p : ℤ) + 1 ≤ (p : ℤ) * (m : ℤ) := by
      have hm_lo' : 2 ^ 32 + 1 ≤ p * m + p := by omega
      have : (2 : ℤ) ^ 32 + 1 ≤ (p : ℤ) * (m : ℤ) + (p : ℤ) := by exact_mod_cast hm_lo'
      linarith
    have hx_lt_z' : (x : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast hx_lt
    have h1_z : (x : ℤ) * (m : ℤ) < ((q : ℤ) + 1) * (2 : ℤ) ^ 32 := by exact_mod_cast h1
    have h2_z : (x : ℤ) * ((2 : ℤ) ^ 32 - (p : ℤ) + 1) < (p : ℤ) * (((q : ℤ) + 1) * (2 : ℤ) ^ 32) := by
      have hp_pos : (0 : ℤ) < p := by omega
      have hx_nn : (0 : ℤ) ≤ x := by omega
      nlinarith
    have h3_z : (x : ℤ) * ((p : ℤ) - 1) < (p : ℤ) * (2 : ℤ) ^ 32 := by
      have hp1_nn : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      nlinarith
    have h4_z : ((x : ℤ) - (p : ℤ)) * (2 : ℤ) ^ 32 < ((q : ℤ) + 1) * (p : ℤ) * (2 : ℤ) ^ 32 := by
      nlinarith
    have h5_z : (x : ℤ) < ((q : ℤ) + 2) * (p : ℤ) := by nlinarith
    have h5 : x < (q + 2) * p := by exact_mod_cast h5_z
    have hmul : (q + 2) * p = q * p + 2 * p := by ring
    omega
  set r0 : ℕ := Rnd2aDefs.u32 ((x : ℤ) - (q : ℤ) * (p : ℤ))
  have hr0_eq : r0 = x - q * p := by
    unfold r0 Rnd2aDefs.u32
    have hge : 0 ≤ (x : ℤ) - (q : ℤ) * (p : ℤ) := by omega
    have hlt : (x : ℤ) - (q : ℤ) * (p : ℤ) < (2 : ℤ) ^ 32 := by omega
    rw [Int.emod_eq_of_lt hge hlt]
    omega
  set r1 : ℕ := min r0 (Rnd2aDefs.u32 ((r0 : ℤ) - (p : ℤ)))
  have hr1_eq : r1 = x % p := by
    rw [show r1 = min r0 (Rnd2aDefs.u32 ((r0 : ℤ) - (p : ℤ))) from rfl, hr0_eq]
    rw [min_sub_u32_eq_mod hp2 hp256 hrem_lt_2p]
    have hx_sub : x = (x - q * p) + q * p := by omega
    conv_rhs => rw [hx_sub]
    rw [Nat.add_mul_mod_self_right]
  have hr1_lt : r1 < p := by rw [hr1_eq]; exact Nat.mod_lt x (by omega)
  have hlift_mod : (lift p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
    unfold lift Int.ModEq; simp
  have hr1_mod : (r1 : ℤ) ≡ s [ZMOD (p : ℤ)] := by
    rw [hr1_eq]
    have h1 : ((x % p : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast int_emod_modEq (x : ℤ) (p : ℤ)
    rw [hx_eq] at h1
    simpa using h1.trans (hlift_mod.add_left s)
  cases prev with
  | none =>
    simp only [Option.getD_none, Nat.cast_zero, zero_add]
    have hmod256 : r1 % 256 = r1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod256]
    exact ⟨hr1_lt, hr1_mod⟩
  | some c =>
    have hc : c < p := hprev c rfl
    simp only [Option.getD_some]
    have hadd_eq : min (Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ))) (Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ) - (p : ℤ))) = (r1 + c) % p := by
      have hrc_eq : Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ)) = r1 + c := by
        unfold Rnd2aDefs.u32
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hrc_eq, show (r1 : ℤ) + (c : ℤ) - (p : ℤ) = ((r1 + c : ℕ) : ℤ) - (p : ℤ) by push_cast; rfl]
      exact min_sub_u32_eq_mod hp2 hp256 (by omega)
    have hmod_lt_p : (r1 + c) % p < p := Nat.mod_lt _ (by omega)
    rw [hadd_eq, Nat.mod_eq_of_lt (by omega : (r1 + c) % p < 256)]
    refine ⟨hmod_lt_p, ?_⟩
    have h1 : (((r1 + c) % p : ℕ) : ℤ) ≡ (r1 : ℤ) + (c : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast int_emod_modEq ((r1 + c : ℕ) : ℤ) (p : ℤ)
    exact h1.trans (by rw [add_comm (c : ℤ) s]; exact hr1_mod.add_right (c : ℤ))

lemma residueSum_spec {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) : ∀ (launches : List (List (ℤ × ℤ))),
    (∀ l ∈ launches, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
    let res := residueSum p launches
    res < p ∧ (res : ℤ) ≡ ((launches.flatMap id).map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
  intro launches hlaunches
  unfold residueSum
  have hfold : ∀ (ls : List (List (ℤ × ℤ))) (init : Option ℕ),
      (∀ c, init = some c → c < p) →
      (∀ l ∈ ls, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
      let r := (ls.foldl (fun (b : Option ℕ) t => some (residueLaunch p b t)) init).getD 0
      r < p ∧ (r : ℤ) ≡ (init.getD 0 : ℤ) + ((ls.flatMap id).map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit _
      simp only [List.foldl_nil, List.flatMap_nil, List.map_nil, List.sum_nil, add_zero]
      cases init with
      | none => exact ⟨by dsimp; omega, Int.ModEq.refl _⟩
      | some c => exact ⟨hinit c rfl, Int.ModEq.refl _⟩
    | cons l rest ih =>
      intro init hinit hls
      simp only [List.foldl_cons, List.flatMap_cons, id_eq, List.map_append, List.sum_append]
      have ⟨hl_len, hl_bd⟩ := hls l (by simp)
      obtain ⟨hr_lt, hr_mod⟩ := residueLaunch_spec hp2 hp256 init hinit l hl_len hl_bd
      have hprev' : ∀ c, some (residueLaunch p init l) = some c → c < p := by
        intro c hc; injection hc with heq; subst heq; exact hr_lt
      obtain ⟨hf_lt, hf_mod⟩ := ih (some (residueLaunch p init l)) hprev'
        (fun l' hl' => hls l' (by simp [hl']))
      refine ⟨hf_lt, hf_mod.trans ?_⟩
      simp only [Option.getD_some, ← add_assoc]
      exact hr_mod.add_right _
  simpa using hfold launches none (by simp) hlaunches

lemma residueSum_modularLaunches_spec {p K : ℕ} (x y : ℕ → ℤ)
    (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    (hxy : ∀ k < K, |x k| ≤ 128 ∧ |y k| ≤ 128) :
    let res := residueSum p (modularLaunches K x y)
    res < p ∧ (res : ℤ) ≡ (∑ k ∈ Finset.range K, x k * y k) [ZMOD (p : ℤ)] := by
  have hstep_eq : launchStep = 130944 := by decide
  have hlaunch_ok : ∀ l ∈ modularLaunches K x y, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128 := by
    intro l hl
    unfold modularLaunches at hl
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    refine ⟨by simp [hstep_eq], ?_⟩
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    have hlt : i * launchStep + k < K := by omega
    exact hxy _ hlt
  obtain ⟨hres_lt, hres_mod⟩ := residueSum_spec hp2 hp256 (modularLaunches K x y) hlaunch_ok
  have hflat : ((modularLaunches K x y).flatMap id) = (List.range K).map fun k => (x k, y k) := by
    unfold modularLaunches
    have hchunk : ∀ m : ℕ,
        ((List.range m).map fun i =>
          (List.range (min launchStep (K - i * launchStep))).map fun k =>
            (x (i * launchStep + k), y (i * launchStep + k))).flatMap id =
        (List.range (min K (m * launchStep))).map fun k => (x k, y k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton,
            List.flatMap_singleton, id_eq, ih]
        by_cases hle : K ≤ m * launchStep
        · have hsub : K - m * launchStep = 0 := by omega
          have hm1 : min K (m * launchStep) = K := Nat.min_eq_left hle
          have hm2 : min K ((m + 1) * launchStep) = K := Nat.min_eq_left (by nlinarith)
          simp [hsub, hm1, hm2]
        · push Not at hle
          have hadd : min K ((m + 1) * launchStep) =
              m * launchStep + min launchStep (K - m * launchStep) := by
            rw [Nat.add_mul, one_mul]; omega
          rw [Nat.min_eq_right (Nat.le_of_lt hle), hadd, List.range_add, List.map_append]
          congr 1
          rw [List.map_map]
          rfl
    have hge : K ≤ ceilDiv K launchStep * launchStep := by
      rw [mul_comm]
      exact (mul_ceilDiv_bounds (a := K) (by decide : 0 < launchStep)).1
    rw [hchunk, Nat.min_eq_left hge]
  rw [hflat, List.map_map] at hres_mod
  have hsum_list : ((List.range K).map (fun k => x k * y k)).sum = ∑ k ∈ Finset.range K, x k * y k := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext k
    simp
  rw [show (fun t : ℤ × ℤ => t.1 * t.2) ∘ (fun k => (x k, y k)) = fun k => x k * y k from rfl, hsum_list] at hres_mod
  exact ⟨hres_lt, hres_mod⟩

end LapRnd106Main

open LapRnd106Main in
theorem rnd_106 : RND_106 :=
  ⟨fun _ launches hp2 hp256 h => residueSum_spec hp2 hp256 launches h,
   fun _ _ x y hp2 hp256 h => residueSum_modularLaunches_spec x y hp2 hp256 h⟩

end NSOrbit
