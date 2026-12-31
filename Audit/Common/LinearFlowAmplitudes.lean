import Audit.Common.LinearFlow

/-!
# The term `psi = x h(t)` at the origin: gradient, curl, gradient of the curl

The second half of `LinearFlow`: `LinearFlow.linear_flow` gives all 24 amplitudes of the field `psi = c x r`.
-/

open DegreeCount AmplitudeTrees

namespace LinearFlow

variable (c r x s : ℝ)

/-! ## Gradient, curl, gradient of the curl -/

noncomputable def g : Fin 3 → Fin 3 → Rho := gradient (velocity comp) none

lemma g00 : g 0 0 = dRho v0 := rfl
lemma g01 : g 0 1 = ⟨(scaled (-1) v1).p - 1, (scaled (-1) v1).ord, (scaled (-1) v1).F⟩ := rfl
lemma g02 : g 0 2 = dZ v0 := rfl
lemma g10 : g 1 0 = dRho v1 := rfl
lemma g11 : g 1 1 = ⟨v0.p - 1, v0.ord, v0.F⟩ := rfl
lemma g12 : g 1 2 = dZ v1 := rfl
lemma g20 : g 2 0 = dRho v2 := rfl
lemma g21 : g 2 1 = ⟨v2.p - 1, v2.ord, fun _ _ => none⟩ := rfl
lemma g22 : g 2 2 = dZ v2 := rfl

lemma dRho_p_one (f : Rho) (hp : f.p = 1) : (dRho f).p = 0 := by
  have h1 : f.p ≠ 0 := by rw [hp]; decide
  unfold dRho
  rw [if_neg h1, cadd_first]
  swap
  · change f.p + 1 = f.p - 1 + 2
    ring
  change f.p + 1 - 2 = 0
  omega

lemma dRho_p_zero (f : Rho) (hp : f.p = 0) : (dRho f).p = 1 := by
  unfold dRho
  rw [if_pos hp]
  change f.p + 1 = 1
  omega

lemma dZ_p (f : Rho) : (dZ f).p = f.p := by
  change (cadd _ _ 1).p = f.p
  rw [cadd_same _ _ _ (by rfl)]
  rfl

/-- The entry is the constant `z` to first order. -/
def Const1 (f : Rho) (z : ℂ) : Prop := E c r x s f 0 0 = z ∧ E c r x s f 1 0 = 0 ∧ E c r x s f 0 1 = 0

lemma G00 (hr : r ≠ 0) : Const1 c r x s (g 0 0) (-c) := by
  have v := E_v0 c r x s hr
  have gr0 : gr c r x s v0 0 0 = 0 := by
    unfold gr; rw [v 1 0 (by omega), v 0 1 (by omega)]; simp
  have gr1 : gr c r x s v0 0 1 = 0 := by
    unfold gr; rw [v 1 1 (by omega), v 0 2 (by omega), v 0 1 (by omega)]; simp
  have gr2 : gr c r x s v0 1 0 = 0 := by
    unfold gr; rw [v 2 0 (by omega), v 1 1 (by omega)]; simp
  rw [g00]
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dRho_one0 c r x s v0 v0_p hr, gr0, v 0 0 (by omega)]; simp [gr0]
  · rw [E_dRho_one1 c r x s v0 v0_p hr, gr2, v 1 0 (by omega)]; simp
  · rw [E_dRho_one0 c r x s v0 v0_p hr, v 0 1 (by omega)]; simp [gr0, gr1]

lemma G02 (hr : r ≠ 0) : Const1 c r x s (g 0 2) 0 := by
  have v := E_v0 c r x s hr
  have h0 : hz c r x s v0 0 0 = 0 := by
    unfold hz; rw [v 1 0 (by omega), v 0 1 (by omega)]; simp
  have h1 : hz c r x s v0 0 1 = 0 := by
    unfold hz
    rw [v 1 1 (by omega), show (1 : ℕ) - 1 = 0 from rfl, v 1 0 (by omega), v 0 2 (by omega), v 0 1 (by omega)]
    simp
  have h2 : hz c r x s v0 1 0 = 0 := by
    unfold hz; rw [v 2 0 (by omega), v 1 1 (by omega)]; simp
  rw [g02]
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dZ0, h0, mul_zero]
  · rw [E_dZ1, h2, h0]; simp
  · rw [E_dZ0, h1, mul_zero]

lemma G20 : Const1 c r x s (g 2 0) 0 := by
  have v := E_v2 c r x s
  have gr0 : gr c r x s v2 0 0 = 0 := by
    unfold gr; rw [v 1 0 (by omega) (by omega), v 0 1 (by omega) (by omega)]; simp; ring
  have gr1 : gr c r x s v2 0 1 = 0 := by
    unfold gr
    rw [v 1 1 (by omega) (by omega), v 0 2 (by omega) (by omega), v 0 1 (by omega) (by omega)]; simp
  have gr2 : gr c r x s v2 1 0 = 0 := by
    unfold gr; rw [v 2 0 (by omega) (by omega), v 1 1 (by omega) (by omega)]; simp; ring
  rw [g20]
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dRho_zero0 c r x s v2 v2_p, gr0, mul_zero]
  · rw [E_dRho_zero1 c r x s v2 v2_p, gr2, gr0]; simp
  · rw [E_dRho_zero0 c r x s v2 v2_p, gr1, mul_zero]

lemma G22 (hr : r ≠ 0) : Const1 c r x s (g 2 2) (2 * c) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have v := E_v2 c r x s
  have h0 : hz c r x s v2 0 0 = 2 * c * r := by
    unfold hz; rw [v 1 0 (by omega) (by omega), v 0 1 (by omega) (by omega)]; simp; ring
  have h1 : hz c r x s v2 0 1 = 0 := by
    unfold hz
    rw [v 1 1 (by omega) (by omega), show (1 : ℕ) - 1 = 0 from rfl, v 1 0 (by omega) (by omega),
      v 0 2 (by omega) (by omega), v 0 1 (by omega) (by omega)]
    simp; ring
  have h2 : hz c r x s v2 1 0 = 2 * c * r := by
    unfold hz; rw [v 2 0 (by omega) (by omega), v 1 1 (by omega) (by omega)]; simp; ring
  rw [g22]
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dZ0, h0]; field_simp
  · rw [E_dZ1, h2, h0]; simp
  · rw [E_dZ0, h1, mul_zero]

lemma G01 : Const1 c r x s (g 0 1) 0 := by
  have v := E_v1 c r x s
  have e : ∀ a b, a + b ≤ 2 → E c r x s (g 0 1) a b = 0 := by
    intro a b h
    change ev c r x s (scale (-1) (v1.F a b)) = 0
    rw [ev_scale]
    exact mul_eq_zero_of_right _ (v a b h)
  exact ⟨e 0 0 (by omega), e 1 0 (by omega), e 0 1 (by omega)⟩

lemma G21 : Const1 c r x s (g 2 1) 0 := ⟨rfl, rfl, rfl⟩

lemma G11 (hr : r ≠ 0) : Const1 c r x s (g 1 1) (-c) := by
  have v := E_v0 c r x s hr
  refine ⟨?_, ?_, ?_⟩
  · change E c r x s v0 0 0 = _; rw [v 0 0 (by omega)]; simp
  · change E c r x s v0 1 0 = _; rw [v 1 0 (by omega)]; simp
  · change E c r x s v0 0 1 = _; rw [v 0 1 (by omega)]; simp

lemma G10 (hr : r ≠ 0) : Const1 c r x s (g 1 0) 0 := by
  have v := E_v1 c r x s
  have gr0 : ∀ a b, a + b ≤ 1 → gr c r x s v1 a b = 0 := by
    intro a b h
    unfold gr
    rw [v (a + 1) b (by omega), v a (b + 1) (by omega), v a b (by omega)]; ring
  have g00' := gr0 0 0 (by omega)
  have g10' := gr0 1 0 (by omega)
  have g01' := gr0 0 1 (by omega)
  rw [g10]
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dRho_one0 c r x s v1 v1_p hr, v 0 0 (by omega)]
    simp [g00']
  · rw [E_dRho_one1 c r x s v1 v1_p hr, g10', v 1 0 (by omega)]; ring
  · rw [E_dRho_one0 c r x s v1 v1_p hr, v 0 1 (by omega)]
    simp [g00', g01']

lemma G12 : Const1 c r x s (g 1 2) 0 := by
  have v := E_v1 c r x s
  have h0 : hz c r x s v1 0 0 = 0 := by
    unfold hz; rw [v 1 0 (by omega), v 0 1 (by omega)]; simp
  have h1 : hz c r x s v1 0 1 = 0 := by
    unfold hz
    rw [v 1 1 (by omega), show (1 : ℕ) - 1 = 0 from rfl, v 1 0 (by omega), v 0 2 (by omega), v 0 1 (by omega)]
    simp
  have h2 : hz c r x s v1 1 0 = 0 := by
    unfold hz; rw [v 2 0 (by omega), v 1 1 (by omega)]; simp
  rw [g12]
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dZ0, h0, mul_zero]
  · rw [E_dZ1, h2, h0]; simp
  · rw [E_dZ0, h1, mul_zero]

/-- The three entries of the curl (line 65). -/
noncomputable def curlT : Fin 3 → Rho :=
  ![cadd (g 2 1) (g 1 2) (-1), cadd (g 0 2) (g 2 0) (-1), cadd (g 1 0) (g 0 1) (-1)]

lemma curl0 : Zero1 c r x s (curlT 0) := by
  have p21 : (g 2 1).p = -1 := by rw [g21]; change v2.p - 1 = -1; rw [v2_p]; rfl
  have p12 : (g 1 2).p = 1 := by rw [g12, dZ_p, v1_p]
  have e : curlT 0 = cadd (g 2 1) (g 1 2) (-1) := rfl
  have k := G12 c r x s
  have entry : ∀ a b, a + b ≤ 1 → E c r x s (curlT 0) a b = 0 := by
    intro a b h
    rw [e, cadd_second _ _ _ (by rw [p12, p21]; rfl)]
    change ev c r x s (add ((g 2 1).F a b) (scale (-1) ((lower (g 1 2)).F a b))) = 0
    have l : E c r x s (lower (g 1 2)) a b = 0 := by
      refine lower_zero c r x s _ a b fun a' ha b' hb => ?_
      have : (a' = 0 ∧ b' = 0) ∨ (a' = 1 ∧ b' = 0) ∨ (a' = 0 ∧ b' = 1) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [k.1, k.2.1, k.2.2]
    unfold E at l
    rw [ev_add, ev_scale, l, g21]
    simp
  exact ⟨entry 0 0 (by omega), entry 1 0 (by omega), entry 0 1 (by omega)⟩

lemma zero_of_difference (f h : Rho) (hp : f.p = h.p) {z : ℂ} (kf : Const1 c r x s f z) (kh : Const1 c r x s h z) :
    Zero1 c r x s (cadd f h (-1)) := by
  have entry : ∀ a b, E c r x s f a b = E c r x s h a b → E c r x s (cadd f h (-1)) a b = 0 := by
    intro a b eq
    rw [cadd_same _ _ _ hp]
    change ev c r x s (add (f.F a b) (scale (-1) (h.F a b))) = 0
    unfold E at eq
    rw [ev_add, ev_scale, eq]; ring
  exact ⟨entry 0 0 (kf.1.trans kh.1.symm), entry 1 0 (kf.2.1.trans kh.2.1.symm),
    entry 0 1 (kf.2.2.trans kh.2.2.symm)⟩

lemma curl1 (hr : r ≠ 0) : Zero1 c r x s (curlT 1) := by
  have p02 : (g 0 2).p = 1 := by rw [g02, dZ_p, v0_p]
  have p20 : (g 2 0).p = 1 := by rw [g20, dRho_p_zero _ v2_p]
  exact zero_of_difference c r x s _ _ (by rw [p02, p20]) (G02 c r x s hr) (G20 c r x s)

lemma curl2 (hr : r ≠ 0) : Zero1 c r x s (curlT 2) := by
  have p10 : (g 1 0).p = 0 := by rw [g10, dRho_p_one _ v1_p]
  have p01 : (g 0 1).p = 0 := by rw [g01]; change v1.p - 1 = 0; rw [v1_p]; rfl
  exact zero_of_difference c r x s _ _ (by rw [p10, p01]) (G10 c r x s hr) (G01 c r x s)

/-- The gradient of the curl. -/
noncomputable def G : Fin 3 → Fin 3 → Rho := gradient curlT none

lemma curl_zero (hr : r ≠ 0) (a : Fin 3) : Zero1 c r x s (curlT a) := by
  fin_cases a
  exacts [curl0 c r x s, curl1 c r x s hr, curl2 c r x s hr]

lemma G_zero (hr : r ≠ 0) (a b : Fin 3) : E c r x s (G a b) 0 0 = 0 := by
  have z := curl_zero c r x s hr
  have d : ∀ a, E c r x s (dRho (curlT a)) 0 0 = 0 := fun a => E_dRho_zeroTable c r x s _ (z a)
  have dz : ∀ a, E c r x s (dZ (curlT a)) 0 0 = 0 := fun a => E_dZ_zeroTable c r x s _ (z a)
  have neg : E c r x s (scaled (-1) (curlT 1)) 0 0 = 0 := by
    change ev c r x s (scale (-1) ((curlT 1).F 0 0)) = 0
    rw [ev_scale]
    exact mul_eq_zero_of_right _ (z 1).1
  fin_cases a <;> fin_cases b
  exacts [d 0, neg, dz 0, d 1, (z 0).1, dz 1, d 2, rfl, dz 2]

lemma ev_value (f : Rho) : ev c r x s (value f) = E c r x s f 0 0 * (ev c r x s (rhoPow f.p)) ^ f.p.natAbs := by
  unfold value E
  generalize f.p.natAbs = n
  induction n with
  | zero => simp
  | succ n ih =>
    change ev c r x s (mul (Nat.rec (f.F 0 0) (fun _ v => mul v (rhoPow f.p)) n) (rhoPow f.p)) = _
    rw [ev_mul, ih, pow_succ, mul_assoc]

lemma value_zero (f : Rho) (h : E c r x s f 0 0 = 0) : ev c r x s (value f) = 0 := by
  rw [ev_value, h, zero_mul]

/-- **The 24 amplitudes of `psi = c x r`** (`D r = r`, no phase): the velocity `(-c rho, 0, 2 c z)` with
`rho = r q^(1/2)`, `z = r x`; the curl is 0; the gradient is `diag(-c, -c, 2 c)`; the gradient of the curl is 0. -/
theorem linear_flow (hr : r ≠ 0) :
    (amplitudes comp none).map (ev c r x s) =
      [-(c : ℂ) * ((r : ℂ) * (s : ℂ)), 0, 2 * (c : ℂ) * ((r : ℂ) * (x : ℂ)),
       0, 0, 0,
       -(c : ℂ), 0, 0, 0, -(c : ℂ), 0, 0, 0, 2 * (c : ℂ),
       0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have e : amplitudes comp none =
      [value v0, value v1, value v2, value (curlT 0), value (curlT 1), value (curlT 2),
       value (g 0 0), value (g 0 1), value (g 0 2), value (g 1 0), value (g 1 1), value (g 1 2),
       value (g 2 0), value (g 2 1), value (g 2 2),
       value (G 0 0), value (G 0 1), value (G 0 2), value (G 1 0), value (G 1 1), value (G 1 2),
       value (G 2 0), value (G 2 1), value (G 2 2)] := rfl
  have V0 : ev c r x s (value v0) = -(c : ℂ) * ((r : ℂ) * (s : ℂ)) := by
    rw [ev_value, v0_p, E_v0 c r x s hr 0 0 (by omega)]
    simp [rhoPow, env]
  have V1 : ev c r x s (value v1) = 0 := value_zero c r x s _ (E_v1 c r x s 0 0 (by omega))
  have V2 : ev c r x s (value v2) = 2 * (c : ℂ) * ((r : ℂ) * (x : ℂ)) := by
    rw [ev_value, v2_p, E_v2 c r x s 0 0 (by omega) (by omega)]
    simp
    ring
  have C : ∀ a, ev c r x s (value (curlT a)) = 0 := fun a => value_zero c r x s _ (curl_zero c r x s hr a).1
  have GG : ∀ a b, ev c r x s (value (G a b)) = 0 := fun a b => value_zero c r x s _ (G_zero c r x s hr a b)
  have z : ∀ a b : Fin 3, Const1 c r x s (g a b) 0 → ev c r x s (value (g a b)) = 0 :=
    fun a b h => value_zero c r x s _ h.1
  have d : ∀ (a b : Fin 3) (w : ℂ), (g a b).p = 0 → Const1 c r x s (g a b) w → ev c r x s (value (g a b)) = w := by
    intro a b w hp h
    rw [ev_value, hp, h.1]
    simp
  have p00 : (g 0 0).p = 0 := by rw [g00, dRho_p_one _ v0_p]
  have p11 : (g 1 1).p = 0 := by rw [g11]; change v0.p - 1 = 0; rw [v0_p]; rfl
  have p22 : (g 2 2).p = 0 := by rw [g22, dZ_p, v2_p]
  rw [e]
  simp only [List.map_cons, List.map_nil]
  rw [V0, V1, V2, C 0, C 1, C 2, d 0 0 _ p00 (G00 c r x s hr), z 0 1 (G01 c r x s), z 0 2 (G02 c r x s hr),
    z 1 0 (G10 c r x s hr), d 1 1 _ p11 (G11 c r x s hr), z 1 2 (G12 c r x s), z 2 0 (G20 c r x s),
    z 2 1 (G21 c r x s), d 2 2 _ p22 (G22 c r x s hr)]
  simp only [GG]

end LinearFlow

#print axioms LinearFlow.linear_flow
