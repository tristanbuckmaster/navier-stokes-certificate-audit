import Audit.Common.AmplitudeTrees

/-!
# The term `psi = x h(t)` at the origin: its linear part is bounded

`bounds/cell_polynomials.md`, `counted_degrees`, "The change at the origin", (1). For `j = 0` the harmonic may have a
term `psi` of order 1 at the origin; its part of order 1 is `c x r`, `r = L0 t / (1 - t)`, with `D r = r`. Here the
expression trees of `AmplitudeTrees` are evaluated for this field (no phase): `LinearFlow.linear_flow` gives all 24
amplitudes: the velocity `(-c rho, 0, 2 c z)`, the gradient `diag(-c, -c, 2 c)`, the curl and its gradient 0. So the
amplitudes of this part are bounded. The rest of the field has order 2 (`AmplitudeTrees.power_table`).
-/

open DegreeCount AmplitudeTrees

namespace LinearFlow

/-- The only scalar is `psi`. -/
def hasPsi : Fld → Bool
  | .psi => true
  | _ => false

/-- The values of the symbols at a point: `s` stands for `q^(1/2)`; the phase factors `K`, `DK`, `D^2 K` are 0; the
jets of `psi = c x r` are `D^a psi = c x r`, `D^a d_x psi = c r`, and 0 from the second derivative in `x` on. -/
noncomputable def env (c r x s : ℝ) : Sym → ℝ → ℝ → ℂ := fun σ _ _ =>
  match σ with
  | .x => x
  | .q => 1 - x ^ 2
  | .r => r
  | .ri => (r : ℂ)⁻¹
  | .sq => s
  | .isq => (s : ℂ)⁻¹
  | .K => 0
  | .K1 => 0
  | .K2 => 0
  | .J _ _ 0 => c * r * x
  | .J _ _ 1 => c * r
  | .J _ _ _ => 0

variable (c r x s : ℝ)

/-- The value of an expression; the exact 0 is 0. -/
noncomputable def ev (o : Ex) : ℂ :=
  match o with
  | none => 0
  | some e => eval (env c r x s) e 0 0

/-- The value of the entry `(a, b)` of a table. -/
noncomputable def E (f : Rho) (a b : ℕ) : ℂ := ev c r x s (f.F a b)

@[simp] lemma ev_none : ev c r x s none = 0 := rfl

@[simp] lemma ev_sym (σ : Sym) : ev c r x s (sym σ) = env c r x s σ 0 0 := rfl

@[simp] lemma ev_const (z : ℂ) : ev c r x s (some (.const z)) = z := rfl

@[simp] lemma ev_add (a b : Ex) : ev c r x s (add a b) = ev c r x s a + ev c r x s b := by
  cases a <;> cases b <;> simp [add, ev, eval]

@[simp] lemma ev_mul (a b : Ex) : ev c r x s (mul a b) = ev c r x s a * ev c r x s b := by
  cases a <;> cases b <;> simp [mul, ev, eval]

@[simp] lemma ev_scale (z : ℂ) (a : Ex) : ev c r x s (scale z a) = z * ev c r x s a := by
  cases a <;> simp [scale, ev, eval]

lemma E_timesX (f : Rho) (a b : ℕ) :
    ev c r x s (timesX f a b) = x * E c r x s f a b + b * E c r x s f a (b - 1) := by
  unfold timesX E
  rw [ev_add, ev_mul, ev_sym]
  split_ifs with h
  · simp [h, env]
  · simp [env]

lemma E_timesQq (f : Rho) (a b : ℕ) :
    ev c r x s (timesQq f a b) = (1 - (x : ℂ) ^ 2) * E c r x s f a b - 2 * b * x * E c r x s f a (b - 1)
      - b * (b - 1) * E c r x s f a (b - 2) := by
  unfold timesQq E
  rcases b with _ | _ | b
  · simp [env]
  · simp [env]; ring
  · have h : ¬ (b + 1 + 1 ≤ 1) := by omega
    simp [env, h]; ring

/-- `times_r_power` at the radial order 0 and 1. -/
lemma E_timesR0 (n : ℤ) (rn : Ex) (f : Rho) (b : ℕ) :
    ev c r x s (timesR n rn f 0 b) = ev c r x s rn * E c r x s f 0 b := by
  simp [timesR, sum, E, List.range_succ]

lemma E_timesR1 (n : ℤ) (rn : Ex) (f : Rho) (b : ℕ) :
    ev c r x s (timesR n rn f 1 b) = ev c r x s rn * (n * E c r x s f 0 b + E c r x s f 1 b) := by
  simp [timesR, sum, E, List.range_succ]

lemma cadd_same (f g : Rho) (z : ℂ) (h : f.p = g.p) :
    cadd f g z = ⟨f.p, min f.ord g.ord, fun a b => add (f.F a b) (scale z (g.F a b))⟩ := by
  unfold cadd
  have h1 : ((f.p - g.p) / 2).toNat = 0 := by omega
  have h2 : ((g.p - f.p) / 2).toNat = 0 := by omega
  simp only [h1, h2, lowerN]

lemma cadd_first (f g : Rho) (z : ℂ) (h : f.p = g.p + 2) :
    cadd f g z = ⟨(lower f).p, min (lower f).ord g.ord, fun a b => add ((lower f).F a b) (scale z (g.F a b))⟩ := by
  unfold cadd
  have h1 : ((f.p - g.p) / 2).toNat = 1 := by omega
  have h2 : ((g.p - f.p) / 2).toNat = 0 := by omega
  simp only [h1, h2, lowerN]

lemma cadd_second (f g : Rho) (z : ℂ) (h : g.p = f.p + 2) :
    cadd f g z = ⟨f.p, min f.ord (lower g).ord, fun a b => add (f.F a b) (scale z ((lower g).F a b))⟩ := by
  unfold cadd
  have h1 : ((f.p - g.p) / 2).toNat = 0 := by omega
  have h2 : ((g.p - f.p) / 2).toNat = 1 := by omega
  simp only [h1, h2, lowerN]

lemma lower_zero (f : Rho) (a b : ℕ) (h : ∀ a' ≤ a, ∀ b' ≤ b, E c r x s f a' b' = 0) :
    E c r x s (lower f) a b = 0 := by
  have q : ∀ a' ≤ a, ev c r x s (timesQq f a' b) = 0 := fun a' ha => by
    rw [E_timesQq, h a' ha b le_rfl, h a' ha (b - 1) (by omega), h a' ha (b - 2) (by omega)]; ring
  change ev c r x s (timesR 2 r2 ⟨f.p, f.ord, timesQq f⟩ a b) = 0
  unfold timesR
  rw [ev_mul]
  refine mul_eq_zero_of_right _ ?_
  have : ∀ (l : List ℕ) (g : ℕ → Ex) (o : Ex), ev c r x s o = 0 → (∀ k ∈ l, ev c r x s (g k) = 0) →
      ev c r x s ((l.map g).foldl add o) = 0 := by
    intro l g
    induction l with
    | nil => intro o ho _; exact ho
    | cons k l ih =>
      intro o ho hl
      refine ih _ ?_ (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      rw [ev_add, ho, hl k List.mem_cons_self, add_zero]
  refine this _ _ none rfl fun k hk => ?_
  have ka : k ≤ a := by
    have := List.mem_range.1 hk
    omega
  rw [ev_scale]
  exact mul_eq_zero_of_right _ (q k ka)

/-- The table `g` of `d_rho` before the division: `D f - x d_x f`. -/
noncomputable def gr (f : Rho) (a b : ℕ) : ℂ :=
  E c r x s f (a + 1) b - x * E c r x s f a (b + 1) - b * E c r x s f a b

lemma E_dRho_g (f : Rho) (a b : ℕ) :
    ev c r x s ((cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1)).F a b)
      = gr c r x s f a b := by
  rw [cadd_same _ _ _ (by rfl)]
  change ev c r x s (add (f.F (a + 1) b) (scale (-1) (timesX (shiftX f) a b))) = _
  rw [ev_add, ev_scale, E_timesX]
  unfold gr E shiftX
  rcases b with _ | b
  · simp; ring
  · simp; ring

/-- `d_rho` of a table with `p = 0`. -/
lemma E_dRho_zero0 (f : Rho) (hp : f.p = 0) (b : ℕ) :
    E c r x s (dRho f) 0 b = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * gr c r x s f 0 b := by
  unfold dRho
  rw [if_pos hp]
  change ev c r x s (timesR (-2) rm2 _ 0 b) = _
  rw [E_timesR0]
  unfold E
  rw [E_dRho_g]
  simp [rm2, env]

/-- `d_rho` of a table with `p = 1`: `d_rho(rho F)` at the radial order 0. -/
lemma E_dRho_one0 (f : Rho) (hp : f.p = 1) (hr : r ≠ 0) (b : ℕ) :
    E c r x s (dRho f) 0 b = (1 - (x : ℂ) ^ 2) * gr c r x s f 0 b - 2 * b * x * gr c r x s f 0 (b - 1)
      - b * (b - 1) * gr c r x s f 0 (b - 2) + E c r x s f 0 b := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : f.p ≠ 0 := by rw [hp]; decide
  unfold dRho
  rw [if_neg h1, cadd_first]
  swap
  · change f.p + 1 = f.p - 1 + 2
    ring
  unfold E
  simp only []
  rw [ev_add, ev_scale, one_mul]
  congr 1
  · change ev c r x s (timesR 2 r2 _ 0 b) = _
    rw [E_timesR0]
    unfold E
    simp only []
    rw [E_timesQq]
    have h : ∀ k, E c r x s ⟨f.p + 1, (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1)).ord,
        timesR (-2) rm2 (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1))⟩ 0 k
        = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * gr c r x s f 0 k := by
      intro k
      change ev c r x s (timesR (-2) rm2 _ 0 k) = _
      rw [E_timesR0]
      unfold E
      rw [E_dRho_g]
      simp [rm2, env]
    rw [h, h, h]
    simp only [r2, ev_mul, ev_sym, env]
    field_simp
  · change ev c r x s (scale (f.p : ℂ) (f.F 0 b)) = _
    rw [ev_scale, hp]; simp

/-- The table `h` of `d_z`: `x D f + q d_x f`. -/
noncomputable def hz (f : Rho) (a b : ℕ) : ℂ :=
  x * E c r x s f (a + 1) b + b * E c r x s f (a + 1) (b - 1) + (1 - (x : ℂ) ^ 2) * E c r x s f a (b + 1)
    - 2 * b * x * E c r x s f a b - b * (b - 1) * E c r x s f a (b - 1)

lemma E_dZ_h (f : Rho) (a b : ℕ) :
    ev c r x s ((cadd ⟨(shiftD f).p, (shiftD f).ord, timesX (shiftD f)⟩
      ⟨(shiftX f).p, (shiftX f).ord, timesQq (shiftX f)⟩ 1).F a b) = hz c r x s f a b := by
  rw [cadd_same _ _ _ (by rfl)]
  change ev c r x s (add (timesX (shiftD f) a b) (scale 1 (timesQq (shiftX f) a b))) = _
  rw [ev_add, ev_scale, E_timesX, E_timesQq]
  unfold hz E shiftD shiftX
  rcases b with _ | _ | b
  · simp
  · simp; ring
  · simp; ring

lemma E_dZ0 (f : Rho) (b : ℕ) : E c r x s (dZ f) 0 b = (r : ℂ)⁻¹ * hz c r x s f 0 b := by
  change ev c r x s (timesR (-1) rm1 _ 0 b) = _
  rw [E_timesR0]
  unfold E
  rw [E_dZ_h]
  simp [rm1, env]

lemma E_dZ1 (f : Rho) (b : ℕ) :
    E c r x s (dZ f) 1 b = (r : ℂ)⁻¹ * (hz c r x s f 1 b - hz c r x s f 0 b) := by
  change ev c r x s (timesR (-1) rm1 _ 1 b) = _
  rw [E_timesR1]
  unfold E
  rw [E_dZ_h, E_dZ_h]
  simp [rm1, env]
  try ring_nf
  try exact Or.inl trivial

/-- `d_rho` of a table with `p = 0`, at the radial order 1. -/
lemma E_dRho_zero1 (f : Rho) (hp : f.p = 0) :
    E c r x s (dRho f) 1 0 = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * (gr c r x s f 1 0 - 2 * gr c r x s f 0 0) := by
  unfold dRho
  rw [if_pos hp]
  change ev c r x s (timesR (-2) rm2 _ 1 0) = _
  rw [E_timesR1]
  unfold E
  rw [E_dRho_g, E_dRho_g]
  simp [rm2, env]
  try ring_nf
  try exact Or.inl trivial

/-- `d_rho` of a table with `p = 1`, at the radial order 1. -/
lemma E_dRho_one1 (f : Rho) (hp : f.p = 1) (hr : r ≠ 0) :
    E c r x s (dRho f) 1 0 = (1 - (x : ℂ) ^ 2) * gr c r x s f 1 0 + E c r x s f 1 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : f.p ≠ 0 := by rw [hp]; decide
  unfold dRho
  rw [if_neg h1, cadd_first]
  swap
  · change f.p + 1 = f.p - 1 + 2
    ring
  unfold E
  simp only []
  rw [ev_add, ev_scale, one_mul]
  congr 1
  · change ev c r x s (timesR 2 r2 _ 1 0) = _
    rw [E_timesR1]
    unfold E
    simp only []
    rw [E_timesQq, E_timesQq]
    have h0 : E c r x s ⟨f.p + 1, (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1)).ord,
        timesR (-2) rm2 (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1))⟩ 0 0
        = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * gr c r x s f 0 0 := by
      change ev c r x s (timesR (-2) rm2 _ 0 0) = _
      rw [E_timesR0]
      unfold E
      rw [E_dRho_g]
      simp [rm2, env]
    have h1' : E c r x s ⟨f.p + 1, (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1)).ord,
        timesR (-2) rm2 (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1))⟩ 1 0
        = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * (gr c r x s f 1 0 - 2 * gr c r x s f 0 0) := by
      change ev c r x s (timesR (-2) rm2 _ 1 0) = _
      rw [E_timesR1]
      unfold E
      rw [E_dRho_g, E_dRho_g]
      simp [rm2, env]
      try ring_nf
      try exact Or.inl trivial
    rw [h0, h1']
    simp only [r2, ev_mul, ev_sym, env]
    simp
    field_simp
    try ring
  · change ev c r x s (scale (f.p : ℂ) (f.F 1 0)) = _
    rw [ev_scale, hp]; simp

/-- The table is 0 at the radial and angular orders `(0,0)`, `(1,0)`, `(0,1)`. -/
def Zero1 (f : Rho) : Prop := E c r x s f 0 0 = 0 ∧ E c r x s f 1 0 = 0 ∧ E c r x s f 0 1 = 0

lemma E_dRho_zeroTable (f : Rho) (h : Zero1 c r x s f) : E c r x s (dRho f) 0 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  have g : gr c r x s f 0 0 = 0 := by
    unfold gr
    rw [h1, h2]; simp
  have g' : E c r x s ⟨f.p + 1, (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1)).ord,
      timesR (-2) rm2 (cadd (shiftD f) ⟨(shiftX f).p, (shiftX f).ord, timesX (shiftX f)⟩ (-1))⟩ 0 0 = 0 := by
    change ev c r x s (timesR (-2) rm2 _ 0 0) = _
    rw [E_timesR0]
    unfold E
    rw [E_dRho_g, g, mul_zero]
  unfold dRho
  split_ifs with hp
  · exact g'
  · rw [cadd_first]
    swap
    · change f.p + 1 = f.p - 1 + 2
      ring
    unfold E
    simp only []
    rw [ev_add, ev_scale, one_mul]
    have l := lower_zero c r x s _ 0 0 (fun a ha b hb => by
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact g')
    unfold E at l
    rw [l, zero_add]
    change ev c r x s (scale (f.p : ℂ) (f.F 0 0)) = 0
    rw [ev_scale]
    exact mul_eq_zero_of_right _ h0

lemma E_dZ_zeroTable (f : Rho) (h : Zero1 c r x s f) : E c r x s (dZ f) 0 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [E_dZ0]
  unfold hz
  rw [h1, h2, h0]
  simp

/-! ## The velocity of `psi = c x r` -/

lemma add_none (a : Ex) : add a none = a := by cases a <;> rfl

lemma mul_none_left (b : Ex) : mul none b = none := by cases b <;> rfl

/-- With the phase weight 0 the twisted jets are the jets. -/
lemma twisted_zero (F : Tab) (p m : ℕ) (hp : p ≤ 3) : twisted 0 F p m = F p m := by
  rcases p with _ | _ | _ | _ | p
  · rfl
  · simp [twisted, wt, scale, mul_none_left, add_none]
  · simp [twisted, wt, scale, mul_none_left, add_none]
  · simp [twisted, wt, scale, mul_none_left, add_none]
  · omega

lemma ev_sum3 (f : ℕ → Ex) (k : ℕ) :
    ev c r x s (sum ((List.range k).map f)) = ∑ i ∈ Finset.range k, ev c r x s (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sum, List.range_succ]

/-- The components: `U = c r (3 x^2 - 1)` and its derivatives, `V = -3 c x r`, `w = 0`. -/
noncomputable def comp : Comp := compZero hasPsi 0

noncomputable def Uv : ℕ → ℂ
  | 0 => c * r * (3 * x ^ 2 - 1)
  | 1 => 6 * c * r * x
  | _ => 6 * c * r

noncomputable def Vv : ℕ → ℂ
  | 0 => -3 * c * r * x
  | 1 => -3 * c * r
  | _ => 0

lemma ev_psi (p m : ℕ) (hp : p ≤ 3) :
    ev c r x s (twisted 0 (jet hasPsi .psi) p m) = match m with
      | 0 => (c : ℂ) * r * x
      | 1 => c * r
      | _ => 0 := by
  rw [twisted_zero _ _ _ hp]
  rcases m with _ | _ | m <;> rfl

lemma ev_absent (f : Fld) (hf : hasPsi f = false) (p m : ℕ) (hp : p ≤ 3) :
    ev c r x s (twisted 0 (jet hasPsi f) p m) = 0 := by
  rw [twisted_zero _ _ _ hp]
  simp [jet, hf]

lemma ev_u (p m : ℕ) (hp : p ≤ 2) (hm : m ≤ 2) : ev c r x s (comp.u p m) = Uv c r x m := by
  have h3 : p ≤ 3 := by omega
  change ev c r x s (scale (-1) (timesQ (twisted 0 (jet hasPsi .psi)) p (m + 1))) = _
  rw [ev_scale]
  unfold timesQ
  rw [ev_sum3]
  rcases m with _ | _ | _ | m
  · simp [Finset.sum_range_succ, ev_psi c r x s p _ h3, dq, env, Uv]; ring
  · simp [Finset.sum_range_succ, ev_psi c r x s p _ h3, dq, env, Uv]; ring
  · have c31 : Nat.choose 3 1 = 3 := rfl
    have c32 : Nat.choose 3 2 = 3 := rfl
    simp [Finset.sum_range_succ, ev_psi c r x s p _ h3, dq, env, Uv, c31, c32]; ring
  · omega

lemma ev_ut (p m : ℕ) (hp : p ≤ 2) (hm : m ≤ 2) : ev c r x s (comp.ut p m) = Vv c r x m := by
  change ev c r x s (scale (-1) (add (twisted 0 (jet hasPsi .psi) (p + 1) m)
    (scale 2 (twisted 0 (jet hasPsi .psi) p m)))) = _
  rw [ev_scale, ev_add, ev_scale, ev_psi c r x s (p + 1) m (by omega), ev_psi c r x s p m (by omega)]
  rcases m with _ | _ | _ | m
  · simp [Vv]; ring
  · simp [Vv]; ring
  · simp [Vv]
  · omega

lemma ev_w (p m : ℕ) (hp : p ≤ 2) : ev c r x s (comp.w p m) = 0 := by
  have om : ∀ q ≤ 2, ev c r x s (twisted 0 (jet hasPsi .omega) q m) = 0 := fun q hq =>
    ev_absent c r x s .omega rfl q m (by omega)
  have sw := ev_absent c r x s .swirl rfl p m (by omega)
  unfold comp compZero
  dsimp only
  rw [ev_add, ev_mul, sw, add_zero]
  refine mul_eq_zero_of_right _ ?_
  rcases p with _ | _ | _ | p
  · exact om 0 (by omega)
  · change ev c r x s (add (twisted 0 (jet hasPsi .omega) 1 m) (twisted 0 (jet hasPsi .omega) 0 m)) = 0
    rw [ev_add, om 1 (by omega), om 0 (by omega), add_zero]
  · change ev c r x s (add (add (twisted 0 (jet hasPsi .omega) 2 m) (scale 2 (twisted 0 (jet hasPsi .omega) 1 m)))
      (twisted 0 (jet hasPsi .omega) 0 m)) = 0
    rw [ev_add, ev_add, ev_scale, om 2 (by omega), om 1 (by omega), om 0 (by omega)]; ring
  · omega

noncomputable def v0 : Rho := velocity comp 0
noncomputable def v1 : Rho := velocity comp 1
noncomputable def v2 : Rho := velocity comp 2

lemma v0_p : v0.p = 1 := rfl
lemma v1_p : v1.p = 1 := rfl
lemma v2_p : v2.p = 0 := by
  change (cadd _ _ (-1)).p = 0
  rw [cadd_same _ _ _ (by rfl)]

/-- `F_0 = -c`. -/
lemma E_v0 (hr : r ≠ 0) (a b : ℕ) (h : a + b ≤ 2) :
    E c r x s v0 a b = if a = 0 ∧ b = 0 then -(c : ℂ) else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  set A : Rho := cadd ⟨0, 2, comp.u⟩ ⟨0, 2, timesX ⟨0, 2, comp.ut⟩⟩ 1 with hA
  have inner : ∀ i ≤ 2, ∀ k ≤ 2, E c r x s A i k
      = Uv c r x k + (x * Vv c r x k + k * Vv c r x (k - 1)) := by
    intro i hi k hk
    rw [hA, cadd_same _ _ _ (by rfl)]
    change ev c r x s (add (comp.u i k) (scale 1 (timesX ⟨0, 2, comp.ut⟩ i k))) = _
    rw [ev_add, ev_scale, one_mul, E_timesX, ev_u c r x s i k hi hk]
    unfold E
    rw [ev_ut c r x s i k hi hk, ev_ut c r x s i (k - 1) hi (by omega)]
  change ev c r x s (timesR (-1) rm1 A a b) = _
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  rcases a with _ | _ | _ | a
  · rw [E_timesR0, inner 0 (by omega) b hb]
    rcases b with _ | _ | _ | b
    · simp [rm1, env, Uv, Vv]; field_simp; ring
    · simp [rm1, env, Uv, Vv]; right; ring
    · simp [rm1, env, Uv, Vv]; right; ring
    · omega
  · rw [E_timesR1, inner 0 (by omega) b hb, inner 1 (by omega) b hb]
    simp
  · have e : ev c r x s (timesR (-1) rm1 A 2 b)
        = ev c r x s rm1 * (E c r x s A 0 b - 2 * E c r x s A 1 b + E c r x s A 2 b) := by
      have c21 : Nat.choose 2 1 = 2 := rfl
      simp [timesR, sum, E, List.range_succ, c21]
      try ring_nf
      try exact Or.inl trivial
    rw [e, inner 0 (by omega) b hb, inner 1 (by omega) b hb, inner 2 (by omega) b hb]
    simp
    right; ring
  · omega

lemma E_v1 (a b : ℕ) (h : a + b ≤ 2) : E c r x s v1 a b = 0 := by
  set W : Rho := ⟨0, 2, comp.w⟩ with hW
  change ev c r x s (timesR (-1) rm1 W a b) = _
  have z : ∀ i ≤ 2, E c r x s W i b = 0 := fun i hi => ev_w c r x s i b hi
  rcases a with _ | _ | _ | a
  · rw [E_timesR0, z 0 (by omega), mul_zero]
  · rw [E_timesR1, z 0 (by omega), z 1 (by omega)]; simp
  · have c21 : Nat.choose 2 1 = 2 := rfl
    have z0 := z 0 (by omega)
    have z1 := z 1 (by omega)
    have z2 := z 2 (by omega)
    unfold E at z0 z1 z2
    simp [timesR, sum, List.range_succ, c21, z0, z1, z2]
  · omega

/-- `v_z = x U - q V = 2 c z`. -/
lemma E_v2 (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    E c r x s v2 a b = if b = 0 then 2 * (c : ℂ) * r * x else if b = 1 then 2 * c * r else 0 := by
  unfold v2 velocity
  change ev c r x s ((cadd ⟨0, 2, timesX ⟨0, 2, comp.u⟩⟩ ⟨0, 2, timesQq ⟨0, 2, comp.ut⟩⟩ (-1)).F a b) = _
  rw [cadd_same _ _ _ (by rfl)]
  change ev c r x s (add (timesX ⟨0, 2, comp.u⟩ a b) (scale (-1) (timesQq ⟨0, 2, comp.ut⟩ a b))) = _
  rw [ev_add, ev_scale, E_timesX, E_timesQq]
  unfold E
  simp only []
  rw [ev_u c r x s a b ha hb, ev_u c r x s a (b - 1) ha (by omega), ev_ut c r x s a b ha hb,
    ev_ut c r x s a (b - 1) ha (by omega), ev_ut c r x s a (b - 2) ha (by omega)]
  rcases b with _ | _ | _ | b
  · simp [Uv, Vv]; ring
  · simp [Uv, Vv]; ring
  · simp [Uv, Vv]; ring
  · omega

end LinearFlow

#print axioms LinearFlow.E_v2
