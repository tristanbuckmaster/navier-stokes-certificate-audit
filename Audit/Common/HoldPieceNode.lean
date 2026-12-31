import Audit.Common.HoldLocalCoords

/-!
# `holds/enclosures.py`, `cell_errors`: one node of a piece, from the operations

Page: `holds/enclosures.md`, "Where S and S' come from", steps 2 to 6: the chain for one node of a piece, from the
rounded operations of `param_map` to the radius and the two quotients. The facts about the piece are hypotheses
(`NodeFacts`). Not here: the factor `1+2u` of `inner_node`, the case analysis of step 6 on the ring, and the last
product for `S'`.
-/

open NSOrbit NSOrbit.KitFloat Complex

namespace holds.enclosures.HoldQuotients

/-- The exact side at `x`: the constant `c`, the line `c x`, the arc of radius `c`. -/
noncomputable def side : Kind → ℝ → ℝ → ℝ
  | .const, c, _ => c
  | .line, c, x => c * x
  | .arc, c, x => Real.sqrt (c ^ 2 - x ^ 2)

/-- `arc_value` with `1 + 10 u` in place of `1.001`. -/
theorem arc_sharp {c v l q1 q2 q3 lh : ℝ} (c0 : 0 < c) (v0 : 0 ≤ v) (l0 : 0 ≤ l) (hl : l ^ 2 = c ^ 2 - v ^ 2)
    (big : 4899 / 10000 * c ≤ l) (h1 : |q1 - c * c| ≤ u * |c * c|) (h2 : |q2 - v * v| ≤ u * |v * v|)
    (h3 : |q3 - (q1 - q2)| ≤ u * |q1 - q2|) (h4 : |lh - Real.sqrt q3| ≤ u * Real.sqrt q3) :
    |lh - l| ≤ (1 + 10 * u) * (c ^ 2 / l + l) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have lp : 0 < l := lt_of_lt_of_le (by positivity) big
  have vc : v * v ≤ c * c := by nlinarith only [hl, sq_nonneg l]
  rw [abs_of_nonneg (mul_self_nonneg c)] at h1
  rw [abs_of_nonneg (mul_self_nonneg v)] at h2
  have cc : 0 ≤ c * c := mul_self_nonneg c
  have d1 : |(q1 - q2) - l * l| ≤ u * (c * c + v * v) := by
    have e : (q1 - q2) - l * l = (q1 - c * c) - (q2 - v * v) := by nlinarith only [hl]
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have dq : |q3 - l * l| ≤ u * (c * c + v * v + l * l) + 2 * u * u * (c * c) := by
    have a1 : |q1 - q2| ≤ l * l + u * (c * c + v * v) := by
      have := abs_sub_abs_le_abs_sub (q1 - q2) (l * l)
      rw [abs_of_nonneg (mul_self_nonneg l)] at this
      linarith
    have a2 := (abs_sub_le q3 (q1 - q2) (l * l)).trans (add_le_add (h3.trans (mul_le_mul_of_nonneg_left a1 hu)) d1)
    have a3 := mul_le_mul_of_nonneg_left (show c * c + v * v ≤ 2 * (c * c) by linarith) (mul_nonneg hu hu)
    linarith
  have dq' : |q3 - l * l| ≤ u * (2 * (c * c)) + 2 * u * u * (c * c) := by
    have : c * c + v * v + l * l = 2 * (c * c) := by nlinarith only [hl]
    rw [this] at dq; exact dq
  have q30 : 0 ≤ q3 := by
    have a1 := (abs_le.1 dq').1
    have a2 : 24 / 100 * (c * c) ≤ l * l := by
      have := mul_le_mul big big (by positivity) l0
      linarith
    have a3 := mul_le_mul_of_nonneg_right (show u * 2 + 2 * u * u ≤ 1 / 10 by
      have := mul_le_mul_of_nonneg_left us hu; linarith) cc
    nlinarith only [a1, a2, a3, cc]
  set s := Real.sqrt q3 with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s * s = q3 := Real.mul_self_sqrt q30
  have a1 : |s - l| * (s + l) = |q3 - l * l| := by
    have e : (s - l) * (s + l) = q3 - l * l := by rw [← s2]; ring
    rw [← e, abs_mul, abs_of_nonneg (add_nonneg s0 l0)]
  have a3 : |s - l| * l ≤ u * (2 * (c * c)) + 2 * u * u * (c * c) :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (a1.le.trans dq')
  have a5 : |s - l| ≤ 9 * u * l := by
    have c4 : c * c ≤ 417 / 100 * (l * l) := by
      have := mul_le_mul big big (by positivity) l0
      linarith
    have b1 : |s - l| * l ≤ (9 * u * l) * l := by
      refine a3.trans ?_
      have b2 := mul_le_mul_of_nonneg_left c4 (show 0 ≤ u * 2 + 2 * u * u from
        add_nonneg (mul_nonneg hu (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) hu) hu))
      have b3 : (u * 2 + 2 * u * u) * (417 / 100) ≤ 9 * u := by
        have := mul_le_mul_of_nonneg_left us hu; linarith
      have b4 := mul_le_mul_of_nonneg_right b3 (mul_self_nonneg l)
      linarith
    exact le_of_mul_le_mul_right b1 lp
  have sl : s ≤ (1 + 9 * u) * l := by
    have := (abs_le.1 a5).2
    linarith
  have sl' : (1 - 9 * u) * l ≤ s := by
    have := (abs_le.1 a5).1
    linarith
  have a8 : |s - l| * l ≤ u * (c * c) * (1 + 10 * u) := by
    have U0 : 0 ≤ u * (c * c) := mul_nonneg hu cc
    have b0 : |s - l| * l * (2 - 9 * u) ≤ 2 * (u * (c * c) * (1 + u)) := by
      have b : |s - l| * ((2 - 9 * u) * l) ≤ |s - l| * (s + l) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have := b.trans (a1.le.trans dq')
      linarith
    have b1 : 2 * (1 + u) ≤ (1 + 10 * u) * (2 - 9 * u) := by
      have := mul_le_mul_of_nonneg_left us hu; linarith
    have b2 := mul_le_mul_of_nonneg_left b1 U0
    have b3 : |s - l| * l * (2 - 9 * u) ≤ u * (c * c) * (1 + 10 * u) * (2 - 9 * u) := by
      linarith
    exact le_of_mul_le_mul_right b3 (by linarith)
  have a9 : |s - l| ≤ u * (c ^ 2 / l) * (1 + 10 * u) := by
    have e : u * (c ^ 2 / l) * (1 + 10 * u) * l = u * (c * c) * (1 + 10 * u) := by
      field_simp
    exact le_of_mul_le_mul_right (a8.trans_eq e.symm) lp
  have a10 : |lh - s| ≤ u * ((1 + 9 * u) * l) := h4.trans (mul_le_mul_of_nonneg_left sl hu)
  refine (abs_sub_le lh s l).trans ((add_le_add a10 a9).trans ?_)
  have Y0 : 0 ≤ u * l := mul_nonneg hu l0
  have k2 := mul_le_mul_of_nonneg_left (show 1 + 9 * u ≤ 1 + 10 * u by linarith) Y0
  linarith

/-- A side under the shift of the outer variable: first order, size of the shift, and the change of the size `e`. -/
lemma side_shift (s : Kind) {c v dv l : ℝ} (v0 : 0 < v) (v2 : v ≤ 2) (l0 : 0 ≤ l) (l3 : l ≤ 3)
    (e : l = side s c v) (hdv : |dv| ≤ 21 * u) (line : s = .line → |dv| ≤ 14 * v * u)
    (arc : s = .arc → l ^ 2 = c ^ 2 - v ^ 2 ∧ 48989 / 100000 ≤ l ∧ v ≤ 17796 / 10000 * l) :
    |side s c (v + dv) - l - slope s v l * dv| ≤ 10 * dv ^ 2 ∧ |slope s v l * dv| ≤ 50 * u ∧
      |side s c (v + dv) - l| ≤ 60 * u ∧ 0 ≤ side s c (v + dv) ∧
      |esize s (v + dv) (side s c (v + dv)) - esize s v l| ≤ 3000 * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  cases s
  · have : side .const c (v + dv) = l := e.symm
    simp only [this, slope, esize, sub_self, zero_mul, abs_zero]
    exact ⟨by positivity, by positivity, by positivity, l0, by positivity⟩
  · have el : l = c * v := e
    have sd : side .line c (v + dv) = c * (v + dv) := rfl
    have cl : slope .line v l = c := by
      simp only [slope]; rw [el]; field_simp
    have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left (el ▸ l0) v0
    have h1 : |c * dv| ≤ 42 * u := by
      rw [abs_mul, abs_of_nonneg c0]
      have h2 := mul_le_mul_of_nonneg_left (line rfl) c0
      have h3 := mul_le_mul_of_nonneg_right l3 hu
      rw [el] at h3
      linarith
    have diff : side .line c (v + dv) - l = c * dv := by rw [sd, el]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [diff, cl, sub_self, abs_zero]; positivity
    · rw [cl]; linarith
    · rw [diff]; linarith
    · rw [sd]
      have h2 := mul_le_mul_of_nonneg_right (show 14 * u ≤ 1 by linarith) v0.le
      have := (abs_le.1 (line rfl)).1
      exact mul_nonneg c0 (by linarith)
    · simp only [esize]; rw [diff]; linarith
  · obtain ⟨hl, lb, vl⟩ := arc rfl
    have lp : 0 < l := by linarith
    set l' := side .arc c (v + dv) with hl'
    have sec : |l' - l - slope .arc v l * dv| ≤ 10 * dv ^ 2 :=
      arc_second v0.le lb vl hl (hdv.trans (by linarith))
    have t : |slope .arc v l * dv| ≤ 40 * u := by
      simp only [slope]
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg v0.le lp.le)]
      have h1 : v / l ≤ 17796 / 10000 := by rw [div_le_iff₀ lp]; exact vl
      have := mul_le_mul h1 hdv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 17796 / 10000)
      linarith
    have dv2 : 10 * dv ^ 2 ≤ u := by
      have h1 := pow_le_pow_left₀ (abs_nonneg dv) hdv 2
      rw [sq_abs] at h1
      have h2 := mul_le_mul_of_nonneg_right (show 4410 * u ≤ 1 by linarith) hu
      linarith
    have d : |l' - l| ≤ 41 * u := by
      have := abs_sub_abs_le_abs_sub (l' - l) (slope .arc v l * dv)
      linarith
    have l'0 : 0 ≤ l' := Real.sqrt_nonneg _
    have l'lb : 48 / 100 ≤ l' := by
      have := (abs_le.1 d).1
      linarith
    have l'p : 0 < l' := by linarith
    refine ⟨sec, t.trans (by linarith), d.trans (by linarith), l'0, ?_⟩
    simp only [esize]
    have num : |(v + dv) ^ 2 * l - v ^ 2 * l'| ≤ 480 * u := by
      have e1 : (v + dv) ^ 2 * l - v ^ 2 * l' = (dv * (2 * v + dv)) * l - v ^ 2 * (l' - l) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg l0, abs_of_nonneg (sq_nonneg v)]
      have h1 : |2 * v + dv| ≤ 5 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * v)]
        linarith
      have h2 := mul_le_mul (mul_le_mul hdv h1 (abs_nonneg _) (by linarith)) l3 l0 (by linarith)
      have h3 := mul_le_mul (pow_le_pow_left₀ v0.le v2 2) d (abs_nonneg _) (by norm_num)
      linarith
    have frac : |(v + dv) ^ 2 / l' - v ^ 2 / l| ≤ 2100 * u := by
      have e1 : (v + dv) ^ 2 / l' - v ^ 2 / l = ((v + dv) ^ 2 * l - v ^ 2 * l') / (l' * l) := by field_simp
      have ll : 235 / 1000 ≤ l' * l := by
        have := mul_le_mul l'lb lb (by norm_num) l'0
        linarith
      rw [e1, abs_div, abs_of_pos (mul_pos l'p lp), div_le_iff₀ (mul_pos l'p lp)]
      have := mul_le_mul_of_nonneg_left ll (show 0 ≤ 2100 * u by linarith)
      linarith
    have e2 : 2 * l' + (v + dv) ^ 2 / l' - (2 * l + v ^ 2 / l)
        = 2 * (l' - l) + ((v + dv) ^ 2 / l' - v ^ 2 / l) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith

/-- **One node, from the operations to the radius and the quotients.** `vh = v + dv` is the held outer variable
(`outer_node` gives `hdv`), `lh`, `hhh` the held sides at `vh` (`line_value`, `arc_sharp`), `kh` the held inner
variable (`inner_node` with the node error `18.015 u`), `d1`, `p`, `wh` the three operations of the last line. The
radius `sqrt (vh^2 + wh^2)` is off by `31.91 u`, the two quotients by `38.3 u` times the other one. -/
theorem node_chain {lo hi : Kind} {v w k l h a b g r K cl ch cLo cHi dv lh hhh kh d1 p wh : ℝ}
    (N : NodeFacts lo hi v w k l h a b g r K cl ch) (hl : l = side lo cLo v) (hh : h = side hi cHi v)
    (al : lo = .arc → cLo = cl) (ah : hi = .arc → cHi = ch) (g1 : g ≤ 1) (vp : 0 < v)
    (hdv : |dv| ≤ NodeFacts.A v a b * u)
    (hlh : |lh - side lo cLo (v + dv)| ≤ (1 + 10 * u) * esize lo (v + dv) (side lo cLo (v + dv)) * u)
    (hhh' : |hhh - side hi cHi (v + dv)| ≤ (1 + 10 * u) * esize hi (v + dv) (side hi cHi (v + dv)) * u)
    (hk : |kh - k| ≤ (901 / 100 * g + k) * u) (h1 : |d1 - (hhh - lh)| ≤ u * |hhh - lh|)
    (h2 : |p - d1 * kh| ≤ u * |d1 * kh|) (h3 : |wh - (lh + p)| ≤ u * |lh + p|) :
    |Real.sqrt ((v + dv) ^ 2 + wh ^ 2) - r| ≤ 3191 / 100 * u * r ∧
      |(v + dv) / Real.sqrt ((v + dv) ^ 2 + wh ^ 2) - v / r| ≤ 383 / 10 * u * (w / r) ∧
      |wh / Real.sqrt ((v + dv) ^ 2 + wh ^ 2) - w / r| ≤ 383 / 10 * u * (v / r) := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have rp := N.r_pos
  have r9 : 9 / 10 ≤ r := le_trans (by norm_num) N.rlo
  have vb2 : v ≤ 2 := by have := N.vb; have := N.b2; linarith
  have Av : NodeFacts.A v a b ≤ 1152 / 100 * b := by
    unfold NodeFacts.A; have := N.a0; have := N.vb; linarith
  have A21 : NodeFacts.A v a b ≤ 21 := by have := N.b2; linarith
  have dv21 : |dv| ≤ 21 * u := hdv.trans (mul_le_mul_of_nonneg_right A21 hu)
  have line : lo = .line ∨ hi = .line → |dv| ≤ 14 * v * u := by
    intro e
    have la : 0 < a ∧ b ≤ 205 / 100 * a := e.elim N.linelo N.linehi
    have : NodeFacts.A v a b ≤ 14 * v := by
      unfold NodeFacts.A; have := N.av; have := la.2; have := la.1; linarith
    exact hdv.trans (mul_le_mul_of_nonneg_right this hu)
  have arclo : lo = .arc → l ^ 2 = cLo ^ 2 - v ^ 2 ∧ 48989 / 100000 ≤ l ∧ v ≤ 17796 / 10000 * l := by
    intro e
    obtain ⟨q, _⟩ := N.arclo e
    have f := N.lofacts e
    exact ⟨by rw [al e]; linarith, f.1, f.2⟩
  have archi : hi = .arc → h ^ 2 = cHi ^ 2 - v ^ 2 ∧ 48989 / 100000 ≤ h ∧ v ≤ 17796 / 10000 * h := by
    intro e
    obtain ⟨q, _⟩ := N.archi e
    have f := N.hifacts e
    exact ⟨by rw [ah e]; linarith, f.1, f.2⟩
  have l3 : l ≤ 3 := by have := N.l2; linarith
  have h3' : h ≤ 3 := by have := N.h2; linarith
  obtain ⟨s1, t1, m1, p1, z1⟩ := side_shift lo vp vb2 N.l0 l3 hl dv21 (fun e => line (Or.inl e)) arclo
  obtain ⟨s2, t2, m2, p2, z2⟩ := side_shift hi vp vb2 N.h0 h3' hh dv21 (fun e => line (Or.inr e)) archi
  set l' := side lo cLo (v + dv) with hl'
  set h' := side hi cHi (v + dv) with hh'
  set el := (1 + 10 * u) * esize lo (v + dv) l' with hel
  set eh := (1 + 10 * u) * esize hi (v + dv) h' with heh
  -- the sizes of the sides
  have esz : ∀ (s : Kind) (x : ℝ), 0 ≤ x → x ≤ 3 → (s = .arc → 48989 / 100000 ≤ x ∧ v ≤ 17796 / 10000 * x) →
      0 ≤ esize s v x ∧ esize s v x ≤ 10 := by
    intro s x x0 x3 hs
    cases s <;> simp only [esize]
    · norm_num
    · exact ⟨x0, by linarith⟩
    · obtain ⟨xb, vx⟩ := hs rfl
      have xp : 0 < x := by linarith
      have q : v ^ 2 / x ≤ 4 := by
        rw [div_le_iff₀ xp, sq]
        have := mul_le_mul vx vb2 vp.le (show 0 ≤ 17796 / 10000 * x by positivity)
        linarith
      exact ⟨add_nonneg (by linarith) (div_nonneg (sq_nonneg _) x0), by linarith⟩
  have E1 := esz lo l N.l0 l3 (fun e => ⟨(arclo e).2.1, (arclo e).2.2⟩)
  have E2 := esz hi h N.h0 h3' (fun e => ⟨(archi e).2.1, (archi e).2.2⟩)
  have esz' : ∀ (s : Kind) (x y : ℝ), 0 ≤ y → (s = .line → 0 ≤ y) → 0 ≤ esize s x y := by
    intro s x y y0 _
    cases s <;> simp only [esize]
    · exact le_rfl
    · exact y0
    · exact add_nonneg (by linarith) (div_nonneg (sq_nonneg _) y0)
  have eb : ∀ (s : Kind) (E E' : ℝ), 0 ≤ E → E ≤ 10 → 0 ≤ E' → |E' - E| ≤ 3000 * u →
      (1 + 10 * u) * E' ≤ 100 ∧ 0 ≤ (1 + 10 * u) * E' ∧ (1 + 10 * u) * E' ≤ E + 4000 * u := by
    intro _ E E' E0 E10 E'0 d
    have d2 := (abs_le.1 d).2
    have E'11 : E' ≤ 11 := by linarith
    have m := mul_le_mul_of_nonneg_left E'11 (show 0 ≤ 10 * u by linarith)
    exact ⟨by linarith, mul_nonneg (by linarith) E'0, by linarith⟩
  have B1 := eb lo _ _ E1.1 E1.2 (esz' lo _ _ p1 (fun _ => p1)) z1
  have B2 := eb hi _ _ E2.1 E2.2 (esz' hi _ _ p2 (fun _ => p2)) z2
  rw [← hel] at B1
  rw [← heh] at B2
  have l'u : l' ≤ 10 := by have := (abs_le.1 m1).2; linarith
  have h'u : h' ≤ 10 := by have := (abs_le.1 m2).2; linarith
  have bl := blend_value (l := l') (h := h') (lh := lh) (hh := hhh) (k := k) (kh := kh) (d1 := d1) (p := p) (w := wh)
    (el := el) (eh := eh) (G := g) p1 p2 l'u h'u B1.2.1 B2.2.1 B1.1 B2.1 N.g0 g1 N.k0 N.k1 hlh hhh' hk h1 h2 h3
  -- the same at the exact `v`
  set W0 := NodeFacts.W lo hi v k l h with hW0
  set d0 := NodeFacts.dsize lo hi v w k l h g with hd0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have diffs : |(|h' - l'|) - (|h - l|)| ≤ 120 * u := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have e : (h' - l') - (h - l) = (h' - h) - (l' - l) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have wshift : |((1 - k) * l' + k * h') - w| ≤ 60 * u := by
    have e : ((1 - k) * l' + k * h') - w = (1 - k) * (l' - l) + k * (h' - h) := by rw [N.blend]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg k1', abs_of_nonneg k0]
    have a := mul_le_mul_of_nonneg_left m1 k1'
    have b := mul_le_mul_of_nonneg_left m2 k0
    linarith
  have dbound : (1 - k) * el + k * eh + 901 / 100 * g * |h' - l'| + 3 * k * |h' - l'| + ((1 - k) * l' + k * h')
      ≤ d0 + 6000 * u := by
    have a := mul_le_mul_of_nonneg_left B1.2.2 k1'
    have b := mul_le_mul_of_nonneg_left B2.2.2 k0
    have D := (abs_le.1 diffs).2
    have cg : 0 ≤ 901 / 100 * g + 3 * k := by have := N.g0; linarith
    have cg2 : 901 / 100 * g + 3 * k ≤ 13 := by have := N.k1; linarith
    have c := mul_le_mul_of_nonneg_left (show |h' - l'| ≤ |h - l| + 120 * u by linarith) cg
    have e := mul_le_mul_of_nonneg_right cg2 (show 0 ≤ 120 * u by linarith)
    have f := (abs_le.1 wshift).2
    rw [hd0]; unfold NodeFacts.dsize
    linarith
  have second : |(((1 - k) * l' + k * h') - w) - W0 * dv| ≤ 10 * dv ^ 2 := by
    have e : (((1 - k) * l' + k * h') - w) - W0 * dv
        = (1 - k) * (l' - l - slope lo v l * dv) + k * (h' - h - slope hi v h * dv) := by
      rw [N.blend, hW0]; unfold NodeFacts.W; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg k1', abs_of_nonneg k0]
    have a := mul_le_mul_of_nonneg_left s1 k1'
    have b := mul_le_mul_of_nonneg_left s2 k0
    linarith
  have dv2 : 10 * dv ^ 2 ≤ 5000 * u ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg dv) dv21 2
    rw [sq_abs] at h1
    have := sq_nonneg u
    linarith
  set dw := wh - w with hdw
  have wh' : wh = w + dw := by rw [hdw]; ring
  have main : |dw - W0 * dv| ≤ (d0 + r / 1000) * u := by
    have tot := (abs_sub_le wh ((1 - k) * l' + k * h') (w + W0 * dv))
    have e1 : wh - (w + W0 * dv) = dw - W0 * dv := by rw [hdw]; ring
    have e2 : ((1 - k) * l' + k * h') - (w + W0 * dv) = (((1 - k) * l' + k * h') - w) - W0 * dv := by ring
    rw [e1, e2] at tot
    have m := mul_le_mul_of_nonneg_right dbound hu
    have small : 111000 * u ^ 2 ≤ r / 1000 * u := by
      have := mul_le_mul_of_nonneg_right (show 115000 * u ≤ r / 1000 by linarith) hu
      have u2 := sq_nonneg u
      linarith
    have := sq_nonneg u
    linarith
  have d100 : d0 ≤ 100 := by
    have a := mul_le_mul_of_nonneg_left E1.2 k1'
    have b := mul_le_mul_of_nonneg_left E2.2 k0
    have D : |h - l| ≤ 3 := abs_le.2 ⟨by linarith [N.h0, l3], by linarith [N.l0, h3']⟩
    have D0 := abs_nonneg (h - l)
    have c := mul_le_mul (show 901 / 100 * g + 3 * k ≤ 13 by have := N.k1; linarith) D D0 (by norm_num : (0 : ℝ) ≤ 13)
    have wv : w ≤ 3 := by
      rw [N.blend]
      have a := mul_le_mul_of_nonneg_left l3 k1'
      have b := mul_le_mul_of_nonneg_left h3' k0
      linarith
    rw [hd0]; unfold NodeFacts.dsize
    linarith
  have Wdv : |W0 * dv| ≤ 50 * u := by
    have e : W0 * dv = (1 - k) * (slope lo v l * dv) + k * (slope hi v h * dv) := by
      rw [hW0]; unfold NodeFacts.W; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (1 - k), abs_mul k, abs_of_nonneg k1', abs_of_nonneg k0]
    have a := mul_le_mul_of_nonneg_left t1 k1'
    have b := mul_le_mul_of_nonneg_left t2 k0
    linarith
  have r3 : r ≤ 3 := by
    have := N.rhi; have := N.K2; linarith
  have sv : |dv| ≤ 100 * u := dv21.trans (by linarith)
  have sw : |dw| ≤ 1000 * u := by
    have := abs_sub_abs_le_abs_sub dw (W0 * dv)
    have m := mul_le_mul_of_nonneg_right (show d0 + r / 1000 ≤ 101 by linarith) hu
    linarith
  have wr : w ≤ r := (sq_le_sq₀ N.w0 rp.le).1 (by have := sq_nonneg v; have := N.r2; linarith)
  have rad := radius_full (dv := dv) (dw := dw) (Wv := W0) (Av := NodeFacts.A v a b) (d := d0) r9 N.w0 wr N.r2 hdv
    main N.radius_first sv sw
  rw [wh']
  have ang := angle_full (dv := dv) (dw := dw) (Wv := W0) (Av := NodeFacts.A v a b) (d := d0) (b := b) r9 N.v0 N.w0
    N.wr.1 N.r2 N.inner Av hdv main N.angle_first.1 N.angle_first.2 sv sw rad r3 vp
  exact ⟨rad, ang⟩

/-- The rounded radius: `r2 = fl (fl (rho^2) + fl (z^2))`, `rr = fl (sqrt r2)`; then `|R' / R - 1| <= 37 u`. -/
theorem radius_rounded {y z a b s rr R : ℝ} (R0 : 0 < R) (close : |Real.sqrt (y ^ 2 + z ^ 2) - R| ≤ 3191 / 100 * u * R)
    (ha : |a - y * y| ≤ u * |y * y|) (hb : |b - z * z| ≤ u * |z * z|) (hs : |s - (a + b)| ≤ u * |a + b|)
    (hr : |rr - Real.sqrt s| ≤ u * Real.sqrt s) : |rr - R| ≤ 37 * u * R := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  set Q := y ^ 2 + z ^ 2 with hQ
  have Q0 : 0 ≤ Q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg (mul_self_nonneg y)] at ha
  rw [abs_of_nonneg (mul_self_nonneg z)] at hb
  have ab : |(a + b) - Q| ≤ u * Q := by
    have e : (a + b) - Q = (a - y * y) + (b - z * z) := by rw [hQ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ha hb).trans (le_of_eq ?_))
    rw [hQ]; ring
  have abb : |a + b| ≤ (1 + u) * Q := by
    have := abs_sub_abs_le_abs_sub (a + b) Q
    rw [abs_of_nonneg Q0] at this
    linarith
  have sQ : |s - Q| ≤ (2 * u + u * u) * Q := by
    refine (abs_sub_le s (a + b) Q).trans ((add_le_add (hs.trans (mul_le_mul_of_nonneg_left abb hu)) ab).trans
      (le_of_eq ?_))
    ring
  have uu := mul_le_mul_of_nonneg_left us hu
  have s0 : 0 ≤ s := by
    have := (abs_le.1 sQ).1
    have := mul_le_mul_of_nonneg_right (show 2 * u + u * u ≤ 1 by linarith) Q0
    linarith
  set q := Real.sqrt Q with hq
  set t := Real.sqrt s with ht
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have q2 : q ^ 2 = Q := Real.sq_sqrt Q0
  have t2 : t ^ 2 = s := Real.sq_sqrt s0
  have tq : |t - q| ≤ (2 * u + u * u) * q := by
    rcases eq_or_lt_of_le q0 with h | h
    · have Qz : Q = 0 := by rw [← q2, ← h]; ring
      rw [Qz, mul_zero, sub_zero] at sQ
      have sz : s = 0 := by
        have := abs_nonneg s
        exact abs_eq_zero.1 (le_antisymm sQ this)
      rw [ht, sz, Real.sqrt_zero, ← h]
      simp
    · refine le_of_mul_le_mul_right ?_ h
      have e : |t - q| * (t + q) = |s - Q| := by
        have : (t - q) * (t + q) = s - Q := by rw [← t2, ← q2]; ring
        rw [← this, abs_mul, abs_of_nonneg (add_nonneg t0 q0)]
      refine (mul_le_mul_of_nonneg_left (show q ≤ t + q by linarith) (abs_nonneg _)).trans (e.le.trans (sQ.trans
        (le_of_eq ?_)))
      rw [← q2]; ring
  have qR : q ≤ (1 + 3191 / 100 * u) * R := by have := (abs_le.1 close).2; linarith
  have tb : t ≤ (1 + 3 * u) * q := by
    have := (abs_le.1 tq).2
    have := mul_le_mul_of_nonneg_right (show u * u ≤ u by linarith) q0
    linarith
  have d1 : |rr - q| ≤ 501 / 100 * u * q := by
    refine (abs_sub_le rr t q).trans ((add_le_add (hr.trans (mul_le_mul_of_nonneg_left tb hu)) tq).trans ?_)
    have h1 := mul_le_mul_of_nonneg_right
      (show u * (1 + 3 * u) + (2 * u + u * u) ≤ 501 / 100 * u by linarith) q0
    linarith
  refine (abs_sub_le rr q R).trans ((add_le_add d1 close).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left qR (show 0 ≤ 501 / 100 * u by linarith)
  have h2 := mul_le_mul_of_nonneg_right (show 501 / 100 * u * (1 + 3191 / 100 * u) + 3191 / 100 * u ≤ 37 * u by
    linarith) R0.le
  linarith

/-- **Step 6, the form of the page**: the error of `t` or `s` is at most `(37.1 M + 4 N) u`. `x` is `t` or `s`,
`tau = x (1-x)`, `c` the factor of `t_error` / `s_error`; `M`, `N` of the ring. -/
theorem ring_form {tau x c M N : ℝ} (h1 : tau ≤ (1 + 1 / 10 ^ 5) * M) (h2 : c * x ≤ 399 / 100 * N) (MN : M ≤ N)
    (M0 : 0 ≤ M) : 371 / 10 * tau + c * x ≤ 371 / 10 * M + 4 * N := by linarith

/-- **The quotient `x = z/R` of a mesh cell**: with the two roundings of the radius and of the quotient, and
`Q <= q (1 + 10^-6)` on the cell. -/
theorem quotient_cell {x xh xr Q q : ℝ} (h1 : |xh - x| ≤ 383 / 10 * u * Q) (h2 : |xr - xh| ≤ 301 / 100 * u)
    (hQ : Q ≤ (1 + 1 / 10 ^ 6) * q) (q0 : 0 ≤ q) : |xr - x| ≤ (384 / 10 * q + 301 / 100) * u := by
  have hu := u_nonneg
  have m := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 383 / 10 * u by linarith)
  have n := mul_le_mul_of_nonneg_right (show 383 / 10 * (1 + 1 / 10 ^ 6) * q ≤ 384 / 10 * q by linarith) hu
  have t := (abs_sub_le xr xh x).trans (add_le_add h2 h1)
  linarith

/-- **The local coordinate of a box**, `(rh - r1) * fl (2 / width) - 1`: `9 u` beside the shift. `width` is exact. -/
theorem box_coordinate {r rh r1 width E d f q xi : ℝ} (wp : 0 < width) (E0 : 0 ≤ E) (hr : |rh - r| ≤ E * u)
    (hE : E * u ≤ width / 10 ^ 6) (inside : |2 * (r - r1) / width - 1| ≤ 1 + 1 / 10 ^ 5)
    (hd : |d - (rh - r1)| ≤ u * |rh - r1|) (hf : |f - 2 / width| ≤ u * |2 / width|) (hq : |q - d * f| ≤ u * |d * f|)
    (hxi : |xi - (q - 1)| ≤ u * |q - 1|) : |xi - (2 * (r - r1) / width - 1)| ≤ (2 * E / width + 9) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  set z := 2 * (r - r1) / width with hz
  have zb : |z| ≤ 2 + 1 / 10 ^ 5 := by
    have := abs_sub_abs_le_abs_sub z 1
    rw [abs_one] at this
    linarith
  set e := 2 * (rh - r) / width with he
  have eb : |e| ≤ 2 * E / width * u := by
    rw [he, abs_div, abs_of_pos wp, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ wp.le
    linarith
  have e6 : 2 * E / width * u ≤ 2 / 10 ^ 6 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ wp]; linarith
  have ze : (rh - r1) * (2 / width) = z + e := by rw [hz, he]; field_simp; ring
  have zeb : |z + e| ≤ 2 + 2 / 10 ^ 5 := (abs_add_le _ _).trans (by linarith [eb.trans e6])
  -- the held product against `(rh - r1) * (2/width)`
  have d' : |d * f - (rh - r1) * (2 / width)| ≤ (2 * u + u * u) * |z + e| := by
    have e1 : d * f - (rh - r1) * (2 / width) = (d - (rh - r1)) * f + (rh - r1) * (f - 2 / width) := by ring
    have fb : |f| ≤ (1 + u) * |2 / width| := by
      have := abs_sub_abs_le_abs_sub f (2 / width)
      linarith
    have e2 : |z + e| = |rh - r1| * |2 / width| := by rw [← ze, abs_mul]
    rw [e1, e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul hd fb (abs_nonneg _) (mul_nonneg hu (abs_nonneg _))
    have b := mul_le_mul_of_nonneg_left hf (abs_nonneg (rh - r1))
    linarith
  rw [ze] at d'
  have dfz : |d * f - (z + e)| ≤ u * (41 / 10) := by
    refine d'.trans ?_
    have a := mul_le_mul_of_nonneg_left zeb (show 0 ≤ 2 * u + u * u by
      have := mul_nonneg hu hu; linarith)
    have b := mul_le_mul_of_nonneg_left (show (2 + u) * (2 + 2 / 10 ^ 5) ≤ 41 / 10 by linarith) hu
    linarith
  have dfb : |d * f| ≤ 2 + 3 / 10 ^ 5 := by
    have := abs_sub_abs_le_abs_sub (d * f) (z + e)
    linarith
  have qb : |q - d * f| ≤ u * (2 + 3 / 10 ^ 5) := hq.trans (mul_le_mul_of_nonneg_left dfb hu)
  have q1 : |q - 1| ≤ 1 + 1 / 10 ^ 4 := by
    have a : q - 1 = (z - 1) + (e + (d * f - (z + e)) + (q - d * f)) := by ring
    rw [a]
    refine (abs_add_le _ _).trans ?_
    have b : |e + (d * f - (z + e)) + (q - d * f)| ≤ 3 / 10 ^ 6 := by
      refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add (eb.trans e6) dfz)) qb) ?_)
      linarith
    linarith
  have last : |xi - (q - 1)| ≤ u * (1 + 1 / 10 ^ 4) := hxi.trans (mul_le_mul_of_nonneg_left q1 hu)
  have split : xi - (z - 1) = (xi - (q - 1)) + (q - d * f) + (d * f - (z + e)) + e := by ring
  rw [split]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add last qb)) dfz)) eb) ?_)
  have : (1 + 1 / 10 ^ 4) + (2 + 3 / 10 ^ 5) + 41 / 10 ≤ (9 : ℝ) := by norm_num
  have := mul_le_mul_of_nonneg_left this hu
  linarith

end holds.enclosures.HoldQuotients

#print axioms holds.enclosures.HoldQuotients.arc_sharp
#print axioms holds.enclosures.HoldQuotients.node_chain
#print axioms holds.enclosures.HoldQuotients.radius_rounded
#print axioms holds.enclosures.HoldQuotients.ring_form
#print axioms holds.enclosures.HoldQuotients.quotient_cell
#print axioms holds.enclosures.HoldQuotients.box_coordinate
