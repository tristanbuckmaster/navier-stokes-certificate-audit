import Audit.holds.covers

/-!
# `holds/covers.py`, `param_map`: who uses the cosine and the sine of line 211

Page `holds/covers.md`, `Disc.cos_sin`. The function is applied to all pieces. Here: for a piece of kind 0 or 1 (not
polar) its two results have no influence on the discs for `rho`, `z` and `R`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace holds.covers

/-! ## A piece of lengths does not use the cosine and the sine of line 211 -/

namespace param_map

/-- A curve of kind 0, 1 or 2 is the same for all discs `cos`, `sin`. -/
theorem curve_unused (M : ArithModel) (outer one cos sin cos' sin' : Disc) {K : ℕ} (hK : K = 0 ∨ K = 1 ∨ K = 2)
    (c : Float64Val) : curve M outer cos sin one K c = curve M outer cos' sin' one K c := by
  have h3 : K ≠ 3 := by omega
  have h4 : K ≠ 4 := by omega
  unfold curve
  simp only [if_neg h3, if_neg h4]

/-- Lines 230-271 for a row of kind 0 or 1, written without line 239: no cosine and no sine is formed. The discs for
`rho`, `z` and `R`. -/
noncomputable def lengths (M : ArithModel) (row : pieces.Row) (u0 u1 : Float64Val) (s1 s2 : Disc) :
    Prog (Disc × Disc × Disc) := do
  let outer ← affine M s1 row.a row.b
  let inner ← affine M s2 u0 u1
  let one ← const M outer.1 float64One
  let lo ← curve M outer.1 one.1 one.1 one.1 row.lo.1 row.lo.2
  let hi ← curve M outer.1 one.1 one.1 one.1 row.hi.1 row.hi.2
  let diff ← Disc.__sub__ M hi.1 lo.1
  let prod ← Disc.__mul__ M diff.1 inner.1
  let w ← Disc.__add__ M lo.1 prod.1
  let rho := if row.kind = 0 then w.1 else outer.1
  let z := if row.kind = 0 then outer.1 else w.1
  let rr ← Disc.__mul__ M rho rho
  let zz ← Disc.__mul__ M z z
  let sum ← Disc.__add__ M rr.1 zz.1
  let root ← Disc.sqrt M sum.1
  pure (rho, z, root.1)

/-- **For a piece that is not polar the discs for `rho`, `z` and `R` do not depend on the cosine and the sine**, whatever
these are (also if they are not finite): `param_map` gives the same three discs as `lengths`, which does not form them. -/
theorem cos_sin_unused (M : ArithModel) (row : pieces.Row) (u0 u1 : Float64Val) (s1 s2 : Disc) (hk : row.kind ≠ 2)
    (hlo : row.lo.1 = 0 ∨ row.lo.1 = 1 ∨ row.lo.1 = 2) (hhi : row.hi.1 = 0 ∨ row.hi.1 = 1 ∨ row.hi.1 = 2)
    {o : Out} {e : Bool} (h : (o, e) ∈ holds.covers.param_map M row u0 u1 s1 s2) :
    (o.rho, o.z, o.r) ∈ lengths M row u0 u1 s1 s2 := by
  unfold holds.covers.param_map at h
  obtain ⟨outer, ho, h⟩ := Prog.mem_bind.1 h
  obtain ⟨inner, hin, h⟩ := Prog.mem_bind.1 h
  obtain ⟨cs, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨one, hone, h⟩ := Prog.mem_bind.1 h
  obtain ⟨lo, hl, h⟩ := Prog.mem_bind.1 h
  obtain ⟨hi, hh, h⟩ := Prog.mem_bind.1 h
  obtain ⟨diff, hdi, h⟩ := Prog.mem_bind.1 h
  obtain ⟨prod, hpr, h⟩ := Prog.mem_bind.1 h
  obtain ⟨w, hw, h⟩ := Prog.mem_bind.1 h
  obtain ⟨wc, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨ws, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨rr, hrr, h⟩ := Prog.mem_bind.1 h
  obtain ⟨zz, hzz, h⟩ := Prog.mem_bind.1 h
  obtain ⟨sum, hsum, h⟩ := Prog.mem_bind.1 h
  obtain ⟨root, hroot, h⟩ := Prog.mem_bind.1 h
  obtain ⟨eo, -⟩ := Prod.ext_iff.1 (Prog.mem_pure.1 h)
  change o = _ at eo
  subst eo
  simp only [if_neg hk] at hrr hzz hroot ⊢
  rw [curve_unused M outer.1 one.1 cs.1.1 cs.1.2 one.1 one.1 hlo] at hl
  rw [curve_unused M outer.1 one.1 cs.1.1 cs.1.2 one.1 one.1 hhi] at hh
  unfold lengths
  exact Prog.mem_bind.2 ⟨outer, ho, Prog.mem_bind.2 ⟨inner, hin, Prog.mem_bind.2 ⟨one, hone, Prog.mem_bind.2 ⟨lo, hl,
    Prog.mem_bind.2 ⟨hi, hh, Prog.mem_bind.2 ⟨diff, hdi, Prog.mem_bind.2 ⟨prod, hpr, Prog.mem_bind.2 ⟨w, hw,
    Prog.mem_bind.2 ⟨rr, hrr, Prog.mem_bind.2 ⟨zz, hzz, Prog.mem_bind.2 ⟨sum, hsum, Prog.mem_bind.2 ⟨root, hroot,
    Prog.mem_pure.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end param_map

end holds.covers

#print axioms holds.covers.param_map.curve_unused
#print axioms holds.covers.param_map.cos_sin_unused
