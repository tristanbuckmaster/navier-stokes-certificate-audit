import NSOrbit.Statements.Rnd4aA

open scoped BigOperators Classical

namespace NSOrbit

open NSOrbit.Rnd4a

theorem rnd_311 : RND_311 := by
  intro count parts xs a c div hdiv hparts htest
  have hpos : (0 : ℝ) < (div : ℝ) := Nat.cast_pos.mpr hdiv
  have hsum :
      |(∑ i : Fin count, xs i) - (∑ i : Fin count, ((parts i).hi.val + (parts i).lo.val))| ≤
        ∑ i : Fin count, (parts i).rad.val := by
    calc
      |(∑ i : Fin count, xs i) - (∑ i : Fin count, ((parts i).hi.val + (parts i).lo.val))|
          = |∑ i : Fin count, (xs i - ((parts i).hi.val + (parts i).lo.val))| := by
            rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin count, |xs i - ((parts i).hi.val + (parts i).lo.val)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin count, (parts i).rad.val := by
            apply Finset.sum_le_sum
            intro i _
            have h := (hparts i).2.2.2.2
            simpa [sub_sub] using h
  have htest' :
      |(∑ i : Fin count, ((parts i).hi.val + (parts i).lo.val)) - a.val| +
        (∑ i : Fin count, (parts i).rad.val) ≤ c.val :=
    htest.2.2.2.2
  have htri : |(∑ i : Fin count, xs i) - a.val| ≤ c.val := by
    have h1 := abs_add_le
      ((∑ i : Fin count, xs i) - (∑ i : Fin count, ((parts i).hi.val + (parts i).lo.val)))
      ((∑ i : Fin count, ((parts i).hi.val + (parts i).lo.val)) - a.val)
    rw [sub_add_sub_cancel] at h1
    linarith
  simp only [addSumsEntry]
  rw [← sub_div, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right htri hpos.le

end NSOrbit
