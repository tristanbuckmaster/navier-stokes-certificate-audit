import Audit.Common.Lengths.PartARows
import Audit.Common.Lengths.PartB
import Audit.Common.Lengths.PartBSecond
import Audit.Common.Lengths.PartCAbove
import Audit.Common.Lengths.PartCEnclosed

/-!
# The rows are short enough

`Common.Lengths.rows` and `Common.Lengths.lengths_suffice`, page `Common/Lengths.md`, section 5. What the statements say
and assume stands in `Statements.lean`; the parts are cut in `Parts.lean`. That the hypotheses can hold together:
`PartCCell.lean` (a cell and a key) and `PartCWitness.lean` (a run of `torus_samples`).
-/

namespace Common.Lengths

/-- **Every row of the five tables is within the limit of its kind**, and so is its error length. The largest limit is
`10^96` (the cross products of `second_order_tests`). -/
theorem rows : RowsStatement :=
  rows_of_parts PartC.torusStatement PartC.enclosed PartB.weight_statement fRows PartB.zeta_statement
    PartB.second_statement PartB.linear_zeta_statement

/-- **The rows are short enough**: every length is at most `10^98`, and the radii of a table pay for all squares that the
card loses near 0. -/
theorem lengths_suffice : LengthsSufficeStatement := lengths_suffice_of_rows rows

end Common.Lengths

#print axioms Common.Lengths.rows
#print axioms Common.Lengths.lengths_suffice
