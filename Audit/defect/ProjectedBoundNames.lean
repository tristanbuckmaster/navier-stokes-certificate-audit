import Audit.defect.ProjectedBoundExample
import Audit.defect.ProjectedBoundCentre

/-!
# The files of `projected_bound` and `centre_harmonics`, collected

`defect.projected.projected_bound` is defined in `ProjectedBoundProg.lean`; its contract is in
`ProjectedBoundMain.lean`, the form under the two warnings of `LIMITS.md` in `ProjectedBoundExample.lean`. The
contract of `centre_harmonics` is in `ProjectedCentreContract.lean`; one entry and one weight of it are in
`ProjectedBoundCentre.lean`. `projected.lean`
cannot import these files, because `ProjectedBoundProg.lean` imports it.
-/

#print axioms defect.projected.projected_bound.contract
#print axioms defect.projected.projected_bound.contract_run
#print axioms defect.projected.Bound.centre_harmonics.entry_enclosed
