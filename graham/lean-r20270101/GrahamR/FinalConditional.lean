import GrahamR.Global7997
import GrahamR.RefinedCost

namespace GrahamR

/-- The integer budget and its slot costs are checked. The remaining
    hypothesis supplies the physical slot realizations. -/
theorem bound7997_of_geometry (h : SlotGeometry7997) : Nstar < tower 3 16003 :=
  bound7997_of_slots h Refined7997.row_sum

end GrahamR
