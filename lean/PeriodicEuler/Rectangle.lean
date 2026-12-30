-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Definitions
public import PeriodicEuler.SliceInterior

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory
open scoped Topology ENNReal
namespace RectBV
set_option autoImplicit false

/-! The BV input on an ordinary open rectangle. Time is the first
coordinate. The second coordinate ranges over (0,2). There is no
periodicity assumption. The state has three real coordinates. -/

namespace Data
variable (D : Data)

end Data

end RectBV

end PeriodicEuler
end
end
