module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.CounterexampleRed
import HRTSym.Frozen.CorB

/-!
# Provider for `HRTSym.corCounterexampleConfig`

Proof of the frozen anchor `HRTSym/Frozen/CorCounterexampleConfig.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem corCounterexampleConfig (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (g : L2R) (hg : g ≠ 0)
    (hreal : ∀ᵐ t ∂volume, (g t).im = 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (α, β / 2), (α + 1, β / 2), (α, (β + 1) / 2)} :
          Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) :=
  HRTSym.corCounterexampleConfig_of_corB HRTSym.corB α β hα hβ g hg hreal

end HRTSym.Provider

end

end
