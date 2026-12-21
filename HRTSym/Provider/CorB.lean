module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.Reductions
import HRTSym.Frozen.Thm31

/-!
# Provider for `HRTSym.corB`

Proof of the frozen anchor `HRTSym/Frozen/CorB.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem corB (g : L2R) (hg : g ≠ 0) (hreal : ∀ᵐ t ∂volume, (g t).im = 0) (s a b : ℝ)
    (habs : a * b * s ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (0, 1), (s, 0), (a, b)} : Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) :=
  HRTSym.corB_of_thm31 HRTSym.thm31 g hg hreal s a b habs

end HRTSym.Provider

end

end
