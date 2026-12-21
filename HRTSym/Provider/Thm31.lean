module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.Reductions
import HRTSym.Frozen.ThmA

/-!
# Provider for `HRTSym.thm31`

Proof of the frozen anchor `HRTSym/Frozen/Thm31.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem thm31 (a b : ℝ) (hab : a * b ≠ 0) (g : L2R) (hg : g ≠ 0) :
    LinearIndependent ℂ
      (fun z : ↥({(0, 0), (0, 1), (0, -1), (a, b), (a, -b)} : Finset (ℝ × ℝ)) =>
        tfShift (z : ℝ × ℝ) g) :=
  HRTSym.thm31_of_thmA HRTSym.thmA a b hab g hg

end HRTSym.Provider

end

end
