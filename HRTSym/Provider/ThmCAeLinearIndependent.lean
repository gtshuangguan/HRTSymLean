module

public import Mathlib
public import HRTSym.Frozen.Defs.TfShift
public import HRTSym.Infra.AeIndep

/-!
# Provider for `HRTSym.thmC_ae_linearIndependent`

Proof of the frozen anchor `HRTSym/Frozen/ThmCAeLinearIndependent.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym.Provider

theorem thmC_ae_linearIndependent (g : L2R) (hg : g ≠ 0) :
    ∀ᵐ μ : Fin 4 → ℝ × ℝ ∂volume, LinearIndependent ℂ (fun i => tfShift (μ i) g) :=
  HRTSym.thmC_ae_linearIndependent_of_vertical g hg

end HRTSym.Provider

end

end
