module

public import Mathlib
public import HRTSym.Frozen.Defs.L2R
public import HRTSym.Frozen.Defs.E
public import HRTSym.Infra.EBasic

/-!
# modulation

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRTSym

/-- Modulation `M_b f(t) = e^{2πibt} f(t)`. -/
def modulation (b : ℝ) : L2R →ₗᵢ[ℂ] L2R where
  toFun f := (memLp_e_mul b f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_e_mul b (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_e_mul b f).toLp _) ((memLp_e_mul b g).toLp _),
      (memLp_e_mul b f).coeFn_toLp, (memLp_e_mul b g).coeFn_toLp]
      with t h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_e_mul b (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_e_mul b f).toLp _),
      (memLp_e_mul b f).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(memLp_e_mul b f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      ((continuous_e.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun t => by simp [norm_e])

end HRTSym

end

end
