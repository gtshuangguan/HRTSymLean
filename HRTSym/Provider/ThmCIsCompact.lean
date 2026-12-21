module

public import Mathlib
public import HRTSym.Frozen.Defs.ExtensionFailureSet
public import HRTSym.Infra.StftDecayR

public section
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace HRTSym.Provider

theorem thmC_isCompact (g : L2R) (hg : g ≠ 0) (Λ₃ : Finset (ℝ × ℝ))
    (hΛ : Λ₃.card = 3) : IsCompact (extensionFailureSet g Λ₃) := by
  classical
  let V := Submodule.span ℂ ((fun z => tfShift z g) '' (Λ₃ : Set (ℝ × ℝ)))
  have hfin : (((fun z => tfShift z g) '' (Λ₃ : Set (ℝ × ℝ)))).Finite :=
    Λ₃.finite_toSet.image _
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hfin
  have hc : IsClosed (extensionFailureSet g Λ₃) :=
    V.isClosed_of_finiteDimensional.preimage (s3_continuous_tfShift_apply g)
  let b := stdOrthonormalBasis ℂ V
  let F : (ℝ × ℝ) → ℝ := fun z => ∑ i, ‖inner ℂ (tfShift z g) ((b i : V) : L2R)‖^2
  have hF : Tendsto F (cocompact (ℝ × ℝ)) (𝓝 0) := by
    have hi : ∀ i, Tendsto (fun z => ‖inner ℂ (tfShift z g) ((b i : V) : L2R)‖^2)
        (cocompact (ℝ × ℝ)) (𝓝 (0 : ℝ)) := by
      intro i
      simpa [s3_stft] using ((s3_tendsto_stft_cocompact g ((b i : V) : L2R)).norm.pow 2)
    simpa [F] using tendsto_finsetSum Finset.univ (fun i _ => hi i)
  have hpos : 0 < ‖g‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have he := hF.eventually (gt_mem_nhds hpos)
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp he
  apply hK.of_isClosed_subset hc
  intro z hz
  by_contra hzK
  have hlt := hsub hzK
  have hzV : tfShift z g ∈ V := hz
  have heq := b.sum_sq_norm_inner_left (⟨tfShift z g, hzV⟩ : V)
  have hn : F z = ‖g‖^2 := by
    change (∑ i, ‖inner ℂ (tfShift z g) ((b i : V) : L2R)‖^2) = _
    calc
      _ = ‖(⟨tfShift z g, hzV⟩ : V)‖^2 := by
        simpa only [Submodule.coe_inner] using heq
      _ = ‖g‖^2 := by
        change ‖tfShift z g‖^2 = ‖g‖^2
        rw [LinearIsometry.norm_map]
  change F z < ‖g‖^2 at hlt
  linarith

end HRTSym.Provider
end
end
