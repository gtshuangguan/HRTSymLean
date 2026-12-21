module

public import Mathlib
public import HRTSym.Frozen.Defs.E
public import HRTSym.Frozen.Defs.DistInt
import HRTSym.Infra.DZ.Assembly
import HRTSym.Infra.DZ.ReversalCF
import HRTSym.Infra.DZ.PhaseApprox
import HRTSym.Infra.DZ.Convergent
import HRTSym.Infra.DZ.Multiscale

/-!
# Provider for `HRTSym.dz_prop21`

Proof of the frozen anchor `HRTSym/Frozen/DZProp21.lean`, to be exported as
`HRTSym.Provider.dz_prop21`. Quarantined while the anchor is DRAFT_SORRY.
-/

public section

noncomputable section

namespace HRTSym.Provider

open HRTSym

theorem dz_prop21 (α : ℝ) (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1) (E : Set ℕ)
    (D : ℝ)
    (hE : ∀ k ∈ E, ∀ j ∈ Finset.Icc 1 k,
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ∈ E, Odd k → 100 < (α.convergent k).den →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (δ / (α.convergent k).den ≤ distInt x / (α.convergent k).den ∧
            ∀ n ∈ Finset.Icc 1 (α.convergent k).den,
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) * α) ∧
              δ / (α.convergent k).den ≤ distInt (x - (n : ℝ) / ((α.convergent k).den : ℝ))) →
          c₂ ≤ ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ∧
          ∏ n ∈ Finset.Icc 1 (α.convergent k).den, ‖e x - e (α * (n : ℝ))‖ ≤ c₁ := by
  set C : ℝ := max 1 (D + ((α.convergent 1).den : ℝ) + 1) with hC
  obtain ⟨K, hK0, hKms⟩ := dz_multiscale C (le_max_left _ _)
  set T0 : ℝ := ∑' j : ℤ, 1 / (j : ℝ) ^ 2 with hT0
  set Z : ℝ := Real.pi ^ 2 * T0 + (2 * Real.pi ^ 2 * Real.exp Real.pi +
    (K + 2 * (1 + Real.log 100) + T0 + 1)) with hZ
  have hm1 : 0 < (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 :=
    pow_pos (lt_min one_pos (by positivity)) _
  have hM1 : 0 < (max 1 ((2 * Real.pi * (101 + 1)) / (4 * δ))) ^ 201 :=
    pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  refine ⟨2 * (max 1 ((2 * Real.pi * (101 + 1)) / (4 * δ))) ^ 201 * Real.exp Z * Real.exp 27,
    (4 * δ) * (min 1 ((4 * δ) / (2 * Real.pi * 101))) ^ 201 * Real.exp (-Z) * Real.exp (-27),
    by positivity, by positivity, ?_⟩
  intro k hkE hk hNk x hx hsep
  obtain ⟨hxδ', hforall⟩ := hsep
  have hk1 : 1 ≤ k := hk.pos
  set N : ℕ := (α.convergent k).den with hNdef
  have hN0 : 0 < N := (α.convergent k).pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hxδ : δ ≤ distInt x := by
    have := (div_le_div_iff_of_pos_right hNr).mp hxδ'
    exact this
  obtain ⟨q', c', hq1, hq0, hc0, hcop, hqk, hck, hmono, h2, hgrow, happ⟩ :=
    dz_reversed_data α hα D k hk1 (hE k hkE)
  -- numerator and Bezout
  set p : ℕ := (α.convergent k).num.toNat with hpdef
  have hpz : (p : ℤ) = (α.convergent k).num :=
    Int.toNat_of_nonneg (dz_convergent_num_nonneg α hα0.le k)
  set q : ℕ := (α.convergent (k - 1)).den with hqdef
  have hpq : (N : ℤ) ∣ (p : ℤ) * q - 1 := by
    have hb := dz_odd_bezout α hα k hk
    refine ⟨(α.convergent (k - 1)).num, ?_⟩
    rw [hpz]
    simp only [hqdef, hNdef]
    linarith
  -- scale and perturbation
  set μ : ℝ := 1 / (((α.convergent k).den : ℝ) ^ 2 * |α - (α.convergent k : ℝ)|) with hμdef
  have hμ : 1 ≤ μ := dz_scale_ge_one α hα k
  have hconv : (α.convergent k : ℝ) = (p : ℝ) / N := by
    rw [Rat.cast_def, hNdef]
    congr 1
    have : ((p : ℤ) : ℝ) = (((α.convergent k).num : ℤ) : ℝ) := by rw [hpz]
    simpa using this.symm
  set t : ℝ := (N : ℝ) ^ 2 * (α - (p : ℝ) / N) with htdef
  have hαt : α = (p : ℝ) / N + t / (N : ℝ) ^ 2 := by
    rw [htdef]; field_simp; ring
  have hne : 0 < |α - (α.convergent k : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat _))
  have ht : |t| * μ = 1 := by
    have : |t| = (N : ℝ) ^ 2 * |α - (α.convergent k : ℝ)| := by
      rw [htdef, abs_mul, abs_of_pos (by positivity), hconv]
    rw [this, hμdef]
    field_simp
    rfl
  -- separation hypotheses
  have hsepα : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) * α) :=
    fun n hn => (hforall n hn).1
  have hsepg : ∀ n ∈ Finset.Icc 1 N, δ / N ≤ distInt (x - (n : ℝ) / N) :=
    fun n hn => (hforall n hn).2
  -- the multiscale input
  have hK : ∀ u : ℝ, |∑ j ∈ (Finset.Icc (-((N : ℤ) / 10)) ((N : ℤ) / 10)).filter
      (fun j => 1 ≤ |j|), Int.fract (u + ((q : ℝ) / N) * j) / j| ≤ K * μ := by
    intro u
    have hgr : ∀ l, l < k → (q' (l + 1) : ℝ) ≤ C * μ * q' l := by
      intro l hl
      refine (hgrow l hl).trans ?_
      have hq0' : (0 : ℝ) ≤ q' l := by exact_mod_cast (show (0 : ℤ) ≤ q' l by have := hq1 l; omega)
      have hμ0 : 0 ≤ μ := by linarith
      have hCle : D + ((α.convergent 1).den : ℝ) + 1 ≤ C := le_max_right _ _
      apply mul_le_mul_of_nonneg_right _ hq0'
      exact mul_le_mul_of_nonneg_right hCle hμ0
    have hP : (0 : ℤ) ≤ (N : ℤ) / 10 := by omega
    have hPk : (N : ℤ) / 10 < q' k := by rw [hqk]; omega
    have := hKms q' c' k μ hμ hq1 hq0 hmono h2 hgr hcop happ ((N : ℤ) / 10) hP hPk u
    have hβ : (c' k : ℝ) / (q' k : ℝ) = (q : ℝ) / N := by
      rw [hck, hqk]; push_cast; rfl
    rw [hβ] at this
    exact this
  exact dz_assembly N p q hNk hpq α t μ hμ ht hαt x δ hδ0 hx hxδ hsepα hsepg K hK

end HRTSym.Provider

end

end
