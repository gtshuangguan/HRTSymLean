module

public import Mathlib
public import HRTSym.Infra.DZ.Reversal
public import HRTSym.Infra.DZ.ScaleBridge

public section
noncomputable section
namespace HRTSym

/-- Partial quotients read off from the denominators. -/
def dzQuot (α : ℝ) (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then (α.convergent 1).den else
    ((α.convergent i).den - (α.convergent (i - 2)).den) / (α.convergent (i - 1)).den

lemma dzQuot_rec (α : ℝ) (hα : Irrational α) (j : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ dzQuot α (j + 2) = a ∧
      (α.convergent (j + 2)).den = a * (α.convergent (j + 1)).den + (α.convergent j).den := by
  obtain ⟨a, ha, -, hq⟩ := dz_convergent_recurrence α hα j
  lift a to ℕ using (by omega)
  have hq' : (α.convergent (j + 2)).den = a * (α.convergent (j + 1)).den + (α.convergent j).den := by
    exact_mod_cast hq
  refine ⟨a, by exact_mod_cast ha, ?_, hq'⟩
  have hpos := (α.convergent (j + 1)).pos
  simp only [dzQuot, show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, if_false,
    show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
  rw [hq', Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos]

lemma dzQuot_pos (α : ℝ) (hα : Irrational α) (i : ℕ) : 1 ≤ dzQuot α i := by
  rcases i with _ | _ | j
  · simp [dzQuot]
  · unfold dzQuot; simp only [Nat.one_ne_zero, ↓reduceIte]; exact (α.convergent 1).pos
  · obtain ⟨a, ha, h, -⟩ := dzQuot_rec α hα j
    rw [h]; exact ha

lemma dzConv_zero_den (α : ℝ) : (α.convergent 0).den = 1 := by
  simp [Real.convergent_zero]

/-- All the reversed-continued-fraction data in one place. Write `N = N_k`. -/
theorem dz_reversed_data (α : ℝ) (hα : Irrational α) (D : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hE : ∀ j ∈ Finset.Icc 1 k,
      ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den ≤
        D * (((α.convergent j).den : ℝ) / (α.convergent (j + 1)).den)) :
    ∃ q c : ℕ → ℤ,
      (∀ l, 1 ≤ q l) ∧ q 0 = 1 ∧ c 0 = 0 ∧ (∀ l, IsCoprime (c l) (q l)) ∧
      q k = (α.convergent k).den ∧ c k = (α.convergent (k - 1)).den ∧
      (∀ l, q l ≤ q (l + 1)) ∧ (∀ l, 2 * q l ≤ q (l + 2)) ∧
      (∀ l, l < k → (q (l + 1) : ℝ) ≤
        (D + (α.convergent 1).den + 1) *
          (1 / (((α.convergent k).den : ℝ) ^ 2 * |α - (α.convergent k : ℝ)|)) * q l) ∧
      (∀ l m, l ≤ m → |(c m : ℝ) / q m - (c l : ℝ) / q l| ≤ 1 / ((q l : ℝ) * q (l + 1))) := by
  set a := dzQuot α with ha
  set b : ℕ → ℕ := fun i => a (k - i) with hbdef
  have hb : ∀ i, 1 ≤ b i := fun i => dzQuot_pos α hα _
  have hend := dz_reverse_ends (fun i => (α.convergent i).den) a
    (dzConv_zero_den α) (by simp [ha, dzQuot])
    (by
      intro n
      obtain ⟨a', h1, h2, h3⟩ := dzQuot_rec α hα n
      simp only [ha, h2]; exact h3) k hk
  refine ⟨fun l => dzR b l 0 0, fun l => dzR b l 1 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact (dzR_basic hb l).1
  · simp [dzR_zero]
  · simp [dzR_zero]
  · intro l; exact dzR_coprime b l
  · exact hend.1
  · exact hend.2
  · intro l; exact dzR_mono hb l
  · intro l; exact dzR_two_step hb l
  · intro l hl
    set M := 1 / (((α.convergent k).den : ℝ) ^ 2 * |α - (α.convergent k : ℝ)|) with hM
    have hM1 : 1 ≤ M := dz_scale_ge_one α hα k
    have hg := dzR_growth hb l
    have hg' : ((dzR b (l + 1) 0 0 : ℤ) : ℝ) ≤ ((b l : ℝ) + 1) * (dzR b l 0 0 : ℤ) := by
      exact_mod_cast hg
    have hq1 : (1 : ℝ) ≤ (dzR b l 0 0 : ℤ) := by exact_mod_cast (dzR_basic hb l).1
    have hbl : (b l : ℝ) + 1 ≤ (D + (α.convergent 1).den + 1) * M := by
      have hN1 : (0 : ℝ) ≤ (α.convergent 1).den := by positivity
      by_cases h1 : k - l = 1
      · have : b l = (α.convergent 1).den := by simp [hbdef, h1, ha, dzQuot]
        rw [this]
        have hD : 0 ≤ D := by
          have := hE k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
          have hp : (0 : ℝ) < ((α.convergent k).den : ℝ) / (α.convergent (k + 1)).den := by
            have := (α.convergent k).pos; have := (α.convergent (k+1)).pos; positivity
          nlinarith [div_pos (show (0:ℝ) < (α.convergent k).den by exact_mod_cast (α.convergent k).pos)
            (show (0:ℝ) < (α.convergent k).den by exact_mod_cast (α.convergent k).pos)]
        nlinarith
      · have hk2 : 2 ≤ k - l := by omega
        obtain ⟨i, hi⟩ : ∃ i, k - l = i + 2 := ⟨k - l - 2, by omega⟩
        obtain ⟨a', h1', h2', h3'⟩ := dzQuot_rec α hα i
        have hcmp := hE (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        obtain ⟨a'', h1'', h2'', h3'', h4''⟩ := dz_scale_partial_quotient α hα D k i hcmp
        have hbl' : b l = a' := by simp [hbdef, hi, ha, h2']
        have h5 : (a' : ℝ) ≤ D * M := by
          have : (a' : ℝ) = a'' := by
            have := h3''
            have h6 : ((α.convergent (i + 2)).den : ℤ) = a' * (α.convergent (i + 1)).den + (α.convergent i).den := by exact_mod_cast h3'
            have hpos : (0 : ℤ) < (α.convergent (i + 1)).den := by exact_mod_cast (α.convergent (i+1)).pos
            have := h6.symm.trans this
            have : (a' : ℤ) = a'' := by nlinarith
            exact_mod_cast this
          rw [this]; exact h4''
        have hD0 : 0 ≤ D := by
          have : (0 : ℝ) ≤ D * M := le_trans (by positivity) h5
          nlinarith
        rw [hbl']
        nlinarith
    calc ((dzR b (l + 1) 0 0 : ℤ) : ℝ) ≤ ((b l : ℝ) + 1) * (dzR b l 0 0 : ℤ) := hg'
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact hbl
  · intro l m hlm
    have := dzR_approx hb l m hlm
    simpa using this

end HRTSym
end
end
