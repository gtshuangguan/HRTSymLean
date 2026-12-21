module

public import Mathlib

/-! Abstract integer-orbit iteration and periodic product cancellation. -/

public section

namespace HRTSym

/-! Reindexing of integer intervals by natural ranges. -/

theorem w6_prod_Icc_pos (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (1 : ℤ) N, f m = ∏ j ∈ Finset.range N, f ((j : ℤ) + 1) := by
  refine Finset.prod_nbij' (fun m : ℤ => (m - 1).toNat) (fun j : ℕ => (j : ℤ) + 1)
    ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; omega
  · intro j hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

theorem w6_prod_Icc_neg (f : ℤ → ℝ) (N : ℕ) :
    ∏ m ∈ Finset.Icc (-(N : ℤ)) (-1), f m = ∏ j ∈ Finset.range N, f (-1 - (j : ℤ)) := by
  refine Finset.prod_nbij' (fun m : ℤ => (-1 - m).toNat) (fun j : ℕ => -1 - (j : ℤ))
    ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · intro j hj; simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; omega
  · intro j hj; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm
    congr 1; omega

private theorem w6_periodic_nat_shift
    (a : ℤ → ℝ) (q : ℕ)
    (hper : ∀ j : ℤ, a (j + (q : ℤ)) = a j)
    (k j : ℕ) : a (((k * q + j : ℕ) : ℤ)) = a (j : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have heq : (((k + 1) * q + j : ℕ) : ℤ) =
          ((k * q + j : ℕ) : ℤ) + (q : ℤ) := by push_cast; ring
      rw [heq, hper, ih]

private theorem w6_periodic_prod_range
    (a : ℤ → ℝ) (q : ℕ)
    (hper : ∀ j : ℤ, a (j + (q : ℤ)) = a j)
    (k u : ℕ) :
    (∏ j ∈ Finset.range (k * q + u), a (j : ℤ)) =
      (∏ j ∈ Finset.range q, a (j : ℤ)) ^ k *
        (∏ j ∈ Finset.range u, a (j : ℤ)) := by
  let B : ℝ := ∏ j ∈ Finset.range q, a (j : ℤ)
  have hfull : ∀ k, (∏ j ∈ Finset.range (k * q), a (j : ℤ)) = B ^ k := by
    intro k
    induction k with
    | zero => simp [B]
    | succ k ih =>
        have hlen : (k + 1) * q = k * q + q := by simp [Nat.succ_mul]
        rw [hlen, Finset.prod_range_add, ih]
        have hblock :
            (∏ j ∈ Finset.range q, a (((k * q + j : ℕ) : ℤ))) = B := by
          apply Finset.prod_congr rfl
          intro j hj
          exact w6_periodic_nat_shift a q hper k j
        rw [hblock, pow_succ]
  have hlen : k * q + u = k * q + u := rfl
  rw [hlen, Finset.prod_range_add, hfull]
  have htail :
      (∏ j ∈ Finset.range u, a (((k * q + j : ℕ) : ℤ))) =
        ∏ j ∈ Finset.range u, a (j : ℤ) := by
    apply Finset.prod_congr rfl
    intro j hj
    exact w6_periodic_nat_shift a q hper k j
  rw [htail]

private theorem w6_periodic_rev_block
    (a : ℤ → ℝ) (q : ℕ) (hq : 0 < q)
    (hper : ∀ j : ℤ, a (j + (q : ℤ)) = a j) :
    (∏ j ∈ Finset.range q, a (-1 - (j : ℤ))) =
      ∏ j ∈ Finset.range q, a (j : ℤ) := by
  calc
    (∏ j ∈ Finset.range q, a (-1 - (j : ℤ))) =
        ∏ j ∈ Finset.range q, a ((q - 1 - j : ℕ) : ℤ) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hjq : j < q := Finset.mem_range.mp hj
      have hidx : -1 - (j : ℤ) + (q : ℤ) = ((q - 1 - j : ℕ) : ℤ) := by
        push_cast
        omega
      rw [← hper (-1 - (j : ℤ)), hidx]
    _ = ∏ j ∈ Finset.range q, a (j : ℤ) := by
      simpa using Finset.prod_range_reflect (fun j : ℕ => a (j : ℤ)) q

theorem w6_periodic_block_cancellation
    (F : ℝ → ℝ) (t₀ : ℝ) (q : ℕ) (hq : 0 < q)
    (hper : ∀ j : ℤ,
      F (t₀ + (j : ℝ) + (q : ℝ)) = F (t₀ + (j : ℝ)))
    (hpos : ∀ j : ℤ, 0 < F (t₀ + (j : ℝ)))
    (k r : ℕ) (hr : r < q) :
    (∏ j ∈ Finset.range (k * q + r + 1), F (t₀ + (j : ℝ))) /
        (∏ j ∈ Finset.range (k * q + r), F (t₀ - 1 - (j : ℝ))) =
      (∏ j ∈ Finset.range (r + 1), F (t₀ + (j : ℝ))) /
        (∏ j ∈ Finset.range r, F (t₀ - 1 - (j : ℝ))) ∧
    (∏ j ∈ Finset.range (k * q + r), F (t₀ - 1 - (j : ℝ))) /
        (∏ j ∈ Finset.range (k * q + r + 1), F (t₀ + (j : ℝ))) =
      (∏ j ∈ Finset.range r, F (t₀ - 1 - (j : ℝ))) /
        (∏ j ∈ Finset.range (r + 1), F (t₀ + (j : ℝ))) := by
  let a : ℤ → ℝ := fun j => F (t₀ + (j : ℝ))
  let b : ℤ → ℝ := fun j => a (-1 - j)
  have haper : ∀ j : ℤ, a (j + (q : ℤ)) = a j := by
    intro j
    simpa [a, Int.cast_add, Int.cast_natCast, add_assoc] using hper j
  have hbper : ∀ j : ℤ, b (j + (q : ℤ)) = b j := by
    intro j
    dsimp [b]
    have hx : (-1 - (j + (q : ℤ))) + (q : ℤ) = -1 - j := by ring
    rw [← haper (-1 - (j + (q : ℤ))), hx]
  have hblock : (∏ j ∈ Finset.range q, b (j : ℤ)) =
      ∏ j ∈ Finset.range q, a (j : ℤ) :=
    w6_periodic_rev_block a q hq haper
  have hforward :
      (∏ j ∈ Finset.range (k * q + (r + 1)), a (j : ℤ)) =
        (∏ j ∈ Finset.range q, a (j : ℤ)) ^ k *
          (∏ j ∈ Finset.range (r + 1), a (j : ℤ)) :=
    w6_periodic_prod_range a q haper k (r + 1)
  have hbackward :
      (∏ j ∈ Finset.range (k * q + r), b (j : ℤ)) =
        (∏ j ∈ Finset.range q, a (j : ℤ)) ^ k *
          (∏ j ∈ Finset.range r, b (j : ℤ)) := by
    rw [w6_periodic_prod_range b q hbper k r, hblock]
  have hBpos : 0 < ∏ j ∈ Finset.range q, a (j : ℤ) := by
    apply Finset.prod_pos
    intro j hj
    exact hpos j
  have hRpos : 0 < ∏ j ∈ Finset.range r, b (j : ℤ) := by
    apply Finset.prod_pos
    intro j hj
    exact hpos (-1 - (j : ℤ))
  have hFpos : 0 < ∏ j ∈ Finset.range (r + 1), a (j : ℤ) := by
    apply Finset.prod_pos
    intro j hj
    exact hpos j
  have hBpow : (∏ j ∈ Finset.range q, a (j : ℤ)) ^ k ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hBpos)
  have hRne : (∏ j ∈ Finset.range r, b (j : ℤ)) ≠ 0 := ne_of_gt hRpos
  have hFne : (∏ j ∈ Finset.range (r + 1), a (j : ℤ)) ≠ 0 := ne_of_gt hFpos
  have hfirstAB :
      (∏ j ∈ Finset.range (k * q + r + 1), a (j : ℤ)) /
          (∏ j ∈ Finset.range (k * q + r), b (j : ℤ)) =
        (∏ j ∈ Finset.range (r + 1), a (j : ℤ)) /
          (∏ j ∈ Finset.range r, b (j : ℤ)) := by
    have hlen : k * q + r + 1 = k * q + (r + 1) := by omega
    rw [hlen, hforward, hbackward]
    field_simp [hBpow, hRne]
  have hsecondAB :
      (∏ j ∈ Finset.range (k * q + r), b (j : ℤ)) /
          (∏ j ∈ Finset.range (k * q + r + 1), a (j : ℤ)) =
        (∏ j ∈ Finset.range r, b (j : ℤ)) /
          (∏ j ∈ Finset.range (r + 1), a (j : ℤ)) := by
    have hlen : k * q + r + 1 = k * q + (r + 1) := by omega
    rw [hlen, hbackward, hforward]
    field_simp [hBpow, hFne]
  have hbackF (n : ℕ) :
      (∏ j ∈ Finset.range n, F (t₀ - 1 - (j : ℝ))) =
        ∏ j ∈ Finset.range n, b (j : ℤ) := by
    apply Finset.prod_congr rfl
    intro j hj
    dsimp [b, a]
    congr 1
    push_cast
    ring
  constructor
  · rw [hbackF (k * q + r), hbackF r]
    simpa [a] using hfirstAB
  · rw [hbackF (k * q + r), hbackF r]
    simpa [a] using hsecondAB

theorem w6_orbit_forward
    (G P Q : ℝ → ℝ) (t₀ : ℝ)
    (hrec : ∀ n : ℤ,
      P (t₀ + n) * G (t₀ + n) = Q (t₀ + n) * G (t₀ + n - 1))
    (hP : ∀ n : ℤ, P (t₀ + n) ≠ 0)
    (N : ℕ) :
    G (t₀ + (N : ℝ)) = G (t₀ - 1) *
      (∏ j ∈ Finset.range (N + 1), Q (t₀ + (j : ℝ))) /
      (∏ j ∈ Finset.range (N + 1), P (t₀ + (j : ℝ))) := by
  have hstep (n : ℕ) :
      G (t₀ + (n : ℝ)) =
        (Q (t₀ + (n : ℝ)) / P (t₀ + (n : ℝ))) *
          G (t₀ + (n : ℝ) - 1) := by
    have hp := hP (n : ℤ)
    have hr := hrec (n : ℤ)
    have hx : t₀ + (n : ℤ) = t₀ + (n : ℝ) := by push_cast; ring
    rw [hx] at hr hp
    field_simp [hp]
    nlinarith [hr]
  induction N with
  | zero =>
      have hzero := hstep 0
      simpa [Finset.prod_range_succ] using hzero.trans (by ring)
  | succ n ih =>
      have harg : t₀ + ((n + 1 : ℕ) : ℝ) - 1 = t₀ + (n : ℝ) := by push_cast; ring
      have hpLast : P (t₀ + ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
        convert hP (n + 1 : ℤ) using 1 <;> push_cast <;> ring
      have hpProd : (∏ j ∈ Finset.range (n + 1), P (t₀ + (j : ℝ))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        exact hP j
      calc
        G (t₀ + ((n + 1 : ℕ) : ℝ)) =
            (Q (t₀ + ((n + 1 : ℕ) : ℝ)) / P (t₀ + ((n + 1 : ℕ) : ℝ))) *
              G (t₀ + (n : ℝ)) := by rw [hstep (n + 1), harg]
        _ = (Q (t₀ + ((n + 1 : ℕ) : ℝ)) / P (t₀ + ((n + 1 : ℕ) : ℝ))) *
              (G (t₀ - 1) *
                (∏ j ∈ Finset.range (n + 1), Q (t₀ + (j : ℝ))) /
                (∏ j ∈ Finset.range (n + 1), P (t₀ + (j : ℝ)))) := by rw [ih]
        _ = G (t₀ - 1) *
              ((∏ j ∈ Finset.range (n + 1), Q (t₀ + (j : ℝ))) *
                Q (t₀ + ((n + 1 : ℕ) : ℝ))) /
              ((∏ j ∈ Finset.range (n + 1), P (t₀ + (j : ℝ))) *
                P (t₀ + ((n + 1 : ℕ) : ℝ))) := by
                field_simp [hpLast, hpProd]
        _ = G (t₀ - 1) *
              (∏ j ∈ Finset.range (n + 1 + 1), Q (t₀ + (j : ℝ))) /
              (∏ j ∈ Finset.range (n + 1 + 1), P (t₀ + (j : ℝ))) := by
                simp only [Finset.prod_range_succ]

theorem w6_orbit_backward
    (G P Q : ℝ → ℝ) (t₀ : ℝ)
    (hrec : ∀ n : ℤ,
      P (t₀ + n) * G (t₀ + n) = Q (t₀ + n) * G (t₀ + n - 1))
    (hQ : ∀ n : ℤ, Q (t₀ + n) ≠ 0)
    (N : ℕ) :
    G (t₀ - (N : ℝ) - 1) = G (t₀ - 1) *
      (∏ j ∈ Finset.range N, P (t₀ - 1 - (j : ℝ))) /
      (∏ j ∈ Finset.range N, Q (t₀ - 1 - (j : ℝ))) := by
  have hstep (n : ℕ) :
      G (t₀ - (n : ℝ) - 2) =
        (P (t₀ - (n : ℝ) - 1) / Q (t₀ - (n : ℝ) - 1)) *
          G (t₀ - (n : ℝ) - 1) := by
    have hq : Q (t₀ - (n : ℝ) - 1) ≠ 0 := by
      convert hQ (-(n : ℤ) - 1) using 1 <;> push_cast <;> ring
    have hr :
        P (t₀ - (n : ℝ) - 1) * G (t₀ - (n : ℝ) - 1) =
          Q (t₀ - (n : ℝ) - 1) * G (t₀ - (n : ℝ) - 2) := by
      convert hrec (-(n : ℤ) - 1) using 1 <;> push_cast <;> ring
    field_simp [hq]
    nlinarith [hr]
  induction N with
  | zero =>
      simp
  | succ n ih =>
      have harg : t₀ - ((n + 1 : ℕ) : ℝ) - 1 = t₀ - (n : ℝ) - 2 := by push_cast; ring
      have hqLast : Q (t₀ - (n : ℝ) - 1) ≠ 0 := by
        convert hQ (-(n : ℤ) - 1) using 1 <;> push_cast <;> ring
      have hqProd : (∏ j ∈ Finset.range n, Q (t₀ - 1 - (j : ℝ))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        convert hQ (-(j : ℤ) - 1) using 1 <;> push_cast <;> ring
      calc
        G (t₀ - ((n + 1 : ℕ) : ℝ) - 1) =
            (P (t₀ - (n : ℝ) - 1) / Q (t₀ - (n : ℝ) - 1)) *
              G (t₀ - (n : ℝ) - 1) := by rw [harg, hstep n]
        _ = (P (t₀ - (n : ℝ) - 1) / Q (t₀ - (n : ℝ) - 1)) *
              (G (t₀ - 1) *
                (∏ j ∈ Finset.range n, P (t₀ - 1 - (j : ℝ))) /
                (∏ j ∈ Finset.range n, Q (t₀ - 1 - (j : ℝ)))) := by rw [ih]
        _ = G (t₀ - 1) *
              ((∏ j ∈ Finset.range n, P (t₀ - 1 - (j : ℝ))) *
                P (t₀ - 1 - (n : ℝ))) /
              ((∏ j ∈ Finset.range n, Q (t₀ - 1 - (j : ℝ))) *
                Q (t₀ - 1 - (n : ℝ))) := by
                have hpEq : t₀ - (n : ℝ) - 1 = t₀ - 1 - (n : ℝ) := by ring
                rw [hpEq]
                field_simp [hqLast, hqProd]
        _ = G (t₀ - 1) *
              (∏ j ∈ Finset.range (n + 1), P (t₀ - 1 - (j : ℝ))) /
              (∏ j ∈ Finset.range (n + 1), Q (t₀ - 1 - (j : ℝ))) := by
                simp only [Finset.prod_range_succ]

end HRTSym

end
