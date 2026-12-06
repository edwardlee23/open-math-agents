import OMAStatements.S_oeis_a308733
import Mathlib

/-
One shift lemma K for sums of w p * g (n - d p) over p up to n / d gives the recurrences of pairs,
triples, the unweighted count U and weight; R turns each recurrence into a factor (1 - X^d) of the
generating function. Comparing coefficients of the series identity gives the recurrence.
-/

open OMA.S_oeis_a308733 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a308733.main := by
  have K : ∀ d (w g : ℕ → ℤ) n, 0 < d → ∑ p ∈ Finset.range (n / d + 1), w p * g (n - d * p) =
      w 0 * g n + if d ≤ n then ∑ p ∈ Finset.range ((n - d) / d + 1), w (p + 1) * g (n - d - d * p) else 0 := by
    intro d w g n hd
    split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.add_sub_cancel, Nat.add_div_right _ hd, Finset.sum_range_succ', add_comm]
      simp only [mul_zero, Nat.sub_zero]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by rw [show m + d - d * (p + 1) = m - d * p by rw [mul_add_one]; omega]
    · simp [Nat.div_eq_of_lt (not_le.1 h)]
  have R : ∀ d (f g : ℕ → ℤ), (∀ n, f n = g n + if d ≤ n then f (n - d) else 0) → mk f * (1 - X ^ d) = mk g :=
    fun d f g h => by
      rw [mul_sub, mul_one]
      ext n
      simp only [map_sub, coeff_mk, coeff_mul_X_pow']
      rw [h n]
      abel
  set U : ℕ → ℤ := fun m => ∑ p ∈ Finset.range (m / 4 + 1), triples (m - 4 * p) with hU
  have hu : ∀ n, U n = triples n + if 4 ≤ n then U (n - 4) else 0 := fun n => by
    simpa [hU] using K 4 (fun _ => 1) triples n (by norm_num)
  have h : ((1 - X) ^ 5 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) * mk a = (X ^ 4 : ℤ⟦X⟧) := by
    have shift : mk a = mk weight * X ^ 4 := by
      ext n
      simp [a, coeff_mul_X_pow']
    have h₂ := R 2 pairs (fun _ => 1) fun n => by unfold pairs; split_ifs <;> omega
    have h₃ := R 3 triples pairs fun n => by simpa [triples] using K 3 (fun _ => 1) pairs n (by norm_num)
    have h₄ := R 4 U triples hu
    have hw := R 4 weight U fun n => by
      rw [weight, K 4 _ _ _ (by norm_num), hu]
      split_ifs
      · simp only [weight, Nat.cast_add, Nat.cast_one, add_mul, Finset.sum_add_distrib, hU]
        push_cast
        ring_nf
      · simp
    have o : mk (fun _ => (1 : ℤ)) * (1 - X) = 1 := by
      rw [mul_sub, mul_one, ← pow_one (X : ℤ⟦X⟧)]
      ext n
      cases n <;> simp
    calc
      _ = (((((mk weight * (1 - X ^ 4)) * (1 - X ^ 4)) * (1 - X ^ 3)) * (1 - X ^ 2)) * (1 - X)) * X ^ 4 := by
        rw [shift]
        ring
      _ = _ := by rw [hw, h₄, h₃, h₂, o, one_mul]
  refine ⟨h, fun n hn => ?_⟩
  rw [show ((1 - X) ^ 5 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) * mk a =
      mk a - mk a * X ^ 1 - mk a * X ^ 2 - mk a * X ^ 4 + C 3 * (mk a * X ^ 5) + mk a * X ^ 6 - mk a * X ^ 8
        - C 3 * (mk a * X ^ 9) + mk a * X ^ 10 + mk a * X ^ 12 + mk a * X ^ 13 - mk a * X ^ 14 by
        simp only [map_ofNat]; ring] at h
  have hc := congrArg (coeff (R := ℤ) n) h
  simp (disch := omega) only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_mul_X_pow', coeff_mk, if_pos, if_neg] at hc
  linarith
