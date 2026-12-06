import OMAStatements.S_oeis_a282089

/-
b n = tan (pi / 2^(n+3)) by the sqrtTwoAddSeries formulas, so c n = tan (pi/4 - pi / 2^(n+3))
by the tangent addition formula. The limit is the derivative of tan at pi/4 (which is 2), and
summability follows because 1 - c n is O(2^(-n)).
-/

open Filter Real OMA.S_oeis_a282089 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282089.main := by
  have ha : ∀ n, a n = sqrtTwoAddSeries 0 (n + 1) := fun n => by
    induction n <;> simp [a, sqrtTwoAddSeries, *]
  have p : ∀ n : ℕ, 0 < π / 2 ^ (n + 3) ∧ π / 2 ^ (n + 3) ≤ π / 8 := fun n =>
    ⟨by positivity, div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega))⟩
  have hb : ∀ n, b n = tan (π / 2 ^ (n + 3)) := fun n => by
    have hs := sin_pi_over_two_pow_succ (n + 1)
    have hc := cos_pi_over_two_pow (n + 2)
    rw [b, ha, ha, tan_eq_sin_div_cos, show n + 3 = n + 1 + 2 by rfl, hs, hc]
    ring
  have np : ∀ x : ℝ, -(π / 2) < x → x < π / 2 → ∀ k : ℤ, x ≠ (2 * k + 1) * π / 2 := fun x l r k e =>
    (cos_pos_of_mem_Ioo ⟨l, r⟩).ne' (cos_eq_zero_iff.2 ⟨k, e⟩)
  have hc : ∀ n, c n = tan (π / 4 - π / 2 ^ (n + 3)) := fun n => by
    induction n with
    | zero => rw [c, hb]; congr 1; ring
    | succ n ih =>
      have := p n
      have := p (n + 1)
      rw [c, ih, hb, ← tan_add' ⟨np _ (by linarith) (by linarith), np _ (by linarith) (by linarith)⟩]
      congr 1
      rw [pow_succ]
      ring
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 2) * (1 - c n)) atTop (nhds π) := by
    have h0 : Tendsto (fun n : ℕ => -(π / 2 ^ (n + 3))) atTop (nhdsWithin 0 (Set.Iio 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using ((tendsto_const_nhds (x := π)).div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 3))).neg,
        Eventually.of_forall fun n => by simpa using (p n).1⟩
    have hd : HasDerivAt tan 2 (π / 4) := by
      convert hasDerivAt_tan (cos_pos_of_mem_Ioo (x := π / 4) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne' using 1
      norm_num [cos_pi_div_four, div_pow]
    convert (hd.tendsto_slope_zero_left.comp h0).const_mul (π / 2) using 2 with n
    · simp only [Function.comp_apply, smul_eq_mul, tan_pi_div_four, ← sub_eq_add_neg, hc]
      field_simp
      ring
    · ring
  refine ⟨ht, summable_of_isBigO_nat (summable_geometric_two.div_const 4) ?_⟩
  refine ((ht.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun n : ℕ => ((1 : ℝ) / 2) ^ n / 4) atTop)).congr
    (fun n => ?_) fun n => one_mul _
  rw [pow_add, div_pow, one_pow]
  field_simp
  ring
