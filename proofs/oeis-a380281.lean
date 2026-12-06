import OMAStatements.S_oeis_a380281

/-
Write halfRising j and oddProduct j with factorials, expand (1 + x^2)^n by the binomial theorem and
integrate term by term: both sides become sums of the same terms. With n = k + d, each term is a
factorial identity, closed by field_simp and ring.
-/

open OMA.S_oeis_a380281 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a380281.main := by
  have hR : ∀ j, halfRising j = (2 * j)! / (2 ^ j * 2 ^ j * j !) := fun j => by
    induction j with
    | zero => simp [halfRising]
    | succ j ih =>
      rw [halfRising, prod_range_succ, ← halfRising, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp [factorial_succ, pow_succ]
      field_simp
      ring
  have hO : ∀ j, (oddProduct j : ℝ) = (2 * j)! / (2 ^ j * j !) := fun j => by
    induction j with
    | zero => simp [oddProduct]
    | succ j ih =>
      rw [oddProduct, prod_range_succ, ← oddProduct, cast_mul, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp [factorial_succ, pow_succ]
      field_simp
      ring
  intro n
  have hb : ∀ x : ℝ, (1 + x ^ 2) ^ n = ∑ k ∈ range (n + 1), x ^ (2 * k) * n.choose k := fun x => by
    rw [add_comm, add_pow]; simp [pow_mul]
  simp_rw [hb]
  rw [intervalIntegral.integral_finsetSum (fun k _ => by apply Continuous.intervalIntegrable; fun_prop), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_mul_const, integral_pow]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hk)
  rw [entry, hR, hR, hO, cast_choose ℝ (by omega : 2 * k + 1 ≤ 2 * (k + d) + 1), cast_choose ℝ (by omega : k ≤ k + d),
    show 2 * (k + d) + 1 - (2 * k + 1) = 2 * d by omega, show k + d - k = d by omega, show 2 * (k + d + 1) = 2 * (k + d) + 1 + 1 by ring]
  simp [factorial_succ, pow_add]
  field_simp
  ring
