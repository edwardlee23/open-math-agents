import OMAStatements.S_oeis_a348511

/-
Counterexample k = 33045325117325 = 5^2 * 541 * 599 * 877 * 4651, not squarefree: the prime shift
is multiplicative, the next primes are 7, 547, 601, 881, 4657, and 7^2 * 547 * 601 * 881 * 4657 = 2 k + 1.
-/

open OMA.S_oeis_a348511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348511.main) := by
  intro h
  have e : ∀ n, primeShift n = n.factorization.prod fun p e => nextPrime p ^ e := fun n => by
    rw [primeShift, Finsupp.prod, Nat.support_factorization]
  have m : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → primeShift (a * b) = primeShift a * primeShift b := fun a b ha hb => by
    rw [e, e, e, Nat.factorization_mul ha hb, Finsupp.prod_add_index'] <;> simp [pow_add]
  have pp : ∀ p k, p.Prime → primeShift (p ^ k) = nextPrime p ^ k := fun p k hp => by
    rw [e, hp.factorization_pow, Finsupp.prod_single_index] <;> simp
  have np : ∀ p q, q.Prime → p < q → (∀ n, p < n → n < q → ¬ n.Prime) → nextPrime p = q :=
    fun p q hq l b => (Nat.find_eq_iff _).2 ⟨⟨l, hq⟩, fun n hn c => b n c.1 hn c.2⟩
  have := h 33045325117325 (by norm_num) (by norm_num) ⟨1, by
    rw [Function.iterate_one, show 33045325117325 = 5 ^ 2 * (541 ^ 1 * (599 ^ 1 * (877 ^ 1 * 4651 ^ 1))) by norm_num,
      m _ _ (by norm_num) (by norm_num), m _ _ (by norm_num) (by norm_num), m _ _ (by norm_num) (by norm_num),
      m _ _ (by norm_num) (by norm_num), pp _ _ (by norm_num), pp _ _ (by norm_num), pp _ _ (by norm_num),
      pp _ _ (by norm_num), pp _ _ (by norm_num), np 5 7, np 541 547, np 599 601, np 877 881, np 4651 4657] <;>
    first | (intro n a b; interval_cases n <;> norm_num) | norm_num⟩
  exact absurd (this 5 (by norm_num)) (by norm_num [Nat.isUnit_iff])
