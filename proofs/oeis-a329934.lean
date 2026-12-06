import OMAStatements.S_oeis_a329934

/-
Suppose term n is at most C log2 n for n at least N. Let A bound the first N terms, s = 4 (C + A + 1)
and B = 4 C s + A. Every term up to index 2^(4 s) is at most B, and each value occurs at most B times
among them, since a repeated value v makes the next term at least its count. So the 2^(4 s) - 1 stored
entries fit into (B + 1) B slots, yet (B + 1) B is below s^4 + 1, which is below 2^(4 s) - 1.
-/

open OMA.S_oeis_a329934 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329934.main) := by
  rintro ⟨C, N, -, h⟩
  have tn : ∀ i, term (i + 3) = nextValue (reverseTerms i) := fun i => by simp [term, reverseTerms]
  have len : ∀ m, (reverseTerms m).length = m + 2 := fun m => by induction m <;> simp [reverseTerms, *]
  set A := (range N).sup term + 2 with hA
  set s := 4 * (C + A + 1) with hs
  set B := C * (4 * s) + A with hB
  have hb : ∀ n ≤ 2 ^ (4 * s), term n ≤ B := fun n hn => by
    by_cases hN : N ≤ n
    · have := Nat.mul_le_mul_left C ((Nat.log_mono_right hn).trans (Nat.log_pow one_lt_two _).le)
      have := h n hN
      omega
    · have := le_sup (f := term) (mem_range.2 (not_le.1 hN))
      omega
  have ent : ∀ m, m + 2 ≤ 2 ^ (4 * s) → ∀ v ∈ reverseTerms m, v ≤ B := by
    intro m
    induction m with
    | zero => simp [reverseTerms]; omega
    | succ m ih =>
      intro hm v hv
      rw [reverseTerms, List.mem_cons] at hv
      rcases hv with rfl | hv
      · rw [← tn]; exact hb _ (by omega)
      · exact ih (by omega) v hv
  have cnt : ∀ m, m + 3 ≤ 2 ^ (4 * s) → ∀ v, (reverseTerms m).count v ≤ B := by
    intro m
    induction m with
    | zero => intro _ v; exact List.count_le_length.trans (by simp [reverseTerms]; omega)
    | succ m ih =>
      intro hm v
      by_cases hv : v = nextValue (reverseTerms m)
      · have := hb _ (by omega : m + 1 + 3 ≤ _)
        rw [tn, reverseTerms, ← hv] at this
        rw [reverseTerms, ← hv]
        simp only [nextValue, List.headD_cons] at this
        omega
      · rw [reverseTerms, List.count_cons_of_ne (Ne.symm hv)]
        exact ih (by omega) v
  have e := Nat.lt_two_pow_self (n := s)
  have := Nat.lt_two_pow_self (n := 4 * s)
  have f : (s + 1) ^ 4 ≤ 2 ^ (4 * s) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left e 4
  have k := List.sum_toFinset_count_eq_length (reverseTerms (2 ^ (4 * s) - 3))
  rw [len] at k
  have := (sum_le_card_nsmul _ _ B fun v _ => cnt (2 ^ (4 * s) - 3) (by omega) v).trans
    (Nat.mul_le_mul_right B (card_le_card (t := range (B + 1)) fun v hv => mem_range.2 (Nat.lt_succ_of_le (ent (2 ^ (4 * s) - 3) (by omega) v (List.mem_toFinset.1 hv)))))
  rw [card_range] at this
  have g : B + 1 ≤ s * s := by nlinarith
  have : s * s * (s * s) + 4 * s ≤ (s + 1) ^ 4 := by ring_nf; omega
  have := Nat.mul_le_mul g g
  have := Nat.mul_le_mul_left (B + 1) (by omega : B ≤ B + 1)
  omega
