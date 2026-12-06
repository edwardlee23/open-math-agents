import OMAStatements.S_oeis_a233419
import Mathlib

/-
Take h odd with k dividing 2 h. Put c = 9 t + 1 + h B where m (m + 1) = 2 t and h = 2 m + 1, so
8 c + 1 = 9 h^2 + 8 h B. Let L be a multiple of the totient of h that is at least the bit length
of c, and v = c + 2^L c: its binary weight is twice that of c, so it is even, and v is 2 c mod h.
Then the second odious number at index 2 v + 2 is 2 (4 v + 1), and h divides 4 v + 1.
-/

open OMA.S_oeis_a233419 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233419.main := by
  intro k hk B
  obtain ⟨h, ⟨m, rfl⟩, d⟩ : ∃ h, Odd h ∧ k ∣ 2 * h := by
    rcases Nat.even_or_odd k with ⟨h, rfl⟩ | o
    · exact ⟨h, Nat.odd_iff.2 (by omega), 1, by omega⟩
    · exact ⟨k, o, dvd_mul_left k 2⟩
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have s : ∀ n, 0 < n → weight n = n % 2 + weight (n / 2) := fun n p => by
    simp [weight, Nat.digits_def' one_lt_two p]
  set c := 9 * t + 1 + (2 * m + 1) * B with hc
  set l := (Nat.digits 2 c).length
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1
    (by simpa [pow_mul] using ((Nat.ModEq.pow_totient (Nat.coprime_two_left.2 (odd_two_mul_add_one m))).pow l).symm :
      1 ≡ 2 ^ ((2 * m + 1).totient * l) [MOD 2 * m + 1])
  have := Nat.digits_append_zeroes_append_digits (b := 2) (k := (2 * m + 1).totient * l - l) (n := c) (m := c) one_lt_two (by omega)
  rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (Nat.totient_pos.2 (by omega)))] at this
  set v := c + 2 ^ ((2 * m + 1).totient * l) * c with hv
  have w : weight v = 2 * weight c := by simp [weight, v, ← this]; ring
  have o : odious (2 * v + 2) = 4 * v + 2 := by
    unfold odious
    rw [show 2 * v + 2 - 1 = 2 * v + 1 by omega, s _ (by omega), show (2 * v + 1) / 2 = v by omega]
    omega
  have : secondOdious (2 * v + 2) = 2 * (4 * v + 1) := by
    unfold secondOdious
    rw [o]
    unfold odious
    rw [show 4 * v + 2 - 1 = 4 * v + 1 by omega, s _ (by omega), show (4 * v + 1) / 2 = 2 * v by omega, s (2 * v) (by omega), show 2 * v / 2 = v by omega]
    omega
  have e : 2 ^ ((2 * m + 1).totient * l) = (2 * m + 1) * q + 1 := by have := Nat.one_le_two_pow (n := (2 * m + 1).totient * l); omega
  refine ⟨2 * v + 2, by have := Nat.le_mul_of_pos_left B (by omega : 0 < 2 * m + 1); omega, this ▸ d.trans (mul_dvd_mul_left 2 ⟨9 * (2 * m + 1) + 8 * B + 4 * c * q, by rw [hv, e, hc]; nlinarith [ht]⟩)⟩
