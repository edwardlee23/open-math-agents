import OMAStatements.S_oeis_a400825
import Mathlib

/-
N = 4 m + 1 with m = (2^k - 1) 2^(k+2). Let r be the least prime factor of a composite N.
In ZMod r, x = 2^(2^k - 1) has x^(2^(k+2)) = -1, so its order is 2^(k+3), which divides r - 1.
Then r ^ 2 is at least (2^(k+3) + 1) ^ 2, which exceeds N.
-/

open OMA.S_oeis_a400825 in
theorem OMA.solution : type_of% @OMA.S_oeis_a400825.main := by
  intro k _ h
  by_contra p
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 2 := ⟨2 ^ k - 2, by have := Nat.one_lt_two_pow (n := k) (by omega); omega⟩
  have e : N k = 4 * ((n + 1) * 2 ^ (k + 2)) + 1 := by simp [N, pow_add, hn]; ring
  rw [e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)] at h
  rw [e] at p
  generalize hM : 4 * ((n + 1) * 2 ^ (k + 2)) + 1 = M at h p
  have s := Nat.minFac_sq_le_self (by omega) p
  have t : M.minFac ≠ 2 := fun t => by have := (Nat.minFac_eq_two_iff M).1 t; omega
  have := Fact.mk (Nat.minFac_prime (n := M) (by rintro rfl; simp at hM))
  have c := congrArg (ZMod.castHom M.minFac_dvd (ZMod M.minFac)) h
  rw [map_pow, map_neg, map_one, map_ofNat, pow_mul] at c
  generalize M.minFac = r at *
  have f := Fact.mk (lt_of_le_of_ne this.1.two_le t.symm)
  have o := orderOf_eq_prime_pow (p := 2) (x := (2 : ZMod r) ^ (n + 1)) (n := k + 2) (by rw [c]; exact ZMod.neg_one_ne_one) (by rw [pow_succ _ (k + 2), pow_mul, c]; norm_num)
  have := o ▸ ZMod.orderOf_dvd_card_sub_one (a := (2 : ZMod r) ^ (n + 1)) (by intro z; simp [z] at c)
  rw [pow_succ, pow_add, hn] at this
  rw [pow_add, hn] at hM
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_two.trans f.1)) this
  have : 8 * n + 17 ≤ r := by omega
  nlinarith
