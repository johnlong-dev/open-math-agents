import LocalCompensation
import CarryCover

namespace Erdos396TernaryClass

/-- Endpoints with the required ten least significant ternary digits. -/
def endpoint (t : ℕ) : ℕ := 9842 + 59049 * t

/-- The doubled endpoint has residue one modulo (3^9), forcing nine carries. -/
theorem power_dvd_centralBinom (t : ℕ) : 3 ^ 9 ∣ (endpoint t).centralBinom := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply Erdos396LocalCompensation.power_dvd_centralBinom_of_double_mod_one
  change (endpoint t + endpoint t) % 19683 = 1
  rw [show endpoint t + endpoint t = 19683 * (6 * t + 1) + 1 by unfold endpoint; omega,
    Nat.mul_add_mod]

private theorem window_congr (t k : ℕ) (hk : k ≤ 18) :
    (endpoint t).descFactorial k ≡ (9842 : ℕ).descFactorial k [MOD 59049] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hterm : endpoint t - k ≡ 9842 - k [MOD 59049] := by
      rw [show endpoint t - k = 59049 * t + (9842 - k) by unfold endpoint; omega]
      exact Nat.ModEq.modulus_mul_add
    exact hterm.mul (ih (by omega))

/-- The prime-power demand at three is the same throughout the residue class. -/
theorem window_mod (t : ℕ) : (endpoint t).descFactorial 18 % 59049 = 19683 := by
  have h := window_congr t 18 (by decide)
  change (endpoint t).descFactorial 18 % 59049 = (9842 : ℕ).descFactorial 18 % 59049 at h
  exact h.trans (by decide +kernel)

theorem window_valuation (t : ℕ) :
    padicValNat 3 ((endpoint t).descFactorial 18) = 9 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : ((endpoint t).descFactorial 18) ≠ 0 :=
    (Nat.descFactorial_pos.mpr (by unfold endpoint; omega)).ne'
  have hlow : 3 ^ 9 ∣ (endpoint t).descFactorial 18 := by
    apply Nat.dvd_iff_mod_eq_zero.2
    rw [← Nat.mod_mod_of_dvd _ (by decide : 3 ^ 9 ∣ 59049), window_mod]
    decide
  have hhigh : ¬ 3 ^ 10 ∣ (endpoint t).descFactorial 18 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change ¬ (endpoint t).descFactorial 18 % 59049 = 0
    rw [window_mod]
    decide
  have hlo := (padicValNat_dvd_iff_le hn).1 hlow
  have hhi := mt (padicValNat_dvd_iff_le hn).2 hhigh
  omega

/-- The length-18 product passes the prime-three test throughout the class. -/
theorem passes_prime_three (t : ℕ) :
    padicValNat 3 ((endpoint t).descFactorial 18) ≤
      padicValNat 3 (endpoint t).centralBinom := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [window_valuation]
  exact (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _)).1 (power_dvd_centralBinom t)

private theorem valuation_mul_power (a t : ℕ) :
    padicValNat 3 (3 ^ a * t).centralBinom = padicValNat 3 t.centralBinom := by
  simpa only [Nat.factorization_def _ Nat.prime_three] using
    WindowResearch.centralStrip Nat.prime_three a t

/-- The first ten digits supply nine carries, with no carry into the higher digits. -/
theorem central_valuation (t : ℕ) :
    padicValNat 3 (endpoint t).centralBinom = 9 + padicValNat 3 t.centralBinom := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbase : padicValNat 3 (9842 : ℕ).centralBinom = 9 := by
    rw [Erdos396LocalCompensation.valuation_eq_carries (b := 11) (by decide +kernel)]
    decide +kernel
  have heq : endpoint t = 3 ^ 10 * t + 9842 := by unfold endpoint; omega
  have hblock : (3 : ℕ) ^ 10 ∣ 3 ^ 10 * t := ⟨t, rfl⟩
  rw [heq, Erdos396LocalCompensation.valuation_add_of_twice_lt_power
    (j := 9842) hblock (by decide), valuation_mul_power, hbase, Nat.add_comm]

/-- Numbers whose base-three digits are all either zero or one. -/
inductive ZeroOneTernary : ℕ → Prop
  | zero : ZeroOneTernary 0
  | digitZero {t : ℕ} : ZeroOneTernary t → ZeroOneTernary (3 * t)
  | digitOne {t : ℕ} : ZeroOneTernary t → ZeroOneTernary (3 * t + 1)

private theorem zero_one_ternary_valuation {t : ℕ} (ht : ZeroOneTernary t) :
    padicValNat 3 t.centralBinom = 0 := by
  have lowDigit (u r : ℕ) (hr : 2 * r < 3) :
      padicValNat 3 (3 * u + r).centralBinom = padicValNat 3 u.centralBinom := by
    simpa only [Nat.factorization_def _ Nat.prime_three] using
      WindowResearch.centralLimbLow Nat.prime_three u r hr
  induction ht with
  | zero => decide +kernel
  | @digitZero u _ ih => simpa using (lowDigit u 0 (by decide)).trans ih
  | @digitOne u _ ih => exact (lowDigit u 1 (by decide)).trans ih

theorem central_valuation_of_zero_one_ternary {t : ℕ} (ht : ZeroOneTernary t) :
    padicValNat 3 (endpoint t).centralBinom = 9 := by
  rw [central_valuation, zero_one_ternary_valuation ht, Nat.add_zero]

end Erdos396TernaryClass
