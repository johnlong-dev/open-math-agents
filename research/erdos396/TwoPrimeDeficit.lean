import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace Erdos396TwoPrimeDeficit
open Finset

def endpoint : ℕ := 953633320188

private def carries (n p : ℕ) : ℕ :=
  ((Ico 1 43).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card

private theorem central_carries {n p : ℕ} (hp : p.Prime) (hlog : Nat.log p (n + n) < 43) :
    n.centralBinom.factorization p = carries n p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  rfl

private theorem certificate (n m : ℕ) (primePowers : Finset (ℕ × ℕ))
    (hp : ∀ pe ∈ primePowers, pe.1.Prime)
    (product : m = ∏ pe ∈ primePowers, pe.1 ^ pe.2)
    (pairwisePowers : ∀ pe ∈ primePowers, ∀ qe ∈ primePowers,
      pe ≠ qe → Nat.Coprime (pe.1 ^ pe.2) (qe.1 ^ qe.2))
    (valid : ∀ pe ∈ primePowers, Nat.log pe.1 (n + n) < 43 ∧ pe.2 ≤ carries n pe.1) :
    m ∣ n.centralBinom := by
  rw [product, ← lcm_eq_prod (f := fun pe : ℕ × ℕ => pe.1 ^ pe.2) pairwisePowers]
  apply Finset.lcm_dvd
  intro pe hpe
  have prime := hp pe hpe
  obtain ⟨hlog, hcarry⟩ := valid pe hpe
  apply (prime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
  rwa [central_carries prime hlog]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem width_four : endpoint.descFactorial 4 ∣ endpoint.centralBinom := by
  refine certificate endpoint (endpoint.descFactorial 4)
    {(2, 3), (3, 2), (5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (109, 1),
     (113, 1), (127, 1), (239, 1), (251, 1), (2549, 1), (11933, 1),
     (61091, 1), (114593, 1), (274081, 1), (693493, 1)} ?_ ?_ ?_ ?_
  · norm_num
  all_goals decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem first_three_governors : ∀ i < 3, endpoint - i ∣ (endpoint - i).centralBinom := by
  intro i hi
  interval_cases i
  · refine certificate _ _ {(2, 2), (3, 1), (114593, 1), (693493, 1)} ?_ ?_ ?_ ?_
    · norm_num
    all_goals decide +kernel
  · refine certificate _ _ {(23, 1), (109, 1), (127, 1), (251, 1), (11933, 1)} ?_ ?_ ?_ ?_
    · norm_num
    all_goals decide +kernel
  · refine certificate _ _ {(2, 1), (17, 2), (113, 1), (239, 1), (61091, 1)} ?_ ?_ ?_ ?_
    · norm_num
    all_goals decide +kernel

theorem fourth_term_deficits :
    (endpoint - 3).factorization 3 = 1 ∧ (endpoint - 3).centralBinom.factorization 3 = 0 ∧
    (endpoint - 3).factorization 5 = 1 ∧ (endpoint - 3).centralBinom.factorization 5 = 0 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  rw [Nat.factorization_def _ h3, central_carries h3 (by decide +kernel),
      Nat.factorization_def _ h5, central_carries h5 (by decide +kernel)]
  decide +kernel

theorem fourth_term_not_governor : ¬ (endpoint - 3) ∣ (endpoint - 3).centralBinom := by
  intro h
  have prime : Nat.Prime 3 := by decide
  have h3 : 3 ^ 1 ∣ endpoint - 3 :=
    (prime.pow_dvd_iff_le_factorization (by decide +kernel)).2 fourth_term_deficits.1.ge
  have hfactorization :=
    (prime.pow_dvd_iff_le_factorization (Nat.centralBinom_pos (endpoint - 3)).ne').1 (h3.trans h)
  rw [fourth_term_deficits.2.1] at hfactorization
  omega

theorem exists_width_four_two_prime_deficit :
    ∃ n : ℕ, n.descFactorial 4 ∣ n.centralBinom ∧
      (∀ i < 3, n - i ∣ (n - i).centralBinom) ∧
      ¬ (n - 3) ∣ (n - 3).centralBinom ∧
      (n - 3).factorization 3 = 1 ∧ (n - 3).centralBinom.factorization 3 = 0 ∧
      (n - 3).factorization 5 = 1 ∧ (n - 3).centralBinom.factorization 5 = 0 :=
  ⟨endpoint, width_four, first_three_governors, fourth_term_not_governor, fourth_term_deficits⟩

end Erdos396TwoPrimeDeficit
