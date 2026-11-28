import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.NormNum.Prime

namespace Erdos396Deficit
open Finset

def endpoint : ℕ := 15283895765

private def primePowers : Finset (ℕ × ℕ) :=
  {(2, 7), (3, 3), (5, 2), (7, 2), (17, 1), (23, 1), (79, 1),
   (131, 1), (251, 1), (277, 1), (463, 1), (769, 1), (1579, 1), (2549, 1),
   (3307, 1), (7187, 1), (10453, 1), (23917, 1), (88177, 1), (92461, 1), (154157, 1)}

private def carries (n p : ℕ) : ℕ :=
  ((Ico 1 36).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card

private theorem central_carries {n p : ℕ} (hp : p.Prime) (hlog : Nat.log p (n + n) < 36) :
    n.centralBinom.factorization p = carries n p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  rfl

private theorem primes : ∀ pe ∈ primePowers, pe.1.Prime := by
  norm_num [primePowers]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem width_six : endpoint.descFactorial 6 ∣ endpoint.centralBinom := by
  have factorProduct : endpoint.descFactorial 6 = ∏ pe ∈ primePowers, pe.1 ^ pe.2 := by
    decide +kernel
  have pairwisePowers : ∀ pe ∈ primePowers, ∀ qe ∈ primePowers,
      pe ≠ qe → Nat.Coprime (pe.1 ^ pe.2) (qe.1 ^ qe.2) := by
    decide +kernel
  have factorsValid : ∀ pe ∈ primePowers,
      Nat.log pe.1 (endpoint + endpoint) < 36 ∧ pe.2 ≤ carries endpoint pe.1 := by
    decide +kernel
  rw [factorProduct, ← lcm_eq_prod (f := fun pe : ℕ × ℕ => pe.1 ^ pe.2) pairwisePowers]
  apply Finset.lcm_dvd
  intro pe hpe
  have hp := primes pe hpe
  obtain ⟨hlog, hcarry⟩ := factorsValid pe hpe
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos endpoint).ne').mpr
  rwa [central_carries hp hlog]

theorem second_term_deficit :
    (endpoint - 2).factorization 3 = 1 ∧ (endpoint - 2).centralBinom.factorization 3 = 0 := by
  have hp : Nat.Prime 3 := by decide
  rw [Nat.factorization_def _ hp, central_carries hp (by decide +kernel)]
  decide +kernel

theorem fifth_term_deficit :
    (endpoint - 5).factorization 3 = 2 ∧ (endpoint - 5).centralBinom.factorization 3 = 0 := by
  have hp : Nat.Prime 3 := by decide
  rw [Nat.factorization_def _ hp, central_carries hp (by decide +kernel)]
  decide +kernel

theorem exists_width_six_deficit_two :
    ∃ n : ℕ, n.descFactorial 6 ∣ n.centralBinom ∧
      (n - 5).factorization 3 = 2 ∧ (n - 5).centralBinom.factorization 3 = 0 :=
  ⟨endpoint, width_six, fifth_term_deficit⟩

end Erdos396Deficit
