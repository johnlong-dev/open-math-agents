import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.GCDMonoid.Finset

/-! An exact divisibility test for a window of consecutive positive integers. -/

namespace Erdos396.WeightedOffsets

open Finset

private theorem valuation_prod {s : Finset ℕ} {f : ℕ → ℕ} (p : ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) :
    (s.prod f).factorization p = ∑ i ∈ s, (f i).factorization p := by
  rw [Nat.factorization_prod h, Finsupp.finsetSum_apply]

/-- Each weighted offset divides the full product. The factors on either side
of the offset are consecutive, so each side is divisible by its length factorial. -/
theorem weighted_offset_dvd {n k j : ℕ} (hj : j ≤ k) :
    (n - j) * j.factorial * (k - j).factorial ∣ n.descFactorial (k + 1) := by
  have hsplit := Nat.descFactorial_mul_descFactorial (n := n)
    (show j + 1 ≤ k + 1 by omega)
  rw [Nat.descFactorial_succ, show k + 1 - (j + 1) = k - j by omega] at hsplit
  rw [← hsplit, mul_comm ((n - (j + 1)).descFactorial (k - j))]
  exact Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_descFactorial n j))
    (Nat.factorial_dvd_descFactorial _ _)

/-- At a fixed prime, any window term of maximal valuation captures the full
valuation after weighting it by the factorials of the two side lengths. -/
theorem valuation_at_max {n k j p : ℕ} (hp : p.Prime) (hn : k < n) (hj : j ≤ k)
    (hmax : ∀ i ≤ k, (n-i).factorization p ≤ (n-j).factorization p) :
    (n.descFactorial (k+1)).factorization p =
      ((n-j) * j.factorial * (k-j).factorial).factorization p := by
  have hpos : ∀ i ≤ k, n-i ≠ 0 := by omega
  have hwindow : n.descFactorial (k+1) ≠ 0 :=
    fun h => by have := Nat.descFactorial_eq_zero_iff_lt.mp h; omega
  have hweight : (n-j) * j.factorial * (k-j).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hpos j hj) j.factorial_ne_zero) (k-j).factorial_ne_zero
  apply le_antisymm _ ((Nat.factorization_le_iff_dvd hweight hwindow).mpr
    (weighted_offset_dvd hj) p)
  let v := fun i : ℕ => (n-i).factorization p
  have powers (i : ℕ) (hi : i ≤ k) : p^(v i) ∣ n-i ∧ p^(v i) ∣ n-j :=
    ⟨(hp.pow_dvd_iff_le_factorization (hpos i hi)).mpr le_rfl,
     (hp.pow_dvd_iff_le_factorization (hpos j hj)).mpr (hmax i hi)⟩
  have hleft : ∑ i ∈ range j, v i ≤ j.factorial.factorization p := by
    rw [← Nat.descFactorial_self j, Nat.descFactorial_eq_prod_range,
      valuation_prod p (fun i hi => by have := mem_range.mp hi; omega)]
    apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    obtain ⟨ha,hb⟩ := powers i (by omega)
    apply (hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp
    simpa only [show (n-i)-(n-j) = j-i by omega] using Nat.dvd_sub ha hb
  have hright : ∑ i ∈ range (k-j), v (j+1+i) ≤ (k-j).factorial.factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one, valuation_prod p (fun i _ => Nat.succ_ne_zero i)]
    apply sum_le_sum
    intro i hi
    have hib := mem_range.mp hi
    obtain ⟨ha,hb⟩ := powers (j+1+i) (by omega)
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp
    simpa only [show (n-j)-(n-(j+1+i)) = i+1 by omega] using Nat.dvd_sub hb ha
  rw [Nat.descFactorial_eq_prod_range,
    valuation_prod p (fun i hi => hpos _ (by have := mem_range.mp hi; omega)),
    Nat.factorization_mul (mul_ne_zero (hpos j hj) j.factorial_ne_zero) (k-j).factorial_ne_zero,
    Nat.factorization_mul (hpos j hj) j.factorial_ne_zero, Finsupp.add_apply, Finsupp.add_apply]
  change (∑ i ∈ range (k+1), v i) ≤ v j + j.factorial.factorization p + (k-j).factorial.factorization p
  rw [show k+1 = (j+1)+(k-j) by omega, sum_range_add, sum_range_succ]
  omega

/-- The `k+1` independent divisibility tests are equivalent to divisibility of
the entire window, including at primes shared by several of the terms. -/
theorem window_dvd_iff {n k m : ℕ} (hn : k < n) :
    n.descFactorial (k+1) ∣ m ↔
      ∀ j ≤ k, (n-j) * j.factorial * (k-j).factorial ∣ m := by
  refine ⟨fun h j hj => (weighted_offset_dvd hj).trans h, ?_⟩
  intro h
  by_cases hm : m = 0
  · simp [hm]
  have hw : n.descFactorial (k+1) ≠ 0 :=
    fun hz => by have := Nat.descFactorial_eq_zero_iff_lt.mp hz; omega
  apply (Nat.factorization_le_iff_dvd hw hm).mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨j,hj,hmax⟩ := (range (k+1)).exists_max_image
      (fun i => (n-i).factorization p) ⟨0, mem_range.mpr (by omega)⟩
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    rw [valuation_at_max hp hn hjk (fun i hi => hmax i (mem_range.mpr (by omega)))]
    have hjnz : n-j ≠ 0 := by omega
    exact (Nat.factorization_le_iff_dvd
      (mul_ne_zero (mul_ne_zero hjnz j.factorial_ne_zero) (k-j).factorial_ne_zero) hm).mpr
      (h j hjk) p
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The weighted offsets have least common multiple exactly equal to the
product of the window. -/
theorem lcm_weighted_offsets {n k : ℕ} (hn : k < n) :
    (range (k+1)).lcm (fun j => (n-j) * j.factorial * (k-j).factorial) =
      n.descFactorial (k+1) := by
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun j hj => weighted_offset_dvd (by have := mem_range.mp hj; omega)
  · exact (window_dvd_iff hn).mpr fun j hj => dvd_lcm (mem_range.mpr (by omega))

theorem width_eighteen {n : ℕ} (hn : 17 < n) :
    n.descFactorial 18 ∣ n.centralBinom ↔
      ∀ j ≤ 17, (n-j) * j.factorial * (17-j).factorial ∣ n.centralBinom :=
  window_dvd_iff hn

end Erdos396.WeightedOffsets
