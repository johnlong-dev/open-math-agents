import WeightedOffsets
import LocalCompensation
import Companions

/-! If a window term lacks two or more copies of an odd prime in its own
central binomial coefficient, the same window contains other deficient terms. -/

namespace Erdos396.DeficitStructure

open Erdos396LocalCompensation

theorem weight_supply {p m j k : ℕ} [hp : Fact p.Prime] (hm : 0 < m) (hj : j ≤ k)
    (hw : (m+j).descFactorial (k+1) ∣ (m+j).centralBinom) :
    padicValNat p m + padicValNat p j.factorial ≤ padicValNat p (m+j).centralBinom := by
  have hd := (WeightedOffsets.weighted_offset_dvd (n := m+j) hj).trans hw
  rw [Nat.add_sub_cancel] at hd
  have hsmall : m * j.factorial ∣ (m+j).centralBinom :=
    (dvd_mul_right (m * j.factorial) (k-j).factorial).trans hd
  have hv := (Nat.factorization_le_iff_dvd (mul_ne_zero hm.ne' j.factorial_ne_zero)
    (Nat.centralBinom_pos _).ne').mpr hsmall p
  simpa only [Nat.factorization_mul hm.ne' j.factorial_ne_zero, Finsupp.add_apply,
    Nat.factorization_def _ hp.out] using hv

private theorem valuation_shift {p m h : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hh : h < padicValNat p m) :
    padicValNat p (m+p^h) = h := by
  obtain ⟨a, ha⟩ := (padicValNat_dvd_iff_le (p := p) hm.ne').mpr hh
  have he : m+p^h = p^h*(p*a+1) := by rw [ha, pow_succ]; ring
  have hnd : ¬ p ∣ p*a+1 := by
    intro hd
    have hone : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p a)).mp hd
    exact hp.out.not_dvd_one hone
  rw [he, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) (by omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

/-- Write `e = v_p(m)` and `s = v_p(B(m))`, where `B` is the central binomial
coefficient. If `e ≥ s+2` in a successful window with endpoint `m+j`, every
`s < h < e` gives another term `m+p^h` in the window, of valuation `h` and
with unchanged supply `s`. Consequently its deficit is exactly `h-s`. -/
theorem deficient_neighbors {p m j k h : ℕ} [hp : Fact p.Prime] (hodd : 2 < p)
    (hm : 0 < m) (hj : j ≤ k)
    (hw : (m+j).descFactorial (k+1) ∣ (m+j).centralBinom)
    (hlo : padicValNat p m.centralBinom < h) (hhi : h < padicValNat p m) :
    0 < p^h ∧ p^h ≤ j ∧ padicValNat p (m+p^h) = h ∧
      padicValNat p (m+p^h).centralBinom = padicValNat p m.centralBinom := by
  have hbound := multi_unit_recovery_requires_small_power (d := 2) (by decide)
    (show padicValNat p m.centralBinom + 2 ≤ padicValNat p m by omega)
    (weight_supply hm hj hw)
  have hstep : p^(h+1) ≤ p^(padicValNat p m) := Nat.pow_le_pow_right hp.out.pos hhi
  have htwice : p^h+p^h < p^(h+1) := by
    rw [pow_succ, ← two_mul, Nat.mul_comm (p^h) p]
    exact Nat.mul_lt_mul_of_pos_right hodd (pow_pos hp.out.pos h)
  have hsize : p^h+p^h < p^(padicValNat p m) := htwice.trans_le hstep
  refine ⟨pow_pos hp.out.pos h, by omega, valuation_shift hm hhi, ?_⟩
  rw [valuation_add_of_twice_lt_power (pow_padicValNat_dvd (p := p) (n := m)) hsize,
      valuation_centralBinom_odd_prime_power hodd, add_zero]

/-- At 2 a successful window can pay at most one missing copy for any term. -/
theorem binary_deficit_le_one {m j k : ℕ} (hm : 0 < m) (hj : j ≤ k)
    (hw : (m+j).descFactorial (k+1) ∣ (m+j).centralBinom) :
    padicValNat 2 m ≤ padicValNat 2 m.centralBinom + 1 := by
  have hwgt := weight_supply (p := 2) hm hj hw
  have hadd := valuation_two_centralBinom_add_le m j
  have hbound := valuation_centralBinom_le_factorial_add_one (p := 2) (j := j)
  omega

/-- If every other term `a` in the window divides its own central binomial
coefficient, the exceptional term can be short by at most one at each prime. -/
theorem isolated_deficit_le_one {p m j k : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hj : j ≤ k)
    (hw : (m+j).descFactorial (k+1) ∣ (m+j).centralBinom)
    (hothers : ∀ i ≤ k, i ≠ j → (m+j-i) ∣ (m+j-i).centralBinom) :
    padicValNat p m ≤ padicValNat p m.centralBinom + 1 := by
  by_cases hp2 : p = 2
  · subst p
    exact binary_deficit_le_one hm hj hw
  by_contra! hbad
  let h := padicValNat p m.centralBinom + 1
  have hodd : 2 < p := by have := hp.out.two_le; omega
  obtain ⟨hpos, hfits, hexp, hsup⟩ := deficient_neighbors (h := h) hodd hm hj hw
    (Nat.lt_succ_self _) hbad
  have hdiv := hothers (j-p^h) (by omega) (by omega)
  rw [show m+j-(j-p^h) = m+p^h by omega] at hdiv
  have hv := (Nat.factorization_le_iff_dvd (show m+p^h ≠ 0 by omega)
    (Nat.centralBinom_pos _).ne').mpr hdiv p
  simp only [Nat.factorization_def _ hp.out] at hv
  rw [hexp, hsup] at hv
  exact (Nat.not_succ_le_self _) hv

/-- At width eighteen a term can be deficient by two or more only at 3 or 5. -/
theorem width_eighteen_multi_prime {p m j : ℕ} [hp : Fact p.Prime] (hm : 0 < m)
    (hj : j ≤ 17) (hw : (m+j).descFactorial 18 ∣ (m+j).centralBinom)
    (hbad : padicValNat p m.centralBinom + 2 ≤ padicValNat p m) : p = 3 ∨ p = 5 := by
  have hbound := multi_unit_recovery_requires_small_power (by decide : 2 ≤ 2) hbad
    (weight_supply hm hj hw)
  have hpow : p^2 ≤ p^(padicValNat p m) := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hsmall : p ≤ 5 := by nlinarith [show p^2 ≤ 34 by omega]
  have hp2 := hp.out.two_le
  have hfour : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp.out
  by_cases htwo : p = 2
  · subst p
    have := binary_deficit_le_one hm hj hw
    omega
  · omega

/-- A deficit of `d ≥ 2` forces at least `((p+1)/2)^(d-1)` deficient terms
between `m` and the endpoint, including `m` itself. -/
theorem count_deficient_in_window {p m j k d : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hj : j ≤ k) (hd : 2 ≤ d)
    (hw : (m+j).descFactorial (k+1) ∣ (m+j).centralBinom)
    (hbad : padicValNat p m.centralBinom + d ≤ padicValNat p m) :
    ((p+1)/2)^(d-1) ≤ ((Finset.Icc m (m+j)).filter fun z =>
      padicValNat p z.centralBinom < padicValNat p z).card := by
  let s := padicValNat p m.centralBinom
  have hpow : s+1+(d-1) ≤ padicValNat p m := by dsimp [s]; omega
  have hbound := multi_unit_recovery_requires_small_power hd hbad (weight_supply hm hj hw)
  exact WindowCompanions.manyDeficient hp.out s (d-1) m j hm
    ((padicValNat_dvd_iff_le (p := p) hm.ne').mpr hpow) le_rfl
    ((Nat.pow_le_pow_right hp.out.pos hpow).trans (by omega))

end Erdos396.DeficitStructure
