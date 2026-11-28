import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring

namespace WindowResearch

private theorem factorialLimb {p : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p) :
    (p*q+r).factorial.factorization p = q.factorial.factorization p + q := by
  induction r with
  | zero => simpa using (Nat.factorization_factorial_mul (n := q) hp)
  | succ r ih =>
    have hs : ¬ p ∣ p*q+r+1 := by
      rw [Nat.add_assoc]
      intro hd
      have h := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p q)).mpr hd
      exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr) h
    rw [← Nat.add_assoc, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hs]
    simpa using ih (by omega)

private theorem centralFactorials (p n : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
      (2*n).factorial.factorization p := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h, Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_pos _).ne' (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.centralBinom_pos _).ne' (Nat.factorial_ne_zero _)]
  rfl

theorem centralLimbLow {p : ℕ} (hp : p.Prime) (q r : ℕ) (h : 2*r < p) :
    (p*q+r).centralBinom.factorization p = q.centralBinom.factorization p := by
  have a := centralFactorials p (p*q+r)
  have b := centralFactorials p q
  rw [show 2*(p*q+r) = p*(2*q)+2*r by ring, factorialLimb hp _ _ h,
    factorialLimb hp q r (by omega)] at a
  omega

theorem centralLimbHigh {p : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p) (h : p ≤ 2*r) :
    (p*q+r).centralBinom.factorization p =
      q.centralBinom.factorization p + (2*q+1).factorization p + 1 := by
  have a := centralFactorials p (p*q+r)
  have b := centralFactorials p q
  have e : 2*(p*q+r) = p*(2*q+1)+(2*r-p) := by
    rw [Nat.mul_add p (2*q) 1, Nat.mul_one, Nat.add_assoc, Nat.add_sub_of_le h]
    ring
  rw [e, factorialLimb hp (2*q+1) (2*r-p) (by omega), factorialLimb hp q r hr,
    Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at a
  omega

theorem centralStrip {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    (p^a*m).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction a with
  | zero => simp
  | succ a ih =>
    simpa [pow_succ', Nat.mul_assoc, ih] using
      (centralLimbLow hp (p^a*m) 0 (by simpa using hp.pos))


open Finset

/-- The product of the weights 2 for a low digit and 1 for a high digit,
among the lowest k base-p digits. -/
def digitWeight (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => (if 2*(n%p)<p then 2 else 1) * digitWeight p k (n/p)

theorem digitWeight_periodic (p k n : ℕ) :
    digitWeight p k (n % p^k) = digitWeight p k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [digitWeight, digitWeight, pow_succ', Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),
      Nat.mod_mul_right_div_self, ih]

theorem digitWeight_carry {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    2^k ≤ 2^(n.centralBinom.factorization p) * digitWeight p k n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, digitWeight, Nat.mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  | succ k ih =>
    let q := n/p
    let r := n%p
    have hr : r < p := Nat.mod_lt _ hp.pos
    have he : p*q+r=n := Nat.div_add_mod _ _
    have hi := ih q
    change 2^(k+1) ≤ 2^(n.centralBinom.factorization p) *
      ((if 2*r < p then 2 else 1) * digitWeight p k q)
    by_cases hl : 2*r<p
    · rw [if_pos hl, ← he, centralLimbLow hp q r hl, pow_succ]
      simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_right 2 hi
    · have hc : q.centralBinom.factorization p+1 ≤ n.centralBinom.factorization p := by
        rw [← he, centralLimbHigh hp q r hr (by omega)]
        omega
      rw [if_neg hl, Nat.one_mul, pow_succ]
      calc
        2^k*2 ≤ (2^q.centralBinom.factorization p * digitWeight p k q)*2 :=
          Nat.mul_le_mul_right _ hi
        _ = 2^(q.centralBinom.factorization p+1) * digitWeight p k q := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)

private theorem sumRangeBlocks (a b : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ range (b*a), f t) = ∑ q ∈ range a, ∑ r ∈ range b, f (b*q+r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

private theorem singleDigitSum (p : ℕ) :
    (∑ r ∈ range p, (if 2*r<p then 2 else 1 : ℕ)) = p+(p+1)/2 := by
  have h : (range p).filter (fun r => 2*r<p) = range ((p+1)/2) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ r ∈ range p, (1+(if 2*r<p then 1 else 0) : ℕ) := by
      apply sum_congr rfl
      intro r _
      split <;> rfl
    _ = _ := by simp [sum_add_distrib, sum_boole, h]

theorem totalDigitWeight {p : ℕ} (hp : 0<p) (k : ℕ) :
    (∑ n ∈ range (p^k), digitWeight p k n) = (p+(p+1)/2)^k := by
  induction k with
  | zero => simp [digitWeight]
  | succ k ih =>
    rw [pow_succ' p, sumRangeBlocks, pow_succ']
    calc
      _ = ∑ q ∈ range (p^k), (p+(p+1)/2) * digitWeight p k q := by
        apply sum_congr rfl
        intro q _
        rw [← singleDigitSum p, sum_mul]
        apply sum_congr rfl
        intro r hr
        rw [digitWeight, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hr),
          Nat.mul_add_div hp, Nat.div_eq_of_lt (mem_range.mp hr), Nat.add_zero]
      _ = _ := by rw [← mul_sum, ih]

/-- A finite set of residues covers every natural number having fewer than d
carries. Its size has an exponential bound in the number k of digits. -/
theorem sparseCarryCover {p : ℕ} (hp : p.Prime) (k d : ℕ) :
    ∃ S ⊆ range (p^k),
      (∀ n : ℕ, n.centralBinom.factorization p < d → n % p^k ∈ S) ∧
      S.card * 2^k ≤ 2^(d-1) * (p+(p+1)/2)^k := by
  let S := (range (p^k)).filter (fun r => 2^k ≤ 2^(d-1)*digitWeight p k r)
  have hs : S ⊆ range (p^k) := filter_subset _ _
  refine ⟨S, hs, ?_, ?_⟩
  · intro n hn
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
    rw [digitWeight_periodic]
    exact (digitWeight_carry hp _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · calc
      S.card * 2^k = ∑ _r ∈ S, 2^k := by simp
      _ ≤ ∑ r ∈ S, 2^(d-1)*digitWeight p k r := by
        exact sum_le_sum fun r hr => (mem_filter.mp hr).2
      _ ≤ ∑ r ∈ range (p^k), 2^(d-1)*digitWeight p k r := sum_le_sum_of_subset hs
      _ = _ := by rw [← mul_sum, totalDigitWeight hp.pos]


theorem centralStripOffset {p : ℕ} (hp : p.Prime) (a m i : ℕ) (hi : 2*i<p) :
    (p^(a+1)*m+i).centralBinom.factorization p = m.centralBinom.factorization p := by
  rw [pow_succ', Nat.mul_assoc, centralLimbLow hp _ _ hi, centralStrip hp]

/-- A finite-sample estimate for a root class F(b+pu)=i+p^(a+1) H(u).
The bound B is the maximum multiplicity with which a residue of the
normalized map H occurs in the sample U. -/
theorem scaledCarryFiberBound {p : ℕ} (hp : p.Prime) (a i k d B : ℕ)
    (hi : 2*i<p) (U : Finset ℕ) (H : ℕ → ℕ)
    (hB : ∀ y < p^k, (U.filter fun u => H u % p^k = y).card ≤ B) :
    (U.filter fun u => (p^(a+1)*H u+i).centralBinom.factorization p < d).card * 2^k ≤
      B * (2^(d-1) * (p+(p+1)/2)^k) := by
  obtain ⟨S, hs, hcover, hsize⟩ := sparseCarryCover hp k d
  have hsub : (U.filter fun u => (p^(a+1)*H u+i).centralBinom.factorization p < d) ⊆
      U.filter (fun u => H u % p^k ∈ S) := by
    intro u hu
    obtain ⟨hu, hc⟩ := mem_filter.mp hu
    rw [centralStripOffset hp _ _ _ hi] at hc
    exact mem_filter.mpr ⟨hu, hcover _ hc⟩
  have hcard : (U.filter fun u => H u % p^k ∈ S).card ≤ B*S.card := by
    rw [← sum_card_fiberwise_eq_card_filter U S (fun u => H u % p^k)]
    calc
      _ ≤ ∑ _y ∈ S, B := sum_le_sum fun y hy => hB y (mem_range.mp (hs hy))
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ (B*S.card)*2^k := Nat.mul_le_mul_right _ ((card_le_card hsub).trans hcard)
    _ = B*(S.card*2^k) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hsize


end WindowResearch
