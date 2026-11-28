import Mathlib

open Finset

namespace Erdos396LocalCompensation

/-- The number of carries among the first `b - 1` positions in base `p`. -/
def carries (p n b : ℕ) : ℕ :=
  ((Ico 1 b).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card

theorem valuation_eq_carries {p n b : ℕ} [Fact p.Prime]
    (hlog : Nat.log p (n + n) < b) :
    padicValNat p n.centralBinom = carries p n b := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact padicValNat_choose' hlog

/-- A residue halfway up the first `L` places forces a carry in each place. -/
theorem power_dvd_centralBinom_of_double_mod_one {p n L : ℕ} [hp : Fact p.Prime]
    (h : (n + n) % p ^ L = 1) : p ^ L ∣ n.centralBinom := by
  let b := max (L + 1) (Nat.log p (n + n) + 1)
  have hlog : Nat.log p (n + n) < b :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  apply (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero n)).2
  rw [valuation_eq_carries hlog]
  have hsub : Ico 1 (L + 1) ⊆ (Ico 1 b).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro i hi
    obtain ⟨hi1, hiL⟩ := mem_Ico.mp hi
    have hiLe : i ≤ L := Nat.lt_succ_iff.mp hiL
    have hpbig : 1 < p ^ i := by
      have hp1 : 1 < p := hp.out.one_lt
      calc
        1 < p ^ 1 := by simpa using hp1
        _ ≤ p ^ i := Nat.pow_le_pow_right hp.out.pos hi1
    have hrem : (n + n) % p ^ i = 1 := by
      rw [← Nat.mod_mod_of_dvd (n + n) (Nat.pow_dvd_pow p hiLe), h,
        Nat.mod_eq_of_lt hpbig]
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hi1, hiL.trans_le (le_max_left _ _)⟩, ?_⟩
    by_contra! hsmall
    rw [Nat.add_mod, Nat.mod_eq_of_lt hsmall] at hrem
    omega
  have hcount := card_le_card hsub
  simpa [carries] using hcount

private theorem mul_add_mod_mul {a d t j : ℕ} (hd : 0 < d) (hj : j < a) :
    (a * t + j) % (a * d) = a * (t % d) + j := by
  have hsmall : a * (t % d) + j < a * d := by
    have hsucc : t % d + 1 ≤ d := Nat.mod_lt _ hd
    have hmul := Nat.mul_le_mul_left a hsucc
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  calc
    (a * t + j) % (a * d) = ((a * d) * (t / d) + (a * (t % d) + j)) % (a * d) := by
      congr 1
      calc
        a * t + j = a * (t % d + d * (t / d)) + j := by rw [Nat.mod_add_div]
        _ = _ := by ring
    _ = a * (t % d) + j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsmall]

private theorem carry_iff_of_large_divisor {a d t j : ℕ} (hd : 0 < d) (hj : j + j < a) :
    a * d ≤ (a * t + j) % (a * d) + (a * t + j) % (a * d) ↔
      a * d ≤ (a * t) % (a * d) + (a * t) % (a * d) := by
  rw [mul_add_mod_mul hd (by omega : j < a), Nat.mul_mod_mul_left]
  constructor
  · intro h
    by_contra! hnot
    have hlt : t % d + t % d < d := by
      by_contra! hle
      have hmul := Nat.mul_le_mul_left a hle
      rw [Nat.mul_add] at hmul
      omega
    have hsucc := Nat.mul_le_mul_left a (show t % d + t % d + 1 ≤ d from hlt)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hsucc
    omega
  · omega

/-- Adding `j` to a multiple of `p^a`, with `2j < p^a`, only adds the carries of `j`. -/
theorem valuation_add_of_twice_lt_power {p m j a : ℕ} [hp : Fact p.Prime]
    (hm : p ^ a ∣ m) (hj : j + j < p ^ a) :
    padicValNat p (m+j).centralBinom =
      padicValNat p m.centralBinom + padicValNat p j.centralBinom := by
  let b := max (Nat.log p ((m+j)+(m+j)) + 1)
    (max (Nat.log p (m+m) + 1) (Nat.log p (j+j) + 1))
  have hlm : Nat.log p (m+m) < b :=
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hlj : Nat.log p (j+j) < b :=
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hlmj : Nat.log p ((m+j)+(m+j)) < b :=
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  rw [valuation_eq_carries hlm, valuation_eq_carries hlj, valuation_eq_carries hlmj]
  let F (n : ℕ) := (Ico 1 b).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)
  change (F (m+j)).card = (F m).card + (F j).card
  have hlow {i : ℕ} (hi : i ≤ a) : m % p ^ i = 0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p hi).trans hm)
  have hhigh {i : ℕ} (hi : a < i) : ¬ p ^ i ≤ j % p ^ i + j % p ^ i := by
    have hpower := Nat.pow_le_pow_right hp.out.pos hi.le
    have hjlt : j < p ^ i := by omega
    rw [Nat.mod_eq_of_lt hjlt]
    omega
  have hhigh_shift {i : ℕ} (hi : a < i) :
      p ^ i ≤ (m+j) % p ^ i + (m+j) % p ^ i ↔ p ^ i ≤ m % p ^ i + m % p ^ i := by
    obtain ⟨t, rfl⟩ := hm
    have hpower : p ^ i = p ^ a * p ^ (i-a) := by
      rw [← pow_add, Nat.add_sub_of_le hi.le]
    rw [hpower]
    exact carry_iff_of_large_divisor (pow_pos hp.out.pos _) hj
  have hdj : Disjoint (F m) (F j) := by
    rw [disjoint_left]
    intro i him hij
    by_cases hi : i ≤ a
    · have hu := (mem_filter.mp him).2
      rw [hlow hi] at hu
      have hpos : 0 < p ^ i := pow_pos hp.out.pos _
      omega
    · exact hhigh (Nat.lt_of_not_ge hi) (mem_filter.mp hij).2
  have hunion : F (m+j) = F m ∪ F j := by
    ext i
    simp only [F, mem_union, mem_filter]
    by_cases hi : i ≤ a
    · rw [show (m+j) % p ^ i = j % p ^ i by
          rw [Nat.add_mod, hlow hi, Nat.zero_add, Nat.mod_mod]]
      rw [hlow hi]
      have hpos : 0 < p ^ i := pow_pos hp.out.pos _
      simp [Nat.not_le_of_gt hpos]
    · have hi' := Nat.lt_of_not_ge hi
      rw [hhigh_shift hi']
      simp [hhigh hi']
  rw [hunion, card_union_of_disjoint hdj]

/-- A recovered deficit of size `d` at offset `j` requires `p^d ≤ 2j`. -/
theorem recovered_deficit_power_le_twice_offset {p m j d : ℕ} [hp : Fact p.Prime]
    (hd : 0 < d) (hfail : padicValNat p m.centralBinom + d ≤ padicValNat p m)
    (hcomp : padicValNat p m ≤ padicValNat p (m+j).centralBinom) : p ^ d ≤ j+j := by
  let a := padicValNat p m
  by_cases hlarge : p ^ a ≤ j+j
  · have hda : d ≤ a := by dsimp [a]; omega
    exact (Nat.pow_le_pow_right hp.out.pos hda).trans hlarge
  · have hshift := valuation_add_of_twice_lt_power (pow_padicValNat_dvd (p := p) (n := m))
      (Nat.lt_of_not_ge hlarge)
    have hdj : d ≤ padicValNat p j.centralBinom := by omega
    have hlog := valuation_eq_carries (p := p) (n := j) (Nat.lt_succ_self (Nat.log p (j+j)))
    have hcount : carries p j (Nat.log p (j+j) + 1) ≤ Nat.log p (j+j) := by
      simpa [carries] using card_filter_le (s := Ico 1 (Nat.log p (j+j) + 1))
        (p := fun i => p ^ i ≤ j % p ^ i + j % p ^ i)
    have hdlog : d ≤ Nat.log p (j+j) := by
      rw [hlog] at hdj
      exact hdj.trans hcount
    have hj : j+j ≠ 0 := by
      intro hz
      rw [hz, Nat.log_zero_right] at hdlog
      omega
    have hple : p ^ Nat.log p (j+j) ≤ j+j := (Nat.pow_log_le_self p hj)
    exact (Nat.pow_le_pow_right hp.out.pos hdlog).trans hple

private theorem two_mul_succ_le_two_pow_succ (q : ℕ) : 2 * (q + 1) ≤ 2 ^ (q + 1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ]
    omega

/-- The supply from doubling a small offset exceeds its factorial demand by at most one. -/
theorem valuation_centralBinom_le_factorial_add_one {p j : ℕ} [hp : Fact p.Prime] :
    padicValNat p j.centralBinom ≤ padicValNat p j.factorial + 1 := by
  let q := j / p
  have hlog : Nat.log p (j+j) < q + 2 := by
    by_cases hz : j+j = 0
    · simp [hz]
    apply (Nat.log_lt_iff_lt_pow hp.out.one_lt hz).2
    have hquot : j < p * (q + 1) := by
      have hrem := Nat.mod_lt j hp.out.pos
      have hsplit := Nat.mod_add_div j p
      rw [Nat.mul_add, Nat.mul_one]
      dsimp [q]
      omega
    have hpow : 2 * (q + 1) ≤ p ^ (q + 1) :=
      (two_mul_succ_le_two_pow_succ q).trans (Nat.pow_le_pow_left hp.out.two_le _)
    calc
      j+j < p * (q + 1) + p * (q + 1) := Nat.add_lt_add hquot hquot
      _ = p * (2 * (q + 1)) := by ring
      _ ≤ p * p ^ (q + 1) := Nat.mul_le_mul_left p hpow
      _ = p ^ (q + 2) := (pow_succ' p (q + 1)).symm
  have hcarr := valuation_eq_carries hlog
  have hcount : carries p j (q + 2) ≤ q + 1 := by
    simpa [carries] using card_filter_le (s := Ico 1 (q + 2))
      (p := fun i => p ^ i ≤ j % p ^ i + j % p ^ i)
  have hfact : q ≤ padicValNat p j.factorial := by
    rw [← padicValNat_mul_div_factorial (p := p) j, padicValNat_factorial_mul]
    dsimp [q]
    omega
  omega

/-- Recovering two or more deficits needs a carry above the trailing prime-power block. -/
theorem multi_unit_recovery_requires_small_power {p m j d : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) (hfail : padicValNat p m.centralBinom + d ≤ padicValNat p m)
    (hcomp : padicValNat p m + padicValNat p j.factorial ≤
      padicValNat p (m+j).centralBinom) : p ^ padicValNat p m ≤ j+j := by
  by_contra! hlarge
  have hshift := valuation_add_of_twice_lt_power (pow_padicValNat_dvd (p := p) (n := m)) hlarge
  have hbound := valuation_centralBinom_le_factorial_add_one (p := p) (j := j)
  omega

/-- A pure power of an odd prime has no carries in that base. -/
theorem valuation_centralBinom_odd_prime_power {p h : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) : padicValNat p (p ^ h).centralBinom = 0 := by
  have hlog := Nat.lt_succ_self (Nat.log p (p^h + p^h))
  rw [valuation_eq_carries hlog]
  have hf : (Ico 1 ((Nat.log p (p^h+p^h)).succ)).filter
      (fun i => p ^ i ≤ p ^ h % p ^ i + p ^ h % p ^ i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro i hi
    have hc := (mem_filter.mp hi).2
    by_cases hih : i ≤ h
    · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p hih)] at hc
      have hpos : 0 < p ^ i := pow_pos hp.out.pos i
      omega
    · have hstep : h+1 ≤ i := by omega
      have hmul := Nat.mul_le_mul_left (p^h) hp3
      have hpos : 0 < p ^ h := pow_pos hp.out.pos h
      have hpow := Nat.pow_le_pow_right hp.out.pos hstep
      rw [pow_succ] at hpow
      have hgt : p^h+p^h < p^i := by omega
      rw [Nat.mod_eq_of_lt (show p^h < p^i by omega)] at hc
      omega
  simp [carries, hf]

private theorem two_centralBinom_val_add_factorial_val (n : ℕ) :
    padicValNat 2 n.centralBinom + padicValNat 2 n.factorial = n := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hprod : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.add_choose_mul_factorial_mul_factorial]
  have h := congrArg (padicValNat 2) hprod
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n),
      padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
      padicValNat_factorial_mul] at h
  omega

/-- The binary central-binomial valuation is subadditive. -/
theorem valuation_two_centralBinom_add_le (m j : ℕ) :
    padicValNat 2 (m+j).centralBinom ≤
      padicValNat 2 m.centralBinom + padicValNat 2 j.centralBinom := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow := (pow_padicValNat_dvd (p := 2) (n := m.factorial * j.factorial)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add m j)
  have hval := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (m+j))).1 hpow
  rw [padicValNat.mul (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero j)] at hval
  have hm := two_centralBinom_val_add_factorial_val m
  have hj := two_centralBinom_val_add_factorial_val j
  have hmj := two_centralBinom_val_add_factorial_val (m+j)
  omega

def endpoint : ℕ := 19377914

def barrierData : Finset (ℕ × ℕ × ℕ) :=
  {(2, 16, 16), (3, 9, 9), (5, 4, 7), (7, 3, 5), (11, 3, 5), (13, 1, 1),
   (17, 1, 3), (19, 1, 2), (23, 1, 1), (29, 0, 4), (31, 1, 2)}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem verifyBarrierData : ∀ x ∈ barrierData,
    x.1.Prime ∧ Nat.log x.1 (endpoint + endpoint) < 27 ∧
      padicValNat x.1 (endpoint.descFactorial 18) = x.2.1 ∧
      carries x.1 endpoint 27 = x.2.2 ∧ x.2.1 ≤ x.2.2 := by
  decide +kernel

private theorem barrierDataComplete : ∀ p ∈ range 35,
    p.Prime → ∃ x ∈ barrierData, x.1 = p := by
  decide +kernel

/-- Exact demand and supply at every recorded barrier prime. -/
theorem barrierValuations {x : ℕ × ℕ × ℕ} (hx : x ∈ barrierData) :
    padicValNat x.1 (endpoint.descFactorial 18) = x.2.1 ∧
      padicValNat x.1 endpoint.centralBinom = x.2.2 := by
  obtain ⟨hp, hlog, hd, hs, _⟩ := verifyBarrierData x hx
  let : Fact x.1.Prime := ⟨hp⟩
  exact ⟨hd, (valuation_eq_carries hlog).trans hs⟩

/-- The endpoint passes every prime test below 35. -/
theorem passesAllBarrierPrimes {p : ℕ} (hp : p.Prime) (h : p ≤ 34) :
    p ^ padicValNat p (endpoint.descFactorial 18) ∣ endpoint.centralBinom := by
  obtain ⟨x, hx, rfl⟩ := barrierDataComplete p (mem_range.mpr (by omega)) hp
  let : Fact x.1.Prime := ⟨hp⟩
  obtain ⟨hd, hs⟩ := barrierValuations hx
  apply (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero endpoint)).2
  rw [hd, hs]
  exact (verifyBarrierData x hx).2.2.2.2

def deficitData : Finset (ℕ × ℕ) := {(2, 1), (5, 2), (11, 1), (14, 3)}

set_option maxRecDepth 4000 in
private theorem verifyDeficitData : ∀ x ∈ deficitData,
    Nat.log 3 ((endpoint - x.1) + (endpoint - x.1)) < 27 ∧
      padicValNat 3 (endpoint - x.1) = x.2 ∧ carries 3 (endpoint - x.1) 27 = 0 := by
  decide +kernel

/-- Four offsets have zero standalone supply at 3 and positive valuation demand. -/
theorem standaloneDeficits {x : ℕ × ℕ} (hx : x ∈ deficitData) :
    padicValNat 3 (endpoint - x.1) = x.2 ∧
      padicValNat 3 (endpoint - x.1).centralBinom = 0 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hlog, hd, hs⟩ := verifyDeficitData x hx
  exact ⟨hd, (valuation_eq_carries hlog).trans hs⟩

theorem failsAt127 : 127 ∣ endpoint.descFactorial 18 ∧ ¬ 127 ∣ endpoint.centralBinom := by
  let : Fact (Nat.Prime 127) := ⟨by decide⟩
  refine ⟨by decide, ?_⟩
  have hno : padicValNat 127 endpoint.centralBinom = 0 :=
    (valuation_eq_carries (b := 27) (by decide +kernel)).trans (by decide +kernel)
  intro h
  have h1 : 127 ^ 1 ∣ endpoint.centralBinom := by simpa using h
  have hle := (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero endpoint)).mp h1
  omega

theorem endpointFails : ¬ endpoint.descFactorial 18 ∣ endpoint.centralBinom :=
  fun h => failsAt127.2 (failsAt127.1.trans h)

end Erdos396LocalCompensation
