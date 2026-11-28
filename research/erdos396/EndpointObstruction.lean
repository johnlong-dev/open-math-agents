import CarryCover

namespace Erdos396.EndpointObstruction

/-- If the central binomial coefficient at a multiple of `p^a` contains that
prime power, its cofactor in the endpoint must reach half the prime power. -/
theorem prime_power_le_twice_cofactor {p a m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : p ^ a ∣ (p ^ a * m).centralBinom) : p ^ a ≤ 2 * m := by
  have he := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).1 h
  rw [WindowResearch.centralStrip hp a m] at he
  have bound : p ^ m.centralBinom.factorization p ≤ 2 * m := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  exact (Nat.pow_le_pow_right hp.pos he).trans bound

/-- An offset below half the prime cannot add a carry. Any prime power
dividing that term must still be at most twice its cofactor. -/
theorem prime_power_at_offset_le_twice_cofactor {p a m i : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hi : 2 * i < p) (h : p ^ a ∣ (p ^ a * m + i).centralBinom) :
    p ^ a ≤ 2 * m := by
  cases a with
  | zero => simp only [pow_zero]; omega
  | succ b =>
    have he := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).1 h
    rw [pow_succ' p b, Nat.mul_assoc, WindowResearch.centralLimbLow hp _ i hi,
      WindowResearch.centralStrip hp b m] at he
    apply prime_power_le_twice_cofactor hp hm
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).2
    rwa [WindowResearch.centralStrip hp]

/-- A necessary condition on each prime power of the parameter of a monomial
endpoint that divides its own central binomial coefficient. -/
theorem monomial_endpoint_bound {p a C u D : ℕ} (hp : p.Prime) (hC : 0 < C)
    (hu : 0 < u)
    (h : C * (p ^ a * u) ^ D ∣ (C * (p ^ a * u) ^ D).centralBinom) :
    p ^ (a * D) ≤ 2 * (C * u ^ D) := by
  have hrewrite : C * (p ^ a * u) ^ D = p ^ (a * D) * (C * u ^ D) := by
    rw [mul_pow, ← pow_mul]
    ac_rfl
  rw [hrewrite] at h
  exact prime_power_le_twice_cofactor hp (Nat.mul_pos hC (pow_pos hu D))
    ((Nat.dvd_mul_right _ _).trans h)

end Erdos396.EndpointObstruction
