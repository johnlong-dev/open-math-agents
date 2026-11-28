import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Erdos396Window

-- The binomial recurrence was previously established in @CataP97's PrimePowerBlocks.
-- We give a short factorial-valuation proof to combine it with the window recurrence.

private theorem factorial_compress {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n.factorial = padicValNat p (n / p).factorial + n / p := by
  rw [← padicValNat_factorial_mul (n / p), padicValNat_mul_div_factorial]

private theorem binom_mul {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p (n.centralBinom) + 2 * padicValNat p n.factorial =
      padicValNat p (n + n).factorial := by
  have h :
      n.centralBinom * n.factorial * n.factorial = (n + n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa using Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← h, padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero n), padicValNat.mul (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero n)]
  omega

/-- The lowest base-p digit contributes one carry if it is at least half the base.
The carry then extends through exactly the trailing middle digits in the quotient. -/
theorem binom_compress {p : ℕ} (hp : p.Prime) (n : ℕ) :
    let q := n / p
    let carry := (2 * (n % p)) / p
    padicValNat p n.centralBinom =
      padicValNat p q.centralBinom + carry * (1 + padicValNat p (2 * q + 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  dsimp only
  let q := n / p
  let r := n % p
  let carry := (2 * r) / p
  change padicValNat p n.centralBinom =
    padicValNat p q.centralBinom + carry * (1 + padicValNat p (2 * q + 1))
  have hr : r < p := Nat.mod_lt n hp.pos
  have hsplit : n + n = (q + q) * p + 2 * r := by
    have hn : r + p * q = n := Nat.mod_add_div n p
    rw [Nat.add_mul, Nat.mul_comm q p]
    omega
  have hquot : (n + n) / p = q + q + carry := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.add_comm]
  have hcarry : carry < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
  have he : carry = 0 ∨ carry = 1 := by
    cases h : carry with
    | zero => exact Or.inl rfl
    | succ c =>
      right
      rw [h] at hcarry
      exact congrArg Nat.succ (Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hcarry))
  have hn := binom_mul (p := p) n
  have hq := binom_mul (p := p) q
  rw [factorial_compress n, factorial_compress (n + n), hquot] at hn
  change padicValNat p n.centralBinom + 2 * (padicValNat p q.factorial + q) =
    padicValNat p (q + q + carry).factorial + (q + q + carry) at hn
  rcases he with h | h
  · rw [h, Nat.zero_mul, Nat.add_zero]
    rw [h, Nat.add_zero] at hn
    omega
  · rw [h, Nat.one_mul]
    rw [h, Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)] at hn
    rw [two_mul]
    simp only [Nat.succ_eq_add_one] at hn
    omega

private theorem desc_mul {p : ℕ} [Fact p.Prime] {n w : ℕ} (hw : w ≤ n) :
    padicValNat p (n - w).factorial + padicValNat p (n.descFactorial w) =
      padicValNat p n.factorial := by
  rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.2 hw).ne',
    Nat.factorial_mul_descFactorial hw]

/-- Divide every multiple of p in the window by p. The resulting quotient terms
form one shorter consecutive window, and each contributes one additional p. -/
theorem desc_compress {p n w : ℕ} (hp : p.Prime) (hw : w ≤ n) :
    let q := n / p
    let s := q - (n - w) / p
    padicValNat p (n.descFactorial w) = s + padicValNat p (q.descFactorial s) := by
  let _ : Fact p.Prime := ⟨hp⟩
  dsimp only
  let q := n / p
  let b := (n - w) / p
  have hb : b ≤ q := Nat.div_le_div_right (Nat.sub_le n w)
  have hs : q - (q - b) = b := Nat.sub_sub_self hb
  change padicValNat p (n.descFactorial w) = (q - b) + padicValNat p (q.descFactorial (q - b))
  have hn := desc_mul (p := p) hw
  have hq := desc_mul (p := p) (Nat.sub_le q b)
  rw [hs] at hq
  rw [factorial_compress n, factorial_compress (n - w)] at hn
  change padicValNat p b.factorial + b + padicValNat p (n.descFactorial w) =
    padicValNat p q.factorial + q at hn
  omega

/-- Exact single-prime test for a descending window after dropping one base-p digit. -/
theorem prime_window_test {p n w : ℕ} (hp : p.Prime) (hw : w ≤ n) :
    let q := n / p
    let s := q - (n - w) / p
    let carry := (2 * (n % p)) / p
    padicValNat p (n.descFactorial w) ≤ padicValNat p n.centralBinom ↔
      s + padicValNat p (q.descFactorial s) ≤
        padicValNat p q.centralBinom + carry * (1 + padicValNat p (2 * q + 1)) := by
  dsimp only
  rw [desc_compress hp hw, binom_compress hp n]

end Erdos396Window
