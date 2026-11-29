import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.Chebyshev

/-! A finite bipartite graph estimate for the rainbow-line reduction in PR #61884.
Double-counting ordered length-two walks bounds the total number of common neighbors.
The diagonal and the pairs below the threshold can account for only part of that total. -/

namespace CommonNeighborCount

open Finset
open scoped Classical

theorem codegreeMass {α β : Type*} (X : Finset α) (Y : Finset β)
    (R : α → β → Prop) [∀ x y, Decidable (R x y)] :
    (∑ p ∈ X ×ˢ X, ((Y.filter (fun y => R p.1 y ∧ R p.2 y)).card : ℝ)) =
      ∑ y ∈ Y, ((X.filter (fun x => R x y)).card : ℝ) ^ 2 := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := X ×ˢ X) (t := Y) (fun p y => R p.1 y ∧ R p.2 y)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  have hn : (∑ p ∈ X ×ˢ X, (Y.filter (fun y => R p.1 y ∧ R p.2 y)).card) =
      ∑ y ∈ Y, (X.filter (fun x => R x y)).card ^ 2 := h.trans (Finset.sum_congr rfl
    (fun y _ => by
      rw [Finset.filter_product (s := X) (t := X) (fun x => R x y) (fun x => R x y),
        Finset.card_product, pow_two]))
  exact_mod_cast hn

theorem degreeMass {α β : Type*} (X : Finset α) (Y : Finset β)
    (R : α → β → Prop) [∀ x y, Decidable (R x y)] :
    (∑ y ∈ Y, ((X.filter (fun x => R x y)).card : ℝ)) =
      (((X ×ˢ Y).filter fun p => R p.1 p.2).card : ℝ) := by
  have h : (∑ y ∈ Y, (X.filter (fun x => R x y)).card) =
      ((X ×ˢ Y).filter fun p => R p.1 p.2).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_comm
  exact_mod_cast h

theorem edgeDegreeMass {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (E : Finset (α × β)) (hE : E ⊆ X ×ˢ Y) :
    (∑ y ∈ Y, ((X.filter (fun x => (x, y) ∈ E)).card : ℝ)) = (E.card : ℝ) := by
  rw [degreeMass]
  have he : (X ×ˢ Y).filter (fun p => p ∈ E) = E := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨hE hp, hp⟩⟩
  simp only [Prod.mk.eta, he]

/-- Split the sum into distinct pairs above the threshold, pairs below it and the diagonal. -/
theorem codegree_upper {α : Type*} (X : Finset α) (g : α × α → ℝ) (n k : ℝ)
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hX : (X.card : ℝ) ≤ n)
    (hg : ∀ p ∈ X ×ˢ X, g p ≤ n) :
    (∑ p ∈ X ×ˢ X, g p) ≤
      n * (((X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ k * n ≤ g p)).card : ℝ) +
        k * n ^ 3 + n ^ 2 := by
  let P := X ×ˢ X
  let Rich := P.filter (fun p => p.1 ≠ p.2 ∧ k * n ≤ g p)
  let Diag := P.filter (fun p => p.1 = p.2)
  have hDiag : Diag.card ≤ X.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro a ha b hb e
      have ha' : a.1 = a.2 := (mem_filter.mp ha).2
      have hb' : b.1 = b.2 := (mem_filter.mp hb).2
      exact Prod.ext e (ha'.symm.trans (e.trans hb'))
  have hkN : 0 ≤ k * n := mul_nonneg hk hn
  have hs (Y : Finset (α × α)) (f : α × α → Prop) [DecidablePred f] :
      (∑ p ∈ Y, if f p then n else 0) = n * ((Y.filter f).card : ℝ) := by
    rw [← sum_filter]
    simp [mul_comm]
  have hp (p : α × α) (h : p ∈ P) :
      g p ≤ (if p.1 ≠ p.2 ∧ k * n ≤ g p then n else 0) +
        k * n + (if p.1 = p.2 then n else 0) := by
    by_cases hp : p.1 = p.2
    · simp only [hp, ne_eq, not_true_eq_false, false_and, if_false, if_true, zero_add]
      linarith [hg p h]
    · by_cases hgt : k * n ≤ g p
      · simp only [hp, ne_eq, not_false_eq_true, hgt, and_self, if_true, if_false, add_zero]
        linarith [hg p h]
      · simpa [hp, hgt] using (lt_of_not_ge hgt).le
  have hPP : (P.card : ℝ) ≤ n ^ 2 := by
    dsimp [P]
    rw [card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul hX hX (by positivity) hn
  have hDiag' : (Diag.card : ℝ) ≤ n :=
    (by exact_mod_cast hDiag : (Diag.card : ℝ) ≤ X.card).trans hX
  calc
    (∑ p ∈ P, g p) ≤ ∑ p ∈ P, ((if p.1 ≠ p.2 ∧ k * n ≤ g p then n else 0) +
        k * n + (if p.1 = p.2 then n else 0)) := sum_le_sum hp
    _ = n * (Rich.card : ℝ) + (P.card : ℝ)*(k * n) + n * (Diag.card : ℝ) := by
      rw [sum_add_distrib, sum_add_distrib, hs, hs, sum_const, nsmul_eq_mul]
    _ ≤ n * (Rich.card : ℝ) + n ^ 2 * (k * n) + n * n :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hPP hkN) _)
        (mul_le_mul_of_nonneg_left hDiag' hn)
    _ = n * (Rich.card : ℝ) + k * n ^ 3 + n ^ 2 := by ring


/-- A finite-size estimate for how many distinct ordered pairs meet a given threshold. -/
theorem rich_pair_bound {n edges mass rich threshold : ℝ} (hn : 0 < n)
    (hlower : edges ^ 2 ≤ n * mass)
    (hupper : mass ≤ n * rich + threshold * n ^ 2 + n ^ 2) :
    (edges / n) ^ 2 - threshold * n - n ≤ rich := by
  rw [div_pow, sub_sub]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  calc
    edges ^ 2 ≤ n * mass := hlower
    _ ≤ n * (n * rich + threshold * n ^ 2 + n ^ 2) := mul_le_mul_of_nonneg_left hupper hn.le
    _ = (rich + (threshold * n + n)) * n ^ 2 := by ring

/-- At edge density η, take both the density of rich pairs and the minimum codegree
as a fraction of the ambient size to be η²/3. -/
theorem density_from_bounds {η n edges mass rich : ℝ} (hη : 0 < η) (hn : 0 < n)
    (hsize : 1 ≤ (η ^ 2 / 3) * n) (hdense : η * n ^ 2 ≤ edges)
    (hlower : edges ^ 2 ≤ n * mass)
    (hupper : mass ≤ n * rich + (η ^ 2 / 3) * n ^ 3 + n ^ 2) :
    (η ^ 2 / 3) * n ^ 2 ≤ rich := by
  have hquot : η * n ≤ edges / n := (le_div_iff₀ hn).mpr (by nlinarith only [hdense])
  have hsquare : (η * n) ^ 2 ≤ (edges / n) ^ 2 := by gcongr
  have hsmall := mul_le_mul_of_nonneg_right hsize hn.le
  have hr := rich_pair_bound (rich := rich) (threshold := η ^ 2 / 3 * n) hn hlower (by nlinarith only [hupper])
  nlinarith only [hr, hsquare, hsmall]

/-- The bound holds over any two finite vertex sets. -/
theorem dense_common_neighbors {α β : Type*} (X : Finset α) (Y : Finset β)
    (E : Finset (α × β)) (η : ℝ) (n : ℕ) (hη : 0 < η) (hn : 0 < (n : ℝ))
    (hsize : 1 ≤ (η ^ 2 / 3) * n) (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hE : E ⊆ X ×ˢ Y) (hdense : η * (n : ℝ) ^ 2 ≤ E.card) :
    (η ^ 2 / 3) * (n : ℝ) ^ 2 ≤ (((X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧
      (η ^ 2 / 3) * n ≤ ((Y.filter (fun y => (p.1, y) ∈ E ∧ (p.2, y) ∈ E)).card : ℝ))).card : ℝ) := by
  classical
  let degree (y : β) : ℝ := (X.filter (fun x => (x, y) ∈ E)).card
  let common (p : α × α) : ℝ := (Y.filter (fun y => (p.1, y) ∈ E ∧ (p.2, y) ∈ E)).card
  have hmass : (∑ p ∈ X ×ˢ X, common p) = ∑ y ∈ Y, (degree y) ^ 2 :=
    codegreeMass X Y (fun x y => (x, y) ∈ E)
  have hlower : (E.card : ℝ) ^ 2 ≤ n * ∑ p ∈ X ×ˢ X, common p := by
    rw [hmass, ← edgeDegreeMass X Y E hE]
    calc
      (∑ y ∈ Y, degree y) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, (degree y) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * ∑ y ∈ Y, (degree y) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hY)
          (Finset.sum_nonneg fun y _ => sq_nonneg (degree y))
  apply density_from_bounds hη hn hsize hdense hlower
  apply codegree_upper X common (n : ℝ) (η ^ 2 / 3) hn.le (by positivity) (by exact_mod_cast hX)
  intro p _
  dsimp only [common]
  exact_mod_cast (Finset.card_filter_le Y (fun y => (p.1, y) ∈ E ∧ (p.2, y) ∈ E)).trans hY

end CommonNeighborCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  classical
  intro η hη
  let κ := η ^ 2 / 3
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / κ)
  refine ⟨κ, hκ, N, ?_⟩
  intro n X Y E hn hX hY hE hdense
  have hlarge : 1 / κ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hsize : 1 ≤ κ * n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hκ).mp hlarge).le
  have hn' : 0 < (n : ℝ) := (div_pos one_pos hκ).trans hlarge
  have h := CommonNeighborCount.dense_common_neighbors X Y E η n hη hn' hsize hX hY hE hdense
  -- The concrete plane and the general vertex type decide membership differently.
  -- Compare both filters by the points they contain.
  dsimp only [κ]
  convert h using 2
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply Iff.of_eq
  apply congrArg (fun k : ℕ => η ^ 2 / 3 * (n : ℝ) ≤ (k : ℝ))
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter]
