import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds

/-! Any positive fixed number of vertices with many common neighbors, by counting subsets of neighborhoods. -/

namespace OMA.CommonNeighbors

open Finset
open scoped Classical

private theorem subsets_lower (k d : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hd : u + (k : ℝ) ≤ (d : ℝ)) :
    u ^ k / (k.factorial : ℝ) ≤ (d.choose k : ℝ) := by
  have hk : k ≤ d + 1 := by
    exact_mod_cast (show (k : ℝ) ≤ (d : ℝ) + 1 by linarith)
  have hsub : u ≤ ((d + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    u ^ k / (k.factorial : ℝ) ≤
        (((d + 1 - k : ℕ) : ℝ) ^ k) / (k.factorial : ℝ) := by gcongr
    _ ≤ (d.choose k : ℝ) := Nat.pow_le_choose (α := ℝ) k d

/-- A dense bipartite relation with at most `n²` right vertices has
`k` distinct left vertices with at least `η n²` common neighbors. -/
theorem many_common_neighbors (k : ℕ) (hk : 0 < k) (τ : ℝ) (hτ : 0 < τ) :
    let η := (τ / 2) * (τ / 4) ^ k
    let N := ⌈4 * (k : ℝ) / τ⌉₊ + 1
    0 < η ∧ ∀ (A E : Type) [Fintype A] [Fintype E] (G : Finset (A × E)),
      N ≤ Fintype.card A → Fintype.card E ≤ (Fintype.card A) ^ 2 →
      τ * (Fintype.card A : ℝ) ^ 3 ≤ G.card →
      ∃ S : Finset A, S.card = k ∧ ∃ F : Finset E,
        η * (Fintype.card A : ℝ) ^ 2 ≤ F.card ∧ ∀ a ∈ S, ∀ e ∈ F, (a, e) ∈ G := by
  classical
  intro η N
  have hη : 0 < η := by dsimp [η]; positivity
  have hN : 4 * (k : ℝ) / τ < (N : ℝ) := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  refine ⟨hη, ?_⟩
  intro A E _ _ G hNA hE hg
  let n : ℝ := Fintype.card A
  let U : Finset E := univ
  let V : Finset A := univ
  have hEn : (U.card : ℝ) ≤ n ^ 2 := by
    dsimp [U, n]
    exact_mod_cast hE
  have hLn : 4 * (k : ℝ) / τ < n := hN.trans_le (by dsimp [n]; exact_mod_cast hNA)
  have hn : 0 < n := (by positivity : 0 < 4 * (k : ℝ) / τ).trans hLn
  have ht : 4 * (k : ℝ) < τ * n := by
    simpa only [mul_comm] using (div_lt_iff₀ hτ).mp hLn
  let B (e : E) : Finset A := V.filter (fun a => (a,e) ∈ G)
  let Heavy := U.filter (fun e => τ*n/2 ≤ (B e).card)
  have hdeg (e : E) : ((B e).card : ℝ) ≤ n := by
    dsimp [B, V, n]
    exact_mod_cast (Finset.card_le_univ ((univ : Finset A).filter (fun a => (a,e) ∈ G)))
  have hsum_nat : (∑ e ∈ U, (B e).card) = G.card := by
    have he : (V ×ˢ U).filter (fun p => p ∈ G) = G := by ext p; simp [U, V]
    rw [← he]
    dsimp [B]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_comm
  have hsum : (∑ e ∈ U, ((B e).card : ℝ)) = G.card := by exact_mod_cast hsum_nat
  have heavylower : τ/2 * n^2 ≤ (Heavy.card : ℝ) := by
    have pointwise (e : E) (he : e ∈ U) :
        ((B e).card : ℝ) ≤ (if τ*n/2 ≤ (B e).card then n else 0) + τ*n/2 := by
      split_ifs with h
      · exact (hdeg e).trans (le_add_of_nonneg_right (by positivity))
      · simpa using (lt_of_not_ge h).le
    have sumbound : (G.card : ℝ) ≤ (Heavy.card : ℝ) * n + (U.card : ℝ) * (τ*n/2) := by
      rw [← hsum]
      calc
        _ ≤ ∑ e ∈ U, ((if τ*n/2 ≤ (B e).card then n else 0) + τ*n/2) :=
          sum_le_sum pointwise
        _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcap := mul_le_mul_of_nonneg_right hEn (show 0 ≤ τ*n/2 by positivity)
    apply (le_of_mul_le_mul_right _ hn)
    change τ / 2 * n ^ 2 * n ≤ _
    nlinarith only [show τ*n^3 ≤ (G.card : ℝ) from hg, sumbound, hcap]
  let P := V.powersetCard k
  let R (S : Finset A) (e : E) : Prop := S ⊆ B e
  let F (S : Finset A) := U.filter (R S)
  have hcount : (∑ S ∈ P, ((F S).card : ℝ)) =
      ∑ e ∈ U, ((B e).card.choose k : ℝ) := by
    have hh := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := U) R
    have bind (e : E) : P.bipartiteBelow R e = (B e).powersetCard k := by
      ext S
      simp only [Finset.mem_bipartiteBelow, P, R, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
        ⟨⟨h.1.trans (Finset.filter_subset _ _), h.2⟩, h.1⟩⟩
    simp only [bind, Finset.card_powersetCard] at hh
    change (∑ S ∈ P, (↑((U.filter (R S)).card) : ℝ)) = _
    exact_mod_cast hh
  let u := τ*n/4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have sumlower : η*n^(k+2) / (k.factorial : ℝ) ≤ ∑ S ∈ P, ((F S).card : ℝ) := by
    rw [hcount]
    calc
      η*n^(k+2) / (k.factorial : ℝ) =
          (τ/2*n^2) * (u^k/(k.factorial : ℝ)) := by
        dsimp [η, u]
        simp only [pow_add, div_pow, mul_pow]
        ring
      _ ≤ (Heavy.card : ℝ) * (u^k/(k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right heavylower (by positivity)
      _ = ∑ _e ∈ Heavy, u^k/(k.factorial : ℝ) := by simp
      _ ≤ ∑ e ∈ Heavy, ((B e).card.choose k : ℝ) := by
        apply sum_le_sum
        intro e he
        apply subsets_lower k _ u hu
        have he' := (mem_filter.mp he).2
        dsimp [u]
        linarith only [he', ht]
      _ ≤ ∑ e ∈ U, ((B e).card.choose k : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hP : (P.card : ℝ) ≤ n^k/(k.factorial : ℝ) := by
    dsimp [P, V, n]
    rw [card_powersetCard]
    simpa using (Nat.choose_le_pow_div (α := ℝ) k (Fintype.card A))
  have hPos : P.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at sumlower
    exact (not_le_of_gt (by positivity : 0 < η * n ^ (k+2) / (k.factorial : ℝ))) sumlower
  obtain ⟨S, hS, hmax⟩ := exists_max_image P (fun S => ((F S).card : ℝ)) hPos
  have hFS : η*n^2 ≤ ((F S).card : ℝ) := by
    have hupper : (∑ T ∈ P, ((F T).card : ℝ)) ≤ (n^k/(k.factorial : ℝ)) * ((F S).card : ℝ) := by
      calc
        _ ≤ ∑ _T ∈ P, ((F S).card : ℝ) := Finset.sum_le_sum hmax
        _ = (P.card : ℝ) * ((F S).card : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)
    apply (le_of_mul_le_mul_left _ (show 0 < n^k/(k.factorial : ℝ) by positivity))
    calc
      (n^k/(k.factorial : ℝ)) * (η*n^2) = η*n^(k+2)/(k.factorial : ℝ) := by rw [pow_add]; ring
      _ ≤ _ := sumlower.trans hupper
  refine ⟨S, (mem_powersetCard.mp hS).2, F S, hFS, ?_⟩
  intro a ha e he
  exact (mem_filter.mp ((mem_filter.mp he).2 ha)).2

end OMA.CommonNeighbors

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H1 := by
  intro τ hτ
  obtain ⟨hη, extract⟩ := OMA.CommonNeighbors.many_common_neighbors 5 (by decide) τ hτ
  exact ⟨_, hη, _, extract⟩
