import CarryCover

namespace WindowCompanions

open WindowResearch (centralLimbLow centralStrip)
open Finset

/-- Low digit strings of length r lie below one half of the block and can be
appended after any prefix q without increasing its number of carries. -/
private theorem lowDigitSet {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ L : Finset ℕ, L.card = ((p+1)/2)^r ∧
      ∀ u ∈ L, 2*u < p^r ∧ ∀ q : ℕ,
        (p^r*q+u).centralBinom.factorization p = q.centralBinom.factorization p := by
  induction r with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨L, hL, hprop⟩ := ih
    let c := (p+1)/2
    let f : ℕ × ℕ → ℕ := fun z => p*z.1 + z.2
    let S := L ×ˢ range c
    have hsmall : ∀ z ∈ S, z.2 < p := by
      intro z hz
      have h := mem_range.mp (mem_product.mp hz).2
      dsimp [c] at h
      have := hp.two_le
      omega
    have hf : Set.InjOn f ↑S := by
      intro x hx y hy h
      change p*x.1+x.2=p*y.1+y.2 at h
      have hr := congrArg (fun n => n%p) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hsmall x hx), Nat.mod_eq_of_lt (hsmall y hy)] at hr
      have hq := congrArg (fun n => n/p) h
      simp only [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (hsmall x hx), Nat.div_eq_of_lt (hsmall y hy),
        Nat.add_zero] at hq
      exact Prod.ext hq hr
    refine ⟨S.image f, ?_, ?_⟩
    · rw [card_image_of_injOn hf]
      simp [S, c, hL, pow_succ]
    · intro u hu
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hu
      change 2*(p*a+b) < p^(r+1) ∧ _
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      have hblt := mem_range.mp hb
      change b < (p+1)/2 at hblt
      have hb2 : 2*b < p := by omega
      obtain ⟨ha2, hq⟩ := hprop a ha
      constructor
      · calc
          2*(p*a+b) = p*(2*a)+2*b := by ring
          _ < p*(2*a)+p := by omega
          _ = p*(2*a+1) := by ring
          _ ≤ p*p^r := Nat.mul_le_mul_left _ ha2
          _ = p^(r+1) := (pow_succ' p r).symm
      · intro q
        change (p^(r+1)*q+(p*a+b)).centralBinom.factorization p = _
        rw [show p^(r+1)*q+(p*a+b)=p*(p^r*q+a)+b by rw [pow_succ']; ring,
          centralLimbLow hp _ _ hb2, hq]

/-- If a term m with at most s own carries is divisible by p^(s+1+r),
and the interval above m reaches one half of that period, then exponentially
many terms in the interval fail their own p-adic governor condition. -/
theorem manyDeficient {p : ℕ} (hp : p.Prime) (s r m j : ℕ)
    (hm : 0<m) (hdiv : p^(s+1+r) ∣ m)
    (hs : padicValNat p m.centralBinom ≤ s) (hj : p^(s+1+r) ≤ 2*j) :
    ((p+1)/2)^r ≤ ((Icc m (m+j)).filter
      (fun z => padicValNat p z.centralBinom < padicValNat p z)).card := by
  simp only [← Nat.factorization_def _ hp] at hs ⊢
  obtain ⟨q, hq⟩ := hdiv
  obtain ⟨L,hL,hgood⟩ := lowDigitSet hp r
  let f := fun u : ℕ => m+p^(s+1)*u
  have hf : Function.Injective f := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (Nat.add_left_cancel h)
  have hsub : L.image f ⊆ ((Icc m (m+j)).filter
      (fun z => z.centralBinom.factorization p < z.factorization p)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    obtain ⟨hu2, hcarry⟩ := hgood u hu
    have hbound := Nat.mul_lt_mul_of_pos_left hu2 (pow_pos hp.pos (s+1))
    have he : f u = p^(s+1)*(p^r*q+u) := by dsimp [f]; rw [hq, pow_add]; ring
    have hpositive : f u ≠ 0 := by dsimp [f]; omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, ?_⟩, ?_⟩
    · rw [pow_add] at hj
      have hterm : p^(s+1)*(2*u) = 2*(p^(s+1)*u) := by ring
      dsimp [f]
      omega
    · have hsup : (f u).centralBinom.factorization p ≤ s := by
        rw [he, centralStrip hp, hcarry]
        rw [hq, centralStrip hp] at hs
        exact hs
      have hd := (hp.pow_dvd_iff_le_factorization hpositive).mp
        (show p^(s+1) ∣ f u by rw [he]; exact Nat.dvd_mul_right _ _)
      omega
  rw [← hL, ← card_image_of_injective L hf]
  exact card_le_card hsub


end WindowCompanions
