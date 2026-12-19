import Mathlib

/-!
# Weighted squarefree integers in a multiplicative interval

The main estimate saves a factor of `log X` against the full Euler product.
It applies to any finite prime set and bounded nonnegative prime weights.
The proof marks one prime factor using the logarithm of the squarefree integer.
For each complementary product the marked prime lies in an interval of ratio
`R`, where Chebyshev's bound controls its logarithmic weight.
-/

open Finset
open scoped Classical

noncomputable section

namespace GoldbachCircleToolkit.WeightedSquarefreeInterval

private theorem dyadic {x : ℝ} (hx : 0 < x) (P : Finset ℕ)
    (inside : ∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2*x) :
    ∑ p ∈ P, Real.log p / p ≤ 2 * Real.log 4 := by
  let Q := (Icc 0 ⌊2*x⌋₊).filter Nat.Prime
  have sub : P ⊆ Q := by
    intro p hp
    obtain ⟨pp,_,upper⟩ := inside p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff (by positivity : 0 ≤ 2*x)).mpr upper⟩,pp⟩
  have logs : ∑ p ∈ P, Real.log p ≤ Real.log 4 * (2*x) := by
    apply le_trans (b := ∑ p ∈ Q, Real.log p)
    · exact sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
    · rw [show (∑ p ∈ Q, Real.log p) = Chebyshev.theta (2*x) from (Chebyshev.theta_eq_sum_Icc _).symm]
      exact Chebyshev.theta_le_log4_mul_x (by positivity)
  calc
    _ ≤ ∑ p ∈ P, Real.log p / x := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,px,_⟩ := inside p hp
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast pp.one_le)) hx px.le
    _ = (∑ p ∈ P, Real.log p) / x := (sum_div ..).symm
    _ ≤ _ := (div_le_iff₀ hx).mpr (logs.trans_eq (by ring))

private theorem prime_window (k : ℕ) {x : ℝ} (hx : 0 < x) (P : Finset ℕ)
    (inside : ∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x*2^k) :
    ∑ p ∈ P, Real.log p / p ≤ k * (2 * Real.log 4) := by
  induction k generalizing x P with
  | zero =>
    have e : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by
      have h := inside p hp
      simpa using (not_lt_of_ge (by simpa using h.2.2) h.2.1))
    simp [e]
  | succ k ih =>
    let y := x*2^k
    let lo := P.filter (fun p : ℕ => (p : ℝ) ≤ y)
    let hi := P.filter (fun p : ℕ => ¬(p : ℝ) ≤ y)
    have h₁ := ih hx lo (by
      intro p hp
      obtain ⟨hm,hy⟩ := mem_filter.mp hp
      exact ⟨(inside p hm).1,(inside p hm).2.1,hy⟩)
    have h₂ := dyadic (x := y) (by dsimp [y]; positivity) hi (by
      intro p hp
      obtain ⟨hm,hy⟩ := mem_filter.mp hp
      exact ⟨(inside p hm).1,lt_of_not_ge hy,(inside p hm).2.2.trans_eq (by dsimp [y]; rw [pow_succ]; ring)⟩)
    have split : (∑ p ∈ lo, Real.log p/p) + (∑ p ∈ hi, Real.log p/p) = ∑ p ∈ P, Real.log p/p :=
      sum_filter_add_sum_filter_not _ _ _
    rw [←split,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add h₁ h₂

private theorem prime_window_ratio {x R : ℝ} (hx : 0 < x) (hR : 1 ≤ R) (P : Finset ℕ)
    (inside : ∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x*R) :
    ∑ p ∈ P, Real.log p / p ≤ (Real.log R / Real.log 2 + 1) * (2 * Real.log 4) := by
  let k := ⌈Real.log R / Real.log 2⌉₊
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have rp : 0 < R := zero_lt_one.trans_le hR
  have upper : R ≤ (2 : ℝ)^k := by
    apply (Real.log_le_log_iff rp (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ l2).mp (Nat.le_ceil _)
  have h := prime_window k hx P (by
    intro p hp
    obtain ⟨pp,hlo,hhi⟩ := inside p hp
    exact ⟨pp,hlo,hhi.trans (mul_le_mul_of_nonneg_left upper hx.le)⟩)
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hR) l2.le)).le
    (by positivity))

/-- Delete the distinguished prime from a squarefree set and retain its complementary factors. -/
private theorem mark_factors (P : Finset ℕ) (f : Finset ℕ → ℕ → ℝ) :
    (∑ S ∈ P.powerset, ∑ p ∈ S, f (S.erase p) p) =
      ∑ T ∈ P.powerset, ∑ p ∈ P \ T, f T p := by
  rw [sum_sigma',sum_sigma']
  apply sum_bij' (fun (a : Σ _ : Finset ℕ, ℕ) _ => ⟨a.1.erase a.2,a.2⟩)
    (fun (a : Σ _ : Finset ℕ, ℕ) _ => ⟨insert a.2 a.1,a.2⟩)
  · rintro ⟨S,p⟩ h
    obtain ⟨hS,hp⟩ := mem_sigma.mp h
    refine mem_sigma.mpr ⟨mem_powerset.mpr (subset_trans (erase_subset ..) (mem_powerset.mp hS)),?_⟩
    exact mem_sdiff.mpr ⟨mem_powerset.mp hS hp,by simp⟩
  · rintro ⟨T,p⟩ h
    obtain ⟨hT,hp⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hp).1 (mem_powerset.mp hT)),mem_insert_self ..⟩
  · rintro ⟨S,p⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨T,p⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · intro a ha
    rfl

private def value (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p : ℝ)
private def mass (w : ℕ → ℝ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, w p / p
private def window (X R y : ℝ) : Prop := X < y ∧ y ≤ X*R

private theorem thin_shell (P : Finset ℕ) (w : ℕ → ℝ) {X R H : ℝ}
    (hX : 1 < X) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (prime : ∀ p ∈ P, p.Prime) (bound : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ H) :
    Real.log X * (∑ S ∈ P.powerset with window X R (value S), mass w S) ≤
      H * ((Real.log R / Real.log 2 + 1) * (2*Real.log 4)) *
        Real.exp (∑ p ∈ P, w p / p) := by
  let W (y : ℝ) := window X R y
  let G (T : Finset ℕ) (p : ℕ) : ℝ :=
    if W ((p:ℝ)*value T) then mass w T * (w p * (Real.log p / p)) else 0
  let C := (Real.log R / Real.log 2 + 1) * (2 * Real.log 4)
  have xp := zero_lt_one.trans hX
  have mpos {T : Finset ℕ} (hT : T ⊆ P) : 0 ≤ mass w T :=
    prod_nonneg (fun p hp => div_nonneg (bound p (hT hp)).1 (Nat.cast_nonneg _))
  have vpos {T : Finset ℕ} (hT : T ⊆ P) : 0 < value T :=
    prod_pos (fun p hp => by exact_mod_cast (prime p (hT hp)).pos)
  have first (S : Finset ℕ) (hS : S ∈ P.powerset) :
      (if W (value S) then Real.log X * mass w S else 0) ≤ ∑ p ∈ S, G (S.erase p) p := by
    have sub := mem_powerset.mp hS
    have rem (p : ℕ) (hp : p ∈ S) : (p:ℝ)*value (S.erase p) = value S :=
      mul_prod_erase S (fun i : ℕ => (i:ℝ)) hp
    by_cases h : W (value S)
    · rw [ite_eq_left h]
      calc
        _ ≤ Real.log (value S) * mass w S :=
          mul_le_mul_of_nonneg_right (Real.log_le_log xp h.1.le) (mpos sub)
        _ = ∑ p ∈ S, Real.log p * mass w S := by
          rw [value,Real.log_prod (fun p hp => by exact_mod_cast (prime p (sub hp)).ne_zero),sum_mul]
        _ = _ := by
          apply sum_congr rfl
          intro p hp
          have mm : w p/p * mass w (S.erase p) = mass w S := mul_prod_erase S _ hp
          simp only [G,rem p hp,ite_eq_left h,←mm]
          ring
    · simp only [ite_eq_right h]
      apply le_of_eq
      symm
      apply sum_eq_zero
      intro p hp
      simp [G,rem p hp,h]
  have second (T : Finset ℕ) (hT : T ∈ P.powerset) :
      ∑ p ∈ P \ T, G T p ≤ mass w T * (H*C) := by
    let A := (P \ T).filter (fun p : ℕ => W ((p:ℝ)*value T))
    have sub := mem_powerset.mp hT
    have vp := vpos sub
    have primeSum := prime_window_ratio (div_pos xp vp) hR A (by
      intro p hp
      obtain ⟨hp,lo,hi⟩ := mem_filter.mp hp
      exact ⟨prime p (mem_sdiff.mp hp).1,(div_lt_iff₀ vp).mpr lo,
        (le_div_iff₀ vp).mpr hi |>.trans_eq (by ring)⟩)
    have sum_eq : (∑ p ∈ P \ T,G T p) = mass w T * (∑ p ∈ A,w p * (Real.log p / p)) := by
      simp only [A,mul_sum,sum_filter,G,mul_ite,mul_zero]
    rw [sum_eq]
    apply mul_le_mul_of_nonneg_left _ (mpos sub)
    calc
      _ ≤ ∑ p ∈ A,H * (Real.log p / p) := by
        apply sum_le_sum
        intro p hp
        have pm := (mem_sdiff.mp (mem_filter.mp hp).1).1
        apply mul_le_mul_of_nonneg_right (bound p pm).2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (prime p pm).one_le)) (Nat.cast_nonneg _)
      _ = H * (∑ p ∈ A,Real.log p / p) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left primeSum hH
  have euler : (∑ T ∈ P.powerset,mass w T) ≤ Real.exp (∑ p ∈ P,w p/p) := by
    rw [Real.exp_sum]
    change (∑ T ∈ P.powerset,∏ p ∈ T,w p/p) ≤ _
    rw [←prod_one_add]
    apply prod_le_prod₀
    · intro p hp
      exact add_nonneg zero_le_one (div_nonneg (bound p hp).1 (Nat.cast_nonneg _))
    · intro p hp
      linarith only [Real.add_one_le_exp (w p / p)]
  have cp : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (add_nonneg (div_nonneg (Real.log_nonneg hR) (Real.log_nonneg (by norm_num))) zero_le_one)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  calc
    _ = ∑ S ∈ P.powerset,if W (value S) then Real.log X * mass w S else 0 := by
      rw [mul_sum,sum_filter]
    _ ≤ _ := sum_le_sum first
    _ = _ := mark_factors P G
    _ ≤ _ := sum_le_sum second
    _ = (H*C) * ∑ T ∈ P.powerset,mass w T := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left euler (mul_nonneg hH cp)

/-- Bound the reciprocal sum of multiplicative weights on any finite set of squarefree
integers in the interval `(X, X * R]` supported on the given primes. -/
theorem weighted_squarefree_interval (D P : Finset ℕ) (w : ℕ → ℝ) {X R H : ℝ}
    (hX : 1 < X) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (prime : ∀ p ∈ P, p.Prime) (bound : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ H)
    (inside : ∀ d ∈ D, Squarefree d ∧ d.primeFactors ⊆ P ∧ X < (d : ℝ) ∧ (d : ℝ) ≤ X * R) :
    ∑ d ∈ D, (∏ p ∈ d.primeFactors, w p) / (d : ℝ) ≤
      H * ((Real.log R / Real.log 2 + 1) * (2*Real.log 4)) *
        Real.exp (∑ p ∈ P, w p / p) / Real.log X := by
  have factor {d : ℕ} (hd : d ∈ D) : value d.primeFactors = d := by
    unfold value
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (inside d hd).1]
  have inj : Set.InjOn Nat.primeFactors (D : Set ℕ) := by
    intro x hx y hy heq
    exact Nat.prod_primeFactors_invOn_squarefree.2.injOn (inside x hx).1 (inside y hy).1 heq
  have major : (∑ d ∈ D,(∏ p ∈ d.primeFactors, w p) / (d : ℝ)) ≤
      ∑ S ∈ P.powerset with window X R (value S),mass w S := by
    apply sum_le_sum_of_injOn Nat.primeFactors inj
    · intro S hS
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr (inside d hd).2.1,(factor hd).symm ▸ (inside d hd).2.2⟩
    · intro d hd
      rw [mass,prod_div_distrib,←factor hd]
      exact le_rfl
    · intro S hS _
      exact prod_nonneg (fun p hp => div_nonneg (bound p (mem_powerset.mp (mem_filter.mp hS).1 hp)).1 (Nat.cast_nonneg _))
  apply (le_div_iff₀ (Real.log_pos hX)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left major (Real.log_pos hX).le).trans (thin_shell P w hX hR hH prime bound)

end GoldbachCircleToolkit.WeightedSquarefreeInterval
