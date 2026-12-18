/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The Selberg Lambda squared sieve as an instance of Mathlib's framework.

Instantiates `Mathlib.NumberTheory.SelbergSieve` with the Lambda squared family
`lambdaSquared w`, proves the main term identity `mainSum (lambdaSquared w) =
1/G`, the explicit form `1/G = product over p dividing M of (1 - 1/p)`, the
bound on the absolute values of the Lambda squared weights, and a concrete
Chebyshev-type bound `pi(N) <= (8/35)(N+1) + 20`.

Attribution: independently authored pure-Mathlib Lean 4.36.0 toolkit module
(zero upstream Conjectures dependencies; strictly standard axioms
[propext, Classical.choice, Quot.sound]).
-/
import GoldbachCircleToolkit.SelbergSieveKit
import Mathlib.NumberTheory.SelbergSieve

/-!
# The Selberg Λ² sieve as an instance of Mathlib's framework

`SieveFoundation.lean` proves the fundamental lemma by plugging the Möbius
function into Mathlib's `BoundingSieve`.  That is the *trivial* choice of
upper Möbius function: it gives the sharp main term but an error of size
`2 ^ ω(M)`.

The Λ² sieve uses the much larger family `lambdaSquared w` instead.  The
price is that the main term is no longer explicit -- it becomes the quadratic
form `mainSum (lambdaSquared w)` -- but the error term can be kept as small as
`w ^ 2` by choosing `w` to be supported on integers up to the sieve level.

This file sets up the concrete `SelbergSieve` for the fundamental-lemma
problem: support `{0, ..., N}`, primes dividing a squarefree `M`, weights all
equal to one, approximation `nu d = 1 / d`, and level `z`.
-/

namespace GoldbachCircleToolkit

namespace SelbergApp

open GoldbachCircleToolkit.SelbergSieve

open scoped ArithmeticFunction.Moebius
open ArithmeticFunction

/-- The arithmetic function `d ↦ 1 / d`, the density of multiples of `d`. -/
noncomputable def nuInv : ArithmeticFunction ℝ where
  toFun d := ((d : ℝ))⁻¹
  map_zero' := by simp

theorem nuInv_apply (d : ℕ) : nuInv d = ((d : ℝ))⁻¹ := rfl

theorem nuInv_multiplicative : nuInv.IsMultiplicative := by
  refine ⟨by simp [nuInv], ?_⟩
  intro m n _
  show ((m * n : ℕ) : ℝ)⁻¹ = ((m : ℝ))⁻¹ * ((n : ℝ))⁻¹
  push_cast
  rw [mul_inv]

/-- The Selberg sieve for the fundamental-lemma problem, with level `z`. -/
noncomputable def stdSelberg (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z) :
    SelbergSieve where
  support := Finset.range (N + 1)
  prodPrimes := M
  prodPrimes_squarefree := hM
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) + 1
  nu := nuInv
  nu_mult := nuInv_multiplicative
  nu_pos_of_prime := by
    intro p hp _
    show 0 < ((p : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    show ((p : ℝ))⁻¹ < 1
    refine inv_lt_one_of_one_lt₀ ?_
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  level := z
  one_le_level := hz

/-- Its sifted sum is exactly the number of integers in `[0, N]` coprime to `M`. -/
theorem siftedSum_stdSelberg (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z) :
    (stdSelberg N M hM z hz).siftedSum
      = (((Finset.range (N + 1)).filter (fun n => M.Coprime n)).card : ℝ) := by
  simp only [BoundingSieve.siftedSum, stdSelberg]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- The Λ² sieve bound for our problem: for *any* weight family `w` with
`w 1 = 1`, the sifted sum is at most `(N + 1) * mainSum (λ² w) + errSum (λ² w)`. -/
theorem stdSelberg_lambdaSquared_bound (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared w)
        + (stdSelberg N M hM z hz).errSum (BoundingSieve.lambdaSquared w) := by
  exact BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := (stdSelberg N M hM z hz).toBoundingSieve) (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w hw)

/-- The diagonalised form of the main term (Mathlib's identity, restated for our
sieve so that later estimates can rewrite directly). -/
theorem stdSelberg_mainSum_diag (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) :
    (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared w)
      = ∑ l ∈ (stdSelberg N M hM z hz).prodPrimes.divisors,
          ((stdSelberg N M hM z hz).selbergTerms l)⁻¹ *
            (∑ d ∈ (stdSelberg N M hM z hz).prodPrimes.divisors,
              if l ∣ d then (stdSelberg N M hM z hz).nu d * w d else 0) ^ 2 :=
  BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq w

/-- For `nu d = 1/d` the Selberg terms on divisors of `M` are `1 / phi l`. -/
theorem selbergTerms_stdSelberg (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    {l : ℕ} (hl : l ∣ M) :
    (stdSelberg N M hM z hz).selbergTerms l = ((Nat.totient l : ℝ))⁻¹ := by
  have h := BoundingSieve.selbergTerms_apply (s := (stdSelberg N M hM z hz).toBoundingSieve) l
  simp only [stdSelberg] at h
  rcases eq_or_ne l 0 with rfl | hl0
  · simp at h ⊢
  · calc (stdSelberg N M hM z hz).selbergTerms l
        = nuInv l * ∏ p ∈ l.primeFactors, (1 - nuInv p)⁻¹ := h
      _ = ((l : ℝ))⁻¹ * ∏ p ∈ l.primeFactors, (1 - ((p : ℝ))⁻¹)⁻¹ := by simp [nuInv]
      _ = ((Nat.totient l : ℝ))⁻¹ := by
        have hprod : ∏ p ∈ l.primeFactors, (1 - ((p : ℝ))⁻¹) = (Nat.totient l : ℝ) / (l : ℝ) :=
          prod_one_sub_inv_eq_totient_div l hl0
        rw [Finset.prod_inv_distrib, hprod]
        have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl0
        have hφR : (Nat.totient l : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl0)).ne'
        field_simp


/-- For `d > 1` the Möbius function sums to zero over the divisors of `d`. -/
theorem sum_moebius_divisors_eq_zero {d : ℕ} (hd : 1 < d) :
    ∑ l ∈ d.divisors, (μ l : ℝ) = 0 := by
  let f : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else 1, by simp⟩
  have hf : IsMultiplicative f := by
    refine ⟨by simp [f], ?_⟩
    intro m n _
    by_cases hm : m = 0
    · subst hm; simp [f]
    · by_cases hn : n = 0
      · subst hn; simp [f]
      · simp [f, hm, hn, mul_ne_zero hm hn]
  have h := hf.prodPrimeFactors_one_sub f (by omega : d ≠ 0)
  have hone : ∀ x ∈ d.divisors, f x = (1 : ℝ) := by
    intro x hx
    obtain ⟨hxd, hd0⟩ := Nat.mem_divisors.mp hx
    have hx0 : x ≠ 0 := (Nat.pos_of_dvd_of_pos hxd (Nat.pos_of_ne_zero hd0)).ne'
    simp [f, hx0]
  calc ∑ l ∈ d.divisors, (μ l : ℝ)
      = ∑ l ∈ d.divisors, (μ l : ℝ) * f l := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [hone x hx, mul_one]
    _ = ∏ p ∈ d.primeFactors, (1 - f p) := h.symm
    _ = 0 := by
        refine Finset.prod_eq_zero_iff.mpr ⟨d.minFac, ?_, ?_⟩
        · exact Nat.mem_primeFactors.mpr
            ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩
        · have hp : d.minFac ≠ 0 := (Nat.minFac_prime (by omega)).ne_zero
          simp [f, hp]

/-- The Möbius weight of `d.divisors` is the indicator of `d = 1`. -/
theorem sum_div_mul_sum_moebius (M : ℕ) (hM : M ≠ 0) (w : ℕ → ℝ) :
    ∑ d ∈ M.divisors, (w d / (d : ℝ)) * (∑ l ∈ d.divisors, (μ l : ℝ)) = w 1 := by
  have hsum : ∑ d ∈ M.divisors, (w d / (d : ℝ)) * (∑ l ∈ d.divisors, (μ l : ℝ))
      = (w 1 / (1 : ℝ)) * (∑ l ∈ (1 : ℕ).divisors, (μ l : ℝ)) := by
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro d hd hne
      have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM)).ne'
      have h1d : 1 < d := by omega
      rw [sum_moebius_divisors_eq_zero h1d, mul_zero]
    · intro hnot
      exact absurd (Nat.mem_divisors.mpr ⟨one_dvd M, hM⟩) hnot
  rw [hsum]
  simp

/-- The Möbius-weighted sum of the divisor sums collapses to `w 1`. -/
theorem sum_moebius_mul_sum_div (M : ℕ) (hM : M ≠ 0) (w : ℕ → ℝ) :
    ∑ l ∈ M.divisors, (μ l : ℝ) *
        (∑ d ∈ M.divisors, if l ∣ d then w d / (d : ℝ) else 0) = w 1 := by
  have hpull : ∀ l, (μ l : ℝ) * (∑ d ∈ M.divisors, if l ∣ d then w d / (d : ℝ) else 0)
      = ∑ d ∈ M.divisors, (μ l : ℝ) * (if l ∣ d then w d / (d : ℝ) else 0) := by
    intro l; rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun l _ => hpull l), Finset.sum_comm]
  have hstep : ∀ d ∈ M.divisors,
      (∑ l ∈ M.divisors, (μ l : ℝ) * (if l ∣ d then w d / (d : ℝ) else 0))
        = (w d / (d : ℝ)) * (∑ l ∈ d.divisors, (μ l : ℝ)) := by
    intro d hd
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM)).ne'
    have hfil : M.divisors.filter (fun l => l ∣ d) = d.divisors := by
      ext l
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hld, -⟩, hdl⟩
        exact ⟨hdl, hd0⟩
      · rintro ⟨hdl, -⟩
        exact ⟨⟨hdl.trans hdvd, hM⟩, hdl⟩
    calc ∑ l ∈ M.divisors, (μ l : ℝ) * (if l ∣ d then w d / (d : ℝ) else 0)
        = ∑ l ∈ M.divisors.filter (fun l => l ∣ d), (μ l : ℝ) * (w d / (d : ℝ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro l _
          by_cases h : l ∣ d <;> simp [h]
      _ = ∑ l ∈ d.divisors, (μ l : ℝ) * (w d / (d : ℝ)) := by rw [hfil]
      _ = (w d / (d : ℝ)) * (∑ l ∈ d.divisors, (μ l : ℝ)) := by
          rw [mul_comm (w d / (d : ℝ)), ← Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep]
  exact sum_div_mul_sum_moebius M hM w

/-- The Möbius-weighted divisor sum, written as an `A_l` functional. -/
noncomputable def Afun (M : ℕ) (w : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ d ∈ M.divisors, if l ∣ d then w d / (d : ℝ) else 0

/-- Cauchy-Schwarz with totient weights: `(Σ μ_l A_l)^2 ≤ G · Q`, where
`Q = Σ φ(l) A_l^2` and `G = Σ μ(l)^2/φ(l)`. -/
theorem sum_mul_sq_le_totient_mul (M : ℕ) (w : ℕ → ℝ) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    (∑ l ∈ M.divisors, (μ l : ℝ) * Afun M w l) ^ 2
      ≤ G * ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := by
  have hpos : ∀ l ∈ M.divisors, (0 : ℝ) < (Nat.totient l : ℝ) := by
    intro l hl
    have hdvd : l ∣ M := (Nat.mem_divisors.mp hl).1
    have hM0 : M ≠ 0 := (Nat.mem_divisors.mp hl).2
    have hl0 : l ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM0)).ne'
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl0)
  set f : ℕ → ℝ := fun l => (μ l : ℝ) / Real.sqrt (Nat.totient l : ℝ) with hf
  set g : ℕ → ℝ := fun l => Real.sqrt (Nat.totient l : ℝ) * Afun M w l with hg
  have hfg : ∀ l ∈ M.divisors, f l * g l = (μ l : ℝ) * Afun M w l := by
    intro l hl
    have h := hpos l hl
    have hs : Real.sqrt (Nat.totient l : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    simp only [hf, hg]
    field_simp
  have hff : ∀ l ∈ M.divisors, f l ^ 2 = (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ) := by
    intro l hl
    have h := (hpos l hl).le
    simp only [hf]
    rw [div_pow, Real.sq_sqrt h]
  have hgg : ∀ l ∈ M.divisors, g l ^ 2 = (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := by
    intro l hl
    have h := (hpos l hl).le
    simp only [hg]
    rw [mul_pow, Real.sq_sqrt h]
  calc (∑ l ∈ M.divisors, (μ l : ℝ) * Afun M w l) ^ 2
      = (∑ l ∈ M.divisors, f l * g l) ^ 2 := by
        rw [Finset.sum_congr rfl hfg]
    _ ≤ (∑ l ∈ M.divisors, f l ^ 2) * ∑ l ∈ M.divisors, g l ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) *
          ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := by
        rw [Finset.sum_congr rfl hff, Finset.sum_congr rfl hgg]
    _ = G * ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := by rw [hG]

/-- If the Möbius-weighted sum is `1`, then the totient-weighted square sum is at
least `1/G`. -/
theorem one_le_totient_mul_of_sum_eq_one (M : ℕ) (w : ℕ → ℝ) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hS : ∑ l ∈ M.divisors, (μ l : ℝ) * Afun M w l = 1) :
    1 ≤ G * ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := by
  have h := sum_mul_sq_le_totient_mul M w G hG
  rw [hS] at h
  simpa using h

/-- The sieve's main term is exactly the totient-weighted square sum. -/
theorem stdSelberg_mainSum_eq_totient_sum (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) :
    (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared w)
      = ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := by
  rw [stdSelberg_mainSum_diag N M hM z hz w]
  have hpp : (stdSelberg N M hM z hz).prodPrimes = M := rfl
  have hnu : (stdSelberg N M hM z hz).nu = nuInv := rfl
  simp only [hpp, hnu, Afun]
  refine Finset.sum_congr rfl ?_
  intro l hl
  have hlM : l ∣ M := (Nat.mem_divisors.mp hl).1
  rw [selbergTerms_stdSelberg N M hM z hz hlM, inv_inv]
  rw [show (∑ d ∈ M.divisors, if l ∣ d then nuInv d * w d else 0)
        = ∑ d ∈ M.divisors, if l ∣ d then w d / (d : ℝ) else 0 from by
    refine Finset.sum_congr rfl ?_
    intro d _
    by_cases h : l ∣ d
    · simp [h, nuInv_apply, div_eq_inv_mul]
    · simp [h]]

/-- Consequently the sieve's main term is never below `1/G` whenever the
Möbius-weighted sum is `1`. -/
theorem stdSelberg_mainSum_ge_inv_G (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hS : ∑ l ∈ M.divisors, (μ l : ℝ) * Afun M w l = 1) (hGpos : 0 < G) :
    1 / G ≤ (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared w) := by
  rw [stdSelberg_mainSum_eq_totient_sum]
  have h := one_le_totient_mul_of_sum_eq_one M w G hG hS
  rw [div_le_iff₀ hGpos]
  calc (1 : ℝ) ≤ G * ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2 := h
    _ = (∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M w l) ^ 2) * G := by ring

/-- The Möbius inversion of the Cauchy-Schwarz optimiser. The `μ (k / d)` factor
is what the first guess was missing: for `d = 2` it flips the sign. -/
noncomputable def wStar (M : ℕ) (G : ℝ) : ℕ → ℝ :=
  fun d => (d : ℝ) / G *
    ∑ k ∈ M.divisors,
      if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0

/-- The optimiser has `w*_1 = 1`. -/
theorem wStar_apply_one (M : ℕ) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) (hG0 : G ≠ 0) :
    wStar M G 1 = 1 := by
  have hsum : (∑ k ∈ M.divisors,
      if (1 : ℕ) ∣ k then (μ (k / 1) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0) = G := by
    rw [hG]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp [Nat.div_one, pow_two]
  simp only [wStar, Nat.cast_one, hsum]
  field_simp

/-- The Möbius-weighted sum is the value of `w` at `1`. -/
theorem sum_moebius_Afun (M : ℕ) (hM : M ≠ 0) (w : ℕ → ℝ) :
    ∑ l ∈ M.divisors, (μ l : ℝ) * Afun M w l = w 1 := by
  simp only [Afun]
  exact sum_moebius_mul_sum_div M hM w

/-- For the optimiser the hypothesis stays satisfied: the weighted sum is `1`. -/
theorem sum_moebius_Afun_wStar (M : ℕ) (hM : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) (hG0 : G ≠ 0) :
    ∑ l ∈ M.divisors, (μ l : ℝ) * Afun M (wStar M G) l = 1 := by
  rw [sum_moebius_Afun M hM, wStar_apply_one M G hG hG0]

/-- The main term is exactly `1/G` once the Cauchy-Schwarz equality case is known.
The whole remaining difficulty is concentrated in the hypothesis `hA`. -/
theorem totient_sum_eq_inv_G_of_Afun_wStar (M : ℕ) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) (hG0 : G ≠ 0)
    (hA : ∀ l ∈ M.divisors,
      Afun M (wStar M G) l = (μ l : ℝ) / (G * (Nat.totient l : ℝ))) :
    ∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M (wStar M G) l) ^ 2 = 1 / G := by
  have hterm : ∀ l ∈ M.divisors,
      (Nat.totient l : ℝ) * (Afun M (wStar M G) l) ^ 2
        = (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ) / G ^ 2 := by
    intro l hl
    have hdvd : l ∣ M := (Nat.mem_divisors.mp hl).1
    have hM0 : M ≠ 0 := (Nat.mem_divisors.mp hl).2
    have hl0 : l ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM0)).ne'
    have hpos : (0 : ℝ) < (Nat.totient l : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl0)
    rw [hA l hl]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hG]
  field_simp [hG0]

/-- The divisors of `l * n` that are multiples of `l` are exactly the multiples of `l`
by the divisors of `n`. -/
lemma filter_divisors_mul_eq_image (l n : ℕ) (hl : l ≠ 0) (hn : n ≠ 0) :
    (l * n).divisors.filter (fun d => l ∣ d) = n.divisors.image (fun m => l * m) := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  have hln : l * n ≠ 0 := Nat.mul_ne_zero hl hn
  ext d
  constructor
  · intro hd
    obtain ⟨hdiv, hld⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ l * n := (Nat.mem_divisors.mp hdiv).1
    obtain ⟨m, hm⟩ := hld
    have hmdiv : m ∣ n := by
      rw [hm] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hlpos hdvd
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Nat.mul_zero] at hm
      exact (Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos hlpos (Nat.pos_of_ne_zero hn))).ne' hm
    rw [hm]
    exact Finset.mem_image.mpr ⟨m, Nat.mem_divisors.mpr ⟨hmdiv, hn⟩, rfl⟩
  · intro hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    have hmdiv : m ∣ n := (Nat.mem_divisors.mp hm).1
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left l hmdiv, hln⟩, ⟨m, rfl⟩⟩

/-- Reindexing a sum over the divisors of `n` by `m ↦ n / m`. -/
lemma sum_divisors_div_eq_sum_divisors (n : ℕ) (hn : n ≠ 0) (F : ℕ → ℝ) :
    (∑ m ∈ n.divisors, F (n / m)) = ∑ e ∈ n.divisors, F e := by
  refine Finset.sum_bij (fun m _ => n / m) ?_ ?_ ?_ ?_
  · intro m hm
    have hmd : m ∣ n := (Nat.mem_divisors.mp hm).1
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmd, hn⟩
  · intro m hm m' hm' h
    have hmd : m ∣ n := (Nat.mem_divisors.mp hm).1
    have hm'd : m' ∣ n := (Nat.mem_divisors.mp hm').1
    have h1 : n / (n / m) = m := Nat.div_div_self hmd hn
    have h2 : n / (n / m') = m' := Nat.div_div_self hm'd hn
    rw [← h1, ← h2, h]
  · intro e he
    have hed : e ∣ n := (Nat.mem_divisors.mp he).1
    exact ⟨n / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, hn⟩,
      Nat.div_div_self hed hn⟩
  · intro m _
    rfl

/-- The inner Möbius sum collapses. -/
lemma sum_divisors_moebius_div {l n : ℕ} (hl : l ≠ 0) (hn : n ≠ 0) :
    (∑ d ∈ (l * n).divisors.filter (fun d => l ∣ d), (μ ((l * n) / d) : ℝ))
      = if n = 1 then 1 else 0 := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  rw [filter_divisors_mul_eq_image l n hl hn,
    Finset.sum_image (by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hlpos h)]
  have hre : ∀ m ∈ n.divisors, ((l * n) / (l * m) : ℕ) = n / m := by
    intro m _
    exact Nat.mul_div_mul_left n m hlpos
  rw [Finset.sum_congr rfl (fun m hm => by rw [hre m hm])]
  rw [sum_divisors_div_eq_sum_divisors n hn (fun e => (μ e : ℝ))]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hzero : (∑ e ∈ n.divisors, (μ e : ℝ)) = 0 := by
      have h := sum_moebius_divisors_eq_zero (d := n) (by omega)
      simpa using h
    rw [hzero, ite_eq_right hn1]

/-- `Afun` as a sum over the multiples of `l` among the divisors of `M`. -/
lemma Afun_eq_sum_filter (M : ℕ) (w : ℕ → ℝ) (l : ℕ) :
    Afun M w l = ∑ d ∈ M.divisors.filter (fun d => l ∣ d), w d / (d : ℝ) := by
  simp only [Afun, Finset.sum_filter]

/-- The normalised weight `w*_d / d` is `1/G` times the inner Möbius sum. -/
lemma wStar_div_eq (M : ℕ) (G : ℝ) (hG0 : G ≠ 0) {d : ℕ} (hd : d ∈ M.divisors) :
    wStar M G d / (d : ℝ)
      = (1 / G) * ∑ k ∈ M.divisors,
          if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0 := by
  obtain ⟨hdvd, hM0⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM0)).ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  simp only [wStar]
  field_simp


/-- Restricting the divisors of M to those dividing k gives the divisors of k. -/
lemma filter_divisors_and_dvd (M k : ℕ) (hkM : k ∈ M.divisors) (l : ℕ) :
    M.divisors.filter (fun d => l ∣ d ∧ d ∣ k) = k.divisors.filter (fun d => l ∣ d) := by
  obtain ⟨hkM', hM0⟩ := Nat.mem_divisors.mp hkM
  have hk0 : k ≠ 0 := (Nat.pos_of_dvd_of_pos hkM' (Nat.pos_of_ne_zero hM0)).ne'
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdM, -⟩, hld, hdk⟩
    exact ⟨⟨hdk, hk0⟩, hld⟩
  · rintro ⟨⟨hdk, -⟩, hld⟩
    exact ⟨⟨dvd_trans hdk hkM', hM0⟩, hld, hdk⟩

/-- Inner Möbius sum: summing μ (k / d) over the divisors d of k that are multiples
of l picks out k = l. -/
lemma sum_moebius_div_filter (M : ℕ) {l k : ℕ} (hkM : k ∈ M.divisors) (hl : l ∈ M.divisors)
    (hl0 : l ≠ 0) :
    (∑ d ∈ M.divisors.filter (fun d => l ∣ d), if d ∣ k then (μ (k / d) : ℝ) else 0)
      = if k = l then 1 else 0 := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
  have hk0 : k ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkM).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hkM).2)).ne'
  rw [← Finset.sum_filter, Finset.filter_filter, filter_divisors_and_dvd M k hkM l]
  by_cases hlk : l ∣ k
  · obtain ⟨n, hn⟩ := hlk
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [Nat.mul_zero] at hn
      exact hk0 hn
    rw [hn]
    have hsum := sum_divisors_moebius_div (l := l) (n := n) hl0 hn0
    rw [hsum]
    have hiff : (l * n = l) ↔ (n = 1) := by
      constructor
      · intro h
        have h2 : l * n = l * 1 := by rw [h, Nat.mul_one]
        exact Nat.eq_of_mul_eq_mul_left hlpos h2
      · rintro rfl
        rw [Nat.mul_one]
    by_cases h1 : n = 1
    · have h2 : l * n = l := hiff.mpr h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (l * n = l) := fun h => h1 (hiff.mp h)
      rw [ite_eq_right h1, ite_eq_right h2]
  · have hne : k ≠ l := by
      rintro rfl
      exact hlk (dvd_refl _)
    simp only [hne, ite_false]
    have hempty : k.divisors.filter (fun d => l ∣ d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hld
      exact hlk (dvd_trans hld (Nat.mem_divisors.mp hd).1)
    rw [hempty, Finset.sum_empty]

/-- The optimal weight gives back the Möbius/phi ratio. -/
theorem Afun_wStar_eq (M : ℕ) (G : ℝ) (_hM : M ≠ 0) (hG0 : G ≠ 0)
    {l : ℕ} (hl : l ∈ M.divisors) :
    Afun M (wStar M G) l = (μ l : ℝ) / (G * (Nat.totient l : ℝ)) := by
  have hl0 : l ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hl).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl).2)).ne'
  have hphi : (Nat.totient l : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.totient l := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl0)
    exact_mod_cast hpos.ne'
  have hstep : ∀ d ∈ M.divisors.filter (fun d => l ∣ d),
      wStar M G d / (d : ℝ)
        = (1 / G) * ∑ k ∈ M.divisors,
            (if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0) := by
    intro d hd
    exact wStar_div_eq M G hG0 (Finset.mem_filter.mp hd).1
  have hfac : ∀ k ∈ M.divisors,
      (∑ d ∈ M.divisors.filter (fun d => l ∣ d),
        (if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0))
        = (μ k : ℝ) / (Nat.totient k : ℝ) *
            (∑ d ∈ M.divisors.filter (fun d => l ∣ d),
              if d ∣ k then (μ (k / d) : ℝ) else 0) := by
    intro k hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hdk : d ∣ k
    · simp only [hdk, ite_true]
      ring
    · simp only [hdk, ite_false]
      ring
  have hinner : ∀ k ∈ M.divisors,
      (∑ d ∈ M.divisors.filter (fun d => l ∣ d),
        (if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0))
        = (μ k : ℝ) / (Nat.totient k : ℝ) * (if k = l then 1 else 0) := by
    intro k hk
    rw [hfac k hk, sum_moebius_div_filter M hk hl hl0]
  have hX : (∑ d ∈ M.divisors.filter (fun d => l ∣ d), ∑ k ∈ M.divisors,
        (if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0))
      = (μ l : ℝ) / (Nat.totient l : ℝ) := by
    calc (∑ d ∈ M.divisors.filter (fun d => l ∣ d), ∑ k ∈ M.divisors,
        (if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0))
        = ∑ k ∈ M.divisors, ∑ d ∈ M.divisors.filter (fun d => l ∣ d),
          (if d ∣ k then (μ (k / d) : ℝ) * (μ k : ℝ) / (Nat.totient k : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ k ∈ M.divisors, (μ k : ℝ) / (Nat.totient k : ℝ) * (if k = l then 1 else 0) :=
          Finset.sum_congr rfl hinner
      _ = (μ l : ℝ) / (Nat.totient l : ℝ) := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro k hk hne
            simp only [hne, ite_false]
            ring
          · intro hlnot
            exact absurd hl hlnot
  rw [Afun_eq_sum_filter, Finset.sum_congr rfl hstep, ← Finset.mul_sum, hX]
  field_simp

/-- The Cauchy-Schwarz equality case, proved: the optimal weight really is μ/φ. -/
theorem totient_sum_wStar_eq_inv_G (M : ℕ) (G : ℝ) (hM : M ≠ 0) (hG0 : G ≠ 0)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    (∑ l ∈ M.divisors, (Nat.totient l : ℝ) * (Afun M (wStar M G) l) ^ 2) = 1 / G :=
  totient_sum_eq_inv_G_of_Afun_wStar M G hG hG0 (fun _l hl => Afun_wStar_eq M G hM hG0 hl)

/-- Unconditional lower bound for the Selberg main term: mainSum ≥ 1/G. -/
theorem stdSelberg_mainSum_ge_inv_G_uncond (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (G : ℝ) (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hGpos : 0 < G) :
    1 / G ≤ (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G)) :=
  stdSelberg_mainSum_ge_inv_G N M hM z hz (wStar M G) G hG
    (sum_moebius_Afun_wStar M (Squarefree.ne_zero hM) G hG hGpos.ne') hGpos

/-- The optimal Selberg weight attains the diagonal lower bound: mainSum (λ² w*) = 1/G.

This is the `optimality'' half of the Selberg bound: the standard sieve's main term with
the weight w* = mu * wStar (whose Afun is mu l / (G * phi l)) is exactly 1/G, so the
lower bound mainSum >= 1/G of stdSelberg_mainSum_ge_inv_G_uncond is in fact an equality. -/
theorem stdSelberg_mainSum_eq_inv_G (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (G : ℝ) (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hM0 : M ≠ 0) (hG0 : G ≠ 0) :
    (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G)) = 1 / G := by
  rw [stdSelberg_mainSum_diag]
  have hterm : ∀ l ∈ (stdSelberg N M hM z hz).prodPrimes.divisors,
      ((stdSelberg N M hM z hz).selbergTerms l)⁻¹ *
        (∑ d ∈ (stdSelberg N M hM z hz).prodPrimes.divisors,
          if l ∣ d then (stdSelberg N M hM z hz).nu d * wStar M G d else 0) ^ 2
      = (Nat.totient l : ℝ) * (Afun M (wStar M G) l) ^ 2 := by
    intro l hl
    have hdvd : l ∣ M := (Nat.mem_divisors.mp hl).1
    rw [selbergTerms_stdSelberg N M hM z hz hdvd, inv_inv]
    have hinner : (∑ d ∈ M.divisors, if l ∣ d then nuInv d * wStar M G d else 0)
        = ∑ d ∈ M.divisors, if l ∣ d then wStar M G d / (d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : l ∣ d
      · simp only [h, ite_true, nuInv_apply, div_eq_mul_inv]
        ring
      · simp [h]
    simp only [stdSelberg, Afun]
    rw [hinner]
  refine (Finset.sum_congr rfl hterm).trans ?_
  simpa only [stdSelberg] using totient_sum_wStar_eq_inv_G M G hM0 hG0 hG

/-! ### Closing the Λ² bound: `G = ∏_{p|M} p/(p-1)`

The optimal Selberg weight gives `mainSum ≥ 1/G` with `G = Σ_{d|M} μ(d)²/φ(d)`.
For squarefree `M` this `G` is exactly the Euler product `∏ p/(p-1)`, so the
Λ² bound is *identical in shape* to the fundamental lemma's `∏ (1 - 1/p)`. -/

/-- The multiplicative function `d ↦ μ(d)²/φ(d)`, extended by `0` at `0`. -/
noncomputable def mobTot : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ((μ n : ℤ) : ℝ) ^ 2 / (Nat.totient n : ℝ), by simp⟩

lemma mobTot_eq {n : ℕ} (hn : n ≠ 0) :
    mobTot n = ((μ n : ℤ) : ℝ) ^ 2 / (Nat.totient n : ℝ) := by
  simp [mobTot, hn]

lemma mobTot_mul {m n : ℕ} (hmn : m.Coprime n) :
    mobTot (m * n) = mobTot m * mobTot n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  rw [mobTot_eq hmn0, mobTot_eq hm, mobTot_eq hn]
  have hμ : ((μ (m * n) : ℤ) : ℝ) = ((μ m : ℤ) : ℝ) * ((μ n : ℤ) : ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
  rw [hμ, Nat.totient_mul hmn]
  push_cast
  rw [mul_pow, div_mul_div_comm]

lemma mobTot_isMultiplicative : mobTot.IsMultiplicative :=
  ⟨by simp [mobTot], fun {m n} hmn => mobTot_mul hmn⟩

lemma mobTot_prime {p : ℕ} (hp : p.Prime) : mobTot p = ((p : ℝ) - 1)⁻¹ := by
  rw [mobTot_eq hp.ne_zero]
  have hμ : ((μ p : ℤ) : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hp]; norm_num
  have hφ : ((Nat.totient p : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hμ, hφ]
  norm_num

lemma one_add_mobTot_prime {p : ℕ} (hp : p.Prime) :
    1 + mobTot p = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [mobTot_prime hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `Σ_{d|M} μ(d)²/φ(d) = ∏_{p|M} p/(p-1)` for squarefree `M`. -/
theorem sum_moebius_sq_div_totient_eq_prod (M : ℕ) (hM : Squarefree M) (_hM0 : M ≠ 0) :
    (∑ d ∈ M.divisors, ((μ d : ℤ) : ℝ) ^ 2 / (Nat.totient d : ℝ))
      = ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := mobTot_isMultiplicative.prodPrimeFactors_one_add_of_squarefree hM
  have hsum : (∑ d ∈ M.divisors, ((μ d : ℤ) : ℝ) ^ 2 / (Nat.totient d : ℝ))
      = ∑ d ∈ M.divisors, mobTot d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    exact (mobTot_eq (Nat.pos_of_mem_divisors hd).ne').symm
  rw [hsum, ← h]
  exact Finset.prod_congr rfl fun p hp =>
    one_add_mobTot_prime (Nat.prime_of_mem_primeFactors hp)

/-- `∏_{p|M}(1-1/p) · Σ_{d|M} μ(d)²/φ(d) = 1` for squarefree `M ≠ 0`. -/
theorem prod_one_sub_inv_mul_sum (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) :
    (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹))
      * (∑ d ∈ M.divisors, ((μ d : ℤ) : ℝ) ^ 2 / (Nat.totient d : ℝ)) = 1 := by
  rw [sum_moebius_sq_div_totient_eq_prod M hM hM0, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- Hence `1/G = ∏_{p|M}(1-1/p)`. -/
theorem inv_sum_moebius_sq_div_eq_prod (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) :
    (∑ d ∈ M.divisors, ((μ d : ℤ) : ℝ) ^ 2 / (Nat.totient d : ℝ))⁻¹
      = ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) :=
  inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact prod_one_sub_inv_mul_sum M hM hM0)

/-- The Λ² bound in the same shape as the fundamental lemma. -/
theorem stdSelberg_mainSum_ge_eulerProduct (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (G : ℝ) (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hGpos : 0 < G) :
    (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹))
      ≤ (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G)) := by
  have hinv := inv_sum_moebius_sq_div_eq_prod M hM (Squarefree.ne_zero hM)
  rw [← hinv, ← hG]
  simpa [one_div] using stdSelberg_mainSum_ge_inv_G_uncond N M hM z hz G hG hGpos

/-! ### A concrete error term: the divisor count -/

open Finset

/-- Among `0, …, N` exactly `1 + N / d` numbers are divisible by `d`. -/
lemma card_filter_dvd (N d : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => d ∣ n)).card = 1 + N / d := by
  have hset : (Finset.range (N + 1)).filter (fun n => d ∣ n)
      = insert 0 (((Finset.range N).filter (fun e => d ∣ e + 1)).image Nat.succ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hn, hdvd⟩
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact Or.inl h0
      · right
        refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
        have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hpos
        rw [hsucc]
        exact hdvd
    · rintro (h0 | ⟨e, he, rfl⟩)
      · subst h0
        exact ⟨by omega, dvd_zero d⟩
      · exact ⟨by omega, by simpa using he.2⟩
  have h0 : (0 : ℕ) ∉ (((Finset.range N).filter (fun e => d ∣ e + 1)).image Nat.succ) := by
    simp
  rw [hset, Finset.card_insert_of_notMem h0,
    Finset.card_image_of_injective _ Nat.succ_injective, Nat.card_multiples]
  omega

theorem multSum_stdSelberg (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z) (d : ℕ) :
    (stdSelberg N M hM z hz).multSum d
      = (((Finset.range (N + 1)).filter (fun n => d ∣ n)).card : ℝ) := by
  simp only [BoundingSieve.multSum, stdSelberg]
  rw [Finset.card_filter]
  push_cast
  rfl

/-- The per-divisor remainder of the standard sieve is at most `1` in absolute value. -/
theorem rem_stdSelberg_abs_le_one (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (d : ℕ) (hd : 1 ≤ d) :
    |(stdSelberg N M hM z hz).rem d| ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hms : (stdSelberg N M hM z hz).multSum d = ((1 + N / d : ℕ) : ℝ) := by
    rw [multSum_stdSelberg, card_filter_dvd]
  have hN : (N : ℝ) = (d : ℝ) * (N / d : ℕ) + ((N % d : ℕ) : ℝ) := by
    have h := Nat.div_add_mod N d
    have h' : (N : ℝ) = ((d * (N / d) + N % d : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have hcomp : (stdSelberg N M hM z hz).rem d
      = 1 - ((N % d : ℕ) : ℝ) / d - 1 / d := by
    have hnu : (stdSelberg N M hM z hz).nu d = ((d : ℝ))⁻¹ := by
      simp [stdSelberg, nuInv_apply]
    have htot : (stdSelberg N M hM z hz).totalMass = (N : ℝ) + 1 := by
      simp [stdSelberg]
    calc (stdSelberg N M hM z hz).rem d
        = (stdSelberg N M hM z hz).multSum d
            - (stdSelberg N M hM z hz).nu d * (stdSelberg N M hM z hz).totalMass := rfl
      _ = 1 - ((N % d : ℕ) : ℝ) / d - 1 / d := by
        rw [hms, hnu, htot, hN]
        push_cast
        field_simp
        ring
  have hm_lt : ((N % d : ℕ) : ℝ) < d := by
    have h := Nat.mod_lt N (show 0 < d by omega)
    exact_mod_cast h
  have h1 : ((N % d : ℕ) : ℝ) / d < 1 := by
    rw [div_lt_one hd0]
    exact hm_lt
  have hle : (1 : ℝ) / (d : ℝ) ≤ 1 := by
    have h := one_div_le_one_div_of_le (a := (1 : ℝ)) (b := (d : ℝ)) one_pos
      (by exact_mod_cast hd)
    simpa [one_div] using h
  have hm_nonneg : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hd0)
  have hd_inv : (0 : ℝ) < 1 / d := one_div_pos.mpr hd0
  rw [hcomp, abs_le]
  constructor <;> linarith

/-- For any coefficient family bounded by `1`, the error term is at most `#divisors M`. -/
theorem errSum_le_card_divisors (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (muPlus : ℕ → ℝ) (hμ : ∀ d, |muPlus d| ≤ 1) (_hM0 : M ≠ 0) :
    (stdSelberg N M hM z hz).errSum muPlus ≤ (M.divisors.card : ℝ) := by
  have hterm : ∀ d ∈ M.divisors,
      |muPlus d| * |(stdSelberg N M hM z hz).rem d| ≤ 1 := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hr := rem_stdSelberg_abs_le_one N M hM z hz d hd1
    have hmul := mul_le_mul (hμ d) hr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using hmul
  calc (stdSelberg N M hM z hz).errSum muPlus
      = ∑ d ∈ M.divisors, |muPlus d| * |(stdSelberg N M hM z hz).rem d| := rfl
    _ ≤ ∑ _d ∈ M.divisors, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (M.divisors.card : ℝ) := by simp

/-- Concrete form of the Λ² sieve bound: the only error term is the divisor count. -/
theorem stdSelberg_lambdaSquared_bound_concrete (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (w : ℕ → ℝ) (hw : w 1 = 1)
    (hw1 : ∀ d, |BoundingSieve.lambdaSquared w d| ≤ 1) (hM0 : M ≠ 0) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared w)
        + (M.divisors.card : ℝ) := by
  refine le_trans (stdSelberg_lambdaSquared_bound N M hM z hz w hw) ?_
  linarith [errSum_le_card_divisors N M hM z hz (BoundingSieve.lambdaSquared w) hw1 hM0]

/-- General error bound: `errSum μ⁺` is at most the sum of the absolute coefficients.
No hypothesis on the size of `μ⁺` — this is the form that applies to Λ² weights, whose
coefficients are *not* bounded by `1` (at `d = M` they equal `3 ^ ω(M)`). -/
theorem errSum_le_sum_abs (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (muPlus : ℕ → ℝ) :
    (stdSelberg N M hM z hz).errSum muPlus ≤ ∑ d ∈ M.divisors, |muPlus d| := by
  simp only [BoundingSieve.errSum]
  refine Finset.sum_le_sum ?_
  intro d hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hle := rem_stdSelberg_abs_le_one N M hM z hz d hd1
  have := mul_le_mul_of_nonneg_left hle (abs_nonneg (muPlus d))
  simpa using this

/-- Unconditional form of the Λ² bound: the error term is the sum of the absolute
`λ²`-coefficients. (For the optimal weights this sum is `≥ 1`, so the divisor-count
bound below does *not* apply to it.) -/
theorem stdSelberg_lambdaSquared_bound_general (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared w)
        + ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d| := by
  refine le_trans (stdSelberg_lambdaSquared_bound N M hM z hz w hw) ?_
  linarith [errSum_le_sum_abs N M hM z hz (BoundingSieve.lambdaSquared w)]

/-- Crude but unconditional bound: the `λ²` coefficients of any weight family with
`|w| ≤ 1` sum to at most `τ(M)³`. (For `wStar` the true size is `4^ω(M) = τ(M)²`.) -/
theorem sum_abs_lambdaSquared_le_cube (M : ℕ) (w : ℕ → ℝ) (hw : ∀ d, |w d| ≤ 1) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d|
      ≤ ((M.divisors.card : ℕ) : ℝ) ^ 3 := by
  have hsub : ∀ d ∈ M.divisors, d.divisors.card ≤ M.divisors.card := by
    intro d hd
    refine Finset.card_le_card ?_
    intro e he
    exact Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hd).2 (Nat.mem_divisors.mp hd).1 he
  have hpair : ∀ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d|
      ≤ ((M.divisors.card : ℕ) : ℝ) ^ 2 := by
    intro d hd
    have hdc : ((d.divisors.card : ℕ) : ℝ) ≤ ((M.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast hsub d hd
    have hnn : (0 : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [BoundingSieve.lambdaSquared]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have h1 : ∀ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
        (if d = d1.lcm d2 then w d1 * w d2 else 0)| ≤ ((d.divisors.card : ℕ) : ℝ) := by
      intro d1 _
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h2 : ∀ d2 ∈ d.divisors,
          |(if d = d1.lcm d2 then w d1 * w d2 else 0)| ≤ 1 := by
        intro d2 _
        split_ifs with h
        · have hw1 : |w d1| ≤ 1 := hw d1
          have hw2 : |w d2| ≤ 1 := hw d2
          rw [abs_mul]
          simpa using mul_le_mul hw1 hw2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
        · simp
      calc ∑ d2 ∈ d.divisors, |(if d = d1.lcm d2 then w d1 * w d2 else 0)|
          ≤ ∑ _d2 ∈ d.divisors, (1 : ℝ) := Finset.sum_le_sum h2
        _ = ((d.divisors.card : ℕ) : ℝ) := by simp [Finset.sum_const]
    calc ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
          (if d = d1.lcm d2 then w d1 * w d2 else 0)|
        ≤ ∑ _d1 ∈ d.divisors, ((d.divisors.card : ℕ) : ℝ) := Finset.sum_le_sum h1
      _ = ((d.divisors.card : ℕ) : ℝ) * ((d.divisors.card : ℕ) : ℝ) := by
        simp [Finset.sum_const]
      _ ≤ ((M.divisors.card : ℕ) : ℝ) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul hdc hdc hnn (by linarith)
  calc ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d|
      ≤ ∑ _d ∈ M.divisors, ((M.divisors.card : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum hpair
    _ = ((M.divisors.card : ℕ) : ℝ) * (((M.divisors.card : ℕ) : ℝ) ^ 2) := by
      simp [Finset.sum_const]
    _ = ((M.divisors.card : ℕ) : ℝ) ^ 3 := by ring


/-- Off the divisors of `M` the optimal weight `wStar` vanishes: no `k ∣ M` is a multiple of `d`. -/
theorem wStar_eq_zero_of_not_dvd (M : ℕ) (G : ℝ) {d : ℕ} (hd : ¬ d ∣ M) :
    wStar M G d = 0 := by
  have h0 : ∀ k ∈ M.divisors,
      (if d ∣ k then (moebius (k / d) : ℝ) * (moebius k : ℝ) / (Nat.totient k : ℝ) else 0) = 0 := by
    intro k hk
    split_ifs with hdk
    · exact absurd (dvd_trans hdk (Nat.mem_divisors.mp hk).1) hd
    · rfl
  simp only [wStar]
  rw [Finset.sum_eq_zero h0]
  ring

/-- Hence the optimal weight is bounded by one off the divisors. -/
theorem wStar_abs_le_one_of_not_dvd (M : ℕ) (G : ℝ) {d : ℕ} (hd : ¬ d ∣ M) :
    |wStar M G d| ≤ 1 := by
  rw [wStar_eq_zero_of_not_dvd M G hd]
  norm_num

/-- Reindexing the divisors of `M` that are multiples of `d` by the divisors of `M / d`. -/
lemma sum_multiples_divisors {M d : ℕ} (hM : M ≠ 0) (hd : d ∣ M) (f : ℕ → ℝ) :
    ∑ k ∈ M.divisors.filter (fun k => d ∣ k), f k
      = ∑ m ∈ (M / d).divisors, f (d * m) := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hM)).ne'
  have hdp : 0 < d := Nat.pos_of_ne_zero hd0
  have hMd0 : M / d ≠ 0 := by
    obtain ⟨c, rfl⟩ := hd
    rw [Nat.mul_div_right c hdp]
    rintro rfl
    exact hM (Nat.mul_zero d)
  refine Finset.sum_bij' (fun k _ => k / d) (fun m _ => d * m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkM, hdk⟩ := Finset.mem_filter.mp hk
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hkM).1
    refine Nat.mem_divisors.mpr ⟨?_, hMd0⟩
    have hkc : k * c / d = k / d * c := by
      have hk' : k = k / d * d := (Nat.div_mul_cancel hdk).symm
      conv_lhs => rw [hk']
      rw [mul_comm (k / d) d, mul_assoc, Nat.mul_div_right _ hdp]
    rw [hkc]
    exact dvd_mul_right _ _
  · intro m hm
    obtain ⟨hmd, _⟩ := Nat.mem_divisors.mp hm
    obtain ⟨s, hs⟩ := hmd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hM⟩, dvd_mul_right _ _⟩
    refine ⟨s, ?_⟩
    rw [← Nat.div_mul_cancel hd, hs]; ring
  · intro k hk
    obtain ⟨_, hdk⟩ := Finset.mem_filter.mp hk
    rw [mul_comm, Nat.div_mul_cancel hdk]
  · intro m _
    rw [Nat.mul_div_right m hdp]
  · intro k hk
    obtain ⟨_, hdk⟩ := Finset.mem_filter.mp hk
    rw [show d * (k / d) = k by rw [mul_comm, Nat.div_mul_cancel hdk]]

lemma moebius_mul_of_coprime {d m : ℕ} (h : Nat.Coprime d m) :
    (moebius (d * m) : ℝ) = (moebius d : ℝ) * (moebius m : ℝ) := by
  have h' := isMultiplicative_moebius.map_mul_of_coprime h
  exact_mod_cast h'

lemma totient_mul_of_coprime {d m : ℕ} (h : Nat.Coprime d m) :
    (Nat.totient (d * m) : ℝ) = (Nat.totient d : ℝ) * (Nat.totient m : ℝ) := by
  rw [Nat.totient_mul h]
  push_cast
  ring

lemma wStar_eq_filter_sum (M : ℕ) (G : ℝ) (d : ℕ) :
    wStar M G d = (d : ℝ) / G *
      ∑ k ∈ M.divisors.filter (fun k => d ∣ k),
        (moebius (k / d) : ℝ) * (moebius k : ℝ) / (Nat.totient k : ℝ) := by
  simp only [wStar]
  congr 1
  rw [Finset.sum_filter]

lemma totient_eq_mul_prod_factors_real (n : ℕ) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at h'
  exact h'

lemma G_eq_inv_prod {M : ℕ} (hM : Squarefree M) (hM0 : M ≠ 0) :
    (∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
      = (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ := by
  have h := inv_sum_moebius_sq_div_eq_prod M hM hM0
  rw [← h, inv_inv]

lemma prod_primeFactors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∏ p ∈ (a * b).primeFactors, (1 - ((p : ℝ))⁻¹)
      = (∏ p ∈ a.primeFactors, (1 - ((p : ℝ))⁻¹))
        * (∏ p ∈ b.primeFactors, (1 - ((p : ℝ))⁻¹)) := by
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

lemma one_sub_inv_prime_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - ((p : ℝ))⁻¹ := by
  have h2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h3 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
  linarith

lemma prod_one_sub_inv_ne_zero {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, (1 - ((p : ℝ))⁻¹) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro p hp
  exact ne_of_gt (one_sub_inv_prime_pos (hs p hp))

lemma G_mul_totient {d : ℕ} :
    (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ * (Nat.totient d : ℝ) = d := by
  have hprod : ∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹) ≠ 0 :=
    prod_one_sub_inv_ne_zero (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [totient_eq_mul_prod_factors_real d]
  calc (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ *
        (↑d * ∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))
      = ↑d * ((∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ *
          ∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹)) := by ring
    _ = ↑d := by rw [inv_mul_cancel₀ hprod, mul_one]

theorem wStar_eq_moebius (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    {d : ℕ} (hd : d ∈ M.divisors) : wStar M G d = (moebius d : ℝ) := by
  obtain ⟨hddvd, -⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hM0 (Nat.eq_zero_of_zero_dvd hddvd)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  set R := M / d with hRdef
  have hRd : R * d = M := Nat.div_mul_cancel hddvd
  have hR0 : R ≠ 0 := by intro h; rw [h, zero_mul] at hRd; exact hM0 hRd.symm
  have hsq : Squarefree (d * R) := by rw [mul_comm, hRd]; exact hM
  have hcop : Nat.Coprime d R := (Nat.squarefree_mul_iff.mp hsq).left
  have hsd : Squarefree d := (Nat.squarefree_mul_iff.mp hsq).right.left
  have hsR : Squarefree R := (Nat.squarefree_mul_iff.mp hsq).right.right
  have hPd : (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 :=
    prod_one_sub_inv_ne_zero (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hPR : (∏ p ∈ R.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 :=
    prod_one_sub_inv_ne_zero (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hGd : (∑ l ∈ d.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
      = (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ := G_eq_inv_prod hsd hd0
  have hGR : (∑ m ∈ R.divisors, (moebius m : ℝ) * (moebius m : ℝ) / (Nat.totient m : ℝ))
      = (∏ p ∈ R.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ := by
    rw [← G_eq_inv_prod hsR hR0]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [wStar_eq_filter_sum, sum_multiples_divisors hM0 hddvd]
  have hstep : ∑ m ∈ R.divisors, (moebius ((d * m) / d) : ℝ) * (moebius (d * m) : ℝ) / (Nat.totient (d * m) : ℝ)
      = (moebius d : ℝ) / (Nat.totient d : ℝ) *
          ∑ m ∈ R.divisors, ((moebius m : ℝ) * (moebius m : ℝ) / (Nat.totient m : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 (Nat.pos_of_ne_zero hR0)).ne'
    have hmd : (d * m) / d = m := Nat.mul_div_right m hdpos
    have hc : Nat.Coprime d m := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hm)
    rw [hmd, moebius_mul_of_coprime hc, totient_mul_of_coprime hc]
    ring
  rw [hstep, hGR]
  have hprodM : (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹))
      = (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))
        * (∏ p ∈ R.primeFactors, (1 - ((p : ℝ))⁻¹)) := by
    have hMeq : M = d * R := by rw [← hRd, mul_comm]
    rw [hMeq, prod_primeFactors_mul_coprime hcop]
  have hGval : G = (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹
      * (∏ p ∈ R.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ := by
    rw [hG, G_eq_inv_prod hM hM0, hprodM, mul_inv]
  rw [hGval, totient_eq_mul_prod_factors_real d]
  have hdcast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  field_simp [hPd, hPR, hdcast]

lemma moebius_abs_le_one (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := d)
  exact_mod_cast h

/-- The optimal weight `wStar` is exactly the Möbius function on the divisors of `M`. -/
theorem wStar_abs_le_one (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (d : ℕ) : |wStar M G d| ≤ 1 := by
  by_cases hd : d ∈ M.divisors
  · rw [wStar_eq_moebius M hM hM0 G hG hd]
    exact moebius_abs_le_one d
  · exact wStar_abs_le_one_of_not_dvd M G (fun hdiv => hd (Nat.mem_divisors.mpr ⟨hdiv, hM0⟩))

/-- With the optimal weight the Selberg error term is at most `τ(M)^3`. -/
theorem sum_abs_lambdaSquared_wStar_le_cube (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (wStar M G) d| ≤ ((M.divisors.card : ℕ) : ℝ) ^ 3 :=
  sum_abs_lambdaSquared_le_cube M (wStar M G) (fun d => wStar_abs_le_one M hM hM0 G hG d)

/-- On the first divisor the optimal weight equals one, so it is an admissible weight. -/
theorem wStar_one (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    wStar M G 1 = 1 := by
  rw [wStar_eq_moebius M hM hM0 G hG (Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩)]
  norm_num [ArithmeticFunction.moebius_apply_one]

/-- The Λ² sieve with the optimal weight: the error term is at most τ(M)^3. -/
theorem stdSelberg_lambdaSquared_bound_wStar (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hM0 : M ≠ 0) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G))
        + ((M.divisors.card : ℕ) : ℝ) ^ 3 := by
  refine le_trans (stdSelberg_lambdaSquared_bound_general N M hM z hz (wStar M G)
    (wStar_one M hM hM0 G hG)) ?_
  linarith [sum_abs_lambdaSquared_wStar_le_cube M hM hM0 G hG]

/-- `λ² w d` is bounded by the sum over all pairs `(d₁,d₂)` of divisors of `M` with
`lcm d₁ d₂ = d`. -/
lemma abs_lambdaSquared_le_pairSum {M : ℕ} (hM0 : M ≠ 0) {d : ℕ} (hd : d ∈ M.divisors)
    (w : ℕ → ℝ) :
    |BoundingSieve.lambdaSquared w d|
      ≤ ∑ d1 ∈ M.divisors, ∑ d2 ∈ M.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
  have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM0)).ne'
  have hsub : d.divisors ⊆ M.divisors := Nat.divisors_subset_of_dvd hM0 hdvd
  classical
  rw [BoundingSieve.lambdaSquared]
  calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then w d1 * w d2 else 0)|
      ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then w d1 * w d2 else 0)| :=
        Finset.abs_sum_le_sum_abs (s := d.divisors) (f := fun d1 : ℕ => ∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then w d1 * w d2 else 0))
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
        refine Finset.sum_le_sum fun d1 _ => ?_
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) := by
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
        split_ifs with h
        · rw [abs_mul]
        · rfl
    _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ M.divisors,
          (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) := by
        refine Finset.sum_congr rfl fun d1 _ => ?_
        refine Finset.sum_subset hsub ?_
        intro d2 _ hd2
        have hnot : ¬ d2 ∣ d := fun hdiv =>
          hd2 (Nat.mem_divisors.mpr ⟨hdiv, hd0⟩)
        have hl : Nat.lcm d1 d2 ≠ d := fun heq => hnot (heq ▸ Nat.dvd_lcm_right d1 d2)
        rw [ite_eq_right (fun (h : d = Nat.lcm d1 d2) => hl h.symm)]
    _ = ∑ d1 ∈ M.divisors, ∑ d2 ∈ M.divisors,
          (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) := by
        refine Finset.sum_subset hsub ?_
        intro d1 _ hd1
        have hnot : ¬ d1 ∣ d := fun hdiv =>
          hd1 (Nat.mem_divisors.mpr ⟨hdiv, hd0⟩)
        apply Finset.sum_eq_zero
        intro d2 _
        have hl : Nat.lcm d1 d2 ≠ d := fun heq => hnot (heq ▸ Nat.dvd_lcm_left d1 d2)
        rw [ite_eq_right (fun (h : d = Nat.lcm d1 d2) => hl h.symm)]

/-- Summing the pair bound over `d ∣ M` counts every pair of divisors exactly once. -/
lemma sum_abs_lambdaSquared_le_sq (M : ℕ) (hM0 : M ≠ 0) (w : ℕ → ℝ) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d|
      ≤ (∑ d ∈ M.divisors, |w d|) ^ 2 := by
  classical
  calc ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d|
      ≤ ∑ d ∈ M.divisors, ∑ d1 ∈ M.divisors, ∑ d2 ∈ M.divisors,
          (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) := by
        refine Finset.sum_le_sum fun d hd =>
          abs_lambdaSquared_le_pairSum hM0 hd w
    _ = ∑ d1 ∈ M.divisors, ∑ d2 ∈ M.divisors, |w d1| * |w d2| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        rw [Finset.sum_ite_eq' M.divisors (Nat.lcm d1 d2) (fun d => |w d1| * |w d2|)]
        split_ifs with hmem
        · rfl
        · exfalso
          exact hmem (Nat.mem_divisors.mpr
            ⟨Nat.lcm_dvd (Nat.mem_divisors.mp ‹d1 ∈ M.divisors›).1
              (Nat.mem_divisors.mp ‹d2 ∈ M.divisors›).1, hM0⟩)
    _ = (∑ d ∈ M.divisors, |w d|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- `Σ |w|` is at most the number of terms when `|w| ≤ 1`. -/
lemma sum_abs_le_card_of_abs_le_one {M : ℕ} (w : ℕ → ℝ) (hw : ∀ d, |w d| ≤ 1) :
    ∑ d ∈ M.divisors, |w d| ≤ ((M.divisors.card : ℕ) : ℝ) := by
  calc ∑ d ∈ M.divisors, |w d| ≤ ∑ _d ∈ M.divisors, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => hw d
    _ = ((M.divisors.card : ℕ) : ℝ) := by simp

/-- With the optimal weight the Selberg error term is at most `τ(M)^2`. -/
theorem sum_abs_lambdaSquared_wStar_le_sq (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (wStar M G) d|
      ≤ ((M.divisors.card : ℕ) : ℝ) ^ 2 := by
  refine le_trans (sum_abs_lambdaSquared_le_sq M hM0 (wStar M G)) ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun d _ => abs_nonneg _) ?_ 2
  exact sum_abs_le_card_of_abs_le_one _ fun d => wStar_abs_le_one M hM hM0 G hG d

/-- The Λ² sieve with the optimal weight: the error term is at most `τ(M)^2`. -/
theorem stdSelberg_lambdaSquared_bound_wStar_sq (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hM0 : M ≠ 0) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G))
        + ((M.divisors.card : ℕ) : ℝ) ^ 2 := by
  refine le_trans (stdSelberg_lambdaSquared_bound_general N M hM z hz (wStar M G)
    (wStar_one M hM hM0 G hG)) ?_
  linarith [sum_abs_lambdaSquared_wStar_le_sq M hM hM0 G hG]


/-- Splitting the divisors of `p * e` when `p` is a prime not dividing `e`. -/
lemma divisors_mul_prime {p e : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e) :
    (p * e).divisors = e.divisors ∪ e.divisors.image (fun x => p * x) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hpe (dvd_zero p)
  have hpe0 : p * e ≠ 0 := mul_ne_zero hp.ne_zero he0
  ext x
  constructor
  · intro hx
    have hx' : x ∣ p * e := (Nat.mem_divisors.mp hx).1
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hpx : p ∣ x
    · right
      obtain ⟨y, rfl⟩ := hpx
      refine ⟨y, ?_, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, he0⟩
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hx'
    · left
      refine Nat.mem_divisors.mpr ⟨?_, he0⟩
      have hcop : Nat.Coprime x p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx).symm
      have hx'' : x ∣ e * p := by rwa [Nat.mul_comm] at hx'
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop hx''
  · intro hx
    rw [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with h | ⟨y, hy, rfl⟩
    · exact Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp h).1 p, hpe0⟩
    · exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hy).1, hpe0⟩

/-- Double counting: the divisor sums of `λ²(μ)` and of `μ` agree. -/
lemma sum_lambdaSquared_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, BoundingSieve.lambdaSquared (fun m => (μ m : ℝ)) d
      = (∑ d ∈ n.divisors, (μ d : ℝ)) ^ 2 := by
  classical
  rcases eq_or_ne n 0 with rfl | h0
  · rw [Nat.divisors_zero, Finset.sum_empty, Finset.sum_empty]
    norm_num
  have hsub : ∀ d ∈ n.divisors, d.divisors ⊆ n.divisors := fun d hd =>
    Nat.divisors_subset_of_dvd h0 (Nat.mem_divisors.mp hd).1
  have hne : ∀ d ∈ n.divisors, d ≠ 0 := fun d hd =>
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero h0)).ne'
  calc ∑ d ∈ n.divisors, BoundingSieve.lambdaSquared (fun m => (μ m : ℝ)) d
      = ∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then (μ d1 : ℝ) * (μ d2 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [BoundingSieve.lambdaSquared]
    _ = ∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ n.divisors,
          (if d = Nat.lcm d1 d2 then (μ d1 : ℝ) * (μ d2 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_congr rfl fun d1 _ => ?_
        refine Finset.sum_subset (hsub d hd) ?_
        intro d2 _ hd2
        have hnot : ¬ d2 ∣ d := fun hdiv =>
          hd2 (Nat.mem_divisors.mpr ⟨hdiv, hne d hd⟩)
        have hl : Nat.lcm d1 d2 ≠ d := fun heq => hnot (heq ▸ Nat.dvd_lcm_right d1 d2)
        rw [ite_eq_right (fun (h : d = Nat.lcm d1 d2) => hl h.symm)]
    _ = ∑ d ∈ n.divisors, ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
          (if d = Nat.lcm d1 d2 then (μ d1 : ℝ) * (μ d2 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset (hsub d hd) ?_
        intro d1 _ hd1
        have hnot : ¬ d1 ∣ d := fun hdiv =>
          hd1 (Nat.mem_divisors.mpr ⟨hdiv, hne d hd⟩)
        refine Finset.sum_eq_zero fun d2 _ => ?_
        have hl : Nat.lcm d1 d2 ≠ d := fun heq => hnot (heq ▸ Nat.dvd_lcm_left d1 d2)
        rw [ite_eq_right (fun (h : d = Nat.lcm d1 d2) => hl h.symm)]
    _ = ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, (μ d1 : ℝ) * (μ d2 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        rw [Finset.sum_ite_eq' n.divisors (Nat.lcm d1 d2)
          (fun d => (μ d1 : ℝ) * (μ d2 : ℝ))]
        split_ifs with hmem
        · rfl
        · exfalso
          exact hmem (Nat.mem_divisors.mpr
            ⟨Nat.lcm_dvd (Nat.mem_divisors.mp ‹d1 ∈ n.divisors›).1
              (Nat.mem_divisors.mp ‹d2 ∈ n.divisors›).1, h0⟩)
    _ = (∑ d ∈ n.divisors, (μ d : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- Divisor sums of `λ²(μ)` equal `[n = 1]`. -/
lemma sum_lambdaSquared_moebius_eq_ite {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, BoundingSieve.lambdaSquared (fun m => (μ m : ℝ)) d
      = if n = 1 then 1 else 0 := by
  rw [sum_lambdaSquared_moebius, sum_moebius_divisors_eq_ite n hn]
  split_ifs with h
  · norm_num
  · norm_num

/-- **The identity `λ²(μ) = μ`**, by Möbius inversion.  This is what turns the
`Λ²` error term of the sieve into `τ(M)` instead of `τ(M)²`. -/
theorem lambdaSquared_moebius_eq (n : ℕ) :
    BoundingSieve.lambdaSquared (fun m => (μ m : ℝ)) n = (μ n : ℝ) := by
  rcases eq_or_ne n 0 with h0 | h0
  · subst h0
    rw [BoundingSieve.lambdaSquared, Nat.divisors_zero, Finset.sum_empty]
    simp
  · have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
        (f := fun m => BoundingSieve.lambdaSquared (fun k => (μ k : ℝ)) m)
        (g := fun m => if m = 1 then 1 else 0)).mp
        (fun m hm => sum_lambdaSquared_moebius_eq_ite (ne_of_gt hm))
    rw [← key n (Nat.pos_of_ne_zero h0)]
    rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℝ) * if b = 1 then 1 else 0)]
    have hfn : (μ n : ℝ) * (if n / n = 1 then 1 else 0) = (μ n : ℝ) := by
      have h1 : n / n = 1 := Nat.div_self (Nat.pos_of_ne_zero h0)
      simp [h1]
    rw [← hfn]
    refine @Finset.sum_eq_single ℕ ℝ _ n.divisors (fun i => (μ i : ℝ) * (if n / i = 1 then 1 else 0)) n ?_ ?_
    · intro i hi hid
      have hdiv : i ∣ n := (Nat.mem_divisors.mp hi).1
      have hni : n / i ≠ 1 := by
        intro h1
        have hni' : n = i := by
          calc n = n / i * i := (Nat.div_mul_cancel hdiv).symm
            _ = 1 * i := by rw [h1]
            _ = i := one_mul i
        exact hid hni'.symm
      simp [hni]
    · intro hns
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, h0⟩) hns

/-- Pointwise `λ²(w*)` equals `λ²(μ)` on the divisors of a squarefree `M`. -/
lemma lambdaSquared_wStar_eq_moebius_on_divisors (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    ∀ d ∈ M.divisors,
      BoundingSieve.lambdaSquared (wStar M G) d
        = BoundingSieve.lambdaSquared (fun m => (μ m : ℝ)) d := by
  intro d hd
  have hdM : d ∣ M := (Nat.mem_divisors.mp hd).1
  rw [BoundingSieve.lambdaSquared, BoundingSieve.lambdaSquared]
  refine Finset.sum_congr rfl (fun d1 h1 => Finset.sum_congr rfl (fun d2 h2 => ?_))
  have h1M : d1 ∈ M.divisors :=
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h1).1.trans hdM, hM0⟩
  have h2M : d2 ∈ M.divisors :=
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h2).1.trans hdM, hM0⟩
  rw [wStar_eq_moebius M hM hM0 G hG h1M, wStar_eq_moebius M hM hM0 G hG h2M]

/-- The `Λ²` error term with the optimal weights is at most `τ(M)`. -/
theorem sum_abs_lambdaSquared_wStar_le_card (M : ℕ) (hM : Squarefree M) (hM0 : M ≠ 0) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (wStar M G) d|
      ≤ ((M.divisors.card : ℕ) : ℝ) := by
  have hstep : ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (wStar M G) d|
      = ∑ _d ∈ M.divisors, (1 : ℝ) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [lambdaSquared_wStar_eq_moebius_on_divisors M hM hM0 G hG d hd, lambdaSquared_moebius_eq]
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
    have hsq : Squarefree d := Squarefree.squarefree_of_dvd hdvd hM
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq]
    norm_num
  rw [hstep]
  simp

/-- The Λ² sieve with the optimal weight: the error term is at most `τ(M)`. -/
theorem stdSelberg_lambdaSquared_bound_wStar_card (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hM0 : M ≠ 0) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G))
        + ((M.divisors.card : ℕ) : ℝ) := by
  refine le_trans (stdSelberg_lambdaSquared_bound_general N M hM z hz (wStar M G)
    (wStar_one M hM hM0 G hG)) ?_
  linarith [sum_abs_lambdaSquared_wStar_le_card M hM hM0 G hG]


/-- The reciprocal of `G` is the Euler product `∏_{p|M}(1 − 1/p)`. -/
theorem inv_G_eq_prod {M : ℕ} (hM : Squarefree M) (hM0 : M ≠ 0) {G : ℝ}
    (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ)) :
    (1 : ℝ) / G = ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
  have hGprod : G = (∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ := by
    rw [hG, G_eq_inv_prod hM hM0]
  rw [hGprod, one_div, inv_inv]

/-- The Λ² main term is at least the Euler product `∏_{p|M}(1 − 1/p)`, so the
Λ² sieve bound has exactly the shape of the fundamental lemma. -/
theorem stdSelberg_mainSum_ge_prod (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (G : ℝ) (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hGpos : 0 < G) :
    ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)
      ≤ (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G)) := by
  rw [← inv_G_eq_prod hM (Squarefree.ne_zero hM) hG]
  exact stdSelberg_mainSum_ge_inv_G_uncond N M hM z hz G hG hGpos

/-- The fully assembled Λ² bound in fundamental-lemma shape:
`siftedSum ≤ (N+1)·mainSum + τ(M)` together with `mainSum ≥ ∏_{p|M}(1 − 1/p)`. -/
theorem stdSelberg_lambdaSquared_bound_final (N M : ℕ) (hM : Squarefree M) (z : ℝ) (hz : 1 ≤ z)
    (G : ℝ) (hG : G = ∑ l ∈ M.divisors, (moebius l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hM0 : M ≠ 0) (hGpos : 0 < G) :
    (stdSelberg N M hM z hz).siftedSum
        ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum
            (BoundingSieve.lambdaSquared (wStar M G)) + ((M.divisors.card : ℕ) : ℝ)
      ∧ ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)
          ≤ (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (wStar M G)) :=
  ⟨stdSelberg_lambdaSquared_bound_wStar_card N M hM z hz G hG hM0,
   stdSelberg_mainSum_ge_prod N M hM z hz G hG hGpos⟩


/-! ### The classical Selberg weights `λ_d = μ(d)·log(z/d)/log z` (`d ≤ z`)

The `λ²`-formalisation above is abstract in the weight family `w`.  This section instantiates
it at the weights actually used in the Selberg method: `λ_d = μ(d)·log(z/d)/log z` for
`d ≤ z` and `0` beyond.  They satisfy `λ_1 = 1`, so the `λ²` sieve bound applies with no
further hypotheses on `M` (the truncation at the level `z` is built into the weights). -/

/-- The classical Selberg weights: `λ_d = μ(d)·log(z/d)/log z` when `1 ≤ d ≤ z`, and `0`
otherwise (in particular `λ_0 = 0`). -/
noncomputable def selbergLam (z : ℝ) (d : ℕ) : ℝ :=
  if d = 0 ∨ z < (d : ℝ) then 0 else (μ d : ℝ) * Real.log (z / d) / Real.log z

lemma selbergLam_zero (z : ℝ) : selbergLam z 0 = 0 := by
  unfold selbergLam
  rw [ite_eq_left (Or.inl rfl)]

lemma selbergLam_eq_zero_of_lt {z : ℝ} {d : ℕ} (hd : z < (d : ℝ)) : selbergLam z d = 0 := by
  unfold selbergLam
  rw [ite_eq_left (Or.inr hd)]

/-- On the level: `λ_d = μ(d)·log(z/d)/log z`. -/
lemma selbergLam_eq {z : ℝ} {d : ℕ} (hd : d ≠ 0) (hdz : (d : ℝ) ≤ z) :
    selbergLam z d = (μ d : ℝ) * Real.log (z / d) / Real.log z := by
  unfold selbergLam
  rw [ite_eq_right]
  push Not
  exact ⟨hd, hdz⟩

/-- The normalising condition `λ_1 = 1`, which is all the `λ²` sieve bound needs. -/
lemma selbergLam_one {z : ℝ} (hz : 1 < z) : selbergLam z 1 = 1 := by
  have hz0 : (0 : ℝ) < z := by linarith
  have hlog : Real.log z ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hz0 (by linarith)
  have hmu : (μ 1 : ℝ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]; norm_num
  have h1 : ¬ ((1 : ℕ) = 0 ∨ z < ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    push Not
    exact ⟨by norm_num, by linarith⟩
  unfold selbergLam
  rw [ite_eq_right h1, Nat.cast_one, div_one, hmu, one_mul]
  exact div_self hlog

/-- The Selberg sieve upper bound at the classical weights.  The error term is the sum of the
absolute `λ²`-coefficients over `M.divisors`; the main term is the `λ²`-quadratic form of
`selbergLam z`. -/
theorem stdSelberg_lambdaSquared_bound_selberg (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (hz1 : 1 < z) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (selbergLam z))
        + ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (selbergLam z) d| :=
  stdSelberg_lambdaSquared_bound_general N M hM z hz (selbergLam z) (selbergLam_one hz1)

/-- The classical Selberg weights are bounded by `1` in absolute value: `|λ_d| ≤ 1`. -/
lemma abs_selbergLam_le_one {z : ℝ} (hz : 1 < z) (d : ℕ) : |selbergLam z d| ≤ 1 := by
  by_cases hbad : d = 0 ∨ z < (d : ℝ)
  · rw [selbergLam, ite_eq_left hbad, abs_zero]
    norm_num
  · rw [selbergLam, ite_eq_right hbad, abs_div, abs_mul]
    have hzpos : (0 : ℝ) < z := by linarith
    have hlogpos : 0 < Real.log z := Real.log_pos hz
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hbad (Or.inl rfl)
    have hdz : (d : ℝ) ≤ z := not_lt.mp fun h => hbad (Or.inr h)
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have : 0 < d := Nat.pos_of_ne_zero hd0
      exact_mod_cast this
    have hratio_pos : 0 < z / d := div_pos hzpos hdpos
    have hratio_le : z / d ≤ z := by
      rw [div_le_iff₀ hdpos]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        have h1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
        exact_mod_cast h1
      nlinarith
    have hone_le : (1 : ℝ) ≤ z / d := by
      rw [le_div_iff₀ hdpos]
      simpa using hdz
    have hlogd_nonneg : 0 ≤ Real.log (z / d) := Real.log_nonneg hone_le
    have hlogd_le : Real.log (z / d) ≤ Real.log z := Real.log_le_log hratio_pos hratio_le
    have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [abs_of_nonneg hlogd_nonneg, abs_of_pos hlogpos, div_le_one hlogpos]
    calc |((μ d : ℤ) : ℝ)| * Real.log (z / d)
        ≤ 1 * Real.log z := mul_le_mul hmu hlogd_le hlogd_nonneg (by norm_num)
      _ = Real.log z := by ring

/-- Hence the total `λ²`-coefficient mass of the classical weights is at most `τ(M)³`. -/
lemma sum_abs_lambdaSquared_selbergLe (M : ℕ) {z : ℝ} (hz : 1 < z) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (selbergLam z) d|
      ≤ ((M.divisors.card : ℕ) : ℝ) ^ 3 :=
  sum_abs_lambdaSquared_le_cube M (selbergLam z) (fun d => abs_selbergLam_le_one hz d)

/-- The Selberg sieve bound at the classical weights with an explicit error `τ(M)³`: this is
the level-truncated counterpart of `stdSelberg_lambdaSquared_bound_wStar`. -/
theorem stdSelberg_lambdaSquared_bound_selberg_cube (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (hz1 : 1 < z) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (selbergLam z))
        + ((M.divisors.card : ℕ) : ℝ) ^ 3 := by
  refine le_trans (stdSelberg_lambdaSquared_bound_selberg N M hM z hz hz1) ?_
  linarith [sum_abs_lambdaSquared_selbergLe (M := M) hz1]

/-- The `λ²` coefficients of the classical Selberg weights vanish above `z²`: the level
truncation `λ_d = 0` for `d > z` makes every non-zero term of `λ²` sit below `z²`. -/
lemma lambdaSquared_selbergLam_eq_zero_of_lt {z : ℝ} (hz : 0 ≤ z) {d : ℕ}
    (hd : z * z < (d : ℝ)) :
    BoundingSieve.lambdaSquared (selbergLam z) d = 0 := by
  unfold BoundingSieve.lambdaSquared
  refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun d2 _ => ?_
  by_cases hlcm : d = Nat.lcm d1 d2
  · rw [ite_eq_left hlcm]
    by_cases h1 : selbergLam z d1 = 0
    · simp [h1]
    · by_cases h2 : selbergLam z d2 = 0
      · simp [h2]
      · exfalso
        have hd1z : (d1 : ℝ) ≤ z := by
          by_contra hlt
          exact h1 (selbergLam_eq_zero_of_lt (not_le.mp hlt))
        have hd2z : (d2 : ℝ) ≤ z := by
          by_contra hlt
          exact h2 (selbergLam_eq_zero_of_lt (not_le.mp hlt))
        have hprod : (d1 : ℝ) * (d2 : ℝ) ≤ z * z :=
          mul_le_mul hd1z hd2z (Nat.cast_nonneg d2) hz
        have hlcm_nat : Nat.lcm d1 d2 ≤ d1 * d2 := by
          rcases Nat.eq_zero_or_pos (d1 * d2) with h0 | hpos
          · have hz' : d1 = 0 ∨ d2 = 0 := Nat.mul_eq_zero.mp h0
            rcases hz' with h | h <;> simp [h]
          · exact Nat.le_of_dvd hpos (Nat.lcm_dvd_mul d1 d2)
        have hdle : ((d : ℕ) : ℝ) ≤ (d1 : ℝ) * (d2 : ℝ) := by
          rw [hlcm]
          have hcast : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≤ ((d1 * d2 : ℕ) : ℝ) := by
            exact_mod_cast hlcm_nat
          simpa using hcast
        linarith
  · rw [ite_eq_right hlcm]

/-- Consequently the `λ²`-coefficient mass of the classical weights only involves the divisors
below `z²`. -/
theorem sum_abs_lambdaSquared_selberg_support (M : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (selbergLam z) d|
      = ∑ d ∈ M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z * z),
          |BoundingSieve.lambdaSquared (selbergLam z) d| := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_ |>.symm
  intro x hx hnot
  have hlt : z * z < (x : ℝ) := not_le.mp fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
  rw [lambdaSquared_selbergLam_eq_zero_of_lt hz hlt, abs_zero]


/-- The fundamental lemma, classical form: with the optimal Selberg weight the number of
integers in [0, N] coprime to a squarefree M is at most
(N + 1) * ∏_{p | M}(1 - 1/p) + tau(M).

This is the fully unconditional end point: the sieve counts primes up to N (take M the
product of primes up to z), the main term is the Euler product and the error is the
divisor count. -/
theorem card_coprime_le_prod_add_card_divisors (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (G : ℝ)
    (hG : G = ∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ))
    (hM0 : M ≠ 0) (hG0 : G ≠ 0) :
    (((Finset.range (N + 1)).filter (fun n => M.Coprime n)).card : ℝ)
      ≤ ((N : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)
          + ((M.divisors.card : ℕ) : ℝ) := by
  rw [← siftedSum_stdSelberg N M hM z hz]
  refine le_trans (stdSelberg_lambdaSquared_bound_wStar_card N M hM z hz G hG hM0) ?_
  rw [stdSelberg_mainSum_eq_inv_G N M hM z hz G hG hM0 hG0, inv_G_eq_prod hM hM0 hG]


/-- The classical bound in `G`-free form: no auxiliary constant needed. -/
theorem card_coprime_le_prod_add_card_divisors_uncond (N M : ℕ) (hM : Squarefree M)
    (z : ℝ) (hz : 1 ≤ z) (hM0 : M ≠ 0) :
    (((Finset.range (N + 1)).filter (fun n => M.Coprime n)).card : ℝ)
      ≤ ((N : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹)
          + ((M.divisors.card : ℕ) : ℝ) := by
  have hG0 : (∑ l ∈ M.divisors, (μ l : ℝ) ^ 2 / (Nat.totient l : ℝ)) ≠ 0 := by
    rw [G_eq_inv_prod hM hM0]
    exact inv_ne_zero (prod_one_sub_inv_ne_zero (fun p hp => Nat.prime_of_mem_primeFactors hp))
  exact card_coprime_le_prod_add_card_divisors N M hM z hz _ rfl hM0 hG0

/-- A prime larger than `z` is coprime to the product of the primes up to `z`. -/
theorem coprime_prod_primesLE {q z : ℕ} (hq : q.Prime) (hz : z < q) :
    Nat.Coprime ((Nat.primesLE z).prod id) q := by
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.mp hp
  have hlt : p < q := lt_of_le_of_lt hpz hz
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hdvd
  have hle : q ≤ p := Nat.le_of_dvd hpp.pos hdvd
  omega

/-- Primes in `(z, N]` are among the integers in `[0, N]` coprime to `∏_{p ≤ z} p`. -/
theorem filter_primes_subset_filter_coprime (N z : ℕ) :
    ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ z < p))
      ⊆ (Finset.range (N + 1)).filter (fun n => ((Nat.primesLE z).prod id).Coprime n) := by
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1, coprime_prod_primesLE hn.2.1 hn.2.2⟩

/-- The Selberg sieve bounds the number of primes in `(z, N]`: the classical
`pi(N) - pi(z) <= (N + 1) * prod_{p <= z} (1 - 1/p) + tau(M)` upper bound. -/
theorem card_primes_lt_le_prod_add_card_divisors (N z : ℕ) (hz : 1 ≤ z) :
    (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ z < p)).card : ℝ)
      ≤ ((N : ℝ) + 1) * ∏ p ∈ Nat.primesLE z, (1 - ((p : ℝ))⁻¹)
          + ((((Nat.primesLE z).prod id).divisors.card : ℕ) : ℝ) := by
  have hM0 : (Nat.primesLE z).prod id ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 ?_
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2.ne_zero
  have hpf : ((Nat.primesLE z).prod id).primeFactors = Nat.primesLE z :=
    Nat.primeFactors_prod (fun p hp => (Nat.mem_primesLE.mp hp).2)
  have hM : Squarefree ((Nat.primesLE z).prod id) := by
    have h := Nat.squarefree_prod_primeFactors ((Nat.primesLE z).prod id)
    rwa [hpf] at h
  have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hbound := card_coprime_le_prod_add_card_divisors_uncond N _ hM (z : ℝ) hzr hM0
  rw [hpf] at hbound
  have hcard : (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ z < p)).card : ℝ)
      ≤ (((Finset.range (N + 1)).filter
          (fun n => ((Nat.primesLE z).prod id).Coprime n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (filter_primes_subset_filter_coprime N z)
  exact le_trans hcard hbound

/-- The number of divisors of a squarefree `M` is `2 ^ (#primeFactors M)`. -/
lemma card_divisors_of_squarefree {M : ℕ} (hM : Squarefree M) (hM0 : M ≠ 0) :
    M.divisors.card = 2 ^ M.primeFactors.card := by
  rw [Nat.card_divisors hM0]
  have h1 : ∀ p ∈ M.primeFactors, M.factorization p + 1 = 2 := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hM hp' hpd]
  rw [Finset.prod_congr rfl h1, Finset.prod_const]

/-- `tau(prod_{p <= z} p) = 2 ^ pi(z)`. -/
lemma card_divisors_prod_primesLE (z : ℕ) :
    (((Nat.primesLE z).prod id).divisors.card) = 2 ^ (Nat.primesLE z).card := by
  have hM0 : (Nat.primesLE z).prod id ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 ?_
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2.ne_zero
  have hpf : ((Nat.primesLE z).prod id).primeFactors = Nat.primesLE z :=
    Nat.primeFactors_prod (fun p hp => (Nat.mem_primesLE.mp hp).2)
  have hM : Squarefree ((Nat.primesLE z).prod id) := by
    have h := Nat.squarefree_prod_primeFactors ((Nat.primesLE z).prod id)
    rwa [hpf] at h
  rw [card_divisors_of_squarefree hM hM0, hpf]

/-- The primes up to `z` number at most `z`. -/
lemma card_primesLE_le (z : ℕ) : (Nat.primesLE z).card ≤ z := by
  rcases Nat.eq_zero_or_pos z with hz | hz
  · subst hz
    simp [Nat.primesLE]
  · have hsub : Nat.primesLE z ⊆ Finset.Icc 2 z := by
      intro p hp
      have h2 : p.Prime := (Nat.mem_primesLE.mp hp).2
      have h3 : p ≤ z := (Nat.mem_primesLE.mp hp).1
      exact Finset.mem_Icc.mpr ⟨h2.two_le, h3⟩
    have hcard := Finset.card_le_card hsub
    have hIcc : (Finset.Icc 2 z).card = z - 1 := by
      simp only [Nat.card_Icc]
      omega
    calc (Nat.primesLE z).card ≤ (Finset.Icc 2 z).card := hcard
      _ = z - 1 := hIcc
      _ ≤ z := Nat.sub_le _ _

/-- The Selberg `pi` bound with the explicit error term `2 ^ z`:
`pi(N) - pi(z) <= (N + 1) * prod_{p <= z} (1 - 1/p) + 2 ^ z`. -/
theorem card_primes_lt_le_prod_add_pow (N z : ℕ) (hz : 1 ≤ z) :
    (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ z < p)).card : ℝ)
      ≤ ((N : ℝ) + 1) * ∏ p ∈ Nat.primesLE z, (1 - ((p : ℝ))⁻¹) + 2 ^ z := by
  have h := card_primes_lt_le_prod_add_card_divisors N z hz
  have hnat : (((Nat.primesLE z).prod id).divisors.card) ≤ 2 ^ z := by
    rw [card_divisors_prod_primesLE z]
    exact Nat.pow_le_pow_right (by norm_num) (card_primesLE_le z)
  have hcard : ((((Nat.primesLE z).prod id).divisors.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ z := by
    calc ((((Nat.primesLE z).prod id).divisors.card : ℕ) : ℝ) ≤ ((2 ^ z : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = (2 : ℝ) ^ z := by push_cast; ring
  linarith

lemma sum_abs_selbergLam_le_card (M : ℕ) {z : ℝ} (hz : 1 < z) :
    ∑ d ∈ M.divisors, |selbergLam z d| ≤ ((M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z)).card : ℝ) := by
  have hsplit : ∑ d ∈ M.divisors, |selbergLam z d|
      = ∑ d ∈ M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), |selbergLam z d| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_ |>.symm
    intro x hx hnot
    have hlt : z < (x : ℝ) := not_le.mp fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [selbergLam_eq_zero_of_lt hlt, abs_zero]
  rw [hsplit]
  have h1 : ∑ d ∈ M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), |selbergLam z d|
      ≤ ∑ d ∈ M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), (1 : ℝ) :=
    Finset.sum_le_sum fun d _ => abs_selbergLam_le_one hz d
  have h2 : ∑ d ∈ M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), (1 : ℝ)
      = ((M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

lemma card_filter_divisors_le_floor (M : ℕ) (hM0 : M ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    ((M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z)).card : ℝ) ≤ z := by
  have hsub : M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z) ⊆ Finset.Icc 1 (Nat.floor z) := by
    intro d hd
    have hdM : d ∈ M.divisors := (Finset.mem_filter.mp hd).1
    have hdz : (d : ℝ) ≤ z := (Finset.mem_filter.mp hd).2
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hdM).1
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM0)
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hdz⟩
  have hcard := Finset.card_le_card hsub
  have hIcc : (Finset.Icc 1 (Nat.floor z)).card = Nat.floor z := by
    simp only [Nat.card_Icc]
    omega
  have hfloor : ((Nat.floor z : ℕ) : ℝ) ≤ z := Nat.floor_le hz
  calc ((M.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z)).card : ℝ)
      ≤ ((Finset.Icc 1 (Nat.floor z)).card : ℝ) := by exact_mod_cast hcard
    _ = ((Nat.floor z : ℕ) : ℝ) := by rw [hIcc]
    _ ≤ z := hfloor

lemma sum_abs_selbergLam_le (M : ℕ) (hM0 : M ≠ 0) {z : ℝ} (hz : 1 < z) :
    ∑ d ∈ M.divisors, |selbergLam z d| ≤ z := by
  have hz0 : (0 : ℝ) ≤ z := le_of_lt (by linarith)
  exact le_trans (sum_abs_selbergLam_le_card M hz)
    (card_filter_divisors_le_floor M hM0 hz0)

theorem sum_abs_lambdaSquared_selberg_le_sq (M : ℕ) (hM0 : M ≠ 0) {z : ℝ} (hz : 1 < z) :
    ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared (selbergLam z) d| ≤ z * z := by
  have hz0 : (0 : ℝ) ≤ z := le_of_lt (by linarith)
  have h1 := sum_abs_lambdaSquared_le_sq M hM0 (selbergLam z)
  have h2 := sum_abs_selbergLam_le M hM0 hz
  have h3 : (0 : ℝ) ≤ ∑ d ∈ M.divisors, |selbergLam z d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [h1, h2, h3, hz0]

theorem stdSelberg_lambdaSquared_bound_selberg_sq (N M : ℕ) (hM : Squarefree M) (z : ℝ)
    (hz : 1 ≤ z) (hz1 : 1 < z) (hM0 : M ≠ 0) :
    (stdSelberg N M hM z hz).siftedSum
      ≤ ((N : ℝ) + 1) * (stdSelberg N M hM z hz).mainSum (BoundingSieve.lambdaSquared (selbergLam z))
        + z * z := by
  refine le_trans (stdSelberg_lambdaSquared_bound_selberg N M hM z hz hz1) ?_
  linarith [sum_abs_lambdaSquared_selberg_le_sq M hM0 hz1]

/-! ### A concrete Chebyshev-type bound for `pi(N)`

Instantiating the sieve bound at `z = 7` yields the fully explicit estimate
`pi(N) <= (8/35) * (N + 1) + 20` for every `N`: the classical Chebyshev/Brun step
(the density of the primes is at most any `prod_{p <= z}(1 - 1/p)`, plus a bounded
error), with all constants made concrete. -/

/-- The primes up to `7`. -/
theorem primesLE_seven : Nat.primesLE 7 = {2, 3, 5, 7} := by decide

/-- The Euler product up to `7` is `8/35`. -/
theorem prod_inv_primesLE_seven :
    (∏ p ∈ Nat.primesLE 7, (1 - ((p : ℝ))⁻¹)) = 8 / 35 := by
  rw [primesLE_seven]
  norm_num [Finset.prod_insert]

/-- Splitting `pi(N)` into the primes `<= 7` and those `> 7`. -/
theorem card_primesLE_split (N : ℕ) :
    (Nat.primesLE N).card
      = ((Nat.primesLE N).filter (fun p => p ≤ 7)).card
        + ((Nat.primesLE N).filter (fun p => 7 < p)).card := by
  have h := (Finset.card_filter_add_card_filter_not (s := Nat.primesLE N) (p := fun p => p ≤ 7)).symm
  have h2 : (Nat.primesLE N).filter (fun p => ¬ p ≤ 7)
      = (Nat.primesLE N).filter (fun p => 7 < p) := by
    refine Finset.filter_congr ?_
    intro p _
    simp [not_le]
  rw [h2] at h
  exact h

/-- For `7 ≤ N` the primes up to `N` that are `<= 7` are exactly the primes up to `7`. -/
theorem filter_primesLE_le_seven {N : ℕ} (hN : 7 ≤ N) :
    (Nat.primesLE N).filter (fun p => p ≤ 7) = Nat.primesLE 7 := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN, hp⟩, hp7⟩
    exact ⟨hp7, hp⟩
  · rintro ⟨hp7, hp⟩
    exact ⟨⟨hp7.trans hN, hp⟩, hp7⟩

/-- The primes up to `N` that are `> 7`, viewed as a filter on `range (N+1)`. -/
theorem filter_primesLE_gt_seven (N : ℕ) :
    (Nat.primesLE N).filter (fun p => 7 < p)
      = (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 7 < p) := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range]
  constructor
  · rintro ⟨⟨hpN, hp⟩, h7⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp, h7⟩
  · rintro ⟨hN1, hp, h7⟩
    exact ⟨⟨Nat.le_of_lt_succ hN1, hp⟩, h7⟩

/-- `tau(prod_{p <= 7} p) = 16`. -/
theorem card_divisors_prod_primesLE_seven :
    ((((Nat.primesLE 7).prod id).divisors.card : ℕ) : ℝ) = 16 := by
  have hc : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by decide
  rw [card_divisors_prod_primesLE 7, primesLE_seven, hc]
  norm_num

/-- **Chebyshev-type bound with explicit constants**:
the number of primes `<= N` is at most `(8/35) * (N + 1) + 20`. -/
theorem card_primesLE_le_chebyshev (N : ℕ) :
    ((Nat.primesLE N).card : ℝ) ≤ 8 / 35 * ((N : ℝ) + 1) + 20 := by
  rcases Nat.lt_or_ge N 7 with hN | hN
  · have h1 : (Nat.primesLE N).card ≤ N := card_primesLE_le N
    have hNle : (N : ℝ) ≤ 6 := by
      exact_mod_cast (Nat.le_of_lt_succ hN : N ≤ 6)
    have h2 : (N : ℝ) ≤ 8 / 35 * ((N : ℝ) + 1) + 20 := by nlinarith
    have h3 : ((Nat.primesLE N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  · have hsplit := card_primesLE_split N
    have hseven := filter_primesLE_le_seven hN
    have hgt := filter_primesLE_gt_seven N
    have hbound := card_primes_lt_le_prod_add_card_divisors N 7 (by norm_num)
    rw [← hgt] at hbound
    rw [prod_inv_primesLE_seven, card_divisors_prod_primesLE_seven] at hbound
    have hcard : (Nat.primesLE N).card
        = 4 + ((Nat.primesLE N).filter (fun p => 7 < p)).card := by
      rw [hsplit, hseven, primesLE_seven]
      norm_num
    have hcardR : (((Nat.primesLE N).card : ℕ) : ℝ)
        = 4 + (((Nat.primesLE N).filter (fun p => 7 < p)).card : ℝ) := by
      rw [hcard]
      push_cast
      ring
    linarith

end SelbergApp

end GoldbachCircleToolkit
