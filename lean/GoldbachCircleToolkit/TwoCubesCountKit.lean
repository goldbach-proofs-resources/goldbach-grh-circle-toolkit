import Mathlib
import GoldbachCircleToolkit.CubicPairSumFiberKit

/-!
# TwoCubesCountKit — Two-cubes representation count `#{(a,b) ∈ ℕ₊² : a³+b³=v} ≤ 2τ(v)`

Pure-Mathlib formalization of the pointwise divisor bound for ordered positive solutions of
`a ^ 3 + b ^ 3 = v` (`v > 0`).

Main results:
- `GoldbachCircleToolkit.TwoCubesCountKit.solPairs`: the finite set of ordered positive pairs.
- `GoldbachCircleToolkit.TwoCubesCountKit.rep2_cubes_le_twoTau`: `(solPairs v).card ≤ 2 * (Nat.divisors v).card`.

Proof route: the sum `d = a + b` divides `v` by the sum-of-cubes factorisation; the fibre over a
fixed `d` has at most two elements by `CubicPairSumFiber.sum_fiber_le_two`.
Summing over the positive divisors gives the explicit bound.
-/

namespace GoldbachCircleToolkit
namespace TwoCubesCountKit

def solPairs (v : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 v ×ˢ Finset.Icc 1 v).filter (fun p => p.1 ^ 3 + p.2 ^ 3 = v)

private lemma mem_solPairs (v a b : ℕ) :
    ((a, b) ∈ solPairs v) ↔ (1 ≤ a ∧ a ≤ v ∧ 1 ≤ b ∧ b ≤ v ∧ a ^ 3 + b ^ 3 = v) := by
  simp only [solPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma mem_solPairs_prod (v : ℕ) (x : ℕ × ℕ) :
    (x ∈ solPairs v) ↔ (1 ≤ x.1 ∧ x.1 ≤ v ∧ 1 ≤ x.2 ∧ x.2 ≤ v ∧ x.1 ^ 3 + x.2 ^ 3 = v) := by
  cases x with
  | mk a b => exact mem_solPairs v a b

/-- If `a^3 + b^3 = v`, then `a + b` divides `v` in `N`. -/
private lemma add_dvd_cubes (v a b : ℕ) (hsum : a ^ 3 + b ^ 3 = v) : a + b ∣ v := by
  -- `(a+b) * (a^2 + b^2 - a*b) = a^3 + b^3`; `a*b ≤ a^2 + b^2` keeps the subtraction in `N`.
  have hab : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith
  have hc : ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) := by
    rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hprod : ((a + b : ℕ) : ℤ) * ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ)
      = (a : ℤ) ^ 3 + (b : ℤ) ^ 3 := by
    rw [Nat.cast_add, hc]
    ring
  have hsumz : (v : ℤ) = (a : ℤ) ^ 3 + (b : ℤ) ^ 3 := by
    rw [← hsum, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  have hdvd : ((a + b : ℕ) : ℤ) ∣ ((v : ℕ) : ℤ) :=
    ⟨((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ), hsumz.trans hprod.symm⟩
  exact_mod_cast hdvd

private theorem rep2_fiber_le_two (v d : ℕ) :
    ((solPairs v).filter (fun p => p.1 + p.2 = d)).card ≤ 2 := by
  classical
  let F := (solPairs v).filter (fun p => p.1 + p.2 = d)
  by_cases hd : d = 0
  · have hempty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
      have hpos := (mem_solPairs_prod v p).mp hp
      omega
    simp [← show F = (solPairs v).filter (fun p => p.1 + p.2 = d) from rfl, hempty]
  let e : (ℕ × ℕ) ↪ (ℤ × ℤ) :=
    ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), by
      intro p q h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change (p.1 : ℤ) = (q.1 : ℤ) at h1
      change (p.2 : ℤ) = (q.2 : ℤ) at h2
      exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)⟩
  have hcard : (F.map e).card ≤ 2 := by
    apply CubicPairSumFiber.sum_fiber_le_two (lam := 0) (s := (d : ℤ)) (D := (v : ℤ))
    · exact_mod_cast hd
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      have h := (Finset.mem_filter.mp hq).2
      change (q.1 : ℤ) + (q.2 : ℤ) = (d : ℤ)
      exact_mod_cast h
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      have h := (mem_solPairs_prod v q).mp (Finset.mem_filter.mp hq).1
      have hc : (q.1 : ℤ) ^ 3 + (q.2 : ℤ) ^ 3 = (v : ℤ) := by exact_mod_cast h.2.2.2.2
      change ((q.1 : ℤ) + (q.2 : ℤ)) * CubicPairSumFiber.cubicQuad 0 q.1 q.2 = _
      rw [← hc]
      unfold CubicPairSumFiber.cubicQuad
      ring
  simpa [F] using hcard

/-- **Headline (unconditional).** For `0 < v`, the number of ordered positive pairs `(a, b)` with
`a^3 + b^3 = v` is at most `2 * (Nat.divisors v).card`. -/
theorem rep2_cubes_le_twoTau (v : ℕ) (hv : 0 < v) :
    (solPairs v).card ≤ 2 * (Nat.divisors v).card := by
  classical
  set F := solPairs v with hF
  set f : ℕ × ℕ → ℕ := fun p => p.1 + p.2 with hf
  have hsubset : F.image f ⊆ Nat.divisors v := by
    intro d hd
    rw [Nat.mem_divisors]
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    rw [mem_solPairs] at hp
    obtain ⟨_, _, _, _, hsum⟩ := hp
    exact ⟨add_dvd_cubes v p.1 p.2 hsum, by omega⟩
  have hcard : F.card = (Nat.divisors v).sum (fun d => (F.filter (fun p => f p = d)).card) :=
    Finset.card_eq_sum_card_fiberwise (fun a ha => hsubset (Finset.mem_image_of_mem f ha))
  calc F.card
      = (Nat.divisors v).sum (fun d => (F.filter (fun p => f p = d)).card) := hcard
    _ ≤ (Nat.divisors v).sum (fun _ => 2) :=
        Finset.sum_le_sum (fun d _ => by simpa [hf] using rep2_fiber_le_two v d)
    _ = 2 * (Nat.divisors v).card := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

end TwoCubesCountKit
end GoldbachCircleToolkit
