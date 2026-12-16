import GoldbachCircleToolkit.TripleDifferenceMomentKit

/-!
# Oriented pairs from Sidon sets

When the two nonzero difference sets are disjoint, no choice of
a matching is needed for oriented pairs. All triples with p < q
can be used simultaneously.
-/

noncomputable section

namespace GoldbachCircleToolkit.TripleDifferenceMomentDemo

open Finset TripleDifferenceMoment
open scoped Classical

variable {A B T : Finset ℤ} {U : ℝ} {x y : Hit}

def triples (A B : Finset ℤ) :=
  (B ×ˢ A.offDiag).filter fun x => x.2.1 < x.2.2

/-- Within a fixed tag, z determines an ordered pair p < q. -/
theorem fixed_root (sidon : ∀ d : ℤ, d ≠ 0 → (pairs A d).card ≤ 1)
    (hx : x ∈ triples A B) (hy : y ∈ triples A B) (same : tag x = tag y)
    (root : x.1 = y.1) : x = y := by
  obtain ⟨l, lx⟩ := mem_filter.mp hx
  obtain ⟨r, ly⟩ := mem_filter.mp hy
  obtain ⟨p, q, _⟩ := mem_offDiag.mp (mem_product.mp l).2
  obtain ⟨u, v, _⟩ := mem_offDiag.mp (mem_product.mp r).2
  unfold tag value at same
  by_cases eq : x.2.1 = y.2.1
  · exact Prod.ext root (Prod.ext eq (by omega))
  have uniq := card_le_one.mp (sidon _ (sub_ne_zero.mpr eq))
  have h₁ : (x.2.1, y.2.1) ∈ pairs A (x.2.1 - y.2.1) := pairs_mem.mpr ⟨p, u, rfl⟩
  have h₂ : (y.2.2, x.2.2) ∈ pairs A (x.2.1 - y.2.1) :=
    pairs_mem.mpr ⟨v, q, by dsimp; omega⟩
  obtain ⟨e, f⟩ := Prod.mk.inj (uniq _ h₁ _ h₂)
  omega

/-- An endpoint fixed within a tag determines the other two coordinates
when A and B have disjoint nonzero difference sets. -/
theorem fixed_endpoint (sep : Disjoint (rangeDiff A) (rangeDiff B)) (i : Bool)
    (hx : x ∈ triples A B) (hy : y ∈ triples A B) (same : tag x = tag y)
    (eq : endAt i x.2 = endAt i y.2) : x = y := by
  obtain ⟨a, p⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨b, q⟩ := mem_product.mp (mem_filter.mp hy).1
  have both : endAt (!i) x.2 - endAt (!i) y.2 = x.1 - y.1 := by
    unfold tag at same
    rw [rebuild x.2 i, rebuild y.2 i] at same
    omega
  have root : x.1 = y.1 := by
    by_contra ne
    have z := range_mem a b ne
    rw [← both] at z
    have k : endAt (!i) x.2 ≠ endAt (!i) y.2 := by omega
    exact disjoint_left.mp sep (range_mem (end_mem p _) (end_mem q _) k) z
  exact hit_eq root same eq

theorem oriented (left : ∀ d : ℤ, d ≠ 0 → (pairs A d).card ≤ 1)
    (right : ∀ d : ℤ, d ≠ 0 → (pairs B d).card ≤ 1)
    (sep : Disjoint (rangeDiff A) (rangeDiff B))
    (ua : (A.card : ℝ) ≤ U) (ub : (B.card : ℝ) ≤ U)
    (moment : load A (tests B T) ≤ U ^ 4) :
    ∑ t ∈ T, (widths (triples A B) t) ^ 4 ≤
      (harmonic T.card : ℝ) * (7 * B.card * U) ^ 2 := by
  have h := matching (A := A) (B := B) (E := triples A B) (K := 1)
    (fun _ hx => mem_product.mp (mem_filter.mp hx).1) le_rfl
    (fun d hd => by exact_mod_cast left d hd)
    (fun d hd => by exact_mod_cast right d hd)
    (fun _ hx _ hy => fixed_root left hx hy)
    (fun i _ hx _ hy => fixed_endpoint sep i hx hy) ua ub moment
  simpa only [mul_one] using h

end GoldbachCircleToolkit.TripleDifferenceMomentDemo
