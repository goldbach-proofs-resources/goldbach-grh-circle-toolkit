import Mathlib

/-!
# Determinant normalization on a congruence lattice

On the lattice N ∣ y - c*x, the map (x,y) ↦ (x,(y-c*x)/N) is an exact
integer change of coordinates when N ≠ 0. It divides every determinant by N,
preserves finite cardinalities and arbitrary joint weights, and preserves
primitive vectors when their first coordinate is coprime to N.

A coprime pivot constructs a common slope for any family whose determinants
with the pivot are divisible by N. No smallness assumption on N is used.
The transformed support must still be retained; these identities do not
provide a cancellation estimate or turn a skew strip into a rectangular box.
-/

namespace GoldbachCircleToolkit.DeterminantLatticeCompression

open Finset
open scoped Classical

abbrev Point := ℤ × ℤ

def det (p q : Point) : ℤ := p.1*q.2-p.2*q.1

def InLattice (N c : ℤ) (p : Point) : Prop := N ∣ p.2-c*p.1

def expand (N c : ℤ) (p : Point) : Point := (p.1,c*p.1+N*p.2)

def compress (N c : ℤ) (p : Point) : Point := (p.1,(p.2-c*p.1)/N)

theorem inLattice_expand (N c : ℤ) (p : Point) : InLattice N c (expand N c p) := by
  refine ⟨p.2, ?_⟩
  dsimp [InLattice, expand]
  ring

theorem expand_compress (N c : ℤ) (hN : N ≠ 0) (p : Point)
    (hp : InLattice N c p) : expand N c (compress N c p) = p := by
  obtain ⟨z, hz⟩ := hp
  apply Prod.ext
  · rfl
  · change c*p.1+N*((p.2-c*p.1)/N) = p.2
    rw [hz, Int.mul_ediv_cancel_left z hN]
    linear_combination -hz

theorem compress_expand (N c : ℤ) (hN : N ≠ 0) (p : Point) :
    compress N c (expand N c p) = p := by
  apply Prod.ext
  · rfl
  · change (c*p.1+N*p.2-c*p.1)/N = p.2
    rw [show c*p.1+N*p.2-c*p.1 = N*p.2 by ring, Int.mul_ediv_cancel_left _ hN]

theorem compress_injOn (N c : ℤ) (hN : N ≠ 0) :
    Set.InjOn (compress N c) {p | InLattice N c p} := by
  intro p hp q hq he
  calc
    p = expand N c (compress N c p) := (expand_compress N c hN p hp).symm
    _ = expand N c (compress N c q) := congrArg (expand N c) he
    _ = q := expand_compress N c hN q hq

theorem card_image_compress (N c : ℤ) (hN : N ≠ 0) (S : Finset Point)
    (hS : ∀ p ∈ S, InLattice N c p) : (S.image (compress N c)).card = S.card := by
  apply card_image_iff.mpr
  intro p hp q hq he
  exact compress_injOn N c hN (hS p hp) (hS q hq) he

theorem det_expand (N c : ℤ) (p q : Point) :
    det (expand N c p) (expand N c q) = N*det p q := by
  dsimp [det, expand]
  ring

theorem det_compress (N c : ℤ) (hN : N ≠ 0) (p q : Point)
    (hp : InLattice N c p) (hq : InLattice N c q) :
    det p q = N*det (compress N c p) (compress N c q) := by
  conv_lhs => rw [←expand_compress N c hN p hp, ←expand_compress N c hN q hq]
  exact det_expand N c _ _

theorem normalized_det (N c d : ℤ) (hN : N ≠ 0) (p q : Point)
    (hp : InLattice N c p) (hq : InLattice N c q) (hd : det p q = N*d) :
    det (compress N c p) (compress N c q) = d := by
  apply mul_left_cancel₀ hN
  exact (det_compress N c hN p q hp hq).symm.trans hd

/-- Bezout's identity constructs one slope simultaneously for the entire family. -/
theorem exists_common_slope (N : ℤ) (pivot : Point) (hcop : IsCoprime pivot.1 N)
    (S : Set Point) (hdet : ∀ q ∈ S, N ∣ det pivot q) :
    ∃ c : ℤ, ∀ q ∈ S, InLattice N c q := by
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u*pivot.2, ?_⟩
  intro q hq
  obtain ⟨d, hd⟩ := hdet q hq
  refine ⟨u*d+v*q.2, ?_⟩
  calc
    _ = (u*pivot.1+v*N)*q.2-u*pivot.2*q.1 := by rw [huv]; ring
    _ = u*det pivot q+N*(v*q.2) := by dsimp [det]; ring
    _ = _ := by rw [hd]; ring

theorem primitive_expand_iff (N c : ℤ) (p : Point) (hcop : IsCoprime p.1 N) :
    IsCoprime (expand N c p).1 (expand N c p).2 ↔ IsCoprime p.1 p.2 := by
  change IsCoprime p.1 (c*p.1+N*p.2) ↔ IsCoprime p.1 p.2
  constructor
  · intro h
    exact h.of_mul_add_right_right.of_mul_right_right
  · intro h
    obtain ⟨u, v, huv⟩ := hcop.mul_right h
    exact ⟨u-v*c, v, by linear_combination huv⟩

theorem primitive_compress_iff (N c : ℤ) (hN : N ≠ 0) (p : Point)
    (hp : InLattice N c p) (hcop : IsCoprime p.1 N) :
    IsCoprime (compress N c p).1 (compress N c p).2 ↔ IsCoprime p.1 p.2 := by
  have h := primitive_expand_iff N c (compress N c p) hcop
  rw [expand_compress N c hN p hp] at h
  exact h.symm

theorem sum_compress {E : Type*} [AddCommMonoid E] (N c : ℤ) (hN : N ≠ 0)
    (S : Finset Point) (hS : ∀ p ∈ S, InLattice N c p) (F : Point → E) :
    (∑ p ∈ S.image (compress N c), F (expand N c p)) = ∑ p ∈ S, F p := by
  rw [sum_image]
  · exact sum_congr rfl fun p hp => congrArg F (expand_compress N c hN p (hS p hp))
  · intro p hp q hq he
    exact compress_injOn N c hN (hS p hp) (hS q hq) he

/-- The pair weight can depend jointly on both points, with no factorization. -/
theorem joint_sum_compress {E : Type*} [AddCommMonoid E] (N c : ℤ) (hN : N ≠ 0)
    (S T : Finset Point) (hS : ∀ p ∈ S, InLattice N c p)
    (hT : ∀ q ∈ T, InLattice N c q) (F : Point → Point → E) :
    (∑ p ∈ S.image (compress N c), ∑ q ∈ T.image (compress N c),
      F (expand N c p) (expand N c q)) = ∑ p ∈ S, ∑ q ∈ T, F p q := by
  calc
    _ = ∑ p ∈ S.image (compress N c), ∑ q ∈ T, F (expand N c p) q :=
      sum_congr rfl fun p _ => sum_compress N c hN T hT (F (expand N c p))
    _ = _ := sum_compress N c hN S hS (fun p => ∑ q ∈ T, F p q)

theorem weighted_det_compress (N c : ℤ) (hN : N ≠ 0) (S T : Finset Point)
    (hS : ∀ p ∈ S, InLattice N c p) (hT : ∀ q ∈ T, InLattice N c q)
    (W : Point → Point → ℂ) (K : ℤ → ℂ) :
    (∑ p ∈ S.image (compress N c), ∑ q ∈ T.image (compress N c),
      W (expand N c p) (expand N c q)*K (N*det p q)) =
      ∑ p ∈ S, ∑ q ∈ T, W p q*K (det p q) := by
  simpa only [det_expand] using
    joint_sum_compress N c hN S T hS hT (fun p q => W p q*K (det p q))

end GoldbachCircleToolkit.DeterminantLatticeCompression
