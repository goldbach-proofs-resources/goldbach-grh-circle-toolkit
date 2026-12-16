import GoldbachCircleToolkit.WeightedCrossingKit

/-!
# Interior vertices and sampled obstructions
-/

open Finset GoldbachCircleToolkit.WeightedCrossing

noncomputable section
namespace GoldbachCircleToolkit.WeightedCrossingDemo

/-- One horizontal arc with an additional vertex in its interior. -/
def flat : Chart Unit ℕ ℕ ℕ :=
  ⟨fun _ => (0,0),fun _ => (2,0),fun _ _ => 0,fun _ => 0⟩

def verts : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0)}

theorem flat_valid : Drawn flat verts {()} := by
  constructor
  · simp [flat,verts]
  · simp [flat,Chart.regular]
  · exact fun _ _ _ _ _ _ => Subsingleton.elim _ _
  intro a _ b _ _ h
  exact (lt_irrefl 0 h).elim

theorem touching : (1,0) ∈ verts ∧ flat.ht () 1=0 ∧
    (flat.src ()).1 < 1 ∧ 1 < (flat.dst ()).1 := by
  simp [flat,verts]

theorem nonuniform (p : ℕ × ℕ → ℝ) (unit : ∀ x ∈ verts,0 ≤ p x ∧ p x ≤ 1) :
    p (0,0)*p (2,0) ≤ 3*(∑ v ∈ verts,p v) := by
  have bnd : Blocks flat {()} ∅ := by
    rintro a _ b _ ⟨x,_,⟨_,_,h⟩,_⟩
    exact (lt_irrefl 0 h).elim
  simpa [flat] using weighted flat_valid bnd (empty_subset _) p unit

/-- The four-endpoint case makes the exponent in the crossing lemma explicit. -/
theorem four_vertices {ι X Y R : Type*} [LinearOrder X] [LinearOrder Y] [LinearOrder R]
    {d : Chart ι X Y R} {V : Finset (X × Y)} {E : Finset ι} {B : Finset (ι × ι)}
    (h : Drawn d V E) (bnd : Blocks d E B) (sub : B ⊆ E ×ˢ E)
    (endpoints : ∀ p ∈ B,(d.support p).card=4)
    {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    E.card*s^2 ≤ 3*(V.card*s)+B.card*s^4 := by
  have u := uniform h bnd sub s lo hi
  have eq : (∑ p ∈ B,s^(d.support p).card) = ∑ _ ∈ B,s^4 := by
    exact sum_congr rfl fun p hp => by rw [endpoints p hp]
  simpa only [eq,sum_const,nsmul_eq_mul] using u

end GoldbachCircleToolkit.WeightedCrossingDemo
