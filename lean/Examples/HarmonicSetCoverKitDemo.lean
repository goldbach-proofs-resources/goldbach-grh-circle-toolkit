import GoldbachCircleToolkit.HarmonicSetCoverKit

/-!
# Two applications of the harmonic cover certificate
-/

open Finset
open GoldbachCircleToolkit.HarmonicSetCover

namespace GoldbachCircleToolkit.HarmonicSetCoverDemo

def side (i : Fin 3) : Finset (Fin 3) := univ.erase i

/-- The three two-element subsets cover every point twice.
The harmonic bound and integrality give two sets. -/
theorem triangleDemo :
    ∃ J : Finset (Fin 3),univ ⊆ J.biUnion side ∧ J.card ≤ 2 := by
  have cov : ∀ x ∈ (univ : Finset (Fin 3)),2 ≤ (univ.filter fun i => x ∈ side i).card := by
    decide
  have rank : ∀ i ∈ (univ : Finset (Fin 3)),(univ ∩ side i).card ≤ 2 := by
    decide
  obtain ⟨J,_,on,h⟩ := fractional_card (by decide : 0 < 2) cov rank
  have h₂ : (harmonic 2:ℝ) = 3/2 := by
    norm_num [harmonic,sum_range_succ]
  rw [h₂,card_univ,Fintype.card_fin] at h
  push_cast at h
  have le : (J.card:ℝ) < 3 := by linarith
  refine ⟨J,on,?_⟩
  have bound : J.card < 3 := by exact_mod_cast le
  omega

/-- If each candidate contains at most one required point, fractional
weights need no increase in cost, even for unequal prices. -/
theorem rankOneDemo {α ι : Type*} [DecidableEq α] {I : Finset ι} {U : Finset α}
    {S : ι → Finset α} (p q : ι → ℝ) (hp : ∀ i ∈ I,0 ≤ p i) (qp : ∀ i ∈ I,0 ≤ q i)
    (cov : ∀ x ∈ U,1 ≤ ∑ i ∈ I,if x ∈ S i then q i else 0)
    (rank : ∀ i ∈ I,(U ∩ S i).card ≤ 1) :
    ∃ J ⊆ I,U ⊆ J.biUnion S ∧ ∑ i ∈ J,p i ≤ ∑ i ∈ I,q i*p i := by
  simpa [harmonic] using bounded_rank p q hp qp cov rank

end GoldbachCircleToolkit.HarmonicSetCoverDemo
