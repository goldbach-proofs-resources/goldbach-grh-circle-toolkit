import GoldbachCircleToolkit.PopularSumGraphKit

/-!
# A sample inside a sum graph

A vertex may be named by many elements of a finite sample. Select
one set of names and use it for all orders of addition and subtraction.
-/

open Finset GoldbachCircleToolkit.PopularSumGraph
open scoped Pointwise

namespace GoldbachCircleToolkit.PopularSumGraphDemo

variable {G α : Type*} [AddCommGroup G] [DecidableEq G] {D H : Finset G} {j : ℕ}

theorem sample_set (reg : MinDegree D H j) (jp : 0 < j)
    (A : Finset α) (ne : A.Nonempty) (f : α → G) (on : ∀ x ∈ A,f x ∈ D) :
    ∃ S ⊆ A,j*A.card ≤ 2*D.card*S.card ∧
      ∀ B ⊆ S,∀ m n : ℕ,((m • B.image f - n • B.image f).card:ℝ) ≤
        scale D H j ^ (m+n)*D.card := by
  obtain ⟨v,hv,low⟩ := retain_sample reg jp ne on
  refine ⟨_,filter_subset ..,low,?_⟩
  intro B sub m n
  apply growth reg jp hv _ m n
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact (mem_filter.mp (sub hx)).2

theorem three_sums (reg : MinDegree D H j) (jp : 0 < j) (ne : D.Nonempty) :
    ∃ K ⊆ D,j ≤ 2*K.card ∧
      ((2 • K - K).card:ℝ) ≤ (8*(D.card:ℝ)^2*(H.card:ℝ)^3/(j:ℝ)^5)^3 * D.card := by
  obtain ⟨v,hv,lo⟩ := keep_large reg jp ne
  refine ⟨keep D H j v,fun _ h => (adj_mem.mp (mem_filter.mp h).1).1,lo,?_⟩
  simpa only [one_nsmul,scale] using growth reg jp hv (Subset.refl _) 2 1

end GoldbachCircleToolkit.PopularSumGraphDemo
