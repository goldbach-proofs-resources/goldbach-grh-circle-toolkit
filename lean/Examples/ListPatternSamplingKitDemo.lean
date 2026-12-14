import GoldbachCircleToolkit.ListPatternSamplingKit

/-!
# List homomorphisms into a family of directed graphs
-/

open Finset GoldbachCircleToolkit.ListPatterns

namespace GoldbachCircleToolkit.ListPatternSamplingDemo

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- Count missing ordered edges, including missing loops. Every
chosen labelling in a later batch is a homomorphism into each of
the same surviving graphs. -/
theorem common_homomorphisms (H : Finset (ι × ι)) (Z : Finset α)
    (E : α → Finset (β × β)) (C : Finset β) (A : ι → Finset β)
    (k r s : ℝ) (loopless : ∀ e ∈ H,e.1 ≠ e.2)
    (sub : ∀ i,A i ⊆ C) (size : ∀ e ∈ H,k ≤ ((A e.1).card:ℝ)*(A e.2).card)
    (kp : 0 < k) (rp : 0 ≤ r) (sp : 0 ≤ s) (ne : Z.Nonempty)
    (small : s*r*H.card*(∑ z ∈ Z,(((C ×ˢ C) \ E z).card:ℝ)) ≤ k*Z.card) :
    ∃ G ⊆ Fintype.piFinset A,s*((Fintype.piFinset A \ G).card:ℝ) ≤
      ((Fintype.piFinset A).card:ℝ) ∧
      ∀ F ⊆ G,∃ W ⊆ Z, r*((Z \ W).card:ℝ) ≤ F.card*(Z.card:ℝ) ∧
        ∀ x ∈ F,∀ z ∈ W,∀ e ∈ H,(x e.1,x e.2) ∈ E z := by
  classical
  let D (z : α) (y : β × β) : ℝ := if y ∉ E z then 1 else 0
  have pos : ∀ z ∈ Z,∀ y ∈ C ×ˢ C,0 ≤ D z y := by
    intro z _ y _
    unfold D
    split <;> simp
  have count z : (∑ y ∈ C ×ˢ C,D z y) = (((C ×ˢ C) \ E z).card:ℝ) := by
    simp only [D,sum_boole,filter_notMem_eq_sdiff]
  obtain ⟨G,fit,cap,go⟩ :=
    list_sampling loopless sub size kp zero_le_one rp sp ne pos (by simpa only [mul_one,count] using small)
  refine ⟨G,fit,cap,?_⟩
  intro F good
  obtain ⟨W,inc,loss,pass⟩ := go F good
  refine ⟨W,inc,loss,?_⟩
  intro x hx z hz e he
  by_contra no
  simpa [D,no] using pass x hx z hz e he

end GoldbachCircleToolkit.ListPatternSamplingDemo
