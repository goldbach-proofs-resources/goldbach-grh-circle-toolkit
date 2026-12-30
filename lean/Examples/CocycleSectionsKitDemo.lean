/- Worked example for CocycleSectionsKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.CocycleSectionsKit

namespace GoldbachCircleToolkitExamples.CocycleSectionsKit
open GoldbachCircleToolkit.CocycleSections

/-- For the regular action, an arbitrary initial vector determines one
section. The normalization at the base point kills the only stabilizer. -/
theorem regularActionDemo {R G V : Type*} [Semiring R] [Group G]
    [AddCommMonoid V] [Module R V] (t : G → G → Module.End R V)
    (h1 : t 1 1 = 1) (hm : ∀ g h j v, t (g*h) j v = t g (h*j) (t h j v))
    (v : V) : ∃! s : G → V, s 1 = v ∧ ∀ g j, t g j (s j) = s (g*j) := by
  have ho (j : G) : ∃ g : G, g • (1 : G) = j := ⟨j,mul_one j⟩
  have hv : v ∈ stabilizerFixed t 1 := by
    intro g hg
    change g * 1 = 1 at hg
    rw [mul_one] at hg
    rw [hg,h1]
    rfl
  obtain ⟨hinj,hsur⟩ := evaluate_bijective t 1 ho hm
  obtain ⟨s,hs⟩ := hsur ⟨v,hv⟩
  have he : s.val 1 = v := congrArg Subtype.val hs
  refine ⟨s.val,⟨he,s.property⟩,?_⟩
  rintro f ⟨hf,hf'⟩
  have h : (⟨f,hf'⟩ : equivariantSections t) = s :=
    hinj (Subtype.ext (hf.trans he.symm))
  exact congrArg Subtype.val h

end GoldbachCircleToolkitExamples.CocycleSectionsKit
