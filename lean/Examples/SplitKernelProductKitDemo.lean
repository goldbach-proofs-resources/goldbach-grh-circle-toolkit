/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SplitKernelProductKit

/-! # Untwisting a product coordinate by normalizing its lift -/

namespace GoldbachCircleToolkit.SplitKernelProduct.Demo

/-- Even if the second coordinate is twisted by an arbitrary character,
the normalized lift is unique. We compute its second component explicitly. -/
theorem twistedLiftDemo {G K : Type*} [Group G] [CommGroup K] (χ : G →* K)
    (x : G) (k : K) :
    ∃! z : G × K, z.1 = x ∧ χ z.1 * z.2 = k ∧ z.2 = (χ x)⁻¹ * k := by
  let f := MonoidHom.fst G K
  let g := (χ.comp f) * MonoidHom.snd G K
  have hz (z : f.ker) : z.val.1 = 1 := f.mem_ker.mp z.property
  have he (z : f.ker) : (g.comp f.ker.subtype) z = z.val.2 := by
    change χ z.val.1 * z.val.2 = z.val.2
    rw [hz,map_one,one_mul]
  have hb : Function.Bijective (g.comp f.ker.subtype) := by
    constructor
    · intro z w h
      rw [he,he] at h
      exact Subtype.ext (Prod.ext ((hz z).trans (hz w).symm) h)
    intro a
    let z : f.ker := ⟨(1,a),f.mem_ker.mpr rfl⟩
    exact ⟨z,he z⟩
  obtain ⟨z,⟨h₁,h₂⟩,hu⟩ := unique_lift f g hb (f.rangeRestrict (x,1)) k
  change z.1 = x at h₁
  change χ z.1 * z.2 = k at h₂
  refine ⟨z,⟨h₁,h₂,?_⟩,fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩
  rw [← h₂, h₁, inv_mul_cancel_left]

end GoldbachCircleToolkit.SplitKernelProduct.Demo
