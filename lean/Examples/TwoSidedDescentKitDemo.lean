/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.TwoSidedDescentKit

/-! # A diagonal action with an auxiliary group coordinate -/

namespace GoldbachCircleToolkit.TwoSidedDescent.Demo

/-- Simultaneous left translation of two coordinates leaves the relative
displacement as the complete invariant, even for noncommuting elements.
The independent auxiliary coordinate can be discarded. -/
theorem displacementDemo {G K V : Type*} [Group G] [Group K] (f : G → G → K → V)
    (hl : ∀ a x y t, f (a*x) (a*y) t = f x y t)
    (hr : ∀ x y t k, f x y (t*k) = f x y t) :
    ∃! g : G → V, ∀ x y t, g (x⁻¹*y) = f x y t := by
  let π := MonoidHom.fst (G × G) K
  let diag := ((MonoidHom.id G).prod (MonoidHom.id G)).prod (1 : G →* K)
  let q := fun z : G × G => z.1⁻¹ * z.2
  have hq : ∀ x y, q x = q y ↔ x * y⁻¹ ∈ diag.range.map π := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    change x⁻¹ * y = u⁻¹ * v ↔ (x * u⁻¹,y * v⁻¹) ∈ diag.range.map π
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← mul_inv_eq_iff_eq_mul]
    constructor
    · intro h
      rw [h]
      exact ⟨diag (x * u⁻¹),⟨_,rfl⟩,rfl⟩
    rintro ⟨_,⟨a,rfl⟩,h⟩
    exact (congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)
  have hs : Function.Surjective (q ∘ π) :=
    fun a => ⟨((1,a),1),show (1 : G)⁻¹ * a = a by simp⟩
  let F := fun z : (G × G) × K => f z.1.1 z.1.2 z.2
  have hf : Invariant π diag.range F := by
    constructor
    · rintro _ ⟨a,rfl⟩ ⟨⟨x,y⟩,t⟩
      change f (a*x) (a*y) (1*t) = _
      rw [one_mul]
      exact hl a x y t
    rintro ⟨⟨x,y⟩,t⟩ ⟨z,k⟩ h
    change z = 1 at h
    subst z
    change f (x*1) (y*1) (t*k) = _
    rw [mul_one,mul_one]
    exact hr x y t k
  obtain ⟨g,hg,hu⟩ := unique_descent π diag.range q hq hs F hf
  exact ⟨g,fun x y t => hg ((x,y),t),fun h hh => hu h (fun z => hh z.1.1 z.1.2 z.2)⟩

end GoldbachCircleToolkit.TwoSidedDescent.Demo
