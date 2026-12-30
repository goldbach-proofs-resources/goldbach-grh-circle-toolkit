/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Twisting a character without changing compact restrictions or a
finite-valued observation of the twisting family.
-/

import GoldbachCircleToolkit.DegreeCharacterKit

namespace GoldbachCircleToolkitExamples.DegreeCharacterKit

open GoldbachCircleToolkit.DegreeCharacter

/-- A multiplicative observation need only have finite image on the twist
family. It can have infinite image on the full character group. -/
theorem degreeTwistDemo {G H k ι : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Group H] [Field k] [IsAlgClosed k] [Fintype ι]
    (deg : ι → G →* Multiplicative ℤ) (ho : ∀ j, IsOpen ((deg j).ker : Set G))
    (obs : (G →* kˣ) →* H)
    (hf : (obs '' Set.range (degreeCharacter deg (A := kˣ))).Finite)
    (χ : G →* kˣ) (a : ι → kˣ) :
    let χ' := χ * degreeCharacter deg a
    obs χ' = obs χ ∧ ∀ P : Subgroup G, IsCompact (P : Set G) → ∀ x ∈ P, χ' x = χ x := by
  intro χ'
  let b := obs.comp (degreeCharacter deg)
  have hb : (Set.range b).Finite := by
    apply hf.subset
    rintro _ ⟨p,rfl⟩
    exact ⟨_,Set.mem_range_self p,rfl⟩
  constructor
  · change obs (χ * degreeCharacter deg a) = _
    have he : obs (degreeCharacter deg a) = 1 :=
      DFunLike.congr_fun (torus_eq_one_of_finite_range b hb) a
    rw [map_mul,he,mul_one]
  intro P hp x hx
  have he := MonoidHom.mem_ker.mp (compact_le_ker deg a ho P hp hx)
  exact (congrArg (χ x * ·) he).trans (mul_one _)

end GoldbachCircleToolkitExamples.DegreeCharacterKit
