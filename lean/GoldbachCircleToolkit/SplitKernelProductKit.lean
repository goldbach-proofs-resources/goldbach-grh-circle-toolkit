/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

/-!
# Recover a direct product from a kernel coordinate

The first map need not be onto its codomain. The second map must extend to
the whole group, and its restriction to the first kernel must be bijective.
`bijective_pair_iff` characterizes this condition and `splitEquiv` gives the
resulting group isomorphism. Refactored from a fixed-subgroup splitting argument.
-/

namespace GoldbachCircleToolkit.SplitKernelProduct

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Testing a pair of homomorphisms on a single kernel suffices, even for
noncommutative groups. The first coordinate is restricted to its image. -/
theorem bijective_pair_iff (f : G →* H) (g : G →* K) :
    Function.Bijective (f.rangeRestrict.prod g) ↔
      Function.Bijective (g.comp f.ker.subtype) := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y he
      apply Subtype.ext
      apply hi
      exact Prod.ext (Subtype.ext ((f.mem_ker.mp x.property).trans
        (f.mem_ker.mp y.property).symm)) he
    intro k
    obtain ⟨x,hx⟩ := hs (1,k)
    exact ⟨⟨x,f.mem_ker.mpr (congrArg (fun p : f.range × K => p.1.val) hx)⟩,
      congrArg Prod.snd hx⟩
  rintro ⟨hi,hs⟩
  constructor
  · intro x y he
    have h₁ : f x = f y := congrArg (fun p : f.range × K => p.1.val) he
    have h₂ : g x = g y := congrArg Prod.snd he
    let z : f.ker := ⟨x / y,f.mem_ker.mpr (by rw [map_div,h₁,div_self'])⟩
    have hz : z = 1 := by
      apply hi
      rw [map_one]
      change g (x / y) = 1
      rw [map_div,h₂,div_self']
    exact div_eq_one.mp (congrArg Subtype.val hz)
  rintro ⟨y,k⟩
  obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
  obtain ⟨z,hz⟩ := hs ((g x)⁻¹ * k)
  change g z.val = (g x)⁻¹ * k at hz
  refine ⟨x*z.val,Prod.ext (Subtype.ext ?_) ?_⟩
  · change f (x*z.val) = f x
    rw [map_mul,f.mem_ker.mp z.property,mul_one]
  change g (x*z.val) = k
  rw [map_mul,hz,mul_inv_cancel_left]

/-- The forward map takes the two specified coordinates. -/
noncomputable def splitEquiv (f : G →* H) (g : G →* K)
    (h : Function.Bijective (g.comp f.ker.subtype)) : G ≃* f.range × K :=
  MulEquiv.ofBijective _ ((bijective_pair_iff f g).mpr h)

/-- Every fiber of the first map has a unique element with a prescribed
second coordinate. In particular, taking `k = 1` selects a normalized lift. -/
theorem unique_lift (f : G →* H) (g : G →* K)
    (h : Function.Bijective (g.comp f.ker.subtype)) (y : f.range) (k : K) :
    ∃! x, f x = y.val ∧ g x = k := by
  let e := splitEquiv f g h
  have he := e.apply_symm_apply (y,k)
  refine ⟨e.symm (y,k),⟨congrArg (fun p : f.range × K => p.1.val) he,
    congrArg Prod.snd he⟩,?_⟩
  rintro x ⟨hf,hg⟩
  exact e.injective ((show e x = (y,k) from Prod.ext (Subtype.ext hf) hg).trans he.symm)

end GoldbachCircleToolkit.SplitKernelProduct
