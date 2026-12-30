/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import Mathlib.LinearAlgebra.Prod

/-!
# Splitting a composite kernel along a lift

For maps `V → W → Z`, only the part of the second kernel reached from `V`
needs a lift. The criterion below uses maps into the ambient modules and
characterizes exactly which lifts give product coordinates. The first map
need not be surjective, and no freeness or finiteness assumptions are needed.
-/

namespace GoldbachCircleToolkit.KernelLift

open LinearMap

variable {R A C V W Z : Type*} [Semiring R]
  [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup Z] [Module R Z]
  {f : A →ₗ[R] V} {q : V →ₗ[R] W} {r : W →ₗ[R] Z} {L : C →ₗ[R] V}
  (hf : Function.Injective f) (hq : ker q = range f)
  (hL : Function.Injective (q.comp L)) (him : range (q.comp L) = ker r ⊓ range q)

private theorem kills_left (hq : ker q = range f) (a : A) : q (f a) = 0 := by
  rw [← mem_ker, hq]
  exact f.mem_range_self a

/-- Explicit product coordinates on the composite kernel from a lift of the
intersection of the intermediate kernel with the preceding range. -/
noncomputable def kernelEquiv : (A × C) ≃ₗ[R] ker (r.comp q) := by
  have hmem (x : A × C) : f.coprod L x ∈ ker (r.comp q) := by
    have hm : q (L x.2) ∈ ker r ⊓ range q := him ▸ (q.comp L).mem_range_self x.2
    rw [mem_ker, comp_apply, coprod_apply, map_add, kills_left hq, zero_add]
    exact hm.1
  refine LinearEquiv.ofBijective ((f.coprod L).codRestrict _ hmem) ⟨?_, ?_⟩
  · intro x y h
    have he : f x.1 + L x.2 = f y.1 + L y.2 := congrArg Subtype.val h
    have hc : x.2 = y.2 := hL (by
      simpa only [comp_apply, map_add, kills_left hq, zero_add] using congrArg q he)
    rw [hc] at he
    exact Prod.ext (hf (add_right_cancel he)) hc
  · intro x
    have hm : q x.val ∈ range (q.comp L) := by
      rw [him]
      exact ⟨x.property, q.mem_range_self _⟩
    obtain ⟨c, hc⟩ := hm
    have hd : x.val - L c ∈ range f := by
      rw [← hq, mem_ker, map_sub, ← comp_apply, hc, sub_self]
    obtain ⟨a, ha⟩ := hd
    exact ⟨(a, c), Subtype.ext (eq_sub_iff_add_eq.mp ha)⟩

/-- The forward map adds the left vector and the chosen lift. -/
@[simp] theorem kernel_equiv_apply (x : A × C) :
    (kernelEquiv hf hq hL him x).val = f x.1 + L x.2 := rfl

/-- The intermediate image determines the second coordinate. Subtracting its
lift recovers the first coordinate in the original kernel. -/
theorem kernel_equiv_symm_coordinates (x : ker (r.comp q)) :
    let p := (kernelEquiv hf hq hL him).symm x
    q (L p.2) = q x.val ∧ f p.1 = x.val - L p.2 := by
  let e := kernelEquiv hf hq hL him
  have hx : f (e.symm x).1 + L (e.symm x).2 = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  exact ⟨by simpa only [map_add, kills_left hq, zero_add] using congrArg q hx,
    eq_sub_iff_add_eq.mpr hx⟩

include hf hq in
/-- The range and injectivity conditions on the lifted map are also necessary
for a splitting with the prescribed forward formula. -/
theorem exists_kernel_equiv_iff :
    (∃ e : (A × C) ≃ₗ[R] ker (r.comp q), ∀ x, (e x).val = f x.1 + L x.2) ↔
      Function.Injective (q.comp L) ∧ range (q.comp L) = ker r ⊓ range q := by
  constructor
  · rintro ⟨e, he⟩
    constructor
    · intro c d h
      have hm : L c - L d ∈ range f := by
        rw [← hq, mem_ker, map_sub]
        exact sub_eq_zero.mpr h
      obtain ⟨a, ha⟩ := hm
      have hp : ((0 : A), c) = (a, d) := by
        apply e.injective
        apply Subtype.ext
        rw [he, he]
        simpa only [map_zero, zero_add] using (eq_sub_iff_add_eq.mp ha).symm
      exact congrArg Prod.snd hp
    · apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hx : q (e (0, c)).val ∈ ker r := (e (0, c)).property
        rw [he] at hx
        exact ⟨by simpa using hx, q.mem_range_self _⟩
      · rintro _ ⟨hm, x, rfl⟩
        obtain ⟨p, hp⟩ := e.surjective ⟨x, hm⟩
        have hx : f p.1 + L p.2 = x := (he p).symm.trans (congrArg Subtype.val hp)
        exact ⟨p.2, by simpa only [comp_apply, map_add, kills_left hq, zero_add]
          using congrArg q hx⟩
  · rintro ⟨hi, hr⟩
    exact ⟨kernelEquiv hf hq hi hr, kernel_equiv_apply hf hq hi hr⟩

end GoldbachCircleToolkit.KernelLift
