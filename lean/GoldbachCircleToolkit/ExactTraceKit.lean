/-
Split a trace at the middle of an exact pair of intertwining maps and evaluate weighted diagonal traces.
Main results include ExactTrace.mid, ExactTrace.diagonal.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

namespace ExactTrace

variable {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An intertwiner has stable image under the target endomorphism. -/
theorem stable (A : Module.End k U) (B : Module.End k V) (f : U →ₗ[k] V)
    (hf : f.comp A = B.comp f) : ∀ x ∈ LinearMap.range f, B x ∈ LinearMap.range f := by
  rintro _ ⟨u,rfl⟩
  exact ⟨A u, DFunLike.congr_fun hf u⟩

/-- Trace of the target endomorphism restricted to the image of the intertwiner. -/
noncomputable def rt (A : Module.End k U) (B : Module.End k V) (f : U →ₗ[k] V)
    (hf : f.comp A = B.comp f) : k :=
  LinearMap.trace k (LinearMap.range f) (B.restrict (stable A B f hf))

theorem mid [FiniteDimensional k V] [FiniteDimensional k W]
    (A : Module.End k U) (B : Module.End k V) (C : Module.End k W)
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (he : LinearMap.range f = LinearMap.ker g)
    (hf : f.comp A = B.comp f) (hg : g.comp B = C.comp g) :
    LinearMap.trace k V B = rt A B f hf + rt B C g hg := by
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have sec (y : LinearMap.range g) : g (s y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs y)
  let q := g.rangeRestrict.comp B
  have hp (v : V) : (B - s.comp q) v ∈ LinearMap.range f := by
    rw [he, LinearMap.mem_ker]
    change g (B v - s (q v)) = 0
    rw [map_sub, sec]
    exact sub_self _
  let p := LinearMap.codRestrict (LinearMap.range f) (B - s.comp q) hp
  have decomp : B = (LinearMap.range f).subtype.comp p + s.comp q := by
    ext v
    exact (sub_add_cancel (B v) (s (q v))).symm
  have left : p.comp (LinearMap.range f).subtype = B.restrict (stable A B f hf) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hq : q x.val = 0 := by
      apply Subtype.ext
      exact LinearMap.mem_ker.mp (he ▸ stable A B f hf x.val x.property)
    change B x.val - s (q x.val) = B x.val
    rw [hq, map_zero, sub_zero]
  have right : q.comp s = C.restrict (stable B C g hg) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change g (B (s y)) = C y.val
    exact (DFunLike.congr_fun hg (s y)).trans (congrArg C (sec y))
  calc
    LinearMap.trace k V B =
        LinearMap.trace k V ((LinearMap.range f).subtype.comp p + s.comp q) :=
      congrArg (LinearMap.trace k V) decomp
    _ = _ := by
      rw [map_add, LinearMap.trace_comp_comm' p, LinearMap.trace_comp_comm' q, left, right]
      rfl

end ExactTrace

namespace ExactTrace

theorem diagonal {k U ι : Type} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (A : Module.End k U) (B : ∀ i, Module.End k (V i)) (w : ι → k)
    (e : U ≃ₗ[k] ((i : ι) → V i)) (he : ∀ x i, e (A x) i = w i • B i (e x i)) :
    LinearMap.trace k U A = ∑ i, w i * LinearMap.trace k (V i) (B i) := by
  classical
  have hA : e.conj A =
      ∑ i, (LinearMap.single k V i).comp ((w i • B i).comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.smul_apply, LinearMap.proj_apply]
    have hx (i : ι) : (e.conj A x) i = w i • B i (x i) := by
      change e (A (e.symm x)) i = _
      rw [he, e.apply_symm_apply]
    simp_rw [← hx]
    exact (LinearMap.sum_single_apply V (e.conj A x)).symm
  rw [← LinearMap.trace_conj' A e, hA, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.comp_id, map_smul, smul_eq_mul]

end ExactTrace

end GoldbachCircleToolkit
