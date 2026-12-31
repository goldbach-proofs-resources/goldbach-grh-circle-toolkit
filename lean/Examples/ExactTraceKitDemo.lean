/- Worked example for ExactTraceKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.ExactTraceKit

namespace GoldbachCircleToolkit.ExactTraceExamples
open LinearMap
/-- The alternating trace of a cyclic six-term exact sequence. -/
theorem traceSixDemo {k : Type} [Field k]
    {VA : Type} [AddCommGroup VA] [Module k VA] [FiniteDimensional k VA]
    {VB : Type} [AddCommGroup VB] [Module k VB] [FiniteDimensional k VB]
    {VC : Type} [AddCommGroup VC] [Module k VC] [FiniteDimensional k VC]
    {VD : Type} [AddCommGroup VD] [Module k VD] [FiniteDimensional k VD]
    {VE : Type} [AddCommGroup VE] [Module k VE] [FiniteDimensional k VE]
    {VF : Type} [AddCommGroup VF] [Module k VF] [FiniteDimensional k VF]
    (A : Module.End k VA) (f : VA →ₗ[k] VB)
    (B : Module.End k VB) (g : VB →ₗ[k] VC)
    (C : Module.End k VC) (h : VC →ₗ[k] VD)
    (D : Module.End k VD) (l : VD →ₗ[k] VE)
    (E : Module.End k VE) (m : VE →ₗ[k] VF)
    (F : Module.End k VF) (n : VF →ₗ[k] VA)
    (e0 : range f = ker g) (c0 : f.comp A = B.comp f)
    (e1 : range g = ker h) (c1 : g.comp B = C.comp g)
    (e2 : range h = ker l) (c2 : h.comp C = D.comp h)
    (e3 : range l = ker m) (c3 : l.comp D = E.comp l)
    (e4 : range m = ker n) (c4 : m.comp E = F.comp m)
    (e5 : range n = ker f) (c5 : n.comp F = A.comp n) :
    trace k VA A - trace k VB B + trace k VC C - trace k VD D +
      trace k VE E - trace k VF F = 0 := by
  have t0 := ExactTrace.mid A B C f g e0 c0 c1
  have t1 := ExactTrace.mid B C D g h e1 c1 c2
  have t2 := ExactTrace.mid C D E h l e2 c2 c3
  have t3 := ExactTrace.mid D E F l m e3 c3 c4
  have t4 := ExactTrace.mid E F A m n e4 c4 c5
  have t5 := ExactTrace.mid F A B n f e5 c5 c0
  rw [t5, t0, t1, t2, t3, t4]
  ring

end GoldbachCircleToolkit.ExactTraceExamples
