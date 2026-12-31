/- Worked example for QuadraticTaylorKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.QuadraticTaylorKit

namespace GoldbachCircleToolkit.QuadraticTaylorExamples
open QuadraticTaylor

theorem quadraticChartDemo {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    (p : Polynomial R →+* A) (hp : p.Etale) (G : A) (e : R →+* T) (t : T) :
    ∃ (B : Type) (_ : CommRing B) (α : T →+* B) (a b : B)
      (F : A →+* Q a b) (D : A →+* Thick a b),
      Universal (p.comp Polynomial.C) (p Polynomial.X) G e t α a b F ∧
      Taylor (p.comp Polynomial.C) (p Polynomial.X) (α.comp e) a b F D ∧
      ((algebraMap B (Localization.Away (QuadraticAlgebra.norm (slope (D G))))).comp α).Etale := by
  obtain ⟨B,iB,α,a,b,F,hfp,hu⟩ := represent p hp G e t
  obtain ⟨D,hD,_⟩ := taylor p hp (α.comp e) a b F hu.1.1 hu.1.2.1
  exact ⟨B,iB,α,a,b,F,D,hu,hD,chart_et p hp G e t α a b F hfp hu D hD⟩

end GoldbachCircleToolkit.QuadraticTaylorExamples
