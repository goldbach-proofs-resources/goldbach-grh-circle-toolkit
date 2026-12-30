/- Worked example for AlternatingOrbitKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.AlternatingOrbitKit

namespace GoldbachCircleToolkit.AlternatingOrbitExamples

open GoldbachCircleToolkit.AlternatingOrbit

/-- Isolate the value at false and simultaneously cancel constant functions. -/
theorem booleanCancellationDemo {M : Type*} [AddCommGroup M] (f : Bool → M) (hf : f true = 0) :
    ∃ w : Bool → ℤ, (∑ y, w y • f y) = f false ∧ ∀ c : M, (∑ y, w y • c) = 0 := by
  let σ : Unit → Bool → Bool := fun _ b => !b
  have hi : ∀ i, Function.Involutive (σ i) := by intro i y; simp [σ]
  have hc : ∀ i j, i ≠ j → Function.Commute (σ i) (σ j) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  obtain ⟨w,_,hr,hz⟩ := exists_weights M σ hi hc false {()}
  refine ⟨w,hr f ?_,fun c => hz () (by simp) (fun _ => c) (fun _ => rfl)⟩
  intro l hl hn _
  match l with
  | [] => exact (hn rfl).elim
  | [_] => exact hf
  | i :: j :: t =>
    exact ((List.nodup_cons.mp hl).1 (List.mem_cons.mpr (.inl (Subsingleton.elim i j)))).elim

end GoldbachCircleToolkit.AlternatingOrbitExamples
