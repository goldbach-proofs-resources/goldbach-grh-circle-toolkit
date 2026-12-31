/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import GoldbachCircleToolkit.EquivariantParityKit

namespace GoldbachCircleToolkitExamples.EquivariantParityKit

open GoldbachCircleToolkit.EquivariantParity

noncomputable section

variable {E W : Type*} [Field E] [AddCommGroup W] [Module E W]

private def pointwise (C : Module.End E W) : Module.End E (Unit → W) where
  toFun x := C ∘ x
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

/-- Pair successive degrees up to an arbitrary positive even cutoff.
The first pair is W and the range of C. Each later pair consists of two
copies of that range. The forward arrow applies C, the backward arrow
is inclusion. This gives a single bijection natural for the full commutant
of C, even when C is neither a projection nor invertible. -/
theorem alternatingPairsDemo [FiniteDimensional E W] (n : ℕ) (hn : 1 ≤ n)
    (heven : n % 2 = 0) (C : Module.End E W) (hc : IsCompl C.ker C.range) :
    let K : ℕ → Submodule E (Unit → W) := fun r =>
      if r = 0 then ⊤ else if r < n then Submodule.pi Set.univ (fun _ : Unit => C.range) else ⊥
    ∃ Φ : (Fin n → Unit → W) →ₗ[E] W × (Fin n → Unit → W),
      Set.BijOn Φ (piece (ι := fun _ => Unit) n K 0 : Set (Fin n → Unit → W))
        (Set.prod (C.ker : Set W) (piece (ι := fun _ => Unit) n K 1 : Set (Fin n → Unit → W))) ∧
      ∀ (u : Module.End E W), Commute u C →
        ∀ x ∈ piece (ι := fun _ => Unit) n K 0,
          Φ (fun j => u ∘ x j) = (u (Φ x).1, fun j => u ∘ (Φ x).2 j) := by
  intro K
  let d : ∀ r, Eval (fun _ => Unit) r W →ₗ[E] Eval (fun _ => Unit) (r + 1) W :=
    fun r => if r % 2 = 0 then pointwise C else 0
  let b : ∀ r, Eval (fun _ => Unit) (r + 1) W →ₗ[E] Eval (fun _ => Unit) r W :=
    fun r => if r % 2 = 0 then LinearMap.id else 0
  have pos (r : ℕ) : K (r + 1) =
      if r + 1 < n then Submodule.pi Set.univ (fun _ : Unit => C.range) else ⊥ := by
    simp [K]
  have live (r : ℕ) (x) (hx : x ∈ K r) (hx0 : x ≠ 0) : r < n := by
    by_contra! h
    have : K r = ⊥ := by simp [K, show r ≠ 0 by omega, not_lt.mpr h]
    exact hx0 (by simpa [this] using hx)
  refine ⟨splitMap (ι := fun _ => Unit) hn () d b C hc, ?_, ?_⟩
  · apply bijOn_split (ι := fun _ => Unit) hn () K d b C hc
    · simp [K]
    · simp [K, show n ≠ 0 by omega]
    · intro r x hx i
      by_cases hz : x = 0
      · subst x; exact C.range.zero_mem
      have hr := live (r + 1) x hx hz
      rw [pos, ite_eq_left hr] at hx
      exact (Submodule.mem_pi.mp hx) i (Set.mem_univ i)
    · intro r x hx
      by_cases hz : x = 0
      · subst x; simp
      have hr := live _ x hx hz
      by_cases hp : r % 2 = 0
      · rw [pos, ite_eq_left (by omega)]
        apply Submodule.mem_pi.mpr
        intro i _
        exact ⟨x i, by simp [d, hp, pointwise]⟩
      simp [d, hp]
    · intro r x hx
      by_cases hz : x = 0
      · subst x; simp
      have hr := live _ x hx hz
      rw [pos, ite_eq_left hr] at hx
      by_cases h : r = 0
      · simp [K, h]
      by_cases hp : r % 2 = 0
      · simpa [K, h, show r < n by omega, b, hp] using hx
      simp [b, hp]
    · intro r x _
      by_cases hp : r % 2 = 0
      · simp [d, show (r + 1) % 2 ≠ 0 by omega]
      simp [d, hp]
    · intro r x _
      by_cases hp : r % 2 = 0
      · simp [b, show (r + 1) % 2 ≠ 0 by omega]
      simp [b, hp]
    · intro x _
      rfl
    · intro r x _
      by_cases hp : r % 2 = 0
      · simp [b, d, hp, show (r + 1) % 2 ≠ 0 by omega]; rfl
      simp [b, d, hp, show (r + 1) % 2 = 0 by omega]; rfl
  · intro u hu x hx
    apply split_act (ι := fun _ => Unit) (K := K) d b hn () C hc (fun _ => id) u rfl hu _ _ hx
    · intro r y _
      funext i
      have h : C (u (y i)) = u (C (y i)) := (DFunLike.congr_fun hu.eq (y i)).symm
      by_cases hp : r % 2 = 0 <;> simp [d, hp, act, pointwise, h]
    · intro r y _
      funext i
      by_cases hp : r % 2 = 0 <;> simp [b, hp, act]

end

end GoldbachCircleToolkitExamples.EquivariantParityKit
