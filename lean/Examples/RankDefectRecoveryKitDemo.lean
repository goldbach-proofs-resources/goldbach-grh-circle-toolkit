/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RankDefectRecoveryKit

/-! # A proper interval of tight subspaces

Test the input pulled back through f against the image under g.
The zero measurement attains the nullity bound exactly between
the range of f and the kernel of g.
-/

namespace GoldbachCircleToolkit.RankDefectRecovery.Demo

open Module Submodule

variable {K E V W : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def intervalTest (f : V →ₗ[K] E) (g : E →ₗ[K] W) : Measurement K E V W where
  test := 0
  power := comap f
  output := map g
  columns := map f
  pull := comap g
  domain_gc := gc_map_comap f
  output_gc := gc_map_comap g
  compatible := fun X => by simp

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem tight_interval (f : V →ₗ[K] E) (g : E →ₗ[K] W) (X : Submodule K E) :
    (intervalTest f g).Tight X ↔ LinearMap.range f ≤ X ∧ X ≤ LinearMap.ker g := by
  refine (equality_iff ((intervalTest f g).compatible X)).trans ?_
  change (LinearMap.ker (0 : V →ₗ[K] W) ≤ X.comap f ∧
    (X.comap f).map (0 : V →ₗ[K] W) = X.map g) ↔ _
  rw [LinearMap.ker_zero, ← map_le_iff_le_comap, Submodule.map_top, Submodule.map_zero,
    eq_comm (a := (⊥ : Submodule K W)), ← le_bot_iff, map_le_iff_le_comap, Submodule.comap_bot]

/-- From one witness, recover the endpoints even when neither is given. -/
theorem interval_endpoints [FiniteDimensional K E] (f : V →ₗ[K] E) (g : E →ₗ[K] W)
    {S : Submodule K E} (hs : (intervalTest f g).Tight S) :
    (intervalTest f g).lower = LinearMap.range f ∧
      (intervalTest f g).upper = LinearMap.ker g := by
  obtain ⟨hl, hu⟩ := (intervalTest f g).recover_extrema hs
  have h := (tight_interval f g S).mp hs
  have hfg := h.1.trans h.2
  have hmax (X : Submodule K E) (hx : (intervalTest f g).Tight X) :
      ∀ Y, (intervalTest f g).defect Y ≤ (intervalTest f g).defect X :=
    fun Y => ((intervalTest f g).defect_le Y).trans
      (((intervalTest f g).tight_iff X).mp hx).ge
  obtain ⟨ha, hb⟩ := (intervalTest f g).endpoints_tight hs
  exact ⟨le_antisymm (hl.2 (hmax _ ((tight_interval f g _).mpr ⟨le_rfl, hfg⟩)))
      ((tight_interval f g _).mp ha).1,
    le_antisymm ((tight_interval f g _).mp hb).2
      (hu.2 (hmax _ ((tight_interval f g _).mpr ⟨hfg, le_rfl⟩)))⟩

/-- In dimension three the iteration recovers an axis and a plane.
Both differ from the starting subspaces. -/
theorem axis_and_plane (K : Type*) [DivisionRing K] :
    let f := LinearMap.inl K K (K × K)
    let g := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))
    let A := intervalTest f g
    ⊥ < A.lower ∧ A.lower < A.upper ∧ A.upper < ⊤ := by
  intro f g A
  have hfg : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr rfl
  obtain ⟨hl, hu⟩ := interval_endpoints f g
    ((tight_interval f g _).mpr ⟨le_rfl, hfg⟩)
  unfold A
  rw [hl, hu]
  refine ⟨IsConcreteLE.lt_iff_le_and_exists.mpr ⟨bot_le, f 1, ⟨1, rfl⟩, ?_⟩,
    IsConcreteLE.lt_iff_le_and_exists.mpr ⟨hfg, (0, 1, 0), LinearMap.mem_ker.mpr rfl, ?_⟩,
    IsConcreteLE.lt_iff_le_and_exists.mpr ⟨le_top, (0, 0, 1), Submodule.mem_top, ?_⟩⟩
  · simp [f]
  · rintro ⟨x, hx⟩
    exact zero_ne_one (congrArg (fun p : K × K × K => p.2.1) hx)
  · exact fun h => one_ne_zero (LinearMap.mem_ker.mp h)

end GoldbachCircleToolkit.RankDefectRecovery.Demo
