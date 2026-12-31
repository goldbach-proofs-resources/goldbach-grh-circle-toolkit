/-
Characterize stable subspaces admitting a prescribed number of semisimple layers.
Main results include SocleLayers.classify.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

section
namespace SocleLayers
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : G →* Module.End k V)
def Stable (U : Submodule k V) := ∀ a : G, ∀ v ∈ U, ρ a v ∈ U
def Simple (U W : Submodule k V) :=
  U < W ∧ Stable ρ W ∧ ∀ Z, Stable ρ Z → U ≤ Z → Z ≤ W → Z = U ∨ Z = W
def Next (U : Submodule k V) := U ⊔ sSup {W | Simple ρ U W}
def Soc (j : ℕ) := Nat.rec (motive := fun _ => Submodule k V) ⊥ (fun _ U => Next ρ U) j
def Layer (U W : Submodule k V) :=
  Stable ρ U ∧ Stable ρ W ∧ U ≤ W ∧
    ∀ Z, Stable ρ Z → U ≤ Z → Z ≤ W →
      ∃ Y, Stable ρ Y ∧ U ≤ Y ∧ Y ≤ W ∧ Z ⊓ Y = U ∧ Z ⊔ Y = W
def Short (j : ℕ) (U : Submodule k V) :=
  ∃ L : ℕ → Submodule k V, L 0 = ⊥ ∧ L j = U ∧ ∀ i, i < j → Layer ρ (L i) (L (i+1))
variable {ρ} {U W : Submodule k V}
/-- Stable subspaces are closed under both lattice operations. -/
theorem Stable.sup_inf (h : Stable ρ U) (g : Stable ρ W) :
    Stable ρ (U ⊔ W) ∧ Stable ρ (U ⊓ W) := by
  refine ⟨?_,fun a v hv => ⟨h a v hv.1, g a v hv.2⟩⟩
  intro a v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (h a x hx) (g a y hy)
end SocleLayers
end

section
namespace SocleLayers

theorem next_layer {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : G →* Module.End k V} {U : Submodule k V}
    (hu : Stable ρ U) : Layer ρ U (Next ρ U) := by
  have hun : U ≤ Next ρ U := le_sup_left
  have hn : Stable ρ (Next ρ U) := by
    refine (hu.sup_inf ?_).1
    let S := {W | Simple ρ U W}
    intro a
    change sSup S ≤ (sSup S).comap (ρ a)
    refine sSup_le fun W hw v hv => ?_
    exact (show W ≤ sSup S from le_sSup hw) (hw.2.1 a v hv)
  refine ⟨hu, hn, hun, ?_⟩
  intro Z hz huz hzn
  -- Finite dimensionality rules out infinite strictly ascending chains.
  let C : Set (Submodule k V) :=
    {Y | Stable ρ Y ∧ U ≤ Y ∧ Y ≤ Next ρ U ∧ Z ⊓ Y = U}
  have hC : C.Nonempty := ⟨U, hu, le_rfl, hun, inf_eq_right.mpr huz⟩
  obtain ⟨Y, ⟨hy, huy, hyn, hzy⟩, hmax⟩ := wellFounded_gt.has_min C hC
  refine ⟨Y, hy, huy, hyn, hzy, le_antisymm (sup_le hzn hyn) ?_⟩
  have huzY : U ≤ Z ⊔ Y := huz.trans le_sup_left
  refine sup_le huzY (sSup_le fun X hx => ?_)
  change Simple ρ U X at hx
  have hux := hx.1.le
  rcases hx.2.2 (X ⊓ (Z ⊔ Y)) ((hx.2.1.sup_inf (hz.sup_inf hy).1).2)
      (le_inf hux huzY) inf_le_left with hmeet | hfull
  · have hxn : X ≤ Next ρ U :=
      (show X ≤ sSup {W | Simple ρ U W} from le_sSup hx).trans le_sup_right
    have hmod : (Y ⊔ X) ⊓ (Z ⊔ Y) = Y := by
      rw [sup_inf_assoc_of_le X le_sup_right, hmeet, sup_eq_left.mpr huy]
    have heq : Z ⊓ (Y ⊔ X) = U := by
      refine le_antisymm (?_ : Z ⊓ (Y ⊔ X) ≤ U) (le_inf huz (huy.trans le_sup_left))
      apply le_trans _ hzy.le
      exact le_inf inf_le_left
        ((le_inf inf_le_right (inf_le_left.trans le_sup_left)).trans hmod.le)
    have hmem : Y ⊔ X ∈ C := ⟨(hy.sup_inf hx.2.1).1, huy.trans le_sup_left, sup_le hyn hxn, heq⟩
    have hle : Y ⊔ X ≤ Y := by
      by_contra h
      exact hmax _ hmem (lt_of_le_not_ge le_sup_left h)
    exact le_sup_right.trans (hle.trans le_sup_right)
  · exact hfull.ge.trans inf_le_right

end SocleLayers
end

section
namespace SocleLayers

theorem advance {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : G →* Module.End k V} {U W R : Submodule k V}
    (hl : Layer ρ U W) (hr : Stable ρ R) (hu : U ≤ R) : W ≤ Next ρ R := by
  have hRN : R ≤ Next ρ R := le_sup_left
  have hN : Stable ρ (Next ρ R) := by
    intro g
    have hc : Next ρ R ≤ (Next ρ R).comap (ρ g) := by
      apply sup_le
      · exact fun v hv => hRN (hr g v hv)
      · refine sSup_le ?_
        intro X hX v hv
        exact (show X ≤ Next ρ R from le_sup_of_le_right (le_sSup hX)) (hX.2.1 g v hv)
    exact fun v hv => hc hv
  obtain ⟨_, hw, huw, hc⟩ := hl
  obtain ⟨Y, hy, huy, hyw, him, hsu⟩ :=
    hc (Next ρ R ⊓ W) ((hN.sup_inf hw).2) (le_inf (hu.trans hRN) huw) inf_le_right
  by_contra hbad
  have hlt : U < Y := by
    refine lt_of_le_of_ne huy ?_
    intro he
    apply hbad
    rw [← hsu]
    exact sup_le inf_le_left (he ▸ hu.trans hRN)
  obtain ⟨X, ⟨hx, hux, hxy⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun X : Submodule k V => Stable ρ X ∧ U < X ∧ X ≤ Y)
    (fun X => Module.finrank k X) ⟨Y, hy, hlt, le_rfl⟩
  have hxn : ¬ X ≤ Next ρ R := by
    intro hn
    exact hux.not_ge ((le_inf (le_inf hn (hxy.trans hyw)) hxy).trans_eq him)
  have hs : Simple ρ R (R ⊔ X) := by
    refine ⟨lt_of_le_of_ne le_sup_left ?_, (hr.sup_inf hx).1, ?_⟩
    · intro he
      exact hxn ((le_sup_right.trans_eq he.symm).trans hRN)
    · intro Z hz hrz hzx
      have hmod : R ⊔ X ⊓ Z = Z := by
        rw [← sup_inf_assoc_of_le X hrz, inf_eq_right.mpr hzx]
      have huxz := le_inf hux.le (hu.trans hrz)
      rcases huxz.eq_or_lt with he | he
      · left
        rw [← hmod, ← he, sup_eq_left.mpr hu]
      · right
        have hxx : X ⊓ Z = X := by
          by_contra hne
          have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
          exact hdim.not_ge (hmin ⟨(hx.sup_inf hz).2, he, inf_le_left.trans hxy⟩ hdim.le)
        exact hmod.symm.trans (congrArg (R ⊔ ·) hxx)
  exact hxn (le_sup_right.trans (le_sup_of_le_right (le_sSup hs)))

end SocleLayers
end

section
namespace SocleLayers
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : G →* Module.End k V}

theorem restrict_layer {U W R : Submodule k V} (h : Layer ρ U W) (hr : Stable ρ R) :
    Layer ρ (U ⊓ R) (W ⊓ R) := by
  obtain ⟨hu,hw,huw,hc⟩ := h
  refine ⟨(hu.sup_inf hr).2,(hw.sup_inf hr).2,inf_le_inf_right _ huw,?_⟩
  intro Z hz hz0 hz1
  have hzr : Z ≤ R := hz1.trans inf_le_right
  obtain ⟨Y,hy,huy,hyw,hmeet,hjoin⟩ :=
    hc (U ⊔ Z) ((hu.sup_inf hz).1) le_sup_left (sup_le huw (hz1.trans inf_le_left))
  refine ⟨Y ⊓ R,(hy.sup_inf hr).2,inf_le_inf_right _ huy,inf_le_inf_right _ hyw,?_,?_⟩
  · exact le_antisymm
      (le_inf ((inf_le_inf le_sup_right inf_le_left).trans_eq hmeet) (inf_le_left.trans hzr))
      (le_inf hz0 (inf_le_inf_right _ huy))
  · have he : Z ⊔ Y = W := by
      rw [sup_comm U Z, sup_assoc, sup_eq_right.mpr huy] at hjoin
      exact hjoin
    rw [← sup_inf_assoc_of_le Y hzr, he]

variable [FiniteDimensional k V]

theorem classify (ρ : G →* Module.End k V) (j : ℕ) :
    Short ρ j (Soc ρ j) ∧
    (∀ U, Short ρ j U ↔ Stable ρ U ∧ U ≤ Soc ρ j) ∧
    ∀ U, Short ρ j U → Module.finrank k (V ⧸ Soc ρ j) ≤ Module.finrank k (V ⧸ U) := by
  have h0 : Stable ρ ⊥ := by
    intro g v hv
    simp only [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  have hs (i : ℕ) : Stable ρ (Soc ρ i) := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (next_layer ih).2.1
  have eqv (U : Submodule k V) : Short ρ j U ↔ Stable ρ U ∧ U ≤ Soc ρ j := by
    constructor
    · rintro ⟨L,hl,hr,hf⟩
      have h (i : ℕ) (hi : i ≤ j) : Stable ρ (L i) ∧ L i ≤ Soc ρ i := by
        induction i with
        | zero => rw [hl]; exact ⟨h0, bot_le⟩
        | succ i ih => exact ⟨(hf i hi).2.1, advance (hf i hi) (hs i) (ih (by omega)).2⟩
      rw [← hr]
      exact h j le_rfl
    · rintro ⟨hu,hle⟩
      exact ⟨fun i => Soc ρ i ⊓ U, bot_inf_eq _, inf_eq_right.mpr hle,
        fun i _ => restrict_layer (next_layer (hs i)) hu⟩
  refine ⟨(eqv _).mpr ⟨hs j, le_rfl⟩, eqv, ?_⟩
  intro U hu
  have hm := Submodule.finrank_mono ((eqv U).mp hu).2
  have h1 := U.finrank_quotient_add_finrank
  have h2 := (Soc ρ j).finrank_quotient_add_finrank
  omega

end SocleLayers
end

end GoldbachCircleToolkit
