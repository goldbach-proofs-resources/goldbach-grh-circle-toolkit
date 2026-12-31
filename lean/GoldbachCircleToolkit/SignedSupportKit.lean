import Mathlib

/-!
# Supports of signed sums in dissociated sets

For a point outside a finite dissociated set, a signed expansion witnesses
a collision of subset sums upon adjoining the point. The support records
which elements are used and forgets their signs. We characterize the
supports forced by minimal dependence, then show how uniform bounds on
the sizes of dissociated sets obstruct injective support assignments.

Author: allezgavin. Original proofs using Mathlib's additive dissociation API.
-/

namespace GoldbachCircleToolkit.SignedSupportKit

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A T U : Finset G} {x : G} {d : ℕ}

/-- A signed expression for `x` using exactly the elements of `U`. -/
def Supports (x : G) (U : Finset G) : Prop :=
  ∃ P Q : Finset G, Disjoint P Q ∧ P ∪ Q = U ∧ x + ∑ a ∈ P, a = ∑ a ∈ Q, a

/-- A count certificate for dissociation, useful for explicit examples. -/
theorem dissociated_iff_count (T : Finset G) :
    AddDissociated (T : Set G) ↔ (T.powerset.image fun P => P.sum id).card = 2 ^ T.card := by
  rw [← card_powerset, card_image_iff]
  have h : (T.powerset : Set (Finset G)) = {P : Finset G | (P : Set G) ⊆ T} := by
    ext P
    simp
  rw [h]
  rfl

/-- Inserting an element with such a representation breaks dissociation. -/
theorem Supports.dependent (h : Supports x U) (hs : U ⊆ T) (hx : x ∉ T) :
    ¬AddDissociated (↑(insert x T) : Set G) := by
  obtain ⟨P, Q, _, rfl, he⟩ := h
  obtain ⟨hp, hq⟩ := union_subset_iff.mp hs
  have hp' : x ∉ P := fun h => hx (hp h)
  refine not_addDissociated.mpr ⟨insert x P, coe_subset.mpr (insert_subset_insert x hp),
    Q, coe_subset.mpr (hq.trans (subset_insert _ _)), ?_, ?_⟩
  · intro h
    exact hx (hq (h ▸ mem_insert_self x P))
  · rwa [sum_insert hp']

private theorem extract {P Q : Finset G}
    (hp : P ⊆ insert x T) (hq : Q ⊆ insert x T) (hd : Disjoint P Q)
    (he : ∑ a ∈ P, a = ∑ a ∈ Q, a) (h : x ∈ P) :
    ∃ U ⊆ T, Supports x U := by
  have hq' := (subset_insert_iff_of_notMem (disjoint_left.mp hd h)).mp hq
  refine ⟨P.erase x ∪ Q, union_subset (subset_insert_iff.mp hp) hq',
    P.erase x, Q, hd.mono_left (erase_subset _ _), rfl, ?_⟩
  rw [← he, ← add_sum_erase _ _ h]

/-- If `T` was dissociated, every failure after adjoining `x` yields a signed expression. -/
theorem dependent_iff (ht : AddDissociated (T : Set G)) (hx : x ∉ T) :
    ¬AddDissociated (↑(insert x T) : Set G) ↔ ∃ U ⊆ T, Supports x U := by
  refine ⟨fun hd => ?_, fun ⟨_, h, hh⟩ => hh.dependent h hx⟩
  obtain ⟨P, Q, hp, hq, h, hn, he⟩ := not_addDissociated_iff_exists_disjoint.mp hd
  rw [coe_subset] at hp hq
  by_cases xp : x ∈ P
  · exact extract hp hq h he xp
  by_cases xq : x ∈ Q
  · exact extract hq hp h.symm he.symm xq
  exact (hn (ht (coe_subset.mpr ((subset_insert_iff_of_notMem xp).mp hp))
    (coe_subset.mpr ((subset_insert_iff_of_notMem xq).mp hq)) he)).elim

/-- Minimal dependence is equivalent to having only the full support available.
The signs are allowed to vary. -/
theorem minimal_iff (ht : AddDissociated (T : Set G)) (hx : x ∉ T) :
    (¬AddDissociated (↑(insert x T) : Set G) ∧
      ∀ V ⊂ insert x T, AddDissociated (V : Set G)) ↔
      ∀ U ⊆ T, Supports x U ↔ U = T := by
  constructor
  · rintro ⟨hd, hmin⟩
    have force : ∀ U ⊆ T, Supports x U → U = T := by
      intro U hu h
      by_contra hn
      have hi : insert x U ⊂ insert x T := by
        refine ⟨insert_subset_insert x hu, fun h' => hn (Subset.antisymm hu ?_)⟩
        exact (subset_insert_iff_of_notMem hx).mp ((subset_insert _ _).trans h')
      exact h.dependent Subset.rfl (fun hh => hx (hu hh)) (hmin _ hi)
    obtain ⟨V, hv, h⟩ := (dependent_iff ht hx).mp hd
    exact fun U hu => ⟨force U hu, fun h' => h'.symm ▸ (force V hv h ▸ h : Supports x T)⟩
  · intro hs
    refine ⟨((hs T Subset.rfl).mpr rfl).dependent Subset.rfl hx, fun V hv => ?_⟩
    by_cases h : x ∈ V
    · have he : V.erase x ⊆ T := subset_insert_iff.mp hv.1
      by_contra hn
      have hd := dependent_iff (ht.subset (coe_subset.mpr he)) (notMem_erase x V)
      rw [insert_erase h] at hd
      obtain ⟨U, hu, hh⟩ := hd.mp hn
      have heq := (hs U (hu.trans he)).mp hh
      exact hv.2 (insert_subset h (heq ▸ hu.trans (erase_subset _ _)))
    · exact ht.subset (coe_subset.mpr ((subset_insert_iff_of_notMem h).mp hv.1))

/-- The signs on a prescribed support are determined by its negative subset. -/
theorem supports_iff :
    Supports x T ↔ ∃ P ⊆ T, x = (∑ a ∈ T, a) - 2 • (∑ a ∈ P, a) := by
  constructor
  · rintro ⟨P, Q, hd, rfl, he⟩
    exact ⟨P, subset_union_left, by rw [sum_union hd, ← he, two_nsmul]; abel⟩
  · rintro ⟨P, hp, rfl⟩
    refine ⟨P, T \ P, disjoint_sdiff_self_right, union_sdiff_of_subset hp, ?_⟩
    rw [sum_sdiff_eq_sub hp, two_nsmul]
    abel

/-- All values obtained by choosing one sign for each element. -/
def values (T : Finset G) : Finset G :=
  T.powerset.image fun P => (∑ a ∈ T, a) - 2 • (∑ a ∈ P, a)

/-- Membership in the finite list of possible values exactly tests the support. -/
theorem mem_values : x ∈ values T ↔ Supports x T := by
  simp only [values, mem_image, mem_powerset, supports_iff, eq_comm]

/-- Where doubling is injective, the number of signed sums equals the number
of subset sums, even when the set has dependencies. -/
theorem card_values (hd : Function.Injective fun v : G => 2 • v) (T : Finset G) :
    (values T).card = (T.powerset.image fun P => P.sum id).card := by
  let f : G → G := fun b => (∑ a ∈ T, a) - 2 • b
  have hf : Function.Injective f := by
    intro b c h
    exact hd (sub_right_inj.mp h)
  rw [← card_image_of_injective (T.powerset.image fun P => P.sum id) hf, image_image]
  rfl

/-- On a dissociated set, each choice of signs gives a different value
if doubling is injective. -/
theorem card_values_of_dissociated (hd : Function.Injective fun v : G => 2 • v) (ht : AddDissociated (T : Set G)) :
    (values T).card = 2 ^ T.card :=
  (card_values hd T).trans ((dissociated_iff_count T).mp ht)

/-- If every `d`-set is dissociated and no `(d+1)`-set is, each omitted point
has a signed expression and every such expression uses the full set. -/
theorem forced (h₀ : ∀ V ∈ A.powersetCard d, AddDissociated (V : Set G))
    (h₁ : ∀ V ∈ A.powersetCard (d+1), ¬AddDissociated (V : Set G))
    (ht : T ∈ A.powersetCard d) (hx : x ∈ A \ T) :
    ∀ U ⊆ T, Supports x U ↔ U = T := by
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
  have hi : insert x T ⊆ A := insert_subset ha hs
  have he : (insert x T).card = d + 1 := by rw [card_insert_of_notMem hn, hc]
  refine (minimal_iff (h₀ T ht) hn).mp ⟨h₁ _ (mem_powersetCard.mpr ⟨hi, he⟩), ?_⟩
  intro V hv
  have hlt := card_lt_card hv
  obtain ⟨W, hw, hw', hwc⟩ :=
    exists_subsuperset_card_eq hv.1 (show V.card ≤ d by omega) (by omega)
  exact (h₀ W (mem_powersetCard.mpr ⟨hw'.trans hi, hwc⟩)).subset (coe_subset.mpr hw)

/-- Two or more omitted points prevent any assignment of distinct supports
on the complement, even if each point may choose its own signs. -/
theorem no_injection (h₀ : ∀ V ∈ A.powersetCard d, AddDissociated (V : Set G))
    (h₁ : ∀ V ∈ A.powersetCard (d+1), ¬AddDissociated (V : Set G))
    (hsize : d + 2 ≤ A.card) (ht : T ∈ A.powersetCard d) (f : G → Finset G)
    (hf : ∀ y ∈ A \ T, f y ⊆ T ∧ Supports y (f y)) : ¬Set.InjOn f (↑(A \ T) : Set G) := by
  intro hinj
  have he : ∀ y ∈ A \ T, f y = T := fun y hy =>
    (forced h₀ h₁ ht hy (f y) (hf y hy).1).mp (hf y hy).2
  have h : (A \ T).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => hinj ha hb ((he a ha).trans (he b hb).symm)
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset hs, hc] at h
  omega

end GoldbachCircleToolkit.SignedSupportKit
