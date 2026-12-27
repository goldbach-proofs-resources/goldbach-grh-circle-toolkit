import GoldbachCircleToolkit.AbelianCodeCutRankKit

/-! Two readings of an abelian code, with unused labels and repeated blocks allowed. -/

namespace GoldbachCircleToolkit.AbelianCodeCutRank

variable {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
variable (K : Type*) [CommRing K] [Nontrivial K] [Finite A] [Fintype B]

/-- Cutting the graph of a homomorphism counts the distinct output symbols. -/
theorem graphCutRankDemo (f : A →+ B) :
    (cutMatrix K ((AddMonoidHom.id A).prod f).range 0).rank = Nat.card f.range := by
  rw [rank_cutMatrix_range, ← AddSubgroup.index_eq_card, AddMonoidHom.ker_id, bot_sup_eq,
    AddSubgroup.index_ker]

/-- Match the labels of two surjective maps, allowing an arbitrary affine shift.
The number of blocks is independent of the sizes of the two fibres. -/
theorem matchingLabelsCutRankDemo (f : A →+ D) (g : B →+ D)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (t : A × B) :
    (cutMatrix K (f.coprod (-g)).ker t).rank = Nat.card D := by
  let p := f.coprod (-g)
  have hp : Function.Surjective p := by
    intro d
    obtain ⟨a, rfl⟩ := hf d
    exact ⟨(a, 0), by simp [p]⟩
  have hl : p.ker.map (AddMonoidHom.fst A B) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨b, hb⟩ := hg (f a)
    exact ⟨(a, b), by simp [p, AddMonoidHom.mem_ker, hb], rfl⟩
  have hr : p.ker.map (AddMonoidHom.snd A B) = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨a, ha⟩ := hf (g b)
    exact ⟨(a, b), by simp [p, AddMonoidHom.mem_ker, ha], rfl⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := p.ker))
  rw [rank_cutMatrix_mul_card, hl, hr, AddSubgroup.card_top, AddSubgroup.card_top,
    mul_comm (Nat.card D), AddSubgroup.card_ker_mul_card_of_surjective hp, Nat.card_prod]

end GoldbachCircleToolkit.AbelianCodeCutRank
