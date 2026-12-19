import GoldbachCircleToolkit.TranslationIncidenceKit

/-!
# Translation incidences in a coset

If all translation labels have one image under a homomorphism, then
each contact stays in one fibre. The largest fibre on D suffices.
-/

open Finset GoldbachCircleToolkit.TranslationIncidence GoldbachCircleToolkit.MixedEnergy

namespace GoldbachCircleToolkit.TranslationIncidenceDemo

variable {α G T : Type*} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup T] [DecidableEq T] {A : Finset α} {f : α → G} {D H : Finset G}
  {k j L : ℕ} {π : G →+ T} {c : T}

theorem same_coset (on : ∀ x ∈ A,π (f x) = c) (d : G) :
    neighbourhood A f D k d ⊆ D.filter (fun e => π e=π d) := by
  intro e he
  obtain ⟨ed,x,hx,y,hy,eq⟩ := mem_filter.mp he
  have sums : ∑ i,π (f (x i)) = ∑ i,π (f (y i)) := by
    exact sum_congr rfl fun i _ => (on _ (Fintype.mem_piFinset.mp hx i)).trans
      (on _ (Fintype.mem_piFinset.mp hy i)).symm
  have eq' := congrArg π eq
  rw [shifted,shifted,map_sub,map_sub,map_sum,map_sum,sums,sub_left_inj] at eq'
  exact mem_filter.mpr ⟨ed,eq'.symm⟩

theorem coset_bound (hk : 0 < k) (on : ∀ x ∈ A,π (f x) = c)
    (many : ∀ x ∈ A,j ≤ (H.filter fun h => h + f x ∈ D).card)
    (sparse : ∀ t,(D.filter (fun e => π e=t)).card ≤ L) :
    (A.card*j)^(2*k) ≤ (H.card*D.card)^k * L * pureEnergy (Fin k) A f :=
  population A f H D hk many (fun d _ => (card_le_card (same_coset on d)).trans (sparse _))

end GoldbachCircleToolkit.TranslationIncidenceDemo
