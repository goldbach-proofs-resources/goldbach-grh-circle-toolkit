import GoldbachCircleToolkit.CertificatePackingKit

/-!
# One request per supplier

Each supplier can provide a finite catalogue of items. For each
item, a sourcing decision may name any sufficient set of suppliers.
-/

open Finset GoldbachCircleToolkit.CertificatePacking

namespace GoldbachCircleToolkit.CertificatePackingDemo

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- An item helps a given supplier under every routing decision
precisely when no other supplier can provide it. -/
theorem private_items (G : Finset α) (A : α → Finset β) (k : ℕ) :
    resilient (fun R => R.biUnion A) G (fun i : G => {i.val}) k ↔
      ∀ i ∈ G,k+1 ≤ (A i \ (G.erase i).biUnion A).card := by
  classical
  constructor
  · intro h i hi
    have test := cuts_of_resilient h {⟨i,hi⟩} (singleton_nonempty _)
    have sub : lost (fun R => R.biUnion A) G {i} ⊆ A i \ (G.erase i).biUnion A := by
      intro z hz
      obtain ⟨live,out⟩ := mem_sdiff.mp hz
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp live
      refine mem_sdiff.mpr ⟨?_,by simpa [sdiff_singleton_eq_erase] using out⟩
      by_cases eq : j = i
      · exact eq ▸ mem
      exact (out (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,by simpa using eq⟩,mem⟩)).elim
    simpa [add_comm] using test.trans (by simpa using card_le_card sub)
  intro h s cert B cap
  have choose (i : G) : ∃ z,z ∈ A i.val \ (G.erase i.val).biUnion A ∧ z ∉ B := by
    by_contra! no
    have bound := card_le_card (show A i.val \ (G.erase i.val).biUnion A ⊆ B from
      fun z hz => no z hz)
    have many := h i.val i.property
    omega
  choose f good out using choose
  refine ⟨f,?_,?_⟩
  · intro i j eq
    obtain ⟨a,_⟩ := mem_sdiff.mp (good i)
    obtain ⟨_,no⟩ := mem_sdiff.mp (good j)
    apply Subtype.ext
    by_contra ne
    exact no (mem_biUnion.mpr ⟨i.val,mem_erase.mpr ⟨ne,i.property⟩,eq ▸ a⟩)
  intro i
  obtain ⟨a,no⟩ := mem_sdiff.mp (good i)
  have hit : f i ∈ G.biUnion A := mem_biUnion.mpr ⟨i.val,i.property,a⟩
  obtain ⟨sub,inS⟩ := cert _ hit
  obtain ⟨j,hj,mem⟩ := mem_biUnion.mp inS
  have eq : j = i.val := by
    by_contra ne
    exact no (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,sub hj⟩,mem⟩)
  exact ⟨mem_sdiff.mpr ⟨hit,out i⟩,j,mem_inter.mpr ⟨hj,mem_singleton.mpr eq⟩⟩

/-- Charge each supplier an entry fee a for using any of its resources,
then b per resource up to degree d. Every unit of the resulting charge
is assigned, including the residual part after the cutoff. -/
theorem capped_fee {ι : Type*} [Fintype ι] (K : Finset α → Finset β) (mono : Monotone K)
    (S : ι → Finset α) (a b d : ℕ) (G : Finset α) :
    let w (n : ℕ) := if n ≤ d then b else 0
    ∃ p : Tariff,p.rate = w ∧
      (∀ n,p.cost n = (if n = 0 then 0 else a) + ∑ j ∈ range n,w (j+1)) ∧
      ∃ H ⊆ G,(K G).card + Tariff.total S (fun _ => p) H ≤
          (K H).card + Tariff.total S (fun _ => p) G ∧
        resilient K H
          (fun j : Σ i,Fin (Tariff.quota S (fun _ => p) H i) => Tariff.target S H j.1) 1 := by
  intro w
  have anti : Antitone w := by
    intro m n le
    unfold w
    split_ifs <;> omega
  let p := Tariff.graduated a w anti
  obtain ⟨H,sub,cap,h⟩ := Tariff.allocation K S (fun _ => p) G
  exact ⟨p,rfl,fun _ => rfl,H,sub,cap,h.assign mono⟩

end GoldbachCircleToolkit.CertificatePackingDemo
