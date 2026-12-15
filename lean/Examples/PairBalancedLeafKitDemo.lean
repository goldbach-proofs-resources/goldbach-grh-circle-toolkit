import GoldbachCircleToolkit.PairBalancedLeafKit

namespace GoldbachCircleToolkit.PairBalancedLeaf

/-- A given six-cycle with distinct projected palette colors gains six
distinct outside leaves and twelve different edge colors when `10 ≤ d`. -/
theorem six_cycle_with_leavesDemo
    {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (hd : 10 ≤ d) (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 d c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1)) :
    ∃ g : Fin 6 → V,
      Function.Injective (Sum.elim f g) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (i + 1))))
        (fun i => c (Sym2.mk (f i) (g i)))) := by
  obtain ⟨g, hvertices, _, hcolors⟩ :=
    pair_balanced_edge_family_with_leaves 6 d c hc (by omega) f hf
      (fun i => i + 1) (by intro i; fin_cases i <;> decide) hcycle (by decide)
  exact ⟨g, hvertices, hcolors⟩

end GoldbachCircleToolkit.PairBalancedLeaf
