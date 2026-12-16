/-
Copyright (c) 2026 xsyg490423. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Example API for the general degree-at-least-four leaf-extension theorem.
-/
import GoldbachCircleToolkit.DegreeAtLeastFourLeafExtension

namespace GoldbachCircleToolkit.DegreeAtLeastFourLeafExtensionDemo

theorem degreeAtLeastFourLeafExtensionDemo
    {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (hd : 4 ≤ d) (c : Sym2 V → Fin 6 × Bool)
    (hc : GoldbachCircleToolkit.PairBalancedLeaf.twoTagBalanced 6 d c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1)) :
    ∃ pi : Equiv.Perm (Fin 6), ∃ g : Fin 6 → V,
      Function.Injective (Sum.elim f g) ∧
      (∀ i, c (Sym2.mk (f i) (g i)) =
        ((c (Sym2.mk (f (pi i)) (f ((pi i) + 1)))).1,
          !((c (Sym2.mk (f (pi i)) (f ((pi i) + 1)))).2))) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (i + 1))))
        (fun i => c (Sym2.mk (f i) (g i)))) :=
  GoldbachCircleToolkit.PairBalancedLeaf.six_cycle_with_reassigned_leaves_of_degree_at_least_four
    d hd c hc f hf hcycle

end GoldbachCircleToolkit.DegreeAtLeastFourLeafExtensionDemo
