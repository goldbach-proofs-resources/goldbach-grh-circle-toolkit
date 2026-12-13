import Mathlib

/-!
# Coordinate lists for polynomial zeros

`exists_support_lists` associates one monomial of a nonzero polynomial to a cover
of its zeros. Each coordinate has a list of admissible values determined by the
coordinates to its right. The widths are bounded by the corresponding exponents
of that single monomial. The lists work for all inputs at once.

`card_le_sum_projections` counts zeros on an arbitrary finite set using its
coordinate projections. The coordinates may have different embeddings into
the coefficient domain.

Original contribution by catouse with OpenAI Codex, Apache-2.0.
The mathematical argument uses the leading coefficient induction from the
Schwartz–Zippel lemma. See Mathlib.Algebra.MvPolynomial.SchwartzZippel.
-/

namespace GoldbachCircleToolkit.PolynomialCoordinateList

open Finset MvPolynomial

variable {R α : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Fix any coordinate embeddings. A single monomial in the support controls
the list widths. Agreement strictly after `i` suffices to determine list `i`. -/
theorem exists_support_lists (p : MvPolynomial (Fin n) R) (hp : p ≠ 0)
    (e : Fin n → α ↪ R) :
    ∃ m ∈ p.support, ∃ L : Fin n → (Fin n → α) → Finset α,
      (∀ i x, (L i x).card ≤ m i) ∧
      (∀ i x y, (∀ j, i < j → x j = y j) → L i x = L i y) ∧
      ∀ x, eval (fun j => e j (x j)) p = 0 → ∃ i, x i ∈ L i x := by
  classical
  induction n with
  | zero =>
    obtain ⟨m, hm⟩ := support_nonempty.mpr hp
    refine ⟨m, hm, fun _ _ => ∅, by simp, by simp, ?_⟩
    rw [p.eq_C_of_isEmpty] at hp ⊢
    simp [C_ne_zero.mp hp]
  | succ n ih =>
    let f := finSuccEquiv R n p
    have hf : f ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv R n).injective).mpr hp
    have hl : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    obtain ⟨m, hm, L, bound, tail, cover⟩ := ih _ hl (e ∘ Fin.succ)
    let v (x : Fin (n + 1) → α) (j : Fin n) := e j.succ (x j.succ)
    let g x := f.map (eval (v x))
    let roots x := (g x).roots.toFinset.preimage (e 0) (e 0).injective.injOn
    refine ⟨m.cons f.natDegree, mem_support_coeff_finSuccEquiv.mp hm,
      Fin.cons roots (fun i x => L i (x ∘ Fin.succ)), ?_, ?_, ?_⟩
    · intro i x
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Finsupp.cons_zero, roots, card_preimage]
        exact (card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' (g x)).trans Polynomial.natDegree_map_le))
      | succ i => exact bound i _
    · intro i x y hxy
      cases i using Fin.cases with
      | zero =>
        have hv : v x = v y := funext fun j => congrArg (e j.succ) (hxy _ (Fin.succ_pos j))
        simp only [Fin.cons_zero, roots, g, hv]
      | succ i =>
        exact tail i _ _ fun j hij => hxy _ (Fin.succ_lt_succ_iff.mpr hij)
    · intro x hx
      by_cases h : eval (v x) (f.coeff f.natDegree) = 0
      · obtain ⟨i, hi⟩ := cover (x ∘ Fin.succ) h
        exact ⟨i.succ, hi⟩
      have hg : g x ≠ 0 := by
        intro hz
        apply h
        rw [← Polynomial.coeff_map, show f.map _ = 0 from hz, Polynomial.coeff_zero]
      refine ⟨0, ?_⟩
      simp only [Fin.cons_zero, roots, mem_preimage, Multiset.mem_toFinset]
      apply (Polynomial.mem_roots hg).mpr
      have eq : (fun j => e j (x j)) = Fin.cons (e 0 (x 0)) (v x) :=
        (Fin.cons_self_tail (fun j => e j (x j))).symm
      rw [eq, eval_eq_eval_mv_eval'] at hx
      exact hx

/-- On an arbitrary finite set of zeros, charge points to coordinate fibres.
One exponent vector works for all coordinates and has sum at most the total degree. -/
theorem card_le_sum_projections [DecidableEq α] (p : MvPolynomial (Fin (n + 1)) R)
    (hp : p ≠ 0) (e : Fin (n + 1) → α ↪ R) (S : Finset (Fin (n + 1) → α))
    (hS : ∀ x ∈ S, eval (fun j => e j (x j)) p = 0) :
    ∃ m ∈ p.support, (∑ i, m i) ≤ p.totalDegree ∧
      S.card ≤ ∑ i, m i * (S.image fun x => x ∘ i.succAbove).card := by
  classical
  obtain ⟨m, hm, L, bound, tail, cover⟩ := exists_support_lists p hp e
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)] using le_totalDegree hm
  let A (i : Fin (n + 1)) := S.filter fun x => x i ∈ L i x
  have sub : S ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨i, hi⟩ := cover x (hS x hx)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  refine sum_le_sum fun i _ => ?_
  let drop (x : Fin (n + 1) → α) := x ∘ i.succAbove
  rw [card_eq_sum_card_fiberwise (f := drop) (t := S.image drop)
    (fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1), mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  apply le_trans _ (bound i x)
  apply card_le_card_of_injOn (fun z => z i)
  · intro z hz
    obtain ⟨ha, he⟩ := mem_filter.mp hz
    rw [← tail i z x (fun j hj => by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.ne'
      exact congrFun he k)]
    exact (mem_filter.mp ha).2
  · intro z hz w hw he
    have eq := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ he
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun eq k

end GoldbachCircleToolkit.PolynomialCoordinateList
