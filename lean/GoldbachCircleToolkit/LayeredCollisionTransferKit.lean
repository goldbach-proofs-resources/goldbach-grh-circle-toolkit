import Mathlib

/-!
# Layered collision transfer for finite fibres

This kit isolates one reusable counting device: a two-weight fibre
decomposition of a finite set plus Cauchy-Schwarz. It is the purely
combinatorial core of a slice-energy reduction, and it mentions no
arithmetic at all.

Suppose `X` is a finite set carrying two maps `F : X → α` and `G : X → β`.
Group `X` into **layers** `F ⁻¹' w`, and inside a layer into **fibres**
`F ⁻¹' w ∩ G ⁻¹' s`, with multiplicity `r w s` the cardinality of that fibre.
Then:

* `layer_energy` — the mean-square (Cauchy-Schwarz) inequality
  `(#X)^2 ≤ #L * Ssup * ∑ i, ∑ t, (r i t)^2`, where `Ssup` bounds the number
  of distinct `G`-values occurring in any one layer.
* `layer_reduction` — the same bound in counting form,
  `#X ≤ #L * Ssup * Jb`, for any upper bound `Jb` of the slice energy
  `J = ∑ i, ∑ t, (r i t)^2`. The extra hypothesis `1 ≤ #X` turns the squared
  bound into a linear one.
* `layer_reduction_clean` — the sharp form, in which the layer set is the image
  of `F` and the fibre set is the image of `G`, so no cardinality of an index
  type appears:
  `#{p | F p.1 = F p.2 ∧ G p.1 ≠ G p.2} ≤ Ssup * ∑ w ∈ image F univ, ∑ s ∈ image G univ, (r w s)^2`.

## Why the abstraction is reusable

The three statements are stated for two arbitrary maps between arbitrary
finite types. Every hypothesis is a statement about fibres of those maps, so
the same lemma applies whenever a counting problem is organised as a
two-parameter family:

* Additive-combinatorics layer arguments, where `F` is an exponent or a
  residue-class map and `G` a further invariant.
* Collision and energy estimates on a finite ambient type, where the goal is
  to bound the number of pairs that agree in one invariant but differ in
  another. That is exactly the shape of a second-moment bound in the
  circle method, and of the birthday/energy bound for a hash-like `F` with a
  read-out `G`.
* Any quantitative stratification where one wants to trade a uniform fibre
  bound (`Ssup`) against a global square-sum (the energy `J`).

Nothing here pins down which arithmetic datum `F` or `G` is. A caller who can
prove `hS` and can bound the energy obtains the collision count for free, and a
caller who can only prove the energy for a restricted slice family can keep the
slice bound as an explicit hypothesis; see the note on provenance below.

## Provenance

Extracted from the J-layer slice-energy reduction of a Goldbach circle-method
platform problem (`gas/jlayer/Proof.lean`). The source file additionally
carries two slices of the form `J_quartic` and `J_cubic`, each an instantiation
of a platform module at a zero defect. Those two statements import
`Conjectures.Goldbach.QuarticSquareSlice` and
`Conjectures.Goldbach.CubicFixedLinearDefect`, so they are not part of this kit:
they are applications of the present general principle, not part of it. The
slice-energy hypothesis they would discharge is already an explicit argument
(`hS`, and `hJ` in `layer_reduction`) below, which is precisely what keeps this
file free of every platform dependency.

The statements and proofs are those of the source file, unchanged, with only
the namespace added and the platform-dependent slices dropped.
-/

namespace GoldbachCircleToolkit.LayeredCollisionTransfer

/-- Cauchy-Schwarz layer count. Suppose that every layer `i` carries at most
`Ssup` distinct values of the second weight. Then the square of the total
number of pairs is at most `#layers * Ssup` times the slice energy, that is,
`#layers * Ssup` times the sum of the squared fiber multiplicities over all
pairs of a layer and a second weight.

Proof. The pairs whose fiber is nonempty form a finite set `A` of indices; the
sum of the multiplicities over `A` is the total count, and the Cauchy-Schwarz
bound `(sum f)^2 <= #support * sum f^2` on `A` gives the claim once the
cardinality of `A` is bounded. Layer by layer, projecting a pair of `A` to its
second coordinate is injective into a set of at most `Ssup` values, so `A` has
at most `#layers * Ssup` elements. -/
theorem layer_energy {L T X : Type*}
    [Fintype L] [Fintype T] [Fintype X] [DecidableEq L] [DecidableEq T]
    (wg : X → L) (sg : X → T) (Ssup : ℝ)
    (hS : ∀ i : L,
      ((Finset.univ.filter (fun t : T => ∃ x : X, wg x = i ∧ sg x = t)).card : ℝ) ≤ Ssup) :
    ((Fintype.card X : ℝ)) ^ 2 ≤ (Fintype.card L : ℝ) * Ssup *
      (∑ p : L × T,
        ((Finset.univ.filter (fun x : X => wg x = p.1 ∧ sg x = p.2)).card : ℝ) ^ 2) := by
  classical
  set r : L → T → ℝ :=
    fun i t => ((Finset.univ.filter (fun x : X => wg x = i ∧ sg x = t)).card : ℝ) with hr
  set A : Finset (L × T) :=
    Finset.univ.filter (fun p : L × T => ∃ x : X, wg x = p.1 ∧ sg x = p.2) with hA
  have hN : (Fintype.card X : ℝ) = ∑ i : L, ∑ t : T, r i t := by
    have h1 : Fintype.card X
        = ∑ i : L, ∑ t : T, (Finset.univ.filter (fun x : X => wg x = i ∧ sg x = t)).card := by
      rw [← Finset.card_univ (α := X)]
      rw [Finset.card_eq_sum_card_fiberwise (f := wg) (t := (Finset.univ : Finset L))
        (fun x _ => Finset.mem_univ (wg x))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.card_eq_sum_card_fiberwise (f := sg) (t := (Finset.univ : Finset T))
        (fun x _ => Finset.mem_univ (sg x))]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.filter_filter]
    rw [h1]
    push_cast
    simp only [hr]
  have hAz : ∀ p : L × T, p ∉ A → r p.1 p.2 = 0 := by
    intro p hp
    rw [hA] at hp
    have hempty : (Finset.univ.filter (fun x : X => wg x = p.1 ∧ sg x = p.2)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro x _ hx
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨x, hx⟩⟩)
    show ((Finset.univ.filter (fun x : X => wg x = p.1 ∧ sg x = p.2)).card : ℝ) = 0
    rw [hempty]
    simp
  have hsumA : ∑ p ∈ A, r p.1 p.2 = ∑ i : L, ∑ t : T, r i t := by
    rw [Finset.sum_subset (Finset.subset_univ A) (fun p _ hp => hAz p hp)]
    simpa using (Fintype.sum_prod_type (f := fun p : L × T => r p.1 p.2))
  have hsqA : ∑ p ∈ A, (r p.1 p.2) ^ 2 = ∑ p : L × T, (r p.1 p.2) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ A) (fun p _ hp => ?_)
    rw [hAz p hp]
    simp
  have hAcard : (A.card : ℝ) ≤ (Fintype.card L : ℝ) * Ssup := by
    have hsplit : (A.card : ℝ) = ∑ i : L, ((A.filter (fun p : L × T => p.1 = i)).card : ℝ) := by
      have hnat : A.card = ∑ i : L, (A.filter (fun p : L × T => p.1 = i)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : L × T => p.1)
          (t := (Finset.univ : Finset L)) (fun x _ => Finset.mem_univ x.1)]
      rw [hnat]
      push_cast
      rfl
    have hfib : ∀ i : L, ((A.filter (fun p : L × T => p.1 = i)).card : ℝ) ≤ Ssup := by
      intro i
      have hnat : (A.filter (fun p : L × T => p.1 = i)).card
          ≤ (Finset.univ.filter (fun t : T => ∃ x : X, wg x = i ∧ sg x = t)).card := by
        refine Finset.card_le_card_of_injOn (fun p : L × T => p.2) ?_ ?_
        · intro p hp
          rw [hA] at hp
          obtain ⟨hpA, hp1⟩ := Finset.mem_filter.mp hp
          have hex : ∃ x : X, wg x = p.1 ∧ sg x = p.2 := (Finset.mem_filter.mp hpA).2
          rw [hp1] at hex
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hex⟩
        · intro a ha b hb hab
          obtain ⟨_, ha1⟩ := Finset.mem_filter.mp ha
          obtain ⟨_, hb1⟩ := Finset.mem_filter.mp hb
          exact Prod.ext (by rw [ha1, hb1]) hab
      have hcast : ((A.filter (fun p : L × T => p.1 = i)).card : ℝ)
          ≤ ((Finset.univ.filter (fun t : T => ∃ x : X, wg x = i ∧ sg x = t)).card : ℝ) := by
        exact_mod_cast hnat
      exact hcast.trans (hS i)
    calc (A.card : ℝ) = ∑ i : L, ((A.filter (fun p : L × T => p.1 = i)).card : ℝ) := hsplit
      _ ≤ ∑ i : L, Ssup := Finset.sum_le_sum (fun i _ => hfib i)
      _ = (Fintype.card L : ℝ) * Ssup := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCS : (∑ p ∈ A, r p.1 p.2) ^ 2
      ≤ (A.card : ℝ) * ∑ p ∈ A, (r p.1 p.2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hJnn : (0 : ℝ) ≤ ∑ p : L × T, (r p.1 p.2) ^ 2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg (r p.1 p.2))
  calc ((Fintype.card X : ℝ)) ^ 2
      = (∑ p ∈ A, r p.1 p.2) ^ 2 := by rw [hsumA, hN]
    _ ≤ (A.card : ℝ) * ∑ p ∈ A, (r p.1 p.2) ^ 2 := hCS
    _ = (A.card : ℝ) * ∑ p : L × T, (r p.1 p.2) ^ 2 := by rw [hsqA]
    _ ≤ ((Fintype.card L : ℝ) * Ssup) * ∑ p : L × T, (r p.1 p.2) ^ 2 :=
          mul_le_mul_of_nonneg_right hAcard hJnn
    _ = (Fintype.card L : ℝ) * Ssup * ∑ p : L × T, (r p.1 p.2) ^ 2 := by rw [mul_assoc]

/-- The layer reduction in counting form: the total number of pairs is at most
`#layers * (sup over layers of |S_w|) * J`, for any upper bound `Jb` of the
slice energy `J`, provided the pair set is nonempty.

The factor `#layers` is an honest feature of the Cauchy-Schwarz argument, which
gives the squared bound `N^2 <= #layers * Ssup * J`; in a reduction where the
layer family is fixed, that factor is absorbed into the constant. The squared
bound is turned into this counting bound using `N <= N^2` for `N >= 1`. -/
theorem layer_reduction {L T X : Type*}
    [Fintype L] [Fintype T] [Fintype X] [DecidableEq L] [DecidableEq T]
    (wg : X → L) (sg : X → T) (Jb Ssup : ℝ) (hS0 : 0 ≤ Ssup)
    (hS : ∀ i : L,
      ((Finset.univ.filter (fun t : T => ∃ x : X, wg x = i ∧ sg x = t)).card : ℝ) ≤ Ssup)
    (hJ : (∑ p : L × T,
        ((Finset.univ.filter (fun x : X => wg x = p.1 ∧ sg x = p.2)).card : ℝ) ^ 2) ≤ Jb)
    (hcount : 1 ≤ (Fintype.card X : ℝ)) :
    (Fintype.card X : ℝ) ≤ (Fintype.card L : ℝ) * Ssup * Jb := by
  have henergy := layer_energy wg sg Ssup hS
  have hsq : ((Fintype.card X : ℝ)) ^ 2 ≤ (Fintype.card L : ℝ) * Ssup * Jb := by
    refine le_trans henergy ?_
    exact mul_le_mul_of_nonneg_left hJ (mul_nonneg (by positivity) hS0)
  have hN0 : (0 : ℝ) ≤ (Fintype.card X : ℝ) := by positivity
  have hle : (Fintype.card X : ℝ) ≤ ((Fintype.card X : ℝ)) ^ 2 := by
    have hstep := mul_le_mul_of_nonneg_left hcount hN0
    simpa [pow_two] using hstep
  linarith

/-- The layer reduction with no count of layers in the conclusion: the number
of ordered pairs of points with equal first weight `F` and different second
weight `G` is at most `Ssup * J`, where `Ssup` bounds, in every layer, the
number of distinct second weights taken there, and `J` is the slice energy,
that is, the sum of the squared fiber multiplicities over the layers and the
second weights.

Neither index set counts layers: the layers range over the image of `F` and the
second weights over the image of `G`, both finite because `X` is.

The proof takes the layer `X w` of a first weight `w`, whose size is the sum of
the multiplicities `r w s` along the second weight, applies the bound
`(sum f)^2 <= #support * sum f^2` inside that layer, and sums over `w`. -/
theorem layer_reduction_clean {X α β : Type*}
    [Fintype X] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : X → α) (G : X → β) (Ssup : ℝ) (hS0 : 0 ≤ Ssup)
    (hS : ∀ w : α,
      ((Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s)).card : ℝ) ≤ Ssup) :
    ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).card : ℝ)
      ≤ Ssup * ∑ w ∈ Finset.univ.image F, ∑ s ∈ Finset.univ.image G,
          (((Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card : ℝ) ^ 2) := by
  classical
  set Ws : Finset α := Finset.univ.image F with hWs
  set Ss : Finset β := Finset.univ.image G with hSs
  set r : α → β → ℕ :=
    fun w s => (Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card with hr
  set lay : α → Finset X := fun w => Finset.univ.filter (fun x : X => F x = w) with hlay
  have hmemW : ∀ x : X, F x ∈ Ws := by
    intro x
    rw [hWs]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hmemS : ∀ x : X, G x ∈ Ss := by
    intro x
    rw [hSs]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hStepC : ∀ w : α, ((lay w).card : ℝ) ^ 2 ≤ Ssup * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
    intro w
    have hcard : (lay w).card = ∑ s ∈ Ss, r w s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := G) (t := Ss) (fun x _ => hmemS x)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      show ((Finset.univ.filter (fun x : X => F x = w)).filter (fun x => G x = s)).card
        = (Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card
      rw [Finset.filter_filter]
    set Aw : Finset β := Ss.filter (fun s => r w s ≠ 0) with hAw
    have hsubW : Aw ⊆ Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s) := by
      intro s hs
      rw [hAw] at hs
      obtain ⟨-, hne⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hne
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    have hAwle : (Aw.card : ℝ) ≤ Ssup := by
      have hnat : Aw.card
          ≤ (Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s)).card :=
        Finset.card_le_card hsubW
      have hcast : (Aw.card : ℝ)
          ≤ ((Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s)).card : ℝ) := by
        exact_mod_cast hnat
      exact hcast.trans (hS w)
    have hsubAS : Aw ⊆ Ss := by
      intro s hs
      rw [hAw] at hs
      exact (Finset.mem_filter.mp hs).1
    have hsum1 : ∑ s ∈ Aw, (r w s : ℝ) = ∑ s ∈ Ss, (r w s : ℝ) := by
      refine Finset.sum_subset hsubAS (fun s hsS hsA => ?_)
      have h0 : r w s = 0 := by
        by_contra hne
        exact hsA (by rw [hAw]; exact Finset.mem_filter.mpr ⟨hsS, hne⟩)
      rw [h0]
      simp
    have hsum2 : ∑ s ∈ Aw, (r w s : ℝ) ^ 2 ≤ ∑ s ∈ Ss, (r w s : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubAS (fun s _ _ => sq_nonneg (r w s : ℝ))
    have hCS : (∑ s ∈ Aw, (r w s : ℝ)) ^ 2
        ≤ (Aw.card : ℝ) * ∑ s ∈ Aw, (r w s : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hnn : (0 : ℝ) ≤ ∑ s ∈ Aw, (r w s : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun s _ => sq_nonneg (r w s : ℝ))
    calc ((lay w).card : ℝ) ^ 2 = (∑ s ∈ Ss, (r w s : ℝ)) ^ 2 := by
          rw [hcard]
          push_cast
          rfl
      _ = (∑ s ∈ Aw, (r w s : ℝ)) ^ 2 := by rw [hsum1]
      _ ≤ (Aw.card : ℝ) * ∑ s ∈ Aw, (r w s : ℝ) ^ 2 := hCS
      _ ≤ Ssup * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := mul_le_mul hAwle hsum2 hnn hS0
  have hterm : ∀ w : α,
      (((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
          (fun p => F p.1 = w)).card : ℝ) ≤ Ssup * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
    intro w
    have hnat : ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
          (fun p => F p.1 = w)).card ≤ (lay w).card * (lay w).card := by
      have hsub : ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
            (fun p => F p.1 = w)) ⊆ lay w ×ˢ lay w := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        have hpF : F p.1 = F p.2 := (Finset.mem_filter.mp hp1).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hp2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, by rw [← hpF, hp2]⟩⟩
      calc ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
            (fun p => F p.1 = w)).card
          ≤ (lay w ×ˢ lay w).card := Finset.card_le_card hsub
        _ = (lay w).card * (lay w).card := Finset.card_product _ _
    have hcast : (((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
          (fun p => F p.1 = w)).card : ℝ) ≤ ((lay w).card : ℝ) ^ 2 := by
      calc (((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
            (fun p => F p.1 = w)).card : ℝ)
          ≤ (((lay w).card * (lay w).card : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = ((lay w).card : ℝ) ^ 2 := by push_cast; ring
    exact hcast.trans (hStepC w)
  have hmap : ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2) : Finset (X × X)) :
      Set (X × X)).MapsTo (fun p : X × X => F p.1) (Ws : Set α) := by
    intro p _
    exact hmemW p.1
  have hDsum : ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).card : ℝ)
      = ∑ w ∈ Ws, (((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
          (fun p => F p.1 = w)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × X => F p.1) (t := Ws) hmap]
    push_cast
    rfl
  have hNH : ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).card : ℝ)
      ≤ ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).card : ℝ) := by
    have hsub : (Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2))
        ⊆ Finset.univ.filter (fun p : X × X => F p.1 = F p.2) := by
      intro p hp
      obtain ⟨-, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h2.1⟩
    exact_mod_cast Finset.card_le_card hsub
  calc ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).card : ℝ)
      ≤ ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).card : ℝ) := hNH
    _ = ∑ w ∈ Ws, (((Finset.univ.filter (fun p : X × X => F p.1 = F p.2)).filter
          (fun p => F p.1 = w)).card : ℝ) := hDsum
    _ ≤ ∑ w ∈ Ws, Ssup * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := Finset.sum_le_sum (fun w _ => hterm w)
    _ = Ssup * ∑ w ∈ Ws, ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ = Ssup * ∑ w ∈ Finset.univ.image F, ∑ s ∈ Finset.univ.image G,
          (((Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card : ℝ) ^ 2) := by
          rw [hWs, hSs]

end GoldbachCircleToolkit.LayeredCollisionTransfer
