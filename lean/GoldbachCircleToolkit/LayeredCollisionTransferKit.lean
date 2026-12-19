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
* `layer_reduction` — the same bound in counting form, and the counting form
  is a **square root**:
  `#X ≤ √(#L * Ssup * Jb)` for any upper bound `Jb` of the slice energy
  `J = ∑ i, ∑ t, (r i t)^2`. This is the honest reading of the layered
  second-moment argument: Cauchy-Schwarz controls a square, so one square
  root is unavoidable, and the layer factor `#L` and the fibre bound `Ssup`
  pay for exactly that square.

  A *linear* counting form `#X ≤ #L * Ssup * Jb` is deliberately not claimed
  here, because it is trivial and does not use any of this machinery. Every
  multiplicity `r` satisfies `r ≤ r ^ 2` (for `r = 0` and `r = 1` with
  equality, for `r ≥ 2` strictly), hence
  `#X = ∑ r ≤ ∑ r ^ 2 = J ≤ Jb` already, and whenever `1 ≤ #L * Ssup` the
  layer factor and the fibre bound are pure padding. Reaching that conclusion
  through Cauchy-Schwarz only obscures the mechanism, so the square root
  version above replaced it. The square root form beats the trivial bound
  `#X ≤ Jb` exactly when `#L * Ssup < Jb`, which is the regime in which the
  layer decomposition carries information; outside that regime it is the
  trivial bound restated.
* `layer_reduction_clean` — the sharp form, in which the layer set is the
  image of `F` and the fibre set is the image of `G`, so no cardinality of an
  index type appears:
  `#{p | F p.1 = F p.2 ∧ G p.1 ≠ G p.2} ≤ (Ssup - 1) * ∑ w ∈ image F univ, ∑ s ∈ image G univ, (r w s)^2`.
  The saving of a full factor `Ssup` down to `Ssup - 1` comes from the
  hypothesis `G p.1 ≠ G p.2` *inside* the counted set: the diagonal of a
  layer is excluded, so within a layer with `k` distinct second weights the
  off-diagonal pairs number `T_w ^ 2 - J_w ≤ (k - 1) * J_w` rather than
  `k * J_w`. See the docstring of the theorem for the bookkeeping.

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

The statements and proofs were developed in the contributors' own working
files before extraction into this kit. The first two were revised after review:
`layer_reduction` was restated in square-root form because its earlier linear
conclusion was weaker than a bound that needs no Cauchy-Schwarz at all, and
`layer_reduction_clean` was strengthened from `Ssup` to `Ssup - 1` by using the
exclusion of the diagonal that was already present in its counted set. The
statement of `layer_energy` is unchanged apart from the namespace of the file.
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

/-- The layer reduction in counting form, as a square root: the total number
of points is at most `√(#layers * Ssup * Jb)`, where `Ssup` bounds the number
of distinct second weights occurring in any one layer and `Jb` upper bounds the
slice energy `J`, the sum of the squared fiber multiplicities.

This is the square root of the second-moment inequality `N^2 <= #layers * Ssup
* J` of `layer_energy`, and the square root is the honest counting form of it.
A linear counting conclusion `N <= #layers * Ssup * Jb` is available as well,
but for an uninteresting reason: every fibre multiplicity `r` satisfies
`r <= r ^ 2` (with equality only at `r = 0` and `r = 1`) and hence
`N = sum r <= sum r ^ 2 = J <= Jb` directly, so such a bound uses no layer
information at all. -/
theorem layer_reduction {L T X : Type*}
    [Fintype L] [Fintype T] [Fintype X] [DecidableEq L] [DecidableEq T]
    (wg : X → L) (sg : X → T) (Jb Ssup : ℝ) (hS0 : 0 ≤ Ssup)
    (hS : ∀ i : L,
      ((Finset.univ.filter (fun t : T => ∃ x : X, wg x = i ∧ sg x = t)).card : ℝ) ≤ Ssup)
    (hJ : (∑ p : L × T,
        ((Finset.univ.filter (fun x : X => wg x = p.1 ∧ sg x = p.2)).card : ℝ) ^ 2) ≤ Jb) :
    (Fintype.card X : ℝ) ≤ Real.sqrt ((Fintype.card L : ℝ) * Ssup * Jb) := by
  have henergy := layer_energy wg sg Ssup hS
  have hLnn : (0 : ℝ) ≤ (Fintype.card L : ℝ) := by positivity
  have hsq : ((Fintype.card X : ℝ)) ^ 2 ≤ (Fintype.card L : ℝ) * Ssup * Jb :=
    le_trans henergy (mul_le_mul_of_nonneg_left hJ (mul_nonneg hLnn hS0))
  exact Real.le_sqrt_of_sq_le hsq

/-- Off-diagonal identity for one layer. For a finite set `A` of points and a
map `g` out of it, the number of ordered pairs from `A × A` on which `g`
differs is `(#A)^2` minus the squared fibre multiplicities of `g` on `A`: the
only pairs missing from `A × A` are the diagonal ones, and those are counted,
fibre by fibre, by `sum_s (r_s)^2`. -/
private lemma card_offdiag {X β : Type*} [Fintype X] [Fintype β] [DecidableEq β]
    (A : Finset X) (g : X → β) :
    (((A ×ˢ A).filter (fun p : X × X => g p.1 ≠ g p.2)).card : ℝ)
      = (A.card : ℝ) ^ 2
        - ∑ s ∈ Finset.univ.image g, (((A.filter (fun x : X => g x = s)).card : ℝ) ^ 2) := by
  classical
  set E : Finset (X × X) := (A ×ˢ A).filter (fun p : X × X => g p.1 = g p.2) with hE
  set Ss : Finset β := Finset.univ.image g with hSs
  have hEmap : ∀ p ∈ E, g p.1 ∈ Ss := by
    intro p _
    rw [hSs]
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ p.1, rfl⟩
  have hEsplit : E.card = ∑ s ∈ Ss, (E.filter (fun p : X × X => g p.1 = s)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p : X × X => g p.1) (t := Ss) hEmap
  have hEfib : ∀ s ∈ Ss, (E.filter (fun p : X × X => g p.1 = s))
      = (A.filter (fun x : X => g x = s)) ×ˢ (A.filter (fun x : X => g x = s)) := by
    intro s _
    rw [hE]
    refine Finset.ext (fun p => ?_)
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hA1, hA2⟩, hgG⟩, hgs⟩
      exact ⟨⟨hA1, hgs⟩, hA2, by rw [← hgG, hgs]⟩
    · rintro ⟨⟨h1, hgs⟩, h2, hg2⟩
      exact ⟨⟨⟨h1, h2⟩, by rw [hgs, hg2]⟩, hgs⟩
  have hEcard : (E.card : ℝ)
      = ∑ s ∈ Ss, (((A.filter (fun x : X => g x = s)).card : ℝ) ^ 2) := by
    rw [hEsplit]
    push_cast
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [hEfib s hs, Finset.card_product]
    push_cast
    ring
  have hpart : E.card + (((A ×ˢ A).filter (fun p : X × X => g p.1 ≠ g p.2)).card)
      = (A ×ˢ A).card := by
    rw [hE]
    exact Finset.card_filter_add_card_filter_not (p := fun z : X × X => g z.1 = g z.2)
  have hT2 : ((A ×ˢ A).card : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [Finset.card_product]
    push_cast
    ring
  have hcast : (E.card : ℝ) + ((((A ×ˢ A).filter (fun p : X × X => g p.1 ≠ g p.2)).card : ℝ))
      = (A.card : ℝ) ^ 2 := by
    have h : (E.card : ℝ) + (((A ×ˢ A).filter (fun p : X × X => g p.1 ≠ g p.2)).card : ℝ)
        = ((A ×ˢ A).card : ℝ) := by exact_mod_cast hpart
    linarith [h, hT2]
  rw [hSs] at hEcard
  linarith [hcast, hEcard]

/-- The layer reduction with no count of layers in the conclusion and with the
diagonal removed from the counted pairs: the number of ordered pairs of points
with equal first weight `F` and *different* second weight `G` is at most
`(Ssup - 1) * J`, where `Ssup` bounds, in every layer, the number of distinct
second weights taken there, and `J` is the slice energy, that is, the sum of
the squared fiber multiplicities over the layers and the second weights.

Neither index set counts layers: the layers range over the image of `F` and the
second weights over the image of `G`, both finite because `X` is.

The saving of one whole unit of `Ssup` is what the hypothesis `G p.1 ≠ G p.2`
in the counted set buys. Fix a layer `w` and write `r_s` for its fibre sizes,
`k` for the number of nonempty fibres, `T_w = sum_s r_s` and `J_w = sum_s
(r_s)^2`. The pairs with `G p.1 ≠ G p.2` inside the layer are exactly the
off-diagonal ones, so

`#{(p, q) in layer w : G p ≠ G q} = (sum_s r_s)^2 - J_w = T_w^2 - J_w`,

the second equality being the fibre-by-fibre count of the diagonal. Cauchy-
Schwarz gives `T_w^2 <= k * J_w`, hence `T_w^2 - J_w <= (k - 1) * J_w`, and
`k <= Ssup` turns that into `(Ssup - 1) * J_w`. Summing over the layers gives
the statement. The factor `k - 1` is the honest reason for the `- 1`: a layer
with only one nonempty fibre contributes no off-diagonal pair at all, and the
layer with `k` nonempty fibres contributes `k - 1` copies of its energy
instead of `k`.

The statement is also sharp in the boundary case `Ssup < 1`: then every layer
has at most one distinct second weight, so the left-hand side is `0` and the
right-hand side is `(Ssup - 1) * 0 = 0`. Accordingly the sign hypothesis
`0 ≤ Ssup` is not consumed by the argument below, and it is bound as `_hS0` to
record that. It is kept in the signature anyway, because callers of the
earlier statement already provide it and dropping an argument would churn
their call sites for no mathematical gain; the sharp bound holds for every
real `Ssup`. -/
theorem layer_reduction_clean {X α β : Type*}
    [Fintype X] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : X → α) (G : X → β) (Ssup : ℝ) (_hS0 : 0 ≤ Ssup)
    (hS : ∀ w : α,
      ((Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s)).card : ℝ) ≤ Ssup) :
    ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).card : ℝ)
      ≤ (Ssup - 1) * ∑ w ∈ Finset.univ.image F, ∑ s ∈ Finset.univ.image G,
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
  have hrA : ∀ w : α, ∀ s : β,
      (((lay w).filter (fun x : X => G x = s)).card : ℝ) = (r w s : ℝ) := by
    intro w s
    have hnat : ((lay w).filter (fun x : X => G x = s)).card
        = (Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card := by
      show ((Finset.univ.filter (fun x : X => F x = w)).filter (fun x => G x = s)).card
        = (Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card
      rw [Finset.filter_filter]
    rw [hnat]
  have hcardT : ∀ w : α, ((lay w).card : ℝ) = ∑ s ∈ Ss, (r w s : ℝ) := by
    intro w
    have hnat : (lay w).card = ∑ s ∈ Ss, r w s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := G) (t := Ss) (fun x _ => hmemS x)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      show ((Finset.univ.filter (fun x : X => F x = w)).filter (fun x => G x = s)).card
        = (Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card
      rw [Finset.filter_filter]
    rw [hnat]
    push_cast
    rfl
  have hstep : ∀ w : α,
      (((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).filter
          (fun p => F p.1 = w)).card : ℝ)
        ≤ (Ssup - 1) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
    intro w
    have hJnn : (0 : ℝ) ≤ ∑ s ∈ Ss, (r w s : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun s _ => sq_nonneg (r w s : ℝ))
    have hset : ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).filter
          (fun p => F p.1 = w))
        = ((lay w) ×ˢ (lay w)).filter (fun p : X × X => G p.1 ≠ G p.2) := by
      show ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).filter
            (fun p => F p.1 = w))
          = ((Finset.univ.filter (fun x : X => F x = w)) ×ˢ
              (Finset.univ.filter (fun x : X => F x = w))).filter
            (fun p : X × X => G p.1 ≠ G p.2)
      refine Finset.ext (fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hFF, hG⟩, hw⟩
        exact ⟨⟨hw, by rw [← hFF, hw]⟩, hG⟩
      · rintro ⟨⟨h1, h2⟩, hG⟩
        exact ⟨⟨by rw [h1, h2], hG⟩, h1⟩
    have hdiag : ((((lay w) ×ˢ (lay w)).filter (fun p : X × X => G p.1 ≠ G p.2)).card : ℝ)
        = (lay w).card ^ 2 - ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
      have hoff := card_offdiag (A := lay w) (g := G)
      have hsumsq : ∑ s ∈ Finset.univ.image G,
            ((((lay w).filter (fun x : X => G x = s)).card : ℝ) ^ 2)
          = ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
        rw [← hSs]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hrA w s]
      rw [hoff, hsumsq]
    have hAwsub : Ss.filter (fun s => r w s ≠ 0)
        ⊆ Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s) := by
      intro s hs
      obtain ⟨-, hne⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hne
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    have hkle : ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) ≤ Ssup := by
      have hnat : (Ss.filter (fun s => r w s ≠ 0)).card
          ≤ (Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s)).card :=
        Finset.card_le_card hAwsub
      have hcast : ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ)
          ≤ ((Finset.univ.filter (fun s : β => ∃ x : X, F x = w ∧ G x = s)).card : ℝ) := by
        exact_mod_cast hnat
      exact hcast.trans (hS w)
    have hsuppS : Ss.filter (fun s => r w s ≠ 0) ⊆ Ss := Finset.filter_subset _ _
    have hJeq : ∑ s ∈ Ss.filter (fun s => r w s ≠ 0), (r w s : ℝ) ^ 2
        = ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
      refine Finset.sum_subset hsuppS (fun s hsS hsA => ?_)
      have h0 : r w s = 0 := by
        by_contra hne
        exact hsA (Finset.mem_filter.mpr ⟨hsS, hne⟩)
      rw [h0]
      simp
    have hCS : ((lay w).card : ℝ) ^ 2
        ≤ ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
      have hCS0 : (∑ s ∈ Ss.filter (fun s => r w s ≠ 0), (r w s : ℝ)) ^ 2
          ≤ ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ)
            * ∑ s ∈ Ss.filter (fun s => r w s ≠ 0), (r w s : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hsum1 : ∑ s ∈ Ss.filter (fun s => r w s ≠ 0), (r w s : ℝ)
          = ∑ s ∈ Ss, (r w s : ℝ) := by
        refine Finset.sum_subset hsuppS (fun s hsS hsA => ?_)
        have h0 : r w s = 0 := by
          by_contra hne
          exact hsA (Finset.mem_filter.mpr ⟨hsS, hne⟩)
        rw [h0]
        simp
      calc ((lay w).card : ℝ) ^ 2
          = (∑ s ∈ Ss.filter (fun s => r w s ≠ 0), (r w s : ℝ)) ^ 2 := by
            rw [hcardT w, hsum1]
        _ ≤ ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ)
              * ∑ s ∈ Ss.filter (fun s => r w s ≠ 0), (r w s : ℝ) ^ 2 := hCS0
        _ ≤ ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hJeq.le (by positivity)
    have hsub : ((lay w).card : ℝ) ^ 2 - ∑ s ∈ Ss, (r w s : ℝ) ^ 2
        ≤ ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) * (∑ s ∈ Ss, (r w s : ℝ) ^ 2)
          - ∑ s ∈ Ss, (r w s : ℝ) ^ 2 :=
      sub_le_sub_right hCS _
    have hdiff : ((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) * (∑ s ∈ Ss, (r w s : ℝ) ^ 2)
          - ∑ s ∈ Ss, (r w s : ℝ) ^ 2
        = (((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) - 1) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by
      ring
    have hk1 : (((Ss.filter (fun s => r w s ≠ 0)).card : ℝ) - 1) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2
        ≤ (Ssup - 1) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hkle]) hJnn
    rw [hset, hdiag]
    linarith [hsub, hdiff, hk1]
  have hmap : ((Finset.univ.filter
        (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2) : Finset (X × X)) :
      Set (X × X)).MapsTo (fun p : X × X => F p.1) (Ws : Set α) := by
    intro p _
    exact hmemW p.1
  have hDsum : ((Finset.univ.filter
        (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).card : ℝ)
      = ∑ w ∈ Ws, (((Finset.univ.filter
          (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).filter
            (fun p => F p.1 = w)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × X => F p.1) (t := Ws) hmap]
    push_cast
    rfl
  calc ((Finset.univ.filter (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).card : ℝ)
      = ∑ w ∈ Ws, (((Finset.univ.filter
          (fun p : X × X => F p.1 = F p.2 ∧ G p.1 ≠ G p.2)).filter
            (fun p => F p.1 = w)).card : ℝ) := hDsum
    _ ≤ ∑ w ∈ Ws, (Ssup - 1) * ∑ s ∈ Ss, (r w s : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun w _ => hstep w)
    _ = (Ssup - 1) * ∑ w ∈ Ws, ∑ s ∈ Ss, (r w s : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ = (Ssup - 1) * ∑ w ∈ Finset.univ.image F, ∑ s ∈ Finset.univ.image G,
          (((Finset.univ.filter (fun x : X => F x = w ∧ G x = s)).card : ℝ) ^ 2) := by
          rw [hWs, hSs]

end GoldbachCircleToolkit.LayeredCollisionTransfer
