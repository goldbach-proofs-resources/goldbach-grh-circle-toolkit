import Mathlib

/-!
# Positive rational couplings on finite triples

`exists_coupling` constructs a strictly positive rational probability law with
uniform marginals on the three parts of a dense partial Latin square.
An edge type with three projections describes the allowed triples.
The proof solves a finite linear system and bounds its solution by oscillation.
The Latin square and group specializations in `exists_latin_coupling` and
`exists_product_coupling` allow independent deletions in all three positions.

Original Mathlib formalization by @allezgavin with OpenAI Codex.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.FiniteProductCoupling

open Finset
open scoped Classical
noncomputable section

variable {E A B C : Type*} [Fintype E] [Fintype A] [Fintype B] [Fintype C]

/-- Edges with a given coordinate. -/
def row (π : E → A) (a : A) : Finset E := univ.filter fun e => π e = a

/-- The marginal of an edge weight at one coordinate. -/
def marginal (π : E → A) (w : E → ℚ) (a : A) : ℚ := ∑ e ∈ row π a, w e

/-- Each row has size at least `n - 2 * d`. Each other projection on that row
is injective and misses at most `d` elements of its part. -/
structure RowBounds (π : E → A) (τ : E → B) (υ : E → C) (n d : ℕ) : Prop where
  lower : ∀ a, n ≤ (row π a).card + 2 * d
  first_inj : ∀ a, Set.InjOn τ (row π a)
  second_inj : ∀ a, Set.InjOn υ (row π a)
  first_card : ∀ a, Fintype.card B ≤ (row π a).card + d
  second_card : ∀ a, Fintype.card C ≤ (row π a).card + d

/-- A probability law supported on all edges, uniform in every coordinate. -/
structure IsCoupling (π : E → A) (τ : E → B) (υ : E → C) (w : E → ℚ) : Prop where
  positive : ∀ e, 0 < w e
  total : ∑ e, w e = 1
  first : ∀ a, marginal π w a = 1 / (Fintype.card A : ℚ)
  second : ∀ b, marginal τ w b = 1 / (Fintype.card B : ℚ)
  third : ∀ c, marginal υ w c = 1 / (Fintype.card C : ℚ)

section Oscillation

variable [Nonempty A] [Nonempty B] [Nonempty C]

private def hi (f : A → ℚ) := (univ.exists_max_image f univ_nonempty).choose
private def lo (f : A → ℚ) := (univ.exists_min_image f univ_nonempty).choose
private def osc (f : A → ℚ) := f (hi f) - f (lo f)

private lemma le_hi (f : A → ℚ) (a : A) : f a ≤ f (hi f) :=
  (univ.exists_max_image f univ_nonempty).choose_spec.2 a (mem_univ a)

private lemma lo_le (f : A → ℚ) (a : A) : f (lo f) ≤ f a :=
  (univ.exists_min_image f univ_nonempty).choose_spec.2 a (mem_univ a)

private lemma signs {f : A → ℚ} (hf : ∑ a, f a = 0) :
    f (lo f) ≤ 0 ∧ 0 ≤ f (hi f) := by
  constructor
  · by_contra! h
    exact (sum_pos (fun i _ => h.trans_le (lo_le f i)) univ_nonempty).ne' hf
  · by_contra! h
    exact (sum_neg (fun i _ => (le_hi f i).trans_lt h) univ_nonempty).ne hf

private lemma zero_of_osc {f : A → ℚ} (hf : ∑ a, f a = 0) (ho : osc f ≤ 0) :
    f = 0 := by
  funext a
  change f a = 0
  unfold osc at ho
  obtain ⟨hl, hu⟩ := signs hf
  linarith [lo_le f a, le_hi f a]

-- Equality at the lower endpoint would make every entry nonpositive
-- and one strictly negative, contradicting the zero sum.
private lemma lower_of_osc {f : A → ℚ} (hf : ∑ a, f a = 0) (ho : osc f ≤ 1 / 3)
    (a : A) : -(1 / 3) < f a := by
  by_contra! h
  unfold osc at ho
  have hn : ∀ i ∈ univ, f i ≤ 0 := by
    intro i _
    linarith [le_hi f i, lo_le f a]
  exact (sum_neg' hn ⟨a, mem_univ a, by linarith⟩).ne hf

omit [Fintype E] in
private lemma omitted_sum {s : Finset E} {τ : E → B} {d : ℕ}
    (hiτ : Set.InjOn τ s) (hc : Fintype.card B ≤ s.card + d)
    {g : B → ℚ} (hg : ∑ b, g b = 0) :
    -(d : ℚ) * g (hi g) ≤ ∑ e ∈ s, g (τ e) ∧
    (∑ e ∈ s, g (τ e)) ≤ -(d : ℚ) * g (lo g) := by
  let t := (s.image τ)ᶜ
  have ht : t.card ≤ d := by
    unfold t
    rw [card_compl, card_image_iff.mpr hiτ]
    omega
  have ht' : (t.card : ℚ) ≤ d := by exact_mod_cast ht
  have eq : (∑ b ∈ t, g b) + (∑ e ∈ s, g (τ e)) = 0 := by
    rw [← sum_image hiτ, sum_compl_add_sum, hg]
  obtain ⟨hl, hu⟩ := signs hg
  have h₁ : (∑ b ∈ t, g b) ≤ (d : ℚ) * g (hi g) := calc
    _ ≤ ∑ _b ∈ t, g (hi g) := sum_le_sum fun b _ => le_hi g b
    _ = (t.card : ℚ) * g (hi g) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ht' hu
  have h₂ : (d : ℚ) * g (lo g) ≤ ∑ b ∈ t, g b := calc
    _ ≤ (t.card : ℚ) * g (lo g) := mul_le_mul_of_nonpos_right ht' hl
    _ = ∑ _b ∈ t, g (lo g) := by simp
    _ ≤ _ := sum_le_sum fun b _ => lo_le g b
  constructor <;> linarith

variable {π : E → A} {τ : E → B} {υ : E → C} {n d : ℕ}

/-- At a maximum and a minimum the diagonal terms have opposite signs.
Both can therefore use the lower bound on the degree. -/
private lemma one_row_bound (H : RowBounds π τ υ n d)
    {f : A → ℚ} {g : B → ℚ} {h : C → ℚ}
    (hf : ∑ a, f a = 0) (hg : ∑ b, g b = 0) (hh : ∑ c, h c = 0)
    {w : E → ℚ} {k t : ℚ} (hk : 0 ≤ k)
    (hw : ∀ e, w e = f (π e) + g (τ e) + h (υ e))
    (he : ∀ a, marginal π w a + t = -k * (row π a).card) :
    ((n : ℚ) - 2 * d) * osc f ≤ d * (k + osc g + osc h) := by
  have formula (a : A) :
      (row π a).card * f a + (∑ e ∈ row π a, g (τ e)) +
        (∑ e ∈ row π a, h (υ e)) + t = -k * (row π a).card := by
    have eq : marginal π w a =
        ∑ e ∈ row π a, (f a + g (τ e) + h (υ e)) := by
      apply sum_congr rfl
      intro e he'
      rw [hw, (mem_filter.mp he').2]
    simpa only [eq, sum_add_distrib, sum_const, nsmul_eq_mul] using he a
  have lower (a : A) : (n : ℚ) - 2 * d ≤ (row π a).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast H.lower a
  have upper : (row π (lo f)).card ≤ (row π (hi f)).card + d := by
    have ha : (row π (lo f)).card ≤ Fintype.card B := by
      simpa only [card_image_iff.mpr (H.first_inj (lo f))] using
        card_le_univ ((row π (lo f)).image τ)
    exact ha.trans (H.first_card _)
  have diff : ((row π (lo f)).card : ℚ) ≤ (row π (hi f)).card + (d : ℚ) := by
    exact_mod_cast upper
  obtain ⟨hl, hu⟩ := signs hf
  have high := mul_le_mul_of_nonneg_right (lower (hi f)) hu
  have low := mul_le_mul_of_nonpos_right (lower (lo f)) hl
  have dg (a : A) := omitted_sum (H.first_inj a) (H.first_card a) hg
  have dh (a : A) := omitted_sum (H.second_inj a) (H.second_card a) hh
  unfold osc
  linarith only [formula (hi f), formula (lo f), high, low,
    (dg (hi f)).1, (dg (lo f)).2, (dh (hi f)).1, (dh (lo f)).2,
    mul_le_mul_of_nonneg_left diff hk]

-- If m is the largest oscillation, the three row inequalities give
-- (n - 4d) m ≤ d k. Use k = 0 for the kernel and k = 1 for positivity.
private lemma max_bound {x y z k : ℚ} (hn : 0 < n) (hd : 7 * d ≤ n)
    (hk : 0 ≤ k)
    (hx : ((n : ℚ) - 2 * d) * x ≤ d * (k + y + z))
    (hy : ((n : ℚ) - 2 * d) * y ≤ d * (k + z + x))
    (hz : ((n : ℚ) - 2 * d) * z ≤ d * (k + x + y)) :
    x ≤ k / 3 ∧ y ≤ k / 3 ∧ z ≤ k / 3 := by
  let m := max x (max y z)
  have ax : x ≤ m := le_max_left _ _
  have ay : y ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have az : z ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hd' : 7 * (d : ℚ) ≤ n := by exact_mod_cast hd
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have dm : (n : ℚ) - 4 * d > 0 := by linarith
  have h : ((n : ℚ) - 2 * d) * m ≤ d * (k + m + m) := by
    have du : (0 : ℚ) ≤ d := by positivity
    have hx' := hx.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ay) az) du)
    have hy' := hy.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl az) ax) du)
    have hz' := hz.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ax) ay) du)
    rcases max_choice x (max y z) with a | a
    · exact (congrArg (fun i => ((n : ℚ) - 2 * d) * i) a).le.trans hx'
    · rcases max_choice y z with b | b
      · exact (congrArg (fun i => ((n : ℚ) - 2 * d) * i) (a.trans b)).le.trans hy'
      · exact (congrArg (fun i => ((n : ℚ) - 2 * d) * i) (a.trans b)).le.trans hz'
  have hmk : m ≤ k / 3 := by
    apply le_of_mul_le_mul_left _ dm
    linarith only [h, mul_le_mul_of_nonneg_right hd' hk]
  exact ⟨ax.trans hmk, ay.trans hmk, az.trans hmk⟩

end Oscillation

section System

private abbrev Variables (A B C : Type*) :=
  (A → ℚ) × (B → ℚ) × (C → ℚ) × ℚ × ℚ × ℚ

private def potential (π : E → A) (τ : E → B) (υ : E → C)
    (x : Variables A B C) (e : E) : ℚ := x.1 (π e) + x.2.1 (τ e) + x.2.2.1 (υ e)

/-- Constants for the three common row sums balance the three mean constraints. -/
private def system (π : E → A) (τ : E → B) (υ : E → C) :
    Variables A B C →ₗ[ℚ] Variables A B C where
  toFun x :=
    (fun a => marginal π (potential π τ υ x) a + x.2.2.2.1,
     fun b => marginal τ (potential π τ υ x) b + x.2.2.2.2.1,
     fun c => marginal υ (potential π τ υ x) c + x.2.2.2.2.2,
     ∑ a, x.1 a, ∑ b, x.2.1 b, ∑ c, x.2.2.1 c)
  map_add' := by
    intro x y
    have eq : potential π τ υ (x + y) = potential π τ υ x + potential π τ υ y := by
      funext e
      simp only [potential, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      abel
    simp only [Prod.ext_iff, funext_iff, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      eq, marginal, sum_add_distrib, add_add_add_comm, implies_true, and_self]
  map_smul' := by
    intro r x
    have eq : potential π τ υ (r • x) = r • potential π τ υ x := by
      funext e
      simp [potential, mul_add]
    simp only [Prod.ext_iff, funext_iff, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      eq, marginal, RingHom.id_apply, smul_add, Finset.smul_sum, implies_true, and_self]

private def rhs (π : E → A) (τ : E → B) (υ : E → C) (k : ℚ) : Variables A B C :=
  (fun a => -k * (row π a).card, fun b => -k * (row τ b).card,
   fun c => -k * (row υ c).card, 0, 0, 0)

variable {π : E → A} {τ : E → B} {υ : E → C} {n d : ℕ}

private lemma equations {x : Variables A B C} {k : ℚ}
    (he : system π τ υ x = rhs π τ υ k) :
    (∀ a, marginal π (potential π τ υ x) a + x.2.2.2.1 = -k * (row π a).card) ∧
    (∀ b, marginal τ (potential π τ υ x) b + x.2.2.2.2.1 = -k * (row τ b).card) ∧
    (∀ c, marginal υ (potential π τ υ x) c + x.2.2.2.2.2 = -k * (row υ c).card) ∧
    (∑ a, x.1 a) = 0 ∧ (∑ b, x.2.1 b) = 0 ∧ (∑ c, x.2.2.1 c) = 0 := by
  simp only [Prod.ext_iff] at he
  obtain ⟨a, b, c, f, g, h⟩ := he
  exact ⟨congrFun a, congrFun b, congrFun c, f, g, h⟩

variable [Nonempty A] [Nonempty B] [Nonempty C]

private lemma solution_bound (ha : RowBounds π τ υ n d) (hb : RowBounds τ υ π n d)
    (hc : RowBounds υ π τ n d) (hn : 0 < n) (hd : 7 * d ≤ n)
    {x : Variables A B C} {k : ℚ} (hk : 0 ≤ k) (he : system π τ υ x = rhs π τ υ k) :
    osc x.1 ≤ k / 3 ∧ osc x.2.1 ≤ k / 3 ∧ osc x.2.2.1 ≤ k / 3 := by
  obtain ⟨ea, eb, ec, fa, fb, fc⟩ := equations he
  apply max_bound hn hd hk
  · exact one_row_bound ha fa fb fc hk (fun _ => rfl) ea
  · exact one_row_bound hb fb fc fa hk (fun _ => by unfold potential; ac_rfl) eb
  · exact one_row_bound hc fc fa fb hk (fun _ => by unfold potential; ac_rfl) ec

private lemma surjective_system (ha : RowBounds π τ υ n d) (hb : RowBounds τ υ π n d)
    (hc : RowBounds υ π τ n d) (hn : 0 < n) (hd : 7 * d ≤ n) :
    Function.Surjective (system π τ υ) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨f, g, h, r, s, t⟩ he
  have eq : system π τ υ (f, g, h, r, s, t) = rhs π τ υ 0 := by
    rw [he]
    simp [rhs, Prod.ext_iff, funext_iff]
  obtain ⟨a, b, c⟩ := solution_bound ha hb hc hn hd le_rfl eq
  obtain ⟨ea, eb, ec, fa, fb, fc⟩ := equations eq
  have ef : f = 0 := zero_of_osc fa (by simpa using a)
  have eg : g = 0 := zero_of_osc fb (by simpa using b)
  have eh : h = 0 := zero_of_osc fc (by simpa using c)
  subst f g h
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨j⟩ := ‹Nonempty B›
  obtain ⟨k⟩ := ‹Nonempty C›
  have er : r = 0 := by simpa [marginal, potential] using ea i
  have es : s = 0 := by simpa [marginal, potential] using eb j
  have et : t = 0 := by simpa [marginal, potential] using ec k
  rw [er, es, et]
  rfl

end System

section Coupling

variable {π : E → A} {τ : E → B} {υ : E → C} {n d : ℕ}

private lemma normalized_marginal {w : E → ℚ} (hw : 0 < ∑ e, w e)
    {r : ℚ} (hr : ∀ a, marginal π w a = r) (a : A) :
    marginal π (fun e => w e / ∑ i, w i) a = 1 / (Fintype.card A : ℚ) := by
  have total : (∑ e, w e) = Fintype.card A * r := by
    rw [← sum_fiberwise univ π w]
    change ∑ a, marginal π w a = _
    simp [hr]
  rw [marginal, ← sum_div]
  change marginal π w a / _ = _
  rw [hr]
  have hc : (Fintype.card A : ℚ) ≠ 0 := by
    intro hc
    rw [total, hc, zero_mul] at hw
    exact lt_irrefl _ hw
  exact (div_eq_div_iff hw.ne' hc).mpr (by rw [one_mul, total, mul_comm])

/-- Normalize positive weights once the marginal in each part is constant.
The three constants may differ. -/
theorem normalize [Nonempty E] {w : E → ℚ} (hw : ∀ e, 0 < w e)
    {r s t : ℚ} (hr : ∀ a, marginal π w a = r)
    (hs : ∀ b, marginal τ w b = s) (ht : ∀ c, marginal υ w c = t) :
    IsCoupling π τ υ (fun e => w e / ∑ i, w i) := by
  have h : 0 < ∑ e, w e := sum_pos (fun e _ => hw e) univ_nonempty
  exact ⟨fun e => div_pos (hw e) h, by rw [← sum_div, div_self h.ne'],
    normalized_marginal h hr, normalized_marginal h hs, normalized_marginal h ht⟩

omit [Fintype A] in
private lemma add_one {w : E → ℚ} {t : ℚ}
    (he : ∀ a, marginal π w a + t = -(1 : ℚ) * (row π a).card) (a : A) :
    marginal π (fun e => 1 + w e) a = -t := by
  rw [marginal, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  unfold marginal at he
  linarith only [he a]

/-- A dense partial Latin square admits a positive rational law with uniform
marginals. The threshold includes equality at `n = 7 * d`. -/
theorem exists_coupling [Nonempty A] [Nonempty B] [Nonempty C]
    (ha : RowBounds π τ υ n d) (hb : RowBounds τ υ π n d)
    (hc : RowBounds υ π τ n d) (hn : 0 < n) (hd : 7 * d ≤ n) :
    ∃ w : E → ℚ, IsCoupling π τ υ w := by
  obtain ⟨i⟩ := ‹Nonempty A›
  have hpos : 0 < (row π i).card := by
    have := ha.lower i
    omega
  obtain ⟨e, _⟩ := card_pos.mp hpos
  have : Nonempty E := ⟨e⟩
  obtain ⟨x, eq⟩ := surjective_system ha hb hc hn hd (rhs π τ υ 1)
  obtain ⟨a, b, c⟩ := solution_bound ha hb hc hn hd zero_le_one eq
  obtain ⟨ea, eb, ec, fa, fb, fc⟩ := equations eq
  have hw (i : E) : 0 < 1 + potential π τ υ x i := by
    unfold potential
    linarith only [lower_of_osc fa a (π i), lower_of_osc fb b (τ i),
      lower_of_osc fc c (υ i)]
  exact ⟨_, normalize hw (add_one ea) (add_one eb) (add_one ec)⟩

end Coupling
section Latin

variable {X : Type*} {S T U : Finset X} {R : X → X → X → Prop} {d : ℕ}

/-- Every choice of two labels has a unique completion. -/
structure IsLatin (R : X → X → X → Prop) : Prop where
  third : ∀ x y, ∃! z, R x y z
  first : ∀ y z, ∃! x, R x y z
  second : ∀ z x, ∃! y, R x y z

private lemma rotate (h : IsLatin R) : IsLatin (fun y z x => R x y z) :=
  ⟨h.first, h.second, h.third⟩

/-- The allowed triples after restricting the three alphabets. -/
abbrev Triples (R : X → X → X → Prop) (S T U : Finset X) :=
  {e : ↥S × ↥T × ↥U // R e.1 e.2.1 e.2.2}

/-- Existence of a full-support rational law on the retained triples.
This packages the finite enumeration used by all three marginals. -/
def HasCoupling (R : X → X → X → Prop) (S T U : Finset X) : Prop :=
  ∃ w : Triples R S T U → ℚ,
    IsCoupling (fun e => e.val.1) (fun e => e.val.2.1) (fun e => e.val.2.2) w

private lemma value_of_mem_row {Y : Type*} {π : E → Y} {a : Y}
    {e : E} (he : e ∈ row π a) : π e = a := (mem_filter.mp he).2

variable [Fintype X]

-- Any missing label from a projected row forces a distinct deleted completion.
private lemma row_card_bound {Y : Type*} (π : E → Y) (τ : E → ↥T) (a : Y)
    (rel : X → X → Prop) (hex : ∀ b, ∃! c, rel b c) (hinj : ∀ c, ∃! b, rel b c)
    (fill : ∀ (b : ↥T) (c : ↥U), rel b c → ∃ e, π e = a ∧ τ e = b)
    (hu : Fintype.card X ≤ U.card + d) :
    Fintype.card ↥T ≤ (row π a).card + d := by
  choose f hf using fun b : ↥T => (hex b).exists
  have h : #(univ \ (row π a).image τ) ≤ #(univ \ U) := by
    apply card_le_card_of_injOn f
    · intro b hb
      refine mem_sdiff.mpr ⟨mem_univ _, fun hU => ?_⟩
      obtain ⟨e, hp, hq⟩ := fill b ⟨f b, hU⟩ (hf b)
      apply (mem_sdiff.mp hb).2
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hp⟩, hq⟩
    · intro b _ b' _ he
      exact Subtype.ext ((hinj (f b')).unique (by rw [← he]; exact hf b) (hf b'))
  rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
    card_univ, card_univ] at h
  have : #((row π a).image τ) ≤ #(row π a) := card_image_le
  omega

private lemma latin_bounds (h : IsLatin R)
    (ht : Fintype.card X ≤ T.card + d) (hu : Fintype.card X ≤ U.card + d)
    (π : E → ↥S) (τ : E → ↥T) (υ : E → ↥U)
    (legal : ∀ e, R (π e) (τ e) (υ e))
    (unique : ∀ e e', π e = π e' → τ e = τ e' → υ e = υ e' → e = e')
    (full : ∀ (a : ↥S) (b : ↥T) (c : ↥U), R a b c → ∃ e, π e = a ∧ τ e = b ∧ υ e = c) :
    RowBounds π τ υ (Fintype.card X) d := by
  have card (a : ↥S) : Fintype.card ↥T ≤ (row π a).card + d := by
    apply row_card_bound π τ a (R a) (h.third a) (fun c => h.second c a) _ hu
    intro b c hc
    obtain ⟨e, ep, eq, _⟩ := full a b c hc
    exact ⟨e, ep, eq⟩
  refine ⟨?_, ?_, ?_, card, ?_⟩
  · intro a
    have ha := card a
    rw [Fintype.card_coe] at ha
    omega
  · intro a e he e' he' eq
    have ep : π e = π e' := (value_of_mem_row he).trans (value_of_mem_row he').symm
    apply unique e e' ep eq
    exact Subtype.ext ((h.third (π e') (τ e')).unique (by rw [← ep, ← eq]; exact legal e) (legal e'))
  · intro a e he e' he' er
    have ep : π e = π e' := (value_of_mem_row he).trans (value_of_mem_row he').symm
    refine unique e e' ep ?_ er
    exact Subtype.ext ((h.second (υ e') (π e')).unique (by rw [← ep, ← er]; exact legal e) (legal e'))
  · intro a
    apply row_card_bound π υ a (fun c b => R a b c) (fun c => h.second c a) (h.third a) _ ht
    intro c b hc
    obtain ⟨e, ep, _, er⟩ := full a b c hc
    exact ⟨e, ep, er⟩

/-- Deleting at most a seventh of the labels independently in each part of a Latin
square leaves a strictly positive rational probability law with uniform marginals. -/
theorem exists_latin_coupling [Nonempty X] (h : IsLatin R)
    (hs : Fintype.card X ≤ S.card + d) (ht : Fintype.card X ≤ T.card + d)
    (hu : Fintype.card X ≤ U.card + d) (hd : 7 * d ≤ Fintype.card X) :
    HasCoupling R S T U := by
  have hn : 0 < Fintype.card X := Fintype.card_pos
  have : Nonempty ↥S := (card_pos.mp (by omega : 0 < S.card)).to_subtype
  have : Nonempty ↥T := (card_pos.mp (by omega : 0 < T.card)).to_subtype
  have : Nonempty ↥U := (card_pos.mp (by omega : 0 < U.card)).to_subtype
  refine exists_coupling ?_ ?_ ?_ hn hd
  · apply latin_bounds h ht hu _ _ _ (fun e => e.property)
    · exact fun _ _ hx hy hz => Subtype.ext (Prod.ext hx (Prod.ext hy hz))
    · exact fun a b c he => ⟨⟨(a,b,c), he⟩, rfl, rfl, rfl⟩
  · apply latin_bounds (rotate h) hu hs _ _ _ (fun e => e.property)
    · exact fun _ _ hy hz hx => Subtype.ext (Prod.ext hx (Prod.ext hy hz))
    · exact fun b c a he => ⟨⟨(a,b,c), he⟩, rfl, rfl, rfl⟩
  · apply latin_bounds (rotate (rotate h)) hs ht _ _ _ (fun e => e.property)
    · exact fun _ _ hz hx hy => Subtype.ext (Prod.ext hx (Prod.ext hy hz))
    · exact fun c a b he => ⟨⟨(a,b,c), he⟩, rfl, rfl, rfl⟩

/-- Equal marginals for a prescribed ordered product in any finite group. -/
theorem exists_product_coupling [Group X] (t : X)
    (hs : Fintype.card X ≤ S.card + d) (ht : Fintype.card X ≤ T.card + d)
    (hu : Fintype.card X ≤ U.card + d) (hd : 7 * d ≤ Fintype.card X) :
    HasCoupling (fun x y z => x * y * z = t) S T U := by
  refine exists_latin_coupling ⟨?_, ?_, ?_⟩ hs ht hu hd
  · intro x y
    refine ⟨(x*y)⁻¹ * t, mul_inv_cancel_left _ _, ?_⟩
    intro z hz
    exact mul_left_cancel (hz.trans (mul_inv_cancel_left (x*y) t).symm)
  · intro y z
    have H : t * (y*z)⁻¹ * y * z = t := by group
    exact ⟨t * (y*z)⁻¹, H, fun x hx => mul_right_cancel (mul_right_cancel (hx.trans H.symm))⟩
  · intro z x
    have H : x * (x⁻¹ * t * z⁻¹) * z = t := by group
    exact ⟨x⁻¹ * t * z⁻¹, H, fun y hy => mul_left_cancel (mul_right_cancel (hy.trans H.symm))⟩

end Latin

end
end GoldbachCircleToolkit.FiniteProductCoupling
