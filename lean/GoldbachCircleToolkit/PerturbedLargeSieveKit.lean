import Mathlib

/-!
# From separated samples to perturbed families

A separated large-sieve inequality is an input. The transfer to a repeated
family of samples uses only local counts. The proof selects a maximum-weight
sample and deletes its neighbours, keeping the original indices until the
selection step. The output is a set of points in the ambient space.

The bilinear application counts offsets locally within each fibre. Hence a
large offset set can have cost one when its images are sufficiently separated.

Original implementation by dhw1225 with OpenAI Codex (GPT-6), Apache-2.0.
-/

open Finset
namespace GoldbachCircleToolkit.PerturbedLargeSieve

variable {X ι κ δ : Type*} [PseudoMetricSpace X]

/-- A ball containing at most K indices costs at most K times the weight
of its heaviest remaining sample. Repetitions of a point count separately. -/
theorem exists_separated_sample (s : Finset ι) (f : ι → X) (w : X → ℝ)
    {r : ℝ} {K : ℕ} (hr : 0 < r) (hw : ∀ x, 0 ≤ w x)
    (hK : ∀ i ∈ s, (s.filter fun j => dist (f i) (f j) < r).card ≤ K) :
    ∃ t : Finset X, (∀ y ∈ t, ∃ i ∈ s, f i = y) ∧
      (t : Set X).Pairwise (fun x y => r ≤ dist x y) ∧
      ∑ i ∈ s, w (f i) ≤ (K : ℝ) * ∑ y ∈ t, w y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => w (f j)) hs
      let a := s.filter fun j => dist (f i) (f j) < r
      have ha : a ⊆ s := filter_subset _ _
      have hi' : i ∈ a := mem_filter.mpr ⟨hi, by simpa using hr⟩
      have hk' (j) (hj : j ∈ s \ a) :
          ((s \ a).filter fun k => dist (f j) (f k) < r).card ≤ K := by
        apply le_trans _ (hK j (mem_sdiff.mp hj).1)
        exact card_le_card fun k hk => mem_filter.mpr
          ⟨(mem_sdiff.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
      obtain ⟨t, ht, hgap, hsum⟩ := ih _ (sdiff_ssubset ha ⟨i, hi'⟩) hk'
      have hfar (y) (hy : y ∈ t) : r ≤ dist (f i) y := by
        obtain ⟨j, hj, rfl⟩ := ht y hy
        exact le_of_not_gt fun h => (mem_sdiff.mp hj).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
      have hi₀ : f i ∉ t := fun h => hr.not_ge (by simpa using hfar _ h)
      refine ⟨insert (f i) t, ?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact ⟨i, hi, rfl⟩
        obtain ⟨j, hj, he⟩ := ht y h
        exact ⟨j, (mem_sdiff.mp hj).1, he⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · exact hfar _ hy
        · rw [dist_comm]
          exact hfar _ hx
        · exact hgap hx hy hxy
      · have hdel : ∑ j ∈ a, w (f j) ≤ (K : ℝ) * w (f i) := by
          refine (sum_le_card_nsmul a (fun j => w (f j)) (w (f i))
            (fun j hj => hmax j (ha hj))).trans ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK i hi)) (hw _)
        rw [sum_insert hi₀, mul_add, add_comm ((K : ℝ) * w (f i)),
          ← sum_sdiff (f := fun j => w (f j)) ha]
        exact add_le_add hsum hdel
    · refine ⟨∅, ?_⟩
      simp [not_nonempty_iff_eq_empty.mp hs]

/-- The local cost of a family of perturbed points is bounded by the
number J of nearby centre keys, the maximal key multiplicity H, and the
number K of nearby offsets for a fixed index. The centre radius grows
from r to r + R, where R bounds the displacement. -/
theorem count_near_perturbations [DecidableEq κ]
    (s : Finset ι) (d : Finset δ) (key : ι → κ) (center : κ → X)
    (point : ι → δ → X) {r R : ℝ} {J H K : ℕ}
    (hR : ∀ i ∈ s, ∀ u ∈ d, dist (point i u) (center (key i)) ≤ R)
    (hJ : ∀ x, ((s.image key).filter fun c => dist x (center c) < r + R).card ≤ J)
    (hH : ∀ c ∈ s.image key, (s.filter fun i => key i = c).card ≤ H)
    (hK : ∀ i ∈ s, ∀ x, (d.filter fun u => dist x (point i u) < r).card ≤ K)
    (x : X) :
    ((s ×ˢ d).filter fun z => dist x (point z.1 z.2) < r).card ≤ K * (H * J) := by
  classical
  let a := s.filter fun i => dist x (center (key i)) < r + R
  let c := (s.image key).filter fun k => dist x (center k) < r + R
  have ha : a.card ≤ H * J := by
    refine le_trans (b := H * c.card) ?_ (Nat.mul_le_mul_left H (hJ x))
    apply card_le_mul_card_image_of_maps_to (f := key)
    · intro i hi
      obtain ⟨his, hir⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem key his, hir⟩
    · intro k hk
      apply le_trans _ (hH k (mem_filter.mp hk).1)
      exact card_le_card fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  refine le_trans (b := K * a.card) ?_ (Nat.mul_le_mul_left K ha)
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
  · rintro ⟨i, u⟩ hz
    obtain ⟨hsd, hu⟩ := mem_filter.mp hz
    obtain ⟨hi, hud⟩ := mem_product.mp hsd
    exact mem_filter.mpr ⟨hi, (dist_triangle x (point i u) (center (key i))).trans_lt
      (add_lt_add_of_lt_of_le hu (hR i hi u hud))⟩
  · intro i hi
    apply le_trans _ (hK i (mem_filter.mp hi).1 x)
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨j, u⟩ hz
      obtain ⟨hzu, he⟩ := mem_filter.mp hz
      change j = i at he
      subst j
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hzu).1).2, (mem_filter.mp hzu).2⟩
    · intro z hz y hy he
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm) he

/-- Twice the ball radius suffices for unit local multiplicity, including
the endpoint since the balls are open. -/
theorem count_le_one_of_separated (d : Finset δ) (f : δ → X) {r : ℝ}
    (h : (d : Set δ).Pairwise (fun a b => 2 * r ≤ dist (f a) (f b))) (x : X) :
    (d.filter fun u => dist x (f u) < r).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha', hax⟩ := mem_filter.mp ha
  obtain ⟨hb', hbx⟩ := mem_filter.mp hb
  by_contra hne
  have hgap := h ha' hb' hne
  have htri := dist_triangle (f a) x (f b)
  rw [dist_comm (f a) x] at htri
  linarith only [hgap, htri, hax, hbx]

/-- Transfer the bound B for separated sets to an indexed family. Only
separated subsets of the actual samples have to satisfy the input bound. -/
theorem perturbed_energy [DecidableEq κ]
    (s : Finset ι) (d : Finset δ) (key : ι → κ) (center : κ → X)
    (point : ι → δ → X) (F : X → ℂ) {r R B : ℝ} {J H K : ℕ}
    (hr : 0 < r)
    (hR : ∀ i ∈ s, ∀ u ∈ d, dist (point i u) (center (key i)) ≤ R)
    (hJ : ∀ x, ((s.image key).filter fun c => dist x (center c) < r + R).card ≤ J)
    (hH : ∀ c ∈ s.image key, (s.filter fun i => key i = c).card ≤ H)
    (hK : ∀ i ∈ s, ∀ x, (d.filter fun u => dist x (point i u) < r).card ≤ K)
    (hB : ∀ t : Finset X, (∀ y ∈ t, ∃ i ∈ s, ∃ u ∈ d, point i u = y) →
      (t : Set X).Pairwise (fun x y => r ≤ dist x y) → ∑ y ∈ t, ‖F y‖ ^ 2 ≤ B) :
    ∑ i ∈ s, ∑ u ∈ d, ‖F (point i u)‖ ^ 2 ≤ (K : ℝ) * (H * (J : ℝ)) * B := by
  let f (z : ι × δ) := point z.1 z.2
  obtain ⟨t, ht, hsep, hsum⟩ := exists_separated_sample (s ×ˢ d) f
    (fun x => ‖F x‖ ^ 2) hr (fun _ => sq_nonneg _)
    (fun z _ => count_near_perturbations s d key center point hR hJ hH hK (f z))
  have hsupport (y) (hy : y ∈ t) : ∃ i ∈ s, ∃ u ∈ d, point i u = y := by
    obtain ⟨⟨i, u⟩, h, he⟩ := ht y hy
    exact ⟨i, (mem_product.mp h).1, u, (mem_product.mp h).2, he⟩
  rw [sum_product, Nat.cast_mul, Nat.cast_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (hB t hsupport hsep) (by positivity))

/-- Cauchy–Schwarz in the coefficient variable, followed by one joint
large-sieve estimate. The point may depend on all three indices. No
factorisation of the offset dependence of F is required. -/
theorem bilinear_perturbed_energy {α β : Type*} [DecidableEq κ]
    (v : Finset α) (n : Finset β) (d : Finset δ) (key : α × β → κ)
    (center : κ → X) (point : α × β → δ → X) (F : X → ℂ) (b : β → ℂ)
    {r R B : ℝ} {J H K : ℕ} (hr : 0 < r)
    (hR : ∀ i ∈ v ×ˢ n, ∀ u ∈ d, dist (point i u) (center (key i)) ≤ R)
    (hJ : ∀ x, (((v ×ˢ n).image key).filter fun c => dist x (center c) < r + R).card ≤ J)
    (hH : ∀ c ∈ (v ×ˢ n).image key, ((v ×ˢ n).filter fun i => key i = c).card ≤ H)
    (hK : ∀ i ∈ v ×ˢ n, ∀ x, (d.filter fun u => dist x (point i u) < r).card ≤ K)
    (hB : ∀ t : Finset X, (∀ y ∈ t, ∃ i ∈ v ×ˢ n, ∃ u ∈ d, point i u = y) →
      (t : Set X).Pairwise (fun x y => r ≤ dist x y) → ∑ y ∈ t, ‖F y‖ ^ 2 ≤ B) :
    ∑ a ∈ v, ∑ u ∈ d, ‖∑ j ∈ n, b j * F (point (a, j) u)‖ ^ 2 ≤
      (∑ j ∈ n, ‖b j‖ ^ 2) * ((K : ℝ) * (H * (J : ℝ)) * B) := by
  have h := perturbed_energy (v ×ˢ n) d key center point F hr hR hJ hH hK hB
  rw [sum_product] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (sum_nonneg fun j _ => sq_nonneg (‖b j‖)))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (s := n) (t := d), mul_sum]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq n (fun j => ‖b j‖)
    (fun j => ‖F (point (a, j) u)‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using
    (norm_sum_le n (fun j => b j * F (point (a, j) u)))

/-- A concrete local count for the sup metric in any finite dimension.
Each coordinate uses half-open cells of width ρ. The last cell can be
shorter. Centres on the boundary of the open ball are excluded. -/
theorem count_sup_ball {m : ℕ} (s : Finset ι) (center : ι → Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : (s : Set ι).Pairwise (fun i j => ρ ≤ dist (center i) (center j)))
    (r : ℝ) (x : Fin m → ℝ) :
    (s.filter fun i => dist x (center i) < r).card ≤ ⌈2 * r / ρ⌉₊ ^ m := by
  classical
  let a := s.filter fun i => dist x (center i) < r
  let y (i : ι) (j : Fin m) := (center i j - x j + r) / ρ
  let code (i : ι) (j : Fin m) := ⌊y i j⌋₊
  let cells := Fintype.piFinset fun _ : Fin m => range ⌈2 * r / ρ⌉₊
  have hb (i) (hi : i ∈ a) (j : Fin m) : 0 ≤ y i j ∧ y i j < 2 * r / ρ := by
    have h := (dist_le_pi_dist x (center i) j).trans_lt (mem_filter.mp hi).2
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨div_nonneg (by linarith only [h]) hρ.le,
      (div_lt_div_iff_of_pos_right hρ).mpr (by linarith only [h])⟩
  have hm : Set.MapsTo code (a : Set ι) (cells : Set (Fin m → ℕ)) := by
    intro i hi
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_range.mpr (Nat.lt_ceil.mpr
      ((Nat.floor_le (hb i hi j).1).trans_lt (hb i hi j).2))
  have hinj : Set.InjOn code (a : Set ι) := by
    intro i hi k hk he
    by_contra hne
    apply (hsep (mem_filter.mp hi).1 (mem_filter.mp hk).1 hne).not_gt
    apply (dist_pi_lt_iff hρ).mpr
    intro j
    have hj : ⌊y i j⌋₊ = ⌊y k j⌋₊ := congrFun he j
    have hi₁ := Nat.floor_le (hb i hi j).1
    have hi₂ := Nat.lt_floor_add_one (y i j)
    have hk₁ := Nat.floor_le (hb k hk j).1
    have hk₂ := Nat.lt_floor_add_one (y k j)
    rw [hj] at hi₁ hi₂
    have h₁ : y i j - y k j < 1 := by linarith only [hi₂, hk₁]
    have h₂ : y k j - y i j < 1 := by linarith only [hk₂, hi₁]
    unfold y at h₁ h₂
    rw [← sub_div, div_lt_iff₀ hρ] at h₁ h₂
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [h₁, h₂]
  have hc : cells.card = ⌈2 * r / ρ⌉₊ ^ m := by simp [cells]
  exact (card_le_card_of_injOn code hm hinj).trans_eq hc

/-- Supply the separated energy input from unit vectors whose Gram kernel
vanishes at distances at least r. The pointwise majorant permits a common
normalization A. All vector hypotheses are local to the test set. -/
theorem separated_energy_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (t : Finset X) (F : X → ℂ) (v : X → E) (a : E)
    {r A : ℝ} (hA : 0 ≤ A)
    (hsep : (t : Set X).Pairwise (fun x y => r ≤ dist x y))
    (hunit : ∀ x ∈ t, ‖v x‖ = 1)
    (horth : ∀ x ∈ t, ∀ y ∈ t, r ≤ dist x y → inner ℂ (v x) (v y) = 0)
    (hdom : ∀ x ∈ t, ‖F x‖ ^ 2 ≤ A * ‖inner ℂ (v x) a‖ ^ 2) :
    ∑ x ∈ t, ‖F x‖ ^ 2 ≤ A * ‖a‖ ^ 2 := by
  have hv : Orthonormal ℂ (fun x : t => v x) := by
    refine ⟨fun x => hunit _ x.property, ?_⟩
    intro x y h
    exact horth _ x.property _ y.property (hsep x.property y.property
      (fun e => h (Subtype.ext e)))
  refine (sum_le_sum hdom).trans ?_
  rw [← mul_sum, ← sum_attach t (fun x => ‖inner ℂ (v x) a‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (hv.sum_inner_products_le a) hA

end GoldbachCircleToolkit.PerturbedLargeSieve
