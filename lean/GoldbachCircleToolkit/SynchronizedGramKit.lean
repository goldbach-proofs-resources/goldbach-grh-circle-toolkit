import Mathlib

/-!
# Finite Gram products and simultaneous events

`tilt_list` shows that multiplying a kernel entrywise by successive factors
`1 + gram v` preserves nonnegativity of the quadratic form and increases the
sum of entries. Repeated factors are allowed. Individual entries may be negative.
`common_count` combines a mass budget for the complement of an event with
Cauchy-Schwarz on the event itself.

Original formalization by Asaiuta with OpenAI Codex. Apache-2.0.
-/

open Finset

namespace GoldbachCircleToolkit.SynchronizedGram

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The real Gram kernel of a finite family of coordinate vectors. -/
noncomputable def gram (v : I → J → ℝ) (i j : I) : ℝ := ∑ x, v i x * v j x

/-- Nonnegativity of the quadratic form alone suffices. Symmetry is optional. -/
def QuadNonneg (K : I → I → ℝ) : Prop :=
  ∀ a : I → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * K i j

/-- Sum of all entries, including the diagonal. -/
noncomputable def mass (K : I → I → ℝ) : ℝ := ∑ i, ∑ j, K i j

theorem ones : QuadNonneg (fun _ _ : I => (1 : ℝ)) := by
  intro a
  simp only [mul_one, ← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

theorem QuadNonneg.mass_nonneg {K : I → I → ℝ} (h : QuadNonneg K) : 0 ≤ mass K := by
  simpa [mass] using h (fun _ => 1)

/-- Expand over the feature coordinates and apply the quadratic bound to each. -/
theorem QuadNonneg.times_gram {K : I → I → ℝ} (h : QuadNonneg K) (v : I → J → ℝ) :
    QuadNonneg (fun i j => K i j * gram v i j) := by
  intro a
  have aux := sum_nonneg (s := (univ : Finset J)) (fun x _ => h (fun i => a i * v i x))
  unfold gram
  simp only [mul_sum]
  rw [sum_comm] at aux
  refine aux.trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  ring

theorem tilt {K : I → I → ℝ} (h : QuadNonneg K) (v : I → J → ℝ) :
    QuadNonneg (fun i j => K i j * (1 + gram v i j)) ∧
    mass K ≤ mass (fun i j => K i j * (1 + gram v i j)) := by
  constructor
  · intro a
    simp only [mul_add, mul_one, sum_add_distrib]
    exact add_nonneg (h a) (h.times_gram v a)
  · simp only [mass, mul_add, mul_one, sum_add_distrib]
    exact le_add_of_nonneg_right (h.times_gram v).mass_nonneg

/-- The initial kernel may itself contain previously applied factors. -/
theorem tilt_list (V : List (I → J → ℝ)) {K : I → I → ℝ} (h : QuadNonneg K) :
    QuadNonneg (fun i j => K i j * (V.map (fun v => 1 + gram v i j)).prod) ∧
    mass K ≤ mass (fun i j => K i j * (V.map (fun v => 1 + gram v i j)).prod) := by
  induction V generalizing K with
  | nil => simp [h]
  | cons v vs ih =>
    obtain ⟨hp, hm⟩ := tilt h v
    obtain ⟨hp', hm'⟩ := ih hp
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact ⟨hp', hm.trans hm'⟩

/-- A pointwise cover by indexed losses and a tail leaves a lower bound on
the weight of a simultaneous event. The budget `m` can be chosen freely. -/
theorem common_mass {Ω : Type*} (S : Finset Ω) (good : Ω → Prop) [DecidablePred good]
    (W E : Ω → ℝ) (loss : I → Ω → ℝ) (m : ℝ)
    (cover : ∀ x ∈ S, W x ≤ (if good x then W x else 0) + E x + ∑ i, loss i x)
    (budget : m + (∑ x ∈ S, E x) + (∑ i, ∑ x ∈ S, loss i x) ≤ ∑ x ∈ S, W x) :
    m ≤ ∑ x ∈ S with good x, W x := by
  have h := sum_le_sum cover
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_comm (f := fun x i => loss i x)] at h
  linarith only [budget, h]

/-- A division-free count bound, valid also for an empty event. -/
theorem common_count {Ω : Type*} (S : Finset Ω) (good : Ω → Prop) [DecidablePred good]
    (W E : Ω → ℝ) (loss : I → Ω → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (cover : ∀ x ∈ S, W x ≤ (if good x then W x else 0) + E x + ∑ i, loss i x)
    (budget : m + (∑ x ∈ S, E x) + (∑ i, ∑ x ∈ S, loss i x) ≤ ∑ x ∈ S, W x) :
    m ^ 2 ≤ ((S.filter good).card : ℝ) * ∑ x ∈ S with good x, W x ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (S.filter good) (fun _ => (1 : ℝ)) W
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have h := common_mass S good W E loss m cover budget
  exact (pow_le_pow_left₀ hm h 2).trans cs

end GoldbachCircleToolkit.SynchronizedGram
