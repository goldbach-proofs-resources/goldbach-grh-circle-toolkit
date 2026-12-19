/-
TwoProbeSelectionKit.lean

Independent implementation by ZanyDReam.

`two_probe_selection` counts ordered pairs that pass a target mass test
and a posterior fraction test after arbitrary exclusions. The proof
uses the excess of target mass over the required fraction of total mass.
`quarter_selection` supplies concrete thresholds from the same moments.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace GoldbachCircleToolkit.TwoProbeSelectionKit

variable {ι κ : Type*}

/-- Weighted mass retained by a specified pair of tests on the same object. -/
noncomputable def pairMass (X : Finset ι) (a : κ → ι → ℝ) (w : ι → ℝ)
    (r : κ × κ) : ℝ :=
  ∑ i ∈ X, w i * a r.1 i * a r.2 i

/-- Ordered pairs include repeats, so their total is an exact second moment. -/
theorem pair_mass_sum (X : Finset ι) (P : Finset κ) (a : κ → ι → ℝ) (w : ι → ℝ) :
    ∑ r ∈ P ×ˢ P, pairMass X a w r = ∑ i ∈ X, w i * (∑ p ∈ P, a p i) ^ 2 := by
  unfold pairMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sq, mul_assoc]

/-- Entries outside the forbidden set meeting both tests. The second test
uses multiplication so no convention on division by zero is needed. -/
noncomputable def selected [DecidableEq κ] (J D : Finset κ) (x y : κ → ℝ)
    (l θ : ℝ) : Finset κ :=
  J.filter (fun r => r ∉ D ∧ l ≤ x r ∧ θ * y r ≤ x r)

/-- A failed fraction test contributes nonpositive surplus. All other entries
cost at most `(1 - θ) * l` plus a surcharge on forbidden or selected entries. -/
theorem surplus_bound [DecidableEq κ] (J D : Finset κ) (x y : κ → ℝ) {F l θ : ℝ}
    (hxy : ∀ r ∈ J, x r ≤ y r) (hx : ∀ r ∈ J, x r ≤ F)
    (hl : 0 ≤ l) (hlF : l ≤ F) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∑ r ∈ J, x r) - θ * (∑ r ∈ J, y r) ≤
      (1 - θ) * (l * J.card + (F - l) *
        (D.card + ((selected J D x y l θ).card : ℝ))) := by
  let G := selected J D x y l θ
  have hd := sub_nonneg.mpr hlF
  have ht := sub_nonneg.mpr hθ.2
  have cap (A : Finset κ) :
      (∑ r ∈ J, if r ∈ A then F - l else 0) ≤ (F - l) * A.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (F - l)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (show J.filter (· ∈ A) ⊆ A from fun _ h => (Finset.mem_filter.mp h).2))) hd
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (b := (1 - θ) * ∑ r ∈ J, (l + (if r ∈ D then F - l else 0) +
    (if r ∈ G then F - l else 0))) ?_ ?_
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    by_cases hb : x r < θ * y r
    · exact (sub_nonpos.mpr hb.le).trans (mul_nonneg ht (by split_ifs <;> linarith))
    have hu : x r - θ * y r ≤ (1 - θ) * x r := by
      linarith [mul_le_mul_of_nonneg_left (hxy r hr) hθ.1]
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ ht)
    by_cases hs : x r < l
    · split_ifs <;> linarith
    by_cases hf : r ∈ D
    · rw [ite_eq_left hf]
      split <;> linarith [hx r hr]
    have hg : r ∈ G := Finset.mem_filter.mpr ⟨hr, hf, le_of_not_gt hs, le_of_not_gt hb⟩
    rw [ite_eq_right hf, ite_eq_left hg]
    linarith [hx r hr]
  · apply mul_le_mul_of_nonneg_left _ ht
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    change _ ≤ l * J.card + (F - l) * (D.card + (G.card : ℝ))
    linarith [cap D, cap G]

variable [DecidableEq κ] (X : Finset ι) (P : Finset κ) (D : Finset (κ × κ))
    (a : κ → ι → ℝ) (f w : ι → ℝ) {F α B t θ : ℝ}

/-- The target first moment and background second moment control the number
of usable pairs. Both moments are written for sums of tests, so the hypotheses
carry factors of the number of tests and its square, respectively. The signal
threshold is a fraction `t` of the original target mass `F`. -/
theorem two_probe_selection (hf : ∀ i ∈ X, 0 ≤ f i) (hw : ∀ i ∈ X, f i ≤ w i)
    (ha : ∀ p ∈ P, ∀ i ∈ X, a p i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i ∈ X, f i = F) (hF : 0 < F) (hα : 0 ≤ α)
    (hfirst : α * P.card * F ≤ ∑ i ∈ X, f i * (∑ p ∈ P, a p i))
    (hsecond : ∑ i ∈ X, w i * (∑ p ∈ P, a p i) ^ 2 ≤ B * (P.card : ℝ) ^ 2 * F)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    α ^ 2 * (P.card : ℝ) ^ 2 ≤ θ * B * (P.card : ℝ) ^ 2 +
      (1 - θ) * (t * (P.card : ℝ) ^ 2 + (1 - t) * (D.card +
        ((selected (P ×ˢ P) D (pairMass X a f) (pairMass X a w) (t * F) θ).card : ℝ))) := by
  have hxy : ∀ r ∈ P ×ˢ P, pairMass X a f r ≤ pairMass X a w r := by
    intro r hr
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hr
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw i hi) (ha _ hp i hi).1) (ha _ hq i hi).1
  have hx : ∀ r ∈ P ×ˢ P, pairMass X a f r ≤ F := by
    intro r hr
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hr
    rw [← hs]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_assoc]
    exact mul_le_of_le_one_right (hf i hi)
      ((mul_le_of_le_one_left (ha _ hq i hi).1 (ha _ hp i hi).2).trans (ha _ hq i hi).2)
  have hloss := surplus_bound (P ×ˢ P) D _ _ hxy hx (mul_nonneg ht.1 hF.le)
    (mul_le_of_le_one_left hF.le ht.2) hθ
  rw [pair_mass_sum, pair_mass_sum, Finset.card_product, Nat.cast_mul] at hloss
  have hc : α ^ 2 * (P.card : ℝ) ^ 2 * F ≤
      ∑ i ∈ X, f i * (∑ p ∈ P, a p i) ^ 2 := by
    apply le_of_mul_le_mul_right _ hF
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X
      (r := fun i => f i * (∑ p ∈ P, a p i))
      (fun i hi => mul_nonneg (hf i hi) (sq_nonneg (∑ p ∈ P, a p i))) hf
      (fun _ _ => le_of_eq (by ring))
    rw [hs] at hcs
    refine le_trans ?_ hcs
    rw [show α ^ 2 * (P.card : ℝ) ^ 2 * F * F = (α * P.card * F) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hfirst 2
  apply le_of_mul_le_mul_right _ hF
  linarith only [hc, hloss, mul_le_mul_of_nonneg_left hsecond hθ.1]


/-- For a positive target success rate `α`, at most `α²/4` of the pairs
may be forbidden. At least that fraction still pass both tests. The background
mass of each retained pair is positive because it dominates its signal. -/
theorem quarter_selection (hf : ∀ i ∈ X, 0 ≤ f i) (hw : ∀ i ∈ X, f i ≤ w i)
    (ha : ∀ p ∈ P, ∀ i ∈ X, a p i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i ∈ X, f i = F) (hF : 0 < F) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hfirst : α * P.card * F ≤ ∑ i ∈ X, f i * (∑ p ∈ P, a p i))
    (hsecond : ∑ i ∈ X, w i * (∑ p ∈ P, a p i) ^ 2 ≤ B * (P.card : ℝ) ^ 2 * F)
    (hD : (D.card : ℝ) ≤ α ^ 2 / 4 * (P.card : ℝ) ^ 2) :
    α ^ 2 / 4 * (P.card : ℝ) ^ 2 ≤
      ((selected (P ×ˢ P) D (pairMass X a f) (pairMass X a w)
        (α ^ 2 / 4 * F) (α ^ 2 / (4 * B))).card : ℝ) := by
  rcases P.eq_empty_or_nonempty with he | hp
  · subst P
    simp
  have hp' : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hp
  have hα' := hα.1
  have step {t θ : ℝ} := two_probe_selection X P D a f w (t := t) (θ := θ)
    hf hw ha hs hF hα'.le hfirst hsecond
  have hb : α ^ 2 ≤ B := by
    have h := step (t := 1) (θ := 1) ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, sub_self, zero_mul, add_zero] at h
    exact le_of_mul_le_mul_right h (by positivity)
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  have ht : α ^ 2 / 4 ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by positivity, by nlinarith [hα.2]⟩
  have hθ : α ^ 2 / (4 * B) ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hh := step ht hθ
  rw [show α ^ 2 / (4 * B) * B = α ^ 2 / 4 by field_simp] at hh
  let G := selected (P ×ˢ P) D (pairMass X a f) (pairMass X a w)
    (α ^ 2 / 4 * F) (α ^ 2 / (4 * B))
  have hsum : 0 ≤ (D.card : ℝ) + G.card := by positivity
  have hcost := mul_le_of_le_one_left hsum (sub_le_self 1 ht.1)
  have hcost' := mul_le_of_le_one_left
    (add_nonneg (mul_nonneg ht.1 (sq_nonneg (P.card : ℝ)))
      (mul_nonneg (sub_nonneg.mpr ht.2) hsum)) (sub_le_self 1 hθ.1)
  change _ ≤ (G.card : ℝ)
  linarith only [hh, hD, hcost, hcost']

end GoldbachCircleToolkit.TwoProbeSelectionKit
