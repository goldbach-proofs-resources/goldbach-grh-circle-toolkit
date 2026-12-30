/-
Stability of three-term progression averages under restriction to residue classes.
The theorem `slice_variance_le` bounds the sum of the mean square deviations
over independent quotient maps. The cyclic specialization applies to any
pairwise coprime family of divisors, including composite moduli.

Original proof and formalization for this toolkit. See the attribution card.
-/
import Mathlib

open Finset
open scoped Classical BigOperators

noncomputable section

namespace GoldbachCircleToolkit.ThreeTermSlice

variable {I G : Type*} {H : I → Type*}
  [AddCommGroup G] [Fintype G]
  [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)]

/-- Each coordinate can be shifted by any prescribed amount while the others stay fixed. -/
def Independent (p : ∀ i, G →+ H i) : Prop :=
  ∀ i (u : H i), ∃ z : G, p i z = u ∧ ∀ j, i ≠ j → p j z = 0

/-- Density of the point `r` with respect to the uniform measure. -/
def pin {A : Type*} [Fintype A] (r u : A) : ℝ :=
  if u = r then Fintype.card A else 0

private lemma pin_pos {A : Type*} [Fintype A] (r u : A) : 0 ≤ pin r u := by
  unfold pin
  split <;> positivity

private lemma pin_symm {A : Type*} [Fintype A] (r u : A) : pin r u = pin u r := by
  simp [pin, eq_comm]

private lemma pin_mean {A : Type*} [Fintype A] [Nonempty A] (r : A) :
    𝔼 u, pin r u = 1 := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [expect_eq_sum_div_card, pin, hA]

private lemma pin_eval {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (u : A) :
    𝔼 r, f r * pin r u = f u := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [expect_eq_sum_div_card, pin, mul_ite, hA]

private lemma mean_abs {A : Type*} [Fintype A] (f : A → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (#(univ : Finset A) : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

private lemma mean_left (g f : G → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 x, g x * f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  have h : (𝔼 x, g x ^ 2) ≤ 1 := by
    calc
      _ ≤ 𝔼 _x : G, (1 : ℝ) := expect_le_expect fun x _ ↦ by
        simpa using pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2
      _ = 1 := Fintype.expect_const _
  exact (expect_mul_sq_le_sq_mul_sq univ g f).trans
    (mul_le_of_le_one_left (expect_nonneg fun _ _ ↦ sq_nonneg _) h)

variable {p : ∀ i, G →+ H i}

private lemma separate (hp : Independent p) (i : I) (f : H i → ℝ) (g : G → ℝ)
    (hg : ∀ x z, (∀ j, i ≠ j → p j z = 0) → g (x + z) = g x) :
    (𝔼 x, f (p i x) * g x) = (𝔼 r, f r) * (𝔼 x, g x) := by
  calc
    _ = 𝔼 u : H i, 𝔼 x, f (p i x + u) * g x := by
      conv_lhs => rw [← Fintype.expect_const (ι := H i) (𝔼 x, f (p i x) * g x)]
      refine expect_congr rfl fun u _ ↦ ?_
      obtain ⟨z, hz, ho⟩ := hp i u
      refine (Fintype.expect_equiv (Equiv.addRight z) _ _ fun x ↦ ?_).symm
      simp [hz, hg x z ho]
    _ = _ := by
      rw [expect_comm, mul_expect]
      refine expect_congr rfl fun x _ ↦ ?_
      rw [← expect_mul]
      exact congrArg (· * g x) (Fintype.expect_equiv (Equiv.addLeft (p i x)) _ f fun _ ↦ rfl)

private lemma single (hp : Independent p) (i : I) (f : H i → ℝ) :
    (𝔼 x, f (p i x)) = 𝔼 r, f r := by
  simpa only [mul_one, Fintype.expect_const] using
    separate hp i f (fun _ ↦ 1) (by intros; rfl)

private lemma two (hp : Independent p) {i j : I} (hij : i ≠ j)
    (f : H i → ℝ) (g : H j → ℝ) :
    (𝔼 x, f (p i x) * g (p j x)) = (𝔼 r, f r) * (𝔼 s, g s) := by
  refine (separate hp i f (fun x ↦ g (p j x)) ?_).trans ?_
  · intro x z hz
    simp [hz j hij]
  · rw [single hp j g]

private def K (p : ∀ i, G →+ H i) (i : I) (a x : G) : ℝ :=
  pin (p i a) (p i x) - 1

omit [Fintype G] in
private lemma K_shift {i : I} {z : G} (hz : p i z = 0) (a x : G) :
    K p i a (x + z) = K p i a x := by simp [K, hz]

private lemma K_cancel (hp : Independent p) (i : I) (a : G) (g : G → ℝ)
    (hg : ∀ x z, (∀ j, i ≠ j → p j z = 0) → g (x + z) = g x) :
    (𝔼 x, K p i a x * g x) = 0 := by
  simpa only [K, expect_sub_distrib, pin_mean, Fintype.expect_const, sub_self, zero_mul]
    using separate hp i (fun r ↦ pin (p i a) r - 1) g hg

private lemma pin_pair (hp : Independent p) {i j : I} (hij : i ≠ j) (a b : G) :
    (𝔼 x, pin (p i a) (p i x) * pin (p j b) (p j x)) = 1 := by
  rw [two hp hij (pin (p i a)) (pin (p j b)), pin_mean, pin_mean, mul_one]

-- With both densities centered, each of the two coordinates has mean zero
-- even with the other coordinate fixed. Distinct unordered pairs are orthogonal.
private def block (p : ∀ i, G →+ H i) (i j : I) (h : G) (g : G → ℝ) (x : G) : ℝ :=
  𝔼 a, g a * (K p i a x * K p j (a - h) x)

private lemma block_shift {i j : I} {z : G} (hi : p i z = 0) (hj : p j z = 0)
    (h : G) (g : G → ℝ) (x : G) :
    block p i j h g (x + z) = block p i j h g x := by
  simp only [block, K_shift hi, K_shift hj]

private lemma block_cancel_left (hp : Independent p) {i j : I} (hij : i ≠ j)
    (h : G) (g v : G → ℝ)
    (hv : ∀ x z, (∀ k, i ≠ k → p k z = 0) → v (x + z) = v x) :
    (𝔼 x, block p i j h g x * v x) = 0 := by
  simp only [block, expect_mul]
  rw [expect_comm]
  have zero (a : G) :
      (𝔼 x, g a * (K p i a x * K p j (a - h) x) * v x) = 0 := by
    simp_rw [mul_assoc, ← mul_expect]
    rw [K_cancel hp i a (fun x ↦ K p j (a - h) x * v x)
      (by intro x z hz; simp only [K_shift (hz j hij), hv x z hz]), mul_zero]
  simp only [zero, Fintype.expect_const]

private lemma block_cancel_right (hp : Independent p) {i j : I} (hij : i ≠ j)
    (h : G) (g v : G → ℝ)
    (hv : ∀ x z, (∀ k, j ≠ k → p k z = 0) → v (x + z) = v x) :
    (𝔼 x, block p i j h g x * v x) = 0 := by
  simp only [block, expect_mul]
  rw [expect_comm]
  have zero (a : G) :
      (𝔼 x, g a * (K p i a x * K p j (a - h) x) * v x) = 0 := by
    simp_rw [mul_comm (K p i a _), mul_assoc, ← mul_expect]
    rw [K_cancel hp j (a - h) (fun x ↦ K p i a x * v x)
      (by intro x z hz; simp only [K_shift (hz i hij.symm), hv x z hz]), mul_zero]
  simp only [zero, Fintype.expect_const]

private lemma block_orthogonal (hp : Independent p) {i j k l : I}
    (hij : i ≠ j) (ha : ¬(i = k ∧ j = l)) (hb : ¬(i = l ∧ j = k))
    (h : G) (g v : G → ℝ) :
    (𝔼 x, block p i j h g x * block p k l h v x) = 0 := by
  by_cases hi : i ≠ k ∧ i ≠ l
  · exact block_cancel_left hp hij h g _ fun x z hz ↦
      block_shift (hz k hi.1) (hz l hi.2) h v x
  have hj : j ≠ k ∧ j ≠ l := by grind
  exact block_cancel_right hp hij h g _ fun x z hz ↦
    block_shift (hz k hj.1) (hz l hj.2) h v x

-- Restoring the two point densities gives an averaging operator. Its difference
-- from the centered operator is orthogonal to the centered output.
private def box (p : ∀ i, G →+ H i) (i j : I) (h : G) (g : G → ℝ) (x : G) : ℝ :=
  𝔼 a, g a * (pin (p i a) (p i x) * pin (p j (a - h)) (p j x))

private lemma box_pairing (hp : Independent p) {i j : I} (hij : i ≠ j)
    (h : G) (g : G → ℝ) :
    (𝔼 x, block p i j h g x * box p i j h g x) =
    (𝔼 x, (block p i j h g x)^2) := by
  let B := block p i j h g
  have hi (a : G) : (𝔼 x, B x * K p i a x) = 0 :=
    block_cancel_right hp hij h g _ fun x z hz ↦ K_shift (hz i hij.symm) a x
  have hj (a : G) : (𝔼 x, B x * K p j a x) = 0 :=
    block_cancel_left hp hij h g _ fun x z hz ↦ K_shift (hz j hij) a x
  have h0 : (𝔼 x, B x) = 0 := by
    simpa only [mul_one] using block_cancel_left hp hij h g (fun _ ↦ 1) (by intros; rfl)
  have step (a x : G) :
      B x * (g a * (pin (p i a) (p i x) * pin (p j (a - h)) (p j x))) =
        B x * (g a * (K p i a x * K p j (a - h) x)) +
        g a * (B x * K p i a x + B x * K p j (a - h) x + B x) := by
    unfold K
    ring
  change (𝔼 x, B x * (𝔼 a, g a * (pin (p i a) (p i x) * pin (p j (a - h)) (p j x)))) =
    (𝔼 x, B x ^ 2)
  simp only [mul_expect, step, expect_add_distrib]
  have err : (𝔼 x, 𝔼 a, g a * (B x * K p i a x + B x * K p j (a-h) x + B x)) = 0 := by
    rw [expect_comm]
    simp only [← mul_expect, expect_add_distrib, hi, hj, h0, add_zero, mul_zero,
      Fintype.expect_const]
  rw [err, add_zero]
  simp only [← mul_expect, pow_two]
  rfl

private lemma box_sq (hp : Independent p) {i j : I} (hij : i ≠ j)
    (h : G) (g : G → ℝ) :
    (𝔼 x, box p i j h g x ^ 2) ≤ 𝔼 a, g a ^ 2 := by
  let W (a x : G) := pin (p i a) (p i x) * pin (p j (a - h)) (p j x)
  have row (x : G) : (𝔼 a, W a x) = 1 := by
    convert pin_pair hp hij x (x + h) using 1
    refine expect_congr rfl fun a _ ↦ ?_
    dsimp [W]
    rw [pin_symm (p i a), pin_symm (p j (a - h))]
    simp [pin, map_sub, map_add, sub_eq_iff_eq_add]
  have col (a : G) : (𝔼 x, W a x) = 1 := pin_pair hp hij a (a - h)
  calc
    _ ≤ 𝔼 x, 𝔼 a, g a ^ 2 * W a x := by
      refine expect_le_expect fun x _ ↦ ?_
      let b := box p i j h g x
      have h0 : (0 : ℝ) ≤ 𝔼 a, (g a ^ 2 * W a x -
          2 * b * (g a * W a x) + b ^ 2 * W a x) := by
        refine expect_nonneg fun a _ ↦ ?_
        convert mul_nonneg (sq_nonneg (g a - b))
          (show 0 ≤ W a x from mul_nonneg (pin_pos ..) (pin_pos ..)) using 1
        ring
      have e : (𝔼 a, g a * W a x) = b := rfl
      rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect, e, row] at h0
      change b ^ 2 ≤ _
      linarith
    _ = _ := by
      rw [expect_comm]
      simp only [← mul_expect, col, mul_one]

private lemma block_sq (hp : Independent p) {i j : I} (hij : i ≠ j)
    (h : G) (g : G → ℝ) :
    (𝔼 x, block p i j h g x ^ 2) ≤ 𝔼 a, g a ^ 2 := by
  have hc : (0 : ℝ) ≤ 𝔼 x,
      (block p i j h g x ^ 2 - 2 * (block p i j h g x * box p i j h g x) +
        box p i j h g x ^ 2) := by
    refine expect_nonneg fun x _ ↦ ?_
    nlinarith [sq_nonneg (block p i j h g x - box p i j h g x)]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, box_pairing hp hij] at hc
  linarith [box_sq hp hij h g]

variable [Fintype I]

-- In the squared sum, an ordered pair can interact only with itself and its reverse.
omit [AddCommGroup G] in
private lemma ordered_pairs (v : I → I → G → ℝ) (s : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hb : ∀ i j, (𝔼 x, v i j x ^ 2) ≤ s i * s j)
    (ho : ∀ i j k l, ¬(i = k ∧ j = l) → ¬(i = l ∧ j = k) →
      (𝔼 x, v i j x * v k l x) = 0) :
    (𝔼 x, (∑ i, ∑ j, v i j x)^2) ≤ 2 * (∑ i, s i)^2 := by
  have term (i j k l : I) :
      (𝔼 x, v i j x * v k l x) ≤
        (if i = k ∧ j = l then s i * s j else 0) +
          (if i = l ∧ j = k then s i * s j else 0) := by
    by_cases ha : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := ha
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact le_add_of_le_of_nonneg (by simpa only [pow_two] using hb i j)
        (by split; exact mul_nonneg (hs i) (hs j); exact le_rfl)
    rw [ite_eq_right ha, zero_add]
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      have ht : (0 : ℝ) ≤
          𝔼 x, (v i j x ^ 2 - 2 * (v i j x * v j i x) + v j i x ^ 2) :=
        expect_nonneg fun x _ ↦ by nlinarith [sq_nonneg (v i j x - v j i x)]
      rw [expect_add_distrib, expect_sub_distrib, ← mul_expect] at ht
      linarith [hb i j, hb j i]
    · next h => exact le_of_eq (ho i j k l ha h)
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 x, v i j x * v k l x := by
      simp only [pow_two, sum_mul]
      simp only [mul_sum, expect_sum_comm]
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, ((if i = k ∧ j = l then s i * s j else 0) +
          (if i = l ∧ j = k then s i * s j else 0)) := by
      exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦
        sum_le_sum fun l _ ↦ term i j k l
    _ = _ := by
      simp [ite_and, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring

private def cost (w : ∀ i, H i → ℝ) (i : I) : ℝ := 𝔼 r, w i r ^ 2

private def input (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ)
    (f : G → ℝ) (i j : I) (h a : G) : ℝ :=
  (f a * f (a + h)) * (w i (p i a) * w j (p j (a + h)))

private def off (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ)
    (f : G → ℝ) (h : G) (i j : I) (x : G) : ℝ :=
  if i = j then 0 else block p i j h (input p w f i j h) x

private lemma off_sq (hp : Independent p) (w : ∀ i, H i → ℝ)
    (f : G → ℝ) (hf : ∀ a, |f a| ≤ 1) (h : G) :
    (𝔼 x, (∑ i, ∑ j, off p w f h i j x) ^ 2) ≤ 2 * (∑ i, cost w i) ^ 2 := by
  have hn (i : I) : 0 ≤ cost w i := expect_nonneg fun _ _ ↦ sq_nonneg _
  refine ordered_pairs (off p w f h) (cost w) hn ?_ ?_
  · intro i j
    by_cases hij : i = j
    · simpa only [off, ite_eq_left hij, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Fintype.expect_const] using mul_nonneg (hn i) (hn j)
    simp only [off, ite_eq_right hij]
    refine (block_sq hp hij h _).trans ?_
    calc
      _ ≤ 𝔼 a, w i (p i a)^2 * w j (p j a + p j h)^2 := by
        refine expect_le_expect fun a _ ↦ ?_
        have ht : |f a * f (a+h)| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hf a)).trans (hf _)
        have hu : (f a * f (a+h))^2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
        rw [input, mul_pow, map_add, mul_pow (w i _)]
        exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hu
      _ = _ := by
        rw [two hp hij (fun r ↦ w i r ^ 2) (fun s ↦ w j (s + p j h) ^ 2)]
        exact congrArg (cost w i * ·) (Fintype.expect_equiv (Equiv.addRight (p j h))
          _ (fun r ↦ w j r ^ 2) fun _ ↦ rfl)
  · intro i j k l ha hb
    by_cases hij : i = j
    · simp [off, hij]
    by_cases hkl : k = l
    · simp [off, hkl]
    simpa only [off, ite_eq_right hij, ite_eq_right hkl] using
      block_orthogonal hp hij ha hb h (input p w f i j h) (input p w f k l h)

private def integrand (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ)
    (f g : G → ℝ) (i : I) (a b : G) : ℝ :=
  f (a + a - b) * g a * w i (p i a) * K p i a b

private def row (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ)
    (f g : G → ℝ) (i : I) (b : G) : ℝ :=
  𝔼 a, integrand p w f g i a b

private def diff (f : G → ℝ) (h x : G) : ℝ := f x * f (x + h + h)

omit [Fintype I] [Fintype G] in
private lemma K_flip (p : ∀ i, G →+ H i) (i : I) (a h x : G) :
    K p i (a + h) (a + a - x) = K p i (a - h) x := by
  have e : p i (a + a - x) = p i (a + h) ↔ p i x = p i (a - h) := by
    rw [map_sub, map_add, map_add, map_sub]
    constructor <;> intro hyp <;> apply sub_eq_zero.mp
    · rw [show p i x - (p i a - p i h) =
        (p i a + p i h) - (p i a + p i a - p i x) by abel, hyp, sub_self]
    · rw [hyp]; abel
  simp only [K, pin, e]

-- The two middle terms are a and a+h. Replacing b by a+a-x separates
-- the first factor, now at x and x+h+h, from the centered densities.
omit [Fintype I] in
private lemma change_vars (u v : G → G → ℝ) :
    (𝔼 b, (𝔼 a, u a b) * (𝔼 a, v a b)) =
      𝔼 h, 𝔼 x, 𝔼 a, u a (a + a - x) * v (a + h) (a + a - x) := by
  calc
    _ = 𝔼 b, 𝔼 a, 𝔼 c, u a b * v c b := by
      simp only [← mul_expect, ← expect_mul]
    _ = 𝔼 b, 𝔼 a, 𝔼 h, u a b * v (a + h) b := by
      refine expect_congr rfl fun b _ ↦ expect_congr rfl fun a _ ↦ ?_
      exact (Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl).symm
    _ = 𝔼 h, 𝔼 a, 𝔼 b, u a b * v (a + h) b := by
      conv_lhs => enter [2, b]; rw [expect_comm]
      rw [expect_comm]
      exact expect_congr rfl fun _ _ ↦ expect_comm ..
    _ = _ := by
      refine expect_congr rfl fun h _ ↦ ?_
      conv_rhs => rw [expect_comm]
      refine expect_congr rfl fun a _ ↦ ?_
      exact (Fintype.expect_equiv (Equiv.subLeft (a + a)) _ _ fun _ ↦ rfl).symm

omit [Fintype I] in
private lemma row_pair (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ) (f g : G → ℝ)
    {i j : I} (hij : i ≠ j) :
    (𝔼 b, row p w f g i b * row p w f g j b) =
      𝔼 h, 𝔼 x, diff f h x * off p w g h i j x := by
  rw [show (𝔼 b, row p w f g i b * row p w f g j b) =
      𝔼 h, 𝔼 x, 𝔼 a, integrand p w f g i a (a + a - x) *
        integrand p w f g j (a + h) (a + a - x) from
    change_vars (integrand p w f g i) (integrand p w f g j)]
  refine expect_congr rfl fun h _ ↦ expect_congr rfl fun x _ ↦ ?_
  rw [off, ite_eq_right hij, block, mul_expect]
  refine expect_congr rfl fun a _ ↦ ?_
  have e : K p i a (a + a - x) = K p i a x := by simpa using K_flip p i a 0 x
  rw [integrand, integrand, e, K_flip, sub_sub_cancel,
    show a + h + (a + h) - (a + a - x) = x + h + h by abel, diff, input]
  ring

omit [Fintype I] in
private lemma row_diag (hp : Independent p) (w : ∀ i, H i → ℝ)
    (f g : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (i : I) :
    (𝔼 b, row p w f g i b ^ 2) ≤ 4 * cost w i := by
  let c := 𝔼 r, |w i r|
  have hc : c^2 ≤ cost w i := by
    simpa only [c, cost, one_mul, sq_abs] using
      mean_left (G := H i) (fun _ ↦ 1) (fun r ↦ |w i r|) (by simp)
  have point (b : G) : |row p w f g i b| ≤ |w i (p i b)| + c := by
    refine (mean_abs _).trans ?_
    calc
      _ ≤ 𝔼 a, (pin (p i b) (p i a) * |w i (p i a)| + |w i (p i a)|) := by
        refine expect_le_expect fun a _ ↦ ?_
        have hfg : |f (a + a - b) * g a| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hg _)
        have hK : |K p i a b| ≤ pin (p i b) (p i a) + 1 := by
          rw [K, pin_symm]
          simpa only [abs_of_nonneg (pin_pos (p i b) (p i a)), abs_one] using
            abs_sub (pin (p i b) (p i a)) (1 : ℝ)
        rw [integrand, abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hfg) hK (abs_nonneg _)
          (abs_nonneg _)).trans (by apply le_of_eq; ring)
      _ = _ := by
        rw [expect_add_distrib, single hp i (fun r ↦ pin (p i b) r * |w i r|),
          single hp i (fun r ↦ |w i r|)]
        have hpv := pin_eval (fun r ↦ |w i r|) (p i b)
        simp_rw [pin_symm _ (p i b), mul_comm |w i _|] at hpv
        exact congrArg (· + c) hpv
  calc
    _ ≤ 𝔼 b, (2 * w i (p i b) ^ 2 + 2 * c ^ 2) := by
      refine expect_le_expect fun b _ ↦ ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (point b) 2
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (|w i (p i b)| - c), sq_abs (w i (p i b))]
    _ ≤ _ := by
      rw [expect_add_distrib, ← mul_expect, Fintype.expect_const,
        single hp i (fun r ↦ w i r ^ 2)]
      change 2 * cost w i + 2 * c ^ 2 ≤ _
      linarith

private lemma off_mean (hp : Independent p) (w : ∀ i, H i → ℝ)
    (f g : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 h, 𝔼 x, diff f h x * (∑ i, ∑ j, off p w g h i j x)) ≤
      (3 / 2 : ℝ) * ∑ i, cost w i := by
  have hn : 0 ≤ ∑ i, cost w i :=
    sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _
  refine (expect_le_expect (s := univ) (g := fun _ ↦ (3 / 2 : ℝ) * ∑ i, cost w i)
    ?_).trans_eq (Fintype.expect_const _)
  intro h _
  have hd (x : G) : |diff f h x| ≤ 1 := by
    rw [diff, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf _)
  have hsq := (mean_left _ _ hd).trans (off_sq hp w g hg h)
  nlinarith [sq_nonneg (∑ i, cost w i)]

-- The diagonal costs at most 4. For the remaining pairs the square root
-- of the factor 2 from reversing pairs is bounded by 3/2.
private lemma rows_sq (hp : Independent p) (w : ∀ i, H i → ℝ)
    (f g : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 b, (∑ i, row p w f g i b)^2) ≤ (11 / 2 : ℝ) * ∑ i, cost w i := by
  have term (i j : I) :
      (𝔼 b, row p w f g i b * row p w f g j b) ≤
        (if i = j then 4 * cost w i else 0) +
          𝔼 h, 𝔼 x, diff f h x * off p w g h i j x := by
    by_cases hij : i = j
    · subst j
      simpa [off, pow_two] using row_diag hp w f g hf hg i
    · rw [ite_eq_right hij, zero_add, row_pair p w f g hij]
  calc
    _ = ∑ i, ∑ j, 𝔼 b, row p w f g i b * row p w f g j b := by
      simp only [pow_two, sum_mul]
      simp only [mul_sum, expect_sum_comm]
    _ ≤ ∑ i, ∑ j, ((if i = j then 4 * cost w i else 0) +
          𝔼 h, 𝔼 x, diff f h x * off p w g h i j x) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ term i j
    _ = 4 * (∑ i, cost w i) +
        𝔼 h, 𝔼 x, diff f h x * (∑ i, ∑ j, off p w g h i j x) := by
      simp [sum_add_distrib, mul_sum, expect_sum_comm]
    _ ≤ _ := by linarith [off_mean hp w f g hf hg]

private def center (w : ∀ i, H i → ℝ) (i : I) (r : H i) : ℝ :=
  w i r - 𝔼 u, w i u

private lemma centers_sq (hp : Independent p) (w : ∀ i, H i → ℝ) :
    (𝔼 x, (∑ i, center w i (p i x)) ^ 2) ≤ ∑ i, cost w i := by
  have term (i j : I) :
      (𝔼 x, center w i (p i x) * center w j (p j x)) ≤
        if i = j then cost w i else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, single hp i (fun r ↦ center w i r * center w i r)]
      simp only [center, ← pow_two, sub_sq, cost, expect_add_distrib, expect_sub_distrib,
        ← expect_mul, ← mul_expect, Fintype.expect_const]
      nlinarith [sq_nonneg (𝔼 u, w i u)]
    · rw [ite_eq_right hij, two hp hij (center w i) (center w j)]
      simp only [center, expect_sub_distrib, Fintype.expect_const, sub_self, mul_zero, le_refl]
  calc
    _ = ∑ i, ∑ j, 𝔼 x, center w i (p i x) * center w j (p j x) := by
      simp only [pow_two, sum_mul]
      simp only [mul_sum, expect_sum_comm]
    _ ≤ ∑ i, ∑ j, if i = j then cost w i else 0 :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ term i j
    _ = _ := by simp

/-- Three-term arithmetic progression average, parametrized by middle and last entries. -/
def average (f g u : G → ℝ) : ℝ :=
  𝔼 a, 𝔼 b, u b * (f (a + a - b) * g a)

/-- The same average conditional on all entries having image `r` under `q`.
For a surjective map the two point densities normalize the two independent entries. -/
def slice {A : Type*} [AddCommGroup A] [Fintype A] (q : G →+ A)
    (f g u : G → ℝ) (r : A) : ℝ :=
  𝔼 a, 𝔼 b, u b * (f (a + a - b) * g a) * (pin r (q a) * pin r (q b))

private def meanPart (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ) (f g u : G → ℝ) : ℝ :=
  𝔼 a, (𝔼 b, u b * (f (a + a - b) * g a)) * (∑ i, center w i (p i a))

private def rowPart (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ) (f g u : G → ℝ) : ℝ :=
  𝔼 b, u b * (∑ i, row p w f g i b)

private lemma meanPart_sq (hp : Independent p) (w : ∀ i, H i → ℝ)
    (f g u : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) :
    meanPart p w f g u ^ 2 ≤ ∑ i, cost w i := by
  refine (mean_left _ _ ?_).trans (centers_sq hp w)
  intro a
  refine (mean_abs _).trans ?_
  refine (expect_le_expect (g := fun _ ↦ (1 : ℝ)) ?_).trans_eq (Fintype.expect_const _)
  intro b _
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hu b)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hg _))

private lemma pin_dual {A : Type*} [Fintype A] [Nonempty A]
    (w : A → ℝ) (a b : A) (z : ℝ) :
    (𝔼 r, w r * (z * (pin r a * pin r b))) - (𝔼 r, w r * z) =
      z * (w a - 𝔼 r, w r) + z * w a * (pin a b - 1) := by
  calc
    _ = z * (𝔼 r, (w r * pin r b) * pin r a) - (𝔼 r, w r) * z := by
      rw [mul_expect, expect_mul]
      refine congrArg (· - (𝔼 r, w r * z)) (expect_congr rfl fun r _ ↦ ?_)
      ring
    _ = _ := by rw [pin_eval (fun r ↦ w r * pin r b)]; ring

-- Split the joint restriction into a centered weight on the middle entry
-- and a term containing the centered equality constraint on the last entry.
private lemma pairing (p : ∀ i, G →+ H i) (w : ∀ i, H i → ℝ) (f g u : G → ℝ) :
    (∑ i, 𝔼 r, w i r * (slice (p i) f g u r - average f g u)) =
      meanPart p w f g u + rowPart p w f g u := by
  simp only [meanPart, rowPart, mul_sum, expect_sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [slice, average, row, mul_sub, mul_expect, expect_mul, expect_sub_distrib]
  have permute (v : H i → G → G → ℝ) :
      (𝔼 r, 𝔼 a, 𝔼 b, v r a b) = 𝔼 a, 𝔼 b, 𝔼 r, v r a b := by
    rw [expect_comm]
    exact expect_congr rfl fun _ _ ↦ expect_comm ..
  rw [permute, permute, ← expect_sub_distrib, expect_comm univ univ
    (fun b a ↦ u b * integrand p w f g i a b), ← expect_add_distrib]
  refine expect_congr rfl fun a _ ↦ ?_
  rw [← expect_sub_distrib, ← expect_add_distrib]
  refine expect_congr rfl fun b _ ↦ ?_
  rw [pin_dual (w i) (p i a) (p i b)]
  simp only [center, integrand, K]
  ring

/-- A weighted form of the variance inequality for real functions. The weights
may have either sign and need not have mean zero on any quotient. -/
theorem weighted_slice_sq_le (hp : Independent p) (w : ∀ i, H i → ℝ)
    (f g u : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) :
    (∑ i, 𝔼 r, w i r * (slice (p i) f g u r - average f g u)) ^ 2 ≤
      12 * ∑ i, 𝔼 r, w i r ^ 2 := by
  rw [pairing]
  have hA := meanPart_sq hp w f g u hf hg hu
  have hB : rowPart p w f g u ^ 2 ≤ (11 / 2 : ℝ) * ∑ i, cost w i :=
    (mean_left u _ hu).trans (rows_sq hp w f g hf hg)
  change _ ≤ 12 * ∑ i, cost w i
  nlinarith [sq_nonneg (2 * meanPart p w f g u - rowPart p w f g u)]

/-- For independent quotient maps, the sum of the mean square deviations of the
three-term progression averages on all fibers is bounded by an absolute constant. -/
theorem slice_variance_le (hp : Independent p) (f g u : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) :
    (∑ i, 𝔼 r, (slice (p i) f g u r - average f g u) ^ 2) ≤ 12 := by
  have ht := weighted_slice_sq_le hp (fun i r ↦ slice (p i) f g u r - average f g u)
    f g u hf hg hu
  simp only [← pow_two] at ht
  nlinarith

/-- A single prescribed residue on each quotient. The cardinality factor
is offset by inverse-modulus weights in the cyclic case. -/
theorem selected_slice_sq_le (hp : Independent p) (r : ∀ i, H i) (b : I → ℝ)
    (f g u : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) :
    (∑ i, b i * (slice (p i) f g u (r i) - average f g u)) ^ 2 ≤
      12 * ∑ i, (Fintype.card (H i) : ℝ) * b i ^ 2 := by
  let w (i : I) (a : H i) := b i * pin a (r i)
  have pair (i : I) (z : H i → ℝ) : (𝔼 a, w i a * z a) = b i * z (r i) := by
    calc
      _ = 𝔼 a, (b i * z a) * pin a (r i) := expect_congr rfl fun _ _ ↦ by unfold w; ring
      _ = _ := pin_eval (fun a ↦ b i * z a) (r i)
  have norm (i : I) : (𝔼 a, w i a ^ 2) = (Fintype.card (H i) : ℝ) * b i ^ 2 := by
    simp only [pow_two, pair i (w i)]
    simp [w, pin]
    ring
  have ht := weighted_slice_sq_le hp w f g u hf hg hu
  have term (i : I) := pair i (fun a ↦ slice (p i) f g u a - average f g u)
  simp_rw [norm, term] at ht
  exact ht

section Cyclic

variable {M : ℕ} [NeZero M] (q : I → ℕ) [∀ i, NeZero (q i)]

/-- Reduction modulo a family of divisors of the ambient modulus. -/
def residues (hd : ∀ i, q i ∣ M) (i : I) : ZMod M →+ ZMod (q i) :=
  (ZMod.castHom (hd i) (ZMod (q i))).toAddMonoidHom

omit [NeZero M] in
/-- A family of pairwise coprime divisors admits all single-coordinate shifts. -/
theorem residues_independent (hd : ∀ i, q i ∣ M)
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) :
    Independent (residues q hd) := by
  intro i r
  let d := ∏ j ∈ univ.erase i, q j
  have hco : (q i).Coprime d :=
    Nat.Coprime.prod_right fun j hj ↦ hc (Ne.symm (mem_erase.mp hj).1)
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime d (q i)).mpr hco.symm
  let y := (↑v⁻¹ : ZMod (q i)) * r
  refine ⟨(d : ZMod M) * (y.val : ZMod M), ?_, ?_⟩
  · change ZMod.castHom (hd i) (ZMod (q i)) _ = r
    rw [map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val, ← hv]
    simp [y]
  · intro j hj
    have hdiv : q j ∣ d := dvd_prod_of_mem q (mem_erase.mpr ⟨hj.symm, mem_univ j⟩)
    obtain ⟨k,hk⟩ := hdiv
    change ZMod.castHom (hd j) (ZMod (q j)) _ = 0
    rw [map_mul, map_natCast, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

/-- On a cyclic group the mean square bound is uniform in the ambient modulus
and in the number of pairwise coprime divisors. -/
theorem cyclic_slice_variance_le (hd : ∀ i, q i ∣ M)
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) (f g u : ZMod M → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) :
    (∑ i, 𝔼 r, (slice (residues q hd i) f g u r - average f g u) ^ 2) ≤ 12 :=
  slice_variance_le (residues_independent q hd hc) f g u hf hg hu

end Cyclic

end GoldbachCircleToolkit.ThreeTermSlice
