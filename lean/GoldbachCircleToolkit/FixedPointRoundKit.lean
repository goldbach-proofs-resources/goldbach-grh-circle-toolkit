/-
Fixed-point ties-away rounding and iterative error budgets (pure Mathlib).

This module is adapted from two Tier-3 research modules:
`research_handoff/chebyshev-certificates/lean/PhaseFixed.lean` (namespaces
`ChebyshevCertificates.FixedPoint`), definitions and proofs on scalar ties-away rounding,
rounded complex multiplication and the complex butterfly, and
`research_handoff/chebyshev-certificates/lean/ChirpHornerMath.lean` (namespace
`ChebyshevCertificates.ChirpBounds`), the alternating Horner recurrence budget.  The definitions
and the proof scripts are carried over with the namespace unified, the import header collapsed to
`import Mathlib`, and `roundShift` made private; no proposition was weakened.  The source files
have no per-file copyright header and are distributed under the repository's Apache-2.0 license
(see `LICENSE`); full attribution and source line references are in
`docs/attribution.d/FixedPointRoundKit.md`.

The scalar rounding is ties-away-from-zero: `roundShift a q = (a + (q / 2)) / q` in `Int`
Euclidean division and the negative branch is `- roundShift (-a) q`, so half-integer ties round
away from zero on both sides.  All division and remainder in the rounding error proof are `Int`
Euclidean division (`/`, `%`), whose remainder is always non-negative.
-/
import Mathlib

namespace GoldbachCircleToolkit.FixedPointRound

/-- `roundShift a q = (a + q / 2) / q` in `Int` Euclidean division: the half-up rounding of
`a / q` for non-negative `a`. -/
private def roundShift (a : ℤ) (q : ℕ) : ℤ :=
  (a + ((q / 2 : ℕ) : ℤ)) / (q : ℤ)

/-- Matches the ties-away-from-zero division used in the fixed-point replay. -/
def roundQuot (a : ℤ) (q : ℕ) : ℤ :=
  if a < 0 then - roundShift (-a) q else roundShift a q

/-- The half-up rounding error of `roundShift` is at most half a unit of the quotient. -/
private theorem abs_roundShift_sub (a : ℤ) {q : ℕ} (hq : 0 < q) :
    |(roundShift a q : ℝ) - (a : ℝ) / q| ≤ 1 / 2 := by
  let z : ℤ := a + ((q / 2 : ℕ) : ℤ)
  let r : ℤ := z % (q : ℤ)
  let k : ℤ := z / (q : ℤ)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hqZ)
  have hrq : r < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have hrq' : r ≤ (q : ℤ) - 1 := by omega
  have hr0R : 0 ≤ (r : ℝ) := by exact_mod_cast hr0
  have hrqR : (r : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast hrq'
  have hqhalfLow : q ≤ 2 * (q / 2) + 1 := by omega
  have hqhalfHigh : 2 * (q / 2) ≤ q := by omega
  have hqhalfLowR : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hqhalfLow
  have hqhalfHighR : 2 * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hqhalfHigh
  have e := Int.emod_add_mul_ediv z (q : ℤ)
  change r + (q : ℤ) * k = a + ((q / 2 : ℕ) : ℤ) at e
  have eR : (r : ℝ) + (q : ℝ) * (k : ℝ) =
      (a : ℝ) + ((q / 2 : ℕ) : ℝ) := by
    have he := congrArg (fun v : ℤ => (v : ℝ)) e
    push_cast at he
    exact he
  have hround : roundShift a q = k := rfl
  rw [hround]
  have hrew : (k : ℝ) - (a : ℝ) / q =
      (((q / 2 : ℕ) : ℝ) - (r : ℝ)) / q := by
    apply (eq_div_iff hqR.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
    linarith
  rw [hrew, abs_div, abs_of_pos hqR, div_le_iff₀ hqR, abs_le]
  constructor <;> linarith

/-- The ties-away-from-zero rounding error of `roundQuot` is at most `1 / 2`. -/
theorem abs_roundQuot_sub (a : ℤ) {q : ℕ} (hq : 0 < q) :
    |(roundQuot a q : ℝ) - (a : ℝ) / q| ≤ 1 / 2 := by
  unfold roundQuot
  split
  · have h := abs_roundShift_sub (-a) hq
    push_cast at h ⊢
    rw [neg_div] at h
    rw [show -(roundShift (-a) q : ℝ) - (a : ℝ) / q =
      -((roundShift (-a) q : ℝ) - -((a : ℝ) / q)) by ring, abs_neg]
    exact h
  · exact abs_roundShift_sub a hq

/-- `decode q a = a / q` as a real number. -/
noncomputable def decode (q : ℕ) (a : ℤ) : ℝ := (a : ℝ) / (q : ℝ)

/-- `mulRound q a b = roundQuot (a * b) q`: the rounded product in fixed-point units. -/
def mulRound (q : ℕ) (a b : ℤ) : ℤ := roundQuot (a * b) q

/-- One rounded multiplication loses at most `1 / (2 q)` of a real unit. -/
theorem mulRound_error (a b : ℤ) {q : ℕ} (hq : 0 < q) :
    |decode q (mulRound q a b) - decode q a * decode q b| ≤ 1 / (2 * (q : ℝ)) := by
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  have e : decode q (mulRound q a b) - decode q a * decode q b =
      ((roundQuot (a * b) q : ℝ) - ((a * b : ℤ) : ℝ) / q) / q := by
    unfold decode mulRound
    push_cast
    ring
  rw [e, abs_div, abs_of_pos qp]
  exact (div_le_div_of_nonneg_right (abs_roundQuot_sub (a * b) hq) qp.le).trans_eq (by ring)

/-- A fixed-point complex number with integer real and imaginary parts in units of `1 / q`. -/
structure QComplex where
  re : ℤ
  im : ℤ
  deriving Repr, DecidableEq

/-- Componentwise addition of fixed-point complex numbers (exact). -/
def QComplex.add (a b : QComplex) : QComplex := ⟨a.re + b.re, a.im + b.im⟩

/-- Componentwise subtraction of fixed-point complex numbers (exact). -/
def QComplex.sub (a b : QComplex) : QComplex := ⟨a.re - b.re, a.im - b.im⟩

/-- Rounded fixed-point complex multiplication: four rounded real products assembled into the
real and imaginary parts. -/
def QComplex.mul (q : ℕ) (a b : QComplex) : QComplex :=
  ⟨mulRound q a.re b.re - mulRound q a.im b.im,
   mulRound q a.re b.im + mulRound q a.im b.re⟩

/-- The complex number represented by a fixed-point `QComplex` in units of `1 / q`. -/
noncomputable def QComplex.toComplex (q : ℕ) (a : QComplex) : ℂ :=
  ⟨decode q a.re, decode q a.im⟩

/-- `decode` is a homomorphism for `QComplex.add`. -/
theorem QComplex.decode_add (q : ℕ) (a b : QComplex) :
    toComplex q (a.add b) = toComplex q a + toComplex q b := by
  apply Complex.ext <;> simp [toComplex, add, decode, add_div]

/-- `decode` is a homomorphism for `QComplex.sub`. -/
theorem QComplex.decode_sub (q : ℕ) (a b : QComplex) :
    toComplex q (a.sub b) = toComplex q a - toComplex q b := by
  apply Complex.ext <;> simp [toComplex, sub, decode, sub_div]

/-- One rounded complex multiplication is within `2 / q` of the exact product. -/
theorem QComplex.mul_error {q : ℕ} (hq : 0 < q) (a b : QComplex) :
    ‖toComplex q (a.mul q b) - toComplex q a * toComplex q b‖ ≤ 2 / (q : ℝ) := by
  let w := toComplex q (a.mul q b) - toComplex q a * toComplex q b
  let er := decode q (mulRound q a.re b.re) - decode q a.re * decode q b.re
  let ei := decode q (mulRound q a.im b.im) - decode q a.im * decode q b.im
  let e₁ := decode q (mulRound q a.re b.im) - decode q a.re * decode q b.im
  let e₂ := decode q (mulRound q a.im b.re) - decode q a.im * decode q b.re
  have hre : w.re = er - ei := by
    dsimp [w, er, ei, mul, toComplex, decode]
    simp only [Complex.mul_re]
    push_cast
    ring
  have him : w.im = e₁ + e₂ := by
    dsimp [w, e₁, e₂, mul, toComplex, decode]
    simp only [Complex.mul_im]
    push_cast
    ring
  have hR := (abs_sub er ei).trans
    (add_le_add (mulRound_error a.re b.re hq) (mulRound_error a.im b.im hq))
  have hI := (abs_add_le e₁ e₂).trans
    (add_le_add (mulRound_error a.re b.im hq) (mulRound_error a.im b.re hq))
  change ‖w‖ ≤ _
  calc
    ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ (1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ))) +
        (1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ))) := by
      rw [hre, him]
      exact add_le_add hR hI
    _ = _ := by ring

/-- Error of both radix-two outputs compared with one exact butterfly. -/
theorem QComplex.butterfly_error {q : ℕ} (hq : 0 < q) (a b w : QComplex)
    (A B W : ℂ) (EA EB EW : ℝ)
    (ha : ‖a.toComplex q - A‖ ≤ EA) (hb : ‖b.toComplex q - B‖ ≤ EB)
    (hw : ‖w.toComplex q - W‖ ≤ EW) (hW : ‖W‖ ≤ 1) :
    ‖(a.add (b.mul q w)).toComplex q - (A + B * W)‖ ≤
      EA + (1 + EW) * EB + ‖B‖ * EW + 2 / (q : ℝ) ∧
    ‖(a.sub (b.mul q w)).toComplex q - (A - B * W)‖ ≤
      EA + (1 + EW) * EB + ‖B‖ * EW + 2 / (q : ℝ) := by
  have hwr : ‖w.toComplex q‖ ≤ 1 + EW := by
    have h := norm_add_le W (w.toComplex q - W)
    rw [show W + (w.toComplex q - W) = w.toComplex q by ring] at h
    exact h.trans (add_le_add hW hw)
  let V := (b.mul q w).toComplex q
  have hM : ‖V - B * W‖ ≤ (1 + EW) * EB + ‖B‖ * EW + 2 / (q : ℝ) := by
    have h1 := mul_error hq b w
    have h2 := mul_le_mul hb hwr (norm_nonneg _) ((norm_nonneg _).trans hb)
    have h3 := mul_le_mul_of_nonneg_left hw (norm_nonneg B)
    have e : V - B * W = (b.toComplex q - B) * w.toComplex q +
          B * (w.toComplex q - W) + (V - b.toComplex q * w.toComplex q) := by ring
    calc
      ‖V - B * W‖ ≤ ‖(b.toComplex q - B) * w.toComplex q‖ +
          ‖B * (w.toComplex q - W)‖ + ‖V - b.toComplex q * w.toComplex q‖ := by
        rw [e]
        apply (norm_add_le _ _).trans
        gcongr
        exact norm_add_le _ _
      _ ≤ _ := by
        rw [Complex.norm_mul, Complex.norm_mul, mul_comm (1 + EW) EB]
        exact add_le_add (add_le_add h2 h3) h1
  rw [decode_add, decode_sub]
  change ‖a.toComplex q + V - (A + B * W)‖ ≤ _ ∧
    ‖a.toComplex q - V - (A - B * W)‖ ≤ _
  constructor
  · rw [show a.toComplex q + V - (A + B * W) = (a.toComplex q - A) + (V - B * W) by ring]
    exact (norm_add_le _ _).trans ((add_le_add ha hM).trans_eq (by ring))
  · rw [show a.toComplex q - V - (A - B * W) = (a.toComplex q - A) - (V - B * W) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add ha hM).trans_eq (by ring))

/-- Alternating Horner recurrence: with a zero tail and a step error bounded by `er` on the
approximation, `ec` on the coefficients and `ez` on the argument, the final error at index `0`
is at most `n * (er + ec + bound * ez)`. -/
theorem alternating_horner_error
    (n : ℕ) (exact approximate coeff coeff' : ℕ → ℝ)
    (z z' ec er ez bound : ℝ) (hz' : |z'| ≤ 1) (hzerr : |z'-z| ≤ ez)
    (hE : exact n = 0) (hA : approximate n = 0)
    (hStep : ∀ j<n, exact j = coeff j-z*exact (j+1))
    (hApprox : ∀ j<n, |approximate j-(coeff' j-z'*approximate (j+1))| ≤ er)
    (hCoef : ∀ j<n, |coeff' j-coeff j| ≤ ec)
    (hValue : ∀ j≤n, |exact j| ≤ bound) :
    |approximate 0-exact 0| ≤ (n : ℝ)*(er+ec+bound*ez) := by
  let cost := er+ec+bound*ez
  have h : ∀ k≤n, |approximate (n-k)-exact (n-k)| ≤ (k : ℝ)*cost := by
    intro k
    induction k with
    | zero => intro hk; simp [hA,hE]
    | succ k ih =>
      intro hk
      let j := n-(k+1)
      have hj : j<n := by dsimp [j]; omega
      have htail : j+1=n-k := by dsimp [j]; omega
      have ht := ih (by omega)
      rw [← htail] at ht
      have h₁ : |z'*(approximate (j+1)-exact (j+1))| ≤ (k : ℝ)*cost := by
        rw [abs_mul]
        exact (mul_le_mul hz' ht (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
      have h₂ : |(z'-z)*exact (j+1)| ≤ ez*bound := by
        rw [abs_mul]
        exact mul_le_mul hzerr (hValue _ (by omega)) (abs_nonneg _) ((abs_nonneg _).trans hzerr)
      have he : approximate j-exact j =
          ((approximate j-(coeff' j-z'*approximate (j+1)))+(coeff' j-coeff j)) -
            z'*(approximate (j+1)-exact (j+1)) - (z'-z)*exact (j+1) := by
        rw [hStep j hj]
        ring
      change |approximate j-exact j| ≤ ((k+1 : ℕ) : ℝ)*cost
      rw [he]
      calc
        _ ≤ (|approximate j-(coeff' j-z'*approximate (j+1))|+|coeff' j-coeff j|) +
            |z'*(approximate (j+1)-exact (j+1))| + |(z'-z)*exact (j+1)| := by
          exact (abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ (er+ec)+(k : ℝ)*cost+ez*bound := by
          exact add_le_add (add_le_add (add_le_add (hApprox j hj) (hCoef j hj)) h₁) h₂
        _ = ((k+1 : ℕ) : ℝ)*cost := by
          dsimp [cost]
          push_cast
          ring
  have hmain := h n le_rfl
  simpa [cost] using hmain

/-- The `q = 40` alternating Horner rounding budget: with `er = ec = 1 / 2^41` and
`ez = 6 / 2^41` (unit argument bound), the accumulated error after 13 steps is below
`5 * 10^-11`. -/
theorem q40_horner_rounding_budget :
    (13 : ℝ) * (1/2^41+1/2^41+6/2^41) < 5e-11 := by norm_num

end GoldbachCircleToolkit.FixedPointRound
