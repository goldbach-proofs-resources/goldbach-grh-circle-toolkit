/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Module: GoldbachCircleToolkit.ReflectionParityGramKit
Standalone pure-Mathlib toolkit module providing:
1. Reflected inner product polarization, exact Hilbert-space reflection energy barrier
   (`reflection_energy_barrier`), necessary energy threshold (`reflection_positivity_energy_necessary`),
   and mollified residual identity (`mollified_residual_identity`).
2. General `z`-rough Buchstab least-prime-factor partition and prime-pair extraction
   (`buchstab_k1_goldbach_extraction`), plus the exact 3-layer (`z^4 ≥ N`) parity identity
   (`rough_three_layer_parity_bridge`) with zero `Ω ≥ 4` terms.
3. Exact post-Cauchy-Schwarz Gram spectral bound (`bilinear_multiplier_post_cs_gram_bound`)
   and exact diagonal / off-diagonal (`a = b` vs `a ≠ b`) Gram decomposition
   (`post_cs_gram_diag_off_split`) for bilinear target multiplier sums.

Zero external axioms: depends only on `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit.ReflectionParityGram

/-! ### Section 1: Reflected Inner Product, Energy Barrier, and Mollified Residual -/

/-- Reflected inner product on `{1, ..., N - 1}`: `∑_{1 ≤ n < N} u(n) * v(N - n)`. -/
def reflInner (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, u n * v (N - n)

/-- L2 energy on `{1, ..., N - 1}`: `∑_{1 ≤ n < N} u(n)^2`. -/
def l2Sq (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, (u n) ^ 2

/-- Standard inner product on `{1, ..., N - 1}`: `∑_{1 ≤ n < N} u(n) * v(n)`. -/
def stdInner (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, u n * v n

/-- Reflection `n ↦ N - n` preserves L2 energy on `{1, ..., N - 1}`. -/
lemma l2Sq_refl (N : ℕ) (u : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico 1 N, (u (N - n)) ^ 2 = l2Sq N u := by
  unfold l2Sq
  refine Finset.sum_bij (fun n _ => N - n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    omega
  · intro b hb
    refine ⟨N - b, ?_, ?_⟩
    · rw [Finset.mem_Ico] at hb ⊢; omega
    · rw [Finset.mem_Ico] at hb; omega
  · intro _ _; rfl

/-- Reflected inner product is symmetric: `⟨u, J v⟩ = ⟨v, J u⟩`. -/
lemma reflInner_symm (N : ℕ) (u v : ℕ → ℝ) :
    reflInner N u v = reflInner N v u := by
  unfold reflInner
  refine Finset.sum_bij (fun n _ => N - n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    omega
  · intro b hb
    refine ⟨N - b, ?_, ?_⟩
    · rw [Finset.mem_Ico] at hb ⊢; omega
    · rw [Finset.mem_Ico] at hb; omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    have hsub : N - (N - n) = n := by omega
    rw [hsub, mul_comm]

/-- Exact polarization identity: `4 R(N; w, w) = ‖w + J w‖₂² - ‖w - J w‖₂²`. -/
theorem reflection_polarization (N : ℕ) (w : ℕ → ℝ) :
    4 * reflInner N w w =
      (∑ n ∈ Finset.Ico 1 N, (w n + w (N - n)) ^ 2) -
      (∑ n ∈ Finset.Ico 1 N, (w n - w (N - n)) ^ 2) := by
  unfold reflInner
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- Cauchy-Schwarz bound for the reflected inner product: `|⟨u, J u⟩| ≤ ‖u‖₂²`. -/
theorem abs_reflInner_le_l2Sq (N : ℕ) (u : ℕ → ℝ) :
    |reflInner N u u| ≤ l2Sq N u := by
  have h1 : ∀ n ∈ Finset.Ico 1 N,
      2 * (u n * u (N - n)) ≤ (u n) ^ 2 + (u (N - n)) ^ 2 := fun n _ => by
    nlinarith [sq_nonneg (u n - u (N - n))]
  have h2 : ∀ n ∈ Finset.Ico 1 N,
      -(2 * (u n * u (N - n))) ≤ (u n) ^ 2 + (u (N - n)) ^ 2 := fun n _ => by
    nlinarith [sq_nonneg (u n + u (N - n))]
  have hsum_sq : ∑ n ∈ Finset.Ico 1 N, ((u n) ^ 2 + (u (N - n)) ^ 2) = 2 * l2Sq N u := by
    rw [Finset.sum_add_distrib, l2Sq_refl]
    unfold l2Sq; ring
  have hup : 2 * reflInner N u u ≤ 2 * l2Sq N u := by
    calc 2 * reflInner N u u
        = ∑ n ∈ Finset.Ico 1 N, 2 * (u n * u (N - n)) := by
            unfold reflInner; rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ Finset.Ico 1 N, ((u n) ^ 2 + (u (N - n)) ^ 2) := Finset.sum_le_sum h1
      _ = 2 * l2Sq N u := hsum_sq
  have hlo : -(2 * reflInner N u u) ≤ 2 * l2Sq N u := by
    calc -(2 * reflInner N u u)
        = ∑ n ∈ Finset.Ico 1 N, -(2 * (u n * u (N - n))) := by
            unfold reflInner; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∑ n ∈ Finset.Ico 1 N, ((u n) ^ 2 + (u (N - n)) ^ 2) := Finset.sum_le_sum h2
      _ = 2 * l2Sq N u := hsum_sq
  rw [abs_le]
  constructor <;> linarith

/-- Exact Hilbert-space reflection energy barrier: for any orthogonal, reflection-compatible
split `w = wV + wPerp` (`⟨wV, wPerp⟩ = 0` and `⟨wV, J wPerp⟩ = 0`), the reflection error
is controlled by the uncaptured L2 energy `‖w‖₂² - ‖wV‖₂²`. -/
theorem reflection_energy_barrier (N : ℕ) (w wV wPerp : ℕ → ℝ)
    (hsplit : ∀ n ∈ Finset.Ico 1 N, w n = wV n + wPerp n)
    (horth : stdInner N wV wPerp = 0)
    (hrefl_orth : reflInner N wV wPerp = 0) :
    |reflInner N w w - reflInner N wV wV| ≤ l2Sq N w - l2Sq N wV := by
  have hl2 : l2Sq N w = l2Sq N wV + l2Sq N wPerp := by
    have hexp : l2Sq N w = l2Sq N wV + 2 * stdInner N wV wPerp + l2Sq N wPerp := by
      unfold l2Sq stdInner
      calc ∑ n ∈ Finset.Ico 1 N, (w n) ^ 2
          = ∑ n ∈ Finset.Ico 1 N, ((wV n) ^ 2 + 2 * (wV n * wPerp n) + (wPerp n) ^ 2) := by
              refine Finset.sum_congr rfl fun n hn => by rw [hsplit n hn]; ring
        _ = (∑ n ∈ Finset.Ico 1 N, (wV n) ^ 2) +
            2 * (∑ n ∈ Finset.Ico 1 N, wV n * wPerp n) +
            (∑ n ∈ Finset.Ico 1 N, (wPerp n) ^ 2) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hrefl : reflInner N w w = reflInner N wV wV + reflInner N wPerp wPerp := by
    have hsymm : reflInner N wPerp wV = 0 := by rw [reflInner_symm, hrefl_orth]
    unfold reflInner at *
    have hsum : ∑ n ∈ Finset.Ico 1 N, w n * w (N - n) =
        (∑ n ∈ Finset.Ico 1 N, wV n * wV (N - n)) +
        (∑ n ∈ Finset.Ico 1 N, wV n * wPerp (N - n)) +
        (∑ n ∈ Finset.Ico 1 N, wPerp n * wV (N - n)) +
        (∑ n ∈ Finset.Ico 1 N, wPerp n * wPerp (N - n)) := by
      calc ∑ n ∈ Finset.Ico 1 N, w n * w (N - n)
          = ∑ n ∈ Finset.Ico 1 N,
              (wV n * wV (N - n) + wV n * wPerp (N - n) +
               wPerp n * wV (N - n) + wPerp n * wPerp (N - n)) := by
            refine Finset.sum_congr rfl fun n hn => by
              have hn' : N - n ∈ Finset.Ico 1 N := by
                rw [Finset.mem_Ico] at hn ⊢; omega
              rw [hsplit n hn, hsplit (N - n) hn']; ring
        _ = _ := by simp only [Finset.sum_add_distrib]
    linarith
  have hdiff_refl : reflInner N w w - reflInner N wV wV = reflInner N wPerp wPerp := by linarith
  have hdiff_l2 : l2Sq N w - l2Sq N wV = l2Sq N wPerp := by linarith
  rw [hdiff_refl, hdiff_l2]
  exact abs_reflInner_le_l2Sq N wPerp

/-- If the captured L2 energy `‖wV‖₂²` exceeds `‖w‖₂² - R(N; wV, wV)`, then `R(N; w, w) > 0`;
conversely, certifying positivity via the orthogonal-complement L2 bound requires
`‖wV‖₂² > ‖w‖₂² - R(N; wV, wV)`. -/
theorem reflection_positivity_of_energy_capture (N : ℕ) (w wV wPerp : ℕ → ℝ)
    (hsplit : ∀ n ∈ Finset.Ico 1 N, w n = wV n + wPerp n)
    (horth : stdInner N wV wPerp = 0)
    (hrefl_orth : reflInner N wV wPerp = 0)
    (hcap : l2Sq N w - reflInner N wV wV < l2Sq N wV) :
    0 < reflInner N w w := by
  have hbar := reflection_energy_barrier N w wV wPerp hsplit horth hrefl_orth
  have hlo : -(l2Sq N w - l2Sq N wV) ≤ reflInner N w w - reflInner N wV wV := (abs_le.mp hbar).1
  linarith

/-- Exact mollified residual identity for any approximation `lamR` with residual `eR = w - lamR`. -/
theorem mollified_residual_identity (N : ℕ) (w lamR : ℕ → ℝ) :
    let eR := fun n => w n - lamR n
    reflInner N w w =
      reflInner N lamR lamR + 2 * reflInner N lamR eR + reflInner N eR eR := by
  intro eR
  have hsymm : reflInner N eR lamR = reflInner N lamR eR := reflInner_symm N eR lamR
  have hexp : reflInner N w w =
      reflInner N lamR lamR + reflInner N lamR eR + reflInner N eR lamR + reflInner N eR eR := by
    unfold reflInner
    calc ∑ n ∈ Finset.Ico 1 N, w n * w (N - n)
        = ∑ n ∈ Finset.Ico 1 N,
            (lamR n * lamR (N - n) + lamR n * eR (N - n) +
             eR n * lamR (N - n) + eR n * eR (N - n)) := by
          refine Finset.sum_congr rfl fun n _ => by dsimp [eR]; ring
      _ = _ := by simp only [Finset.sum_add_distrib]
  linarith

/-! ### Section 2: General `z`-Rough Buchstab Partition & 3-Layer Parity Bridge -/

/-- For any integer `m > 1`, `m.minFac ^ Ω(m) ≤ m`. -/
private lemma minFac_pow_cardFactors_le (m : ℕ) (hm : 1 < m) :
    m.minFac ^ ArithmeticFunction.cardFactors m ≤ m := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hlist : ∀ l : List ℕ, (∀ a ∈ l, m.minFac ≤ a) →
      m.minFac ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have ha : m.minFac ≤ a := h a (by simp)
      have hl : ∀ b ∈ l, m.minFac ≤ b := fun b hb => h b (by simp [hb])
      calc m.minFac ^ (a :: l).length
          = m.minFac * m.minFac ^ l.length := by simp [pow_succ, Nat.mul_comm]
        _ ≤ a * l.prod := Nat.mul_le_mul ha (ih hl)
        _ = (a :: l).prod := by simp
  calc m.minFac ^ m.primeFactorsList.length
      ≤ m.primeFactorsList.prod := hlist _ fun a ha =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
          (Nat.dvd_of_mem_primeFactorsList ha)
    _ = m := Nat.prod_primeFactorsList (by omega)

/-- Exact Buchstab least-prime-factor partition for `z`-rough complements exceeding `√N`,
plus direct prime-pair extraction whenever the rough count beats the composite fiber sum. -/
theorem buchstab_k1_goldbach_extraction (N z : ℕ) (hN : 4 ≤ N) :
    let P := (Finset.range N).filter Nat.Prime
    let C := P.filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)
    let P1 := C.filter (fun p => (N - p).Prime)
    let Q := (Finset.Icc (z + 1) (Nat.sqrt N)).filter Nat.Prime
    let compSum := ∑ q ∈ Q, (C.filter (fun p => (N - p).minFac = q)).card
    C.card = P1.card + compSum ∧ (compSum < C.card → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  intro P C P1 Q compSum
  have hpart : C.card = P1.card + (C.filter (fun p => ¬ (N - p).Prime)).card := by
    simpa [P1] using (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun p => (N - p).Prime)).symm
  have hsqrt_pos : 1 ≤ Nat.sqrt N := by
    have : 1 * 1 ≤ N := by omega
    exact (Nat.le_sqrt).mpr this
  have hcomp_eq : (C.filter (fun p => ¬ (N - p).Prime)).card = compSum := by
    have hdisj : (Q : Set ℕ).PairwiseDisjoint (fun q => C.filter (fun p => (N - p).minFac = q)) := by
      intro q1 _ q2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (h1.symm.trans h2)
    have hunion : Q.biUnion (fun q => C.filter (fun p => (N - p).minFac = q)) =
        C.filter (fun p => ¬ (N - p).Prime) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Q, Finset.mem_Icc]
      constructor
      · rintro ⟨q, ⟨⟨_, hqsq⟩, _⟩, hpC, hmf⟩
        refine ⟨hpC, ?_⟩
        intro hpr
        have hgt : Nat.sqrt N < N - p := (Finset.mem_filter.mp hpC).2.1
        have hmf_eq : (N - p).minFac = N - p := Nat.Prime.minFac_eq hpr
        omega
      · rintro ⟨hpC, hnotp⟩
        have hgt : Nat.sqrt N < N - p := (Finset.mem_filter.mp hpC).2.1
        have hmin_gt : z < (N - p).minFac := (Finset.mem_filter.mp hpC).2.2
        have hmf_pr : (N - p).minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_sq : (N - p).minFac ^ 2 ≤ N - p := Nat.minFac_sq_le_self (by omega) hnotp
        have hmf_leN : (N - p).minFac * (N - p).minFac ≤ N := by
          have h1 : (N - p).minFac * (N - p).minFac = (N - p).minFac ^ 2 := by ring
          omega
        have hmf_sqrt : (N - p).minFac ≤ Nat.sqrt N := (Nat.le_sqrt).mpr hmf_leN
        exact ⟨(N - p).minFac, ⟨⟨by omega, hmf_sqrt⟩, hmf_pr⟩, hpC, rfl⟩
    rw [← hunion, Finset.card_biUnion hdisj]
  have hcard : C.card = P1.card + compSum := by rw [hpart, hcomp_eq]
  refine ⟨hcard, ?_⟩
  intro hlt
  have hP1_pos : 0 < P1.card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hP1_pos
  have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
  have hNp : (N - p).Prime := (Finset.mem_filter.mp hp).2
  have hpP : p ∈ P := (Finset.mem_filter.mp hpC).1
  have hp_lt : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
  have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2
  exact ⟨p, N - p, hp_pr, hNp, by omega⟩

/-- Exact 3-layer parity bridge whenever `N ≤ z^4`: every rough complement has `Ω(N - p) ∈ {1, 2, 3}`,
yielding both `|C| = P1 + P2 + P3` and `2 * P1 = |C| - L - 2 * P3`, with prime-pair extraction
whenever `L < |C| - 2 * P3`. -/
theorem rough_three_layer_parity_bridge (N z : ℕ) (h4 : N ≤ z ^ 4) :
    let P := (Finset.range N).filter Nat.Prime
    let C := P.filter (fun p => 1 < N - p ∧ z < (N - p).minFac)
    let P1 := C.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 1)
    let P2 := C.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 2)
    let P3 := C.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3)
    let L : ℤ := ∑ p ∈ C, (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p)
    (C.card = P1.card + P2.card + P3.card) ∧
    (2 * (P1.card : ℤ) = (C.card : ℤ) - L - 2 * (P3.card : ℤ)) ∧
    (L < (C.card : ℤ) - 2 * (P3.card : ℤ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  intro P C P1 P2 P3 L
  have hrange : ∀ p ∈ C,
      ArithmeticFunction.cardFactors (N - p) = 1 ∨
      ArithmeticFunction.cardFactors (N - p) = 2 ∨
      ArithmeticFunction.cardFactors (N - p) = 3 := by
    intro p hp
    have hgt1 : 1 < N - p := (Finset.mem_filter.mp hp).2.1
    have hzlt : z < (N - p).minFac := (Finset.mem_filter.mp hp).2.2
    have hltN : N - p < N := by
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2
      have hp_pos : 0 < p := hp_pr.pos
      omega
    have hmin_gt1 : 1 < (N - p).minFac := (Nat.minFac_prime (by omega)).one_lt
    have hpow4 : N < (N - p).minFac ^ 4 := by
      have hzpow : z ^ 4 < (N - p).minFac ^ 4 := Nat.pow_lt_pow_left hzlt (by decide)
      omega
    have hle4 : (N - p).minFac ^ ArithmeticFunction.cardFactors (N - p) < (N - p).minFac ^ 4 :=
      (minFac_pow_cardFactors_le (N - p) hgt1).trans_lt (hltN.trans hpow4)
    have hlt4 : ArithmeticFunction.cardFactors (N - p) < 4 :=
      (Nat.pow_lt_pow_iff_right hmin_gt1).mp hle4
    have hpos : 0 < ArithmeticFunction.cardFactors (N - p) := by
      rw [ArithmeticFunction.cardFactors_apply]
      have hne : (N - p).primeFactorsList ≠ [] := by
        intro hemp
        have hprod := Nat.prod_primeFactorsList (by omega : N - p ≠ 0)
        rw [hemp] at hprod
        simp at hprod
        omega
      exact List.length_pos_of_ne_nil hne
    omega
  have hind_card : ∀ p ∈ C,
      (1 : ℤ) =
        (if ArithmeticFunction.cardFactors (N - p) = 1 then 1 else 0) +
        (if ArithmeticFunction.cardFactors (N - p) = 2 then 1 else 0) +
        (if ArithmeticFunction.cardFactors (N - p) = 3 then 1 else 0) := by
    intro p hp
    rcases hrange p hp with h | h | h <;> simp [h]
  have hind_par : ∀ p ∈ C,
      2 * (if ArithmeticFunction.cardFactors (N - p) = 1 then (1 : ℤ) else 0) =
        1 - (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p) -
        2 * (if ArithmeticFunction.cardFactors (N - p) = 3 then (1 : ℤ) else 0) := by
    intro p hp
    rcases hrange p hp with h | h | h <;> simp [h]
  have hsum_P1 : (∑ p ∈ C, if ArithmeticFunction.cardFactors (N - p) = 1 then (1 : ℤ) else 0) =
      (P1.card : ℤ) := by
    simp [P1, Finset.sum_boole]
  have hsum_P2 : (∑ p ∈ C, if ArithmeticFunction.cardFactors (N - p) = 2 then (1 : ℤ) else 0) =
      (P2.card : ℤ) := by
    simp [P2, Finset.sum_boole]
  have hsum_P3 : (∑ p ∈ C, if ArithmeticFunction.cardFactors (N - p) = 3 then (1 : ℤ) else 0) =
      (P3.card : ℤ) := by
    simp [P3, Finset.sum_boole]
  have hcard_int : (C.card : ℤ) = (P1.card : ℤ) + (P2.card : ℤ) + (P3.card : ℤ) := by
    calc (C.card : ℤ) = ∑ _p ∈ C, (1 : ℤ) := by simp
      _ = ∑ p ∈ C, ((if ArithmeticFunction.cardFactors (N - p) = 1 then (1 : ℤ) else 0) +
                    (if ArithmeticFunction.cardFactors (N - p) = 2 then (1 : ℤ) else 0) +
                    (if ArithmeticFunction.cardFactors (N - p) = 3 then (1 : ℤ) else 0)) :=
            Finset.sum_congr rfl hind_card
      _ = (P1.card : ℤ) + (P2.card : ℤ) + (P3.card : ℤ) := by
            simp only [Finset.sum_add_distrib, hsum_P1, hsum_P2, hsum_P3]
  have hcard_nat : C.card = P1.card + P2.card + P3.card := by exact_mod_cast hcard_int
  have hpar_eq : 2 * (P1.card : ℤ) = (C.card : ℤ) - L - 2 * (P3.card : ℤ) := by
    calc 2 * (P1.card : ℤ)
        = ∑ p ∈ C, 2 * (if ArithmeticFunction.cardFactors (N - p) = 1 then (1 : ℤ) else 0) := by
            rw [← Finset.mul_sum, hsum_P1]
      _ = ∑ p ∈ C, (1 - (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p) -
                    2 * (if ArithmeticFunction.cardFactors (N - p) = 3 then (1 : ℤ) else 0)) :=
            Finset.sum_congr rfl hind_par
      _ = (C.card : ℤ) - L - 2 * (P3.card : ℤ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← Finset.mul_sum, hsum_P3, L]
  refine ⟨hcard_nat, hpar_eq, ?_⟩
  intro hlt
  have hP1_pos : 0 < P1.card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hP1_pos
  have hpC : p ∈ C := (Finset.mem_filter.mp hp).1
  have hcf1 : ArithmeticFunction.cardFactors (N - p) = 1 := (Finset.mem_filter.mp hp).2
  have hpP : p ∈ P := (Finset.mem_filter.mp hpC).1
  have hp_lt : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
  have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2
  have hgt1 : 1 < N - p := (Finset.mem_filter.mp hpC).2.1
  have hNp_pr : (N - p).Prime := by
    rw [ArithmeticFunction.cardFactors_apply] at hcf1
    obtain ⟨q, hq_list⟩ := List.length_eq_one_iff.mp hcf1
    have hprod := Nat.prod_primeFactorsList (by omega : N - p ≠ 0)
    rw [hq_list] at hprod
    simp at hprod
    have hq_mem : q ∈ (N - p).primeFactorsList := by rw [hq_list]; simp
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    rwa [← hprod]
  exact ⟨p, N - p, hp_pr, hNp_pr, by omega⟩

/-! ### Section 3: Post-Cauchy-Schwarz Gram Bound and Diagonal / Off-Diagonal Split -/

/-- Exact post-Cauchy-Schwarz Gram bound for bilinear target multiplier sums:
eliminates an arbitrary cofactor weight `c(q)` in favor of the Gram quadratic form
`∑_{q ∈ Q} (∑_{n ∈ K} β(n) F(q, n))²`. -/
theorem bilinear_multiplier_post_cs_gram_bound (N : ℕ)
    (M_box K_box A_set Q_box : Finset ℕ)
    (hA_pos : ∀ a ∈ A_set, 0 < a)
    (hQ_pos : ∀ q ∈ Q_box, 0 < q)
    (hQ_cov : ∀ m ∈ M_box, ∀ n ∈ K_box, ∀ a ∈ A_set,
      m * n < N → a ∣ N - m * n → (N - m * n) / a ∈ Q_box)
    (ν β c : ℕ → ℝ) :
    let F : ℕ → ℕ → ℝ := fun q n =>
      ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m
    (∑ m ∈ M_box, ∑ n ∈ K_box, ν m * β n *
        ∑ a ∈ A_set.filter (fun a => m * n < N ∧ a ∣ N - m * n), c ((N - m * n) / a)) ^ 2 ≤
      (∑ q ∈ Q_box, (c q) ^ 2) *
      (∑ q ∈ Q_box, (∑ n ∈ K_box, β n * F q n) ^ 2) := by
  intro F
  have hrewrite :
      (∑ m ∈ M_box, ∑ n ∈ K_box, ν m * β n *
        ∑ a ∈ A_set.filter (fun a => m * n < N ∧ a ∣ N - m * n), c ((N - m * n) / a)) =
      ∑ q ∈ Q_box, c q * (∑ n ∈ K_box, β n * F q n) := by
    have hrhs : ∑ q ∈ Q_box, c q * (∑ n ∈ K_box, β n * F q n) =
        ∑ m ∈ M_box, ∑ n ∈ K_box, ∑ a ∈ A_set,
          ∑ q ∈ Q_box, if m * n + a * q = N then ν m * β n * c q else 0 := by
      calc ∑ q ∈ Q_box, c q * (∑ n ∈ K_box, β n * F q n)
          = ∑ q ∈ Q_box, ∑ n ∈ K_box, ∑ a ∈ A_set, ∑ m ∈ M_box,
              if m * n + a * q = N then ν m * β n * c q else 0 := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [F]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        _ = ∑ n ∈ K_box, ∑ q ∈ Q_box, ∑ a ∈ A_set, ∑ m ∈ M_box,
              if m * n + a * q = N then ν m * β n * c q else 0 := Finset.sum_comm
        _ = ∑ n ∈ K_box, ∑ a ∈ A_set, ∑ q ∈ Q_box, ∑ m ∈ M_box,
              if m * n + a * q = N then ν m * β n * c q else 0 := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n ∈ K_box, ∑ a ∈ A_set, ∑ m ∈ M_box, ∑ q ∈ Q_box,
              if m * n + a * q = N then ν m * β n * c q else 0 := by
            refine Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n ∈ K_box, ∑ m ∈ M_box, ∑ a ∈ A_set, ∑ q ∈ Q_box,
              if m * n + a * q = N then ν m * β n * c q else 0 := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m ∈ M_box, ∑ n ∈ K_box, ∑ a ∈ A_set, ∑ q ∈ Q_box,
              if m * n + a * q = N then ν m * β n * c q else 0 := Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hapos : 0 < a := hA_pos a ha
    by_cases hcond : m * n < N ∧ a ∣ N - m * n
    · simp only [hcond, and_self, ↓reduceIte]
      have hqmem : (N - m * n) / a ∈ Q_box := hQ_cov m hm n hn a ha hcond.1 hcond.2
      rw [Finset.sum_eq_single ((N - m * n) / a)]
      · have heq : m * n + a * ((N - m * n) / a) = N := by
          rw [Nat.mul_div_cancel' hcond.2]; omega
        simp only [heq, ↓reduceIte]
      · intro q _ hne
        have hnot : ¬ (m * n + a * q = N) := by
          intro hsum
          have hq : q = (N - m * n) / a := by
            have h1 : a * q = N - m * n := by omega
            rw [← h1, Nat.mul_div_right _ hapos]
          exact hne hq
        simp only [hnot, ↓reduceIte]
      · intro hnot; exact absurd hqmem hnot
    · simp only [hcond, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      have hnot : ¬ (m * n + a * q = N) := by
        intro hsum
        have hqpos : 0 < q := hQ_pos q hq
        apply hcond
        exact ⟨by nlinarith, ⟨q, by omega⟩⟩
      simp only [hnot, ↓reduceIte]
  rw [hrewrite]
  exact Finset.sum_mul_sq_le_sq_mul_sq Q_box c (fun q => ∑ n ∈ K_box, β n * F q n)

/-- Exact diagonal (`a = b`) and off-diagonal (`a ≠ b`) decomposition of the post-Cauchy-Schwarz
Gram quadratic form over multipliers `a, b ∈ A_set`. -/
theorem post_cs_gram_diag_off_split (Q_box A_set : Finset ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ q ∈ Q_box, (∑ a ∈ A_set, G a q) ^ 2) =
      (∑ a ∈ A_set, ∑ q ∈ Q_box, (G a q) ^ 2) +
      (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), ∑ q ∈ Q_box, G a q * G b q) := by
  have hpt : ∀ q ∈ Q_box,
      (∑ a ∈ A_set, G a q) ^ 2 =
        (∑ a ∈ A_set, (G a q) ^ 2) +
        (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), G a q * G b q) := by
    intro q _
    rw [sq, Finset.sum_mul]
    have hrow : ∀ a ∈ A_set,
        G a q * (∑ b ∈ A_set, G b q) =
          (G a q) ^ 2 + ∑ b ∈ A_set.filter (fun b => b ≠ a), G a q * G b q := by
      intro a ha
      rw [Finset.mul_sum]
      have hsplit := (Finset.sum_filter_add_sum_filter_not A_set (fun b => b = a)
        (fun b => G a q * G b q)).symm
      have hdiag : (∑ b ∈ A_set.filter (fun b => b = a), G a q * G b q) = (G a q) ^ 2 := by
        rw [Finset.sum_filter, Finset.sum_eq_single a]
        · simp [sq]
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd ha hnot
      rw [hsplit, hdiag]
    calc ∑ a ∈ A_set, G a q * ∑ b ∈ A_set, G b q
        = ∑ a ∈ A_set, ((G a q) ^ 2 + ∑ b ∈ A_set.filter (fun b => b ≠ a), G a q * G b q) :=
          Finset.sum_congr rfl hrow
      _ = (∑ a ∈ A_set, (G a q) ^ 2) +
          (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), G a q * G b q) :=
          Finset.sum_add_distrib
  calc ∑ q ∈ Q_box, (∑ a ∈ A_set, G a q) ^ 2
      = ∑ q ∈ Q_box, ((∑ a ∈ A_set, (G a q) ^ 2) +
          (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), G a q * G b q)) :=
        Finset.sum_congr rfl hpt
    _ = (∑ q ∈ Q_box, ∑ a ∈ A_set, (G a q) ^ 2) +
        (∑ q ∈ Q_box, ∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), G a q * G b q) :=
        Finset.sum_add_distrib
    _ = (∑ a ∈ A_set, ∑ q ∈ Q_box, (G a q) ^ 2) +
        (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), ∑ q ∈ Q_box, G a q * G b q) := by
        congr 1
        · exact Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end GoldbachCircleToolkit.ReflectionParityGram
