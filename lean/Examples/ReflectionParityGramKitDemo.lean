/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ReflectionParityGramKit

open scoped BigOperators
open GoldbachCircleToolkit.ReflectionParityGram

namespace GoldbachCircleToolkitExamples

/-- End-to-end demo combining the reflection energy barrier, mollified residual identity,
and 3-layer rough parity extraction. -/
theorem reflectionParityGramBarrierDemo (N : ℕ) (w wV wPerp : ℕ → ℝ)
    (hsplit : ∀ n ∈ Finset.Ico 1 N, w n = wV n + wPerp n)
    (horth : stdInner N wV wPerp = 0)
    (hrefl_orth : reflInner N wV wPerp = 0)
    (hcap : l2Sq N w - reflInner N wV wV < l2Sq N wV) :
    0 < reflInner N w w ∧
      reflInner N w w =
        reflInner N wV wV + 2 * reflInner N wV (fun n => w n - wV n) +
        reflInner N (fun n => w n - wV n) (fun n => w n - wV n) :=
  ⟨reflection_positivity_of_energy_capture N w wV wPerp hsplit horth hrefl_orth hcap,
   mollified_residual_identity N w wV⟩

/-- End-to-end demo of the Buchstab k=1 extraction and 3-layer (`z^4 ≥ N`) parity bridge. -/
theorem reflectionParityGramBuchstabDemo (N z : ℕ) (hN : 4 ≤ N) (h4 : N ≤ z ^ 4)
    (hmargin :
      (∑ p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac),
        (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p)) <
      ((((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac)).card : ℤ) -
      2 * (((((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac)).filter
        (fun p => ArithmeticFunction.cardFactors (N - p) = 3)).card : ℤ)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ∧
    ((((Finset.range N).filter Nat.Prime).filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)).card =
      ((((Finset.range N).filter Nat.Prime).filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)).filter
        (fun p => (N - p).Prime)).card +
      ∑ q ∈ (Finset.Icc (z + 1) (Nat.sqrt N)).filter Nat.Prime,
        ((((Finset.range N).filter Nat.Prime).filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)).filter
          (fun p => (N - p).minFac = q)).card) :=
  ⟨(rough_three_layer_parity_bridge N z h4).2.2 hmargin,
   (buchstab_k1_goldbach_extraction N z hN).1⟩

/-- End-to-end demo of the post-Cauchy-Schwarz Gram bound and diagonal / off-diagonal split. -/
theorem reflectionParityGramPostCsDemo (N : ℕ)
    (M_box K_box A_set Q_box : Finset ℕ)
    (hA_pos : ∀ a ∈ A_set, 0 < a)
    (hQ_pos : ∀ q ∈ Q_box, 0 < q)
    (hQ_cov : ∀ m ∈ M_box, ∀ n ∈ K_box, ∀ a ∈ A_set,
      m * n < N → a ∣ N - m * n → (N - m * n) / a ∈ Q_box)
    (ν β c : ℕ → ℝ) :
    let Ga : ℕ → ℕ → ℝ := fun a q =>
      ∑ n ∈ K_box, β n * ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m
    (∑ m ∈ M_box, ∑ n ∈ K_box, ν m * β n *
        ∑ a ∈ A_set.filter (fun a => m * n < N ∧ a ∣ N - m * n), c ((N - m * n) / a)) ^ 2 ≤
      (∑ q ∈ Q_box, (c q) ^ 2) *
        ((∑ a ∈ A_set, ∑ q ∈ Q_box, (Ga a q) ^ 2) +
         (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), ∑ q ∈ Q_box, Ga a q * Ga b q)) := by
  intro Ga
  have hcs := bilinear_multiplier_post_cs_gram_bound N M_box K_box A_set Q_box
    hA_pos hQ_pos hQ_cov ν β c
  have hsplit := post_cs_gram_diag_off_split Q_box A_set Ga
  have hswap : ∀ q ∈ Q_box,
      (∑ n ∈ K_box, β n * ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m) =
      ∑ a ∈ A_set, Ga a q := by
    intro q _
    calc ∑ n ∈ K_box, β n * ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m
        = ∑ n ∈ K_box, ∑ a ∈ A_set,
            β n * ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ a ∈ A_set, Ga a q := Finset.sum_comm
  have hsq :
      (∑ q ∈ Q_box, (∑ n ∈ K_box, β n *
        ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m) ^ 2) =
      ∑ q ∈ Q_box, (∑ a ∈ A_set, Ga a q) ^ 2 :=
    Finset.sum_congr rfl fun q hq => by rw [hswap q hq]
  dsimp only at hcs
  rw [hsq, hsplit] at hcs
  exact hcs

namespace ThreeLayer

/-! ### Acceptance conditions for the three-layer route

The root proposition splits at four. On the remaining even numbers a strict
margin can recover a pair, but a pair can also supply that margin. The last
reduction records the arithmetic estimates a separate argument must supply.
-/

def Pair (N : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

def Goldbach : Prop := ∀ N : ℕ, 4 ≤ N → Even N → Pair N

def AtFour : Prop := Pair 4

def TailPairs : Prop := ∀ N : ℕ, 6 ≤ N → Even N → Pair N

theorem pair4 : AtFour := ⟨2, 2, by decide, by decide, rfl⟩

/-- The finite boundary and the full even tail together cover the root. -/
theorem goldbach_of_split : AtFour → TailPairs → Goldbach := by
  intro hfour htail N hN heven
  by_cases h : N = 4
  · subst N
    exact hfour
  · apply htail N _ heven
    obtain ⟨k, hk⟩ := heven
    omega

/-- Here the complement exceeds one. The Buchstab window uses a different cutoff. -/
def candidates (N z : ℕ) : Finset ℕ :=
  ((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac)

def margin (N z : ℕ) : Prop :=
  let C := candidates N z
  (∑ p ∈ C, (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p)) <
    (C.card : ℤ) - 2 * ((C.filter (fun p =>
      ArithmeticFunction.cardFactors (N - p) = 3)).card : ℤ)

/-- For the reverse direction, orient the pair so that the complement exceeds z. -/
theorem margin_iff_pair (N z : ℕ) (h4 : N ≤ z ^ 4) (hz : 2 * z < N) :
    margin N z ↔ Pair N := by
  constructor
  · exact (rough_three_layer_parity_bridge N z h4).2.2
  · rintro ⟨a, b, ha, hb, hab⟩
    have orient : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ z < q := by
      by_cases h : z < b
      · exact ⟨a, b, ha, hb, hab, h⟩
      · exact ⟨b, a, hb, ha, by omega, by omega⟩
    obtain ⟨p, q, hp, hq, hpq, hzq⟩ := orient
    have hsub : N - p = q := by omega
    have hq1 := hq.one_lt
    have hc : p ∈ candidates N z := by
      unfold candidates
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, ?_⟩
      rw [hsub, hq.minFac_eq]
      exact ⟨hq1, hzq⟩
    have hpos : 0 < ((candidates N z).filter (fun x =>
        ArithmeticFunction.cardFactors (N - x) = 1)).card := by
      refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hc, ?_⟩⟩
      rw [hsub, ArithmeticFunction.cardFactors_apply_prime hq]
    have hid := (rough_three_layer_parity_bridge N z h4).2.1
    unfold margin candidates
    unfold candidates at hpos
    dsimp only at hid ⊢
    omega

def InvalidFour : Prop := ¬ margin 4 2

/-- At equality 2z = N, the strict cutoff discards the only representation 2 + 2. -/
theorem not_margin4 : InvalidFour := by
  have hempty : candidates 4 2 = ∅ := by decide
  simp [InvalidFour, margin, hempty]

def At128 : Prop := Pair 128

def Margin128 : Prop := margin 128 4

theorem pair128 : At128 := ⟨19, 109, by decide, by decide, rfl⟩

theorem at128_iff_margin : At128 ↔ Margin128 :=
  (margin_iff_pair 128 4 (by decide) (by decide)).symm

def TailMargins : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∃ z : ℕ, N ≤ z ^ 4 ∧ 2 * z < N ∧ margin N z

/-- An admissible window always exists on the tail. Its margin is equivalent
to the pair condition, so changing the formulation leaves the same obligation. -/
theorem tail_iff_margins : TailPairs ↔ TailMargins := by
  constructor
  · intro hpairs N hN heven
    let z := (N - 1) / 2
    have hz : 2 * z < N := by omega
    have hz2 : 2 ≤ z := by omega
    have h4 : N ≤ z ^ 4 := by
      calc
        N ≤ 2 * z + 2 := by omega
        _ ≤ 2 * z ^ 2 := by nlinarith
        _ ≤ z ^ 4 := by nlinarith [show 2 ≤ z ^ 2 by nlinarith]
    exact ⟨z, h4, hz, (margin_iff_pair N z h4 hz).2 (hpairs N hN heven)⟩
  · intro hmargins N hN heven
    obtain ⟨z, h4, hz, hm⟩ := hmargins N hN heven
    exact (margin_iff_pair N z h4 hz).1 hm

/-- Lower bound on the candidate count and upper bounds on the signed sum and
the third layer, all on one window, with strict separation of the bounds. -/
def SameWindowBounds (N z : ℕ) (lower upperL upper3 : ℤ) : Prop :=
  let C := candidates N z
  lower ≤ (C.card : ℤ) ∧
    (∑ p ∈ C, (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p)) ≤ upperL ∧
    ((C.filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3)).card : ℤ) ≤ upper3 ∧
    upperL + 2 * upper3 < lower

theorem margin_of_bounds (N z : ℕ) (lower upperL upper3 : ℤ)
    (h : SameWindowBounds N z lower upperL upper3) : margin N z := by
  obtain ⟨hlower, hL, h3, hgap⟩ := h
  unfold margin
  dsimp only
  omega

/-- An input specification. Choosing the exact counts as bounds would merely
restate the margin. An application must establish the estimates independently. -/
def TailBounds : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∃ (z : ℕ) (lower upperL upper3 : ℤ),
    N ≤ z ^ 4 ∧ 2 * z < N ∧ SameWindowBounds N z lower upperL upper3

theorem margins_of_bounds : TailBounds → TailMargins := by
  intro hbounds N hN heven
  obtain ⟨z, lower, upperL, upper3, h4, hz, h⟩ := hbounds N hN heven
  exact ⟨z, h4, hz, margin_of_bounds N z lower upperL upper3 h⟩

end ThreeLayer

end GoldbachCircleToolkitExamples
