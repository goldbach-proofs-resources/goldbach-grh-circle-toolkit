/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-! Factor weighted least-common-multiple kernels, retain complex cancellation and control overlapping divisor clusters.
Use DivisorKernel.kernel_eq for signed entries and ProfileGram.lcm_sum_eq for a nonnegative feature decomposition. -/
namespace GoldbachCircleToolkit.DivisorProfile

/-! Exact signed quadratic forms for incidence, divisibility and gcd kernels. -/
namespace DivisorGram
open Finset
open scoped ComplexConjugate

variable {I X : Type*} [Fintype I]

/-- Sum by the shared label, allowing arbitrary complex weights. -/
theorem incidence_eq (c : I → ℂ) (D : Finset X) (w : X → ℂ)
    (R : X → I → Prop) [∀ d i, Decidable (R d i)] :
    (∑ i, ∑ j, c i * conj (c j) * ∑ d ∈ D, if R d i ∧ R d j then w d else 0) =
      ∑ d ∈ D, w d * ((‖∑ i with R d i, c i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
  simp only [sum_filter, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : R d i <;> by_cases hj : R d j <;> simp [hi, hj, mul_comm]

/-- The weight can model a truncated or signed divisor expansion. -/
theorem divisor_eq (a : I → ℕ) (c : I → ℂ) (D : Finset ℕ) (w : ℕ → ℂ) :
    (∑ i, ∑ j, c i * conj (c j) * ∑ d ∈ D, if d ∣ a i ∧ d ∣ a j then w d else 0) =
      ∑ d ∈ D, w d * ((‖∑ i with d ∣ a i, c i‖ ^ 2 : ℝ) : ℂ) :=
  incidence_eq c D w (fun d i => d ∣ a i)

/-- Any common divisor cover works, even with extraneous labels. -/
theorem gcd_eq (a : I → ℕ) (c : I → ℂ) (D : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hD : ∀ i, (a i).divisors ⊆ D) :
    (∑ i, ∑ j, c i * conj (c j) * (Nat.gcd (a i) (a j) : ℂ)) =
      ∑ d ∈ D, (Nat.totient d : ℂ) * ((‖∑ i with d ∣ a i, c i‖ ^ 2 : ℝ) : ℂ) := by
  refine Eq.trans ?_ (divisor_eq a c D (fun d => (Nat.totient d : ℂ)))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (c i * conj (c j) * ·) ?_
  have hpos := Nat.gcd_pos_of_pos_left (a j) (ha i)
  have he : D.filter (fun d => d ∣ a i ∧ d ∣ a j) = (Nat.gcd (a i) (a j)).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, hpos.ne'⟩, fun h =>
      ⟨hD i (Nat.mem_divisors.mpr ⟨h.1.1, (ha i).ne'⟩), h.1⟩⟩
  rw [← sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]

end DivisorGram

/-! Weighted divisor decomposition of an lcm kernel. The entry identity allows signed weights. -/
namespace DivisorKernel
open Finset

variable (g J : ℕ → ℝ) (hg : ∀ n, 0 < n → 0 < g n)
    (hm : ∀ a b, 0 < a → 0 < b → g (Nat.lcm a b) * g (Nat.gcd a b) = g a * g b)
    (hJ : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, J d = (n : ℝ) / g n)

include hg hm hJ in
/-- Expand the weighted lcm kernel along the divisors of the gcd. -/
theorem kernel_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    g (Nat.lcm a b) / (Nat.lcm a b : ℝ) =
      (g a / a) * (g b / b) * ∑ d ∈ (Nat.gcd a b).divisors, J d := by
  have hp := Nat.gcd_pos_of_pos_left b ha
  have hd : (Nat.gcd a b : ℝ) * Nat.lcm a b = (a : ℝ) * b := by
    rw [← Nat.cast_mul, Nat.gcd_mul_lcm, Nat.cast_mul]
  rw [hJ _ hp, div_mul_div_comm, ← hm a b ha hb, ← hd, div_mul_div_comm]
  have hn : (Nat.gcd a b : ℝ) * g (Nat.gcd a b) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (hg _ hp).ne'
  rw [show g (Nat.lcm a b) * g (Nat.gcd a b) * (Nat.gcd a b : ℝ) =
      g (Nat.lcm a b) * ((Nat.gcd a b : ℝ) * g (Nat.gcd a b)) by ring,
    show (Nat.gcd a b : ℝ) * Nat.lcm a b * g (Nat.gcd a b) =
      (Nat.lcm a b : ℝ) * ((Nat.gcd a b : ℝ) * g (Nat.gcd a b)) by ring,
    mul_div_mul_right _ _ hn]

variable {I : Type*} (a : I → ℕ) (D : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hD : ∀ i, (a i).divisors ⊆ D)

include hg hm hJ ha hD in
/-- Reindex the weighted expansion on the prescribed finite set. -/
theorem weighted_eq (i j : I) :
    g (Nat.lcm (a i) (a j)) / (Nat.lcm (a i) (a j) : ℝ) =
      ∑ d ∈ D, J d * (if d ∣ a i then g (a i) / a i else 0) *
        (if d ∣ a j then g (a j) / a j else 0) := by
  have he : D.filter (fun d => d ∣ a i ∧ d ∣ a j) = (Nat.gcd (a i) (a j)).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, (Nat.gcd_pos_of_pos_left _ (ha i)).ne'⟩, fun h =>
      ⟨hD i (Nat.mem_divisors.mpr ⟨h.1.1, (ha i).ne'⟩), h.1⟩⟩
  rw [kernel_eq g J hg hm hJ (ha i) (ha j), ← he, sum_filter, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hi : d ∣ a i <;> by_cases hj : d ∣ a j <;> simp [hi, hj]
  ac_rfl

noncomputable def feature (i : I) (d : ℕ) : ℝ :=
  Real.sqrt (J d) * (if d ∣ a i then g (a i) / a i else 0)

include hg hm hJ ha hD in
/-- Nonnegative divisor coefficients give a real Gram representation. -/
theorem gram_eq (hn : ∀ d ∈ D, 0 ≤ J d) (i j : I) :
    g (Nat.lcm (a i) (a j)) / (Nat.lcm (a i) (a j) : ℝ) =
      ∑ d ∈ D, feature g J a i d * feature g J a j d := by
  rw [weighted_eq g J hg hm hJ a D ha hD i j]
  refine sum_congr rfl fun d hd => ?_
  unfold feature
  rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), Real.mul_self_sqrt (hn d hd), mul_assoc]

include hJ in
/-- Test the last coefficient by subtracting all proper-divisor contributions. -/
theorem nonneg_iff {n : ℕ} (hn : 0 < n) :
    0 ≤ J n ↔ (∑ d ∈ n.divisors.erase n, J d) ≤ (n : ℝ) / g n := by
  rw [← hJ n hn, ← sum_erase_add _ J (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)]
  exact (le_add_iff_nonneg_right _).symm

end DivisorKernel

/-! Real Gram profiles tested against arbitrary complex coefficients. -/
namespace ProfileGram
open Finset
open scoped ComplexConjugate

variable {I T : Type*}

/-- Sum the Gram decomposition with all complex phases intact. -/
theorem sum_eq (S : Finset I) (D : Finset T) (K : I → I → ℝ) (v : I → T → ℝ)
    (a : I → ℂ) (hK : ∀ i j, K i j = ∑ d ∈ D, v i d * v j d) :
    (∑ i ∈ S, ∑ j ∈ S, a i * conj (a j) * (K i j : ℂ)) =
      ((∑ d ∈ D, ‖∑ i ∈ S, a i * (v i d : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hs (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  conv_lhs => rw [sum_comm]
  simp only [hK, Complex.ofReal_sum, hs, Complex.ofReal_mul, map_sum, map_mul,
    Complex.conj_ofReal, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

/-- The lcm kernel has a sum-of-squares certificate whenever the divisor
weights on the covering set are nonnegative. -/
theorem lcm_sum_eq (S : Finset I) (g J : ℕ → ℝ) (hg : ∀ n, 0 < n → 0 < g n)
    (hm : ∀ a b, 0 < a → 0 < b → g (Nat.lcm a b) * g (Nat.gcd a b) = g a * g b)
    (hJ : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, J d = (n : ℝ) / g n)
    (b : I → ℕ) (D : Finset ℕ) (hb : ∀ i, 0 < b i)
    (hD : ∀ i, (b i).divisors ⊆ D) (hn : ∀ d ∈ D, 0 ≤ J d) (a : I → ℂ) :
    (∑ i ∈ S, ∑ j ∈ S, a i * conj (a j) *
      ((g (Nat.lcm (b i) (b j)) / (Nat.lcm (b i) (b j) : ℝ) : ℝ) : ℂ)) =
      ((∑ d ∈ D, ‖∑ i ∈ S, a i * (DivisorKernel.feature g J b i d : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
  sum_eq S D (fun i j => g (Nat.lcm (b i) (b j)) / (Nat.lcm (b i) (b j) : ℝ))
    (DivisorKernel.feature g J b) a
    (DivisorKernel.gram_eq g J hg hm hJ b D hb hD hn)

end ProfileGram

/-! Weighted cluster tails. No disjointness or regularity of cluster sizes is required. -/
namespace ClusterTail
open Finset

variable {I X : Type*} (c : I → ℂ)

theorem cluster_sq (s : Finset I) :
    ‖∑ i ∈ s, c i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s c) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖c i‖)

variable (D : Finset X) (S : X → Finset I) (w : X → ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d)

include hw in
theorem weighted_le [Fintype I] [DecidableEq I] :
    (∑ d ∈ D, w d * ‖∑ i ∈ S d, c i‖ ^ 2) ≤
      ∑ i, ‖c i‖ ^ 2 * ∑ d ∈ D with i ∈ S d, w d * (S d).card := by
  calc
    _ ≤ ∑ d ∈ D, w d * ((S d).card * ∑ i ∈ S d, ‖c i‖ ^ 2) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (cluster_sq c (S d)) (hw d hd)
    _ = _ := by
      simp only [mul_sum]
      conv_rhs =>
        simp only [sum_filter]
        rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun i _ => by ac_rfl

include hw in
theorem total_le {K : ℝ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (hK : ∀ d ∈ D, w d * (S d).card ≤ K) :
    (∑ d ∈ D, w d * ‖∑ i ∈ S d, c i‖ ^ 2) ≤ K * ∑ d ∈ D, ((S d).card : ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  refine (mul_le_mul_of_nonneg_left (cluster_sq c (S d)) (hw d hd)).trans ?_
  rw [← mul_assoc]
  have hs : ∑ i ∈ S d, ‖c i‖ ^ 2 ≤ ((S d).card : ℝ) := by
    simpa using sum_le_sum (s := S d) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (hw d hd) (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (hK d hd) (Nat.cast_nonneg _))

/-- Bound a divisor tail by the incidence loads of the contributing labels. -/
theorem divisor_tail_le [Fintype I] [DecidableEq I] (a : I → ℕ) (T : Finset ℕ)
    (u : ℕ → ℝ) (hu : ∀ d ∈ T, 0 ≤ u d) :
    (∑ d ∈ T, u d * ‖∑ i with d ∣ a i, c i‖ ^ 2) ≤
      ∑ i, ‖c i‖ ^ 2 * ∑ d ∈ T with d ∣ a i, u d * (univ.filter fun j => d ∣ a j).card := by
  simpa only [mem_filter, mem_univ, true_and] using
    weighted_le c T (fun d => univ.filter fun i => d ∣ a i) u hu

end ClusterTail

/-! Pair a common input with the combined row before splitting off a sparse set. -/
namespace PhaseSieve
open Finset

variable {X I : Type*}

/-- A weighted support budget can replace a cardinality bound. -/
theorem weighted_cs (S : Finset X) (W T : X → ℂ) {K B : ℝ}
    (hK : ∑ x ∈ S, ‖W x‖ ^ 2 ≤ K) (hB : ∑ x ∈ S, ‖T x‖ ^ 2 ≤ B) :
    ‖∑ x ∈ S, W x * T x‖ ≤ Real.sqrt (K * B) := by
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq S (fun x => ‖W x‖) (fun x => ‖T x‖)).trans
    (mul_le_mul hK hB (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hK))

variable [Fintype X] [DecidableEq X]

/-- Pay an absolute tail cost only outside the chosen support. -/
theorem sparse_split (S : Finset X) (W T : X → ℂ) {K B R : ℝ}
    (hW : ∀ x, ‖W x‖ ≤ 1) (hK : (S.card : ℝ) ≤ K)
    (hB : ∑ x ∈ S, ‖T x‖ ^ 2 ≤ B) (hR : ∑ x ∈ Sᶜ, ‖T x‖ ≤ R) :
    ‖∑ x, W x * T x‖ ≤ Real.sqrt (K * B) + R := by
  rw [← sum_add_sum_compl S]
  refine (norm_add_le _ _).trans (add_le_add (weighted_cs S W T ?_ hB) ?_)
  · refine le_trans (sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hW x) 2) ?_
    simpa using hK
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => ?_).trans hR)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW x)

omit [DecidableEq X] in
/-- Combine the rows before taking norms to preserve cancellation. -/
theorem combine_rows [Fintype I] (c : I → ℂ) (W : X → ℂ) (f : I → X → ℂ) :
    (∑ i, c i * ∑ x, W x * f i x) = ∑ x, W x * ∑ i, c i * f i x := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

end PhaseSieve

/-! Transfer a profile energy estimate to responses against one common input. -/
namespace ProfileDual
open Finset
open scoped ComplexConjugate

variable {I X D : Type*} [Fintype I] [Fintype X] [Fintype D]
    (W : X → ℂ) (F : I → X → ℂ) (r : I → ℂ) (w : D → ℝ) (g : D → I → ℂ)
    {B ε : ℝ} (hr : ∀ i, r i = ∑ x, W x * F i x)
    (hB : ∑ x, ‖W x‖ ^ 2 ≤ B)
    (hmodel : ∀ c : I → ℂ, (∑ x, ‖∑ i, c i * F i x‖ ^ 2) ≤
      (∑ d, w d * ‖∑ i, c i * g d i‖ ^ 2) + ε * ∑ i, ‖c i‖ ^ 2)
include hr hB hmodel

/-- Apply the model only after combining the rows with their complex phases. -/
theorem pairing_sq (c : I → ℂ) :
    ‖∑ i, c i * r i‖ ^ 2 ≤ B *
      ((∑ d, w d * ‖∑ i, c i * g d i‖ ^ 2) + ε * ∑ i, ‖c i‖ ^ 2) := by
  simp_rw [hr]
  rw [PhaseSieve.combine_rows]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖W x‖)
    (fun x => ‖∑ i, c i * F i x‖)).trans
    (mul_le_mul hB (hmodel c) (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hB))

/-- Testing against the conjugate response needs no division by its energy. -/
theorem response_sq :
    (∑ i, ‖r i‖ ^ 2) ^ 2 ≤ B *
      ((∑ d, w d * ‖∑ i, conj (r i) * g d i‖ ^ 2) + ε * ∑ i, ‖r i‖ ^ 2) := by
  have h := pairing_sq W F r w g hr hB hmodel (fun i => conj (r i))
  have he : (∑ i, conj (r i) * r i) = ((∑ i, ‖r i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simpa only [Complex.norm_conj] using h

end ProfileDual

/-! A single orthogonal sign sample captures selected masses net of a given cost. -/
namespace SignWitness
open Finset

variable {Ω I X : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (σ : Ω → I → ℝ)
    (orth : ∀ i j, ∑ ω, σ ω i * σ ω j = if i = j then (Fintype.card Ω : ℝ) else 0)
    (cap : ∀ ω i, |σ ω i| ≤ 1)

include orth in
theorem extract (m : I → ℝ) (r : I) :
    (Fintype.card Ω : ℝ) * m r = ∑ ω, σ ω r * ∑ i, σ ω i * m i := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, orth, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

include orth cap in
theorem point_le (m : I → ℝ) (r : I) :
    (Fintype.card Ω : ℝ) * m r ≤ ∑ ω, |∑ i, σ ω i * m i| := by
  rw [extract σ orth m r]
  refine sum_le_sum fun ω _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (cap ω r)

variable [Fintype X] (m : X → I → ℝ) (r : X → I)

include orth cap in
theorem total_le :
    (∑ x, (Fintype.card Ω : ℝ) * m x (r x)) ≤ ∑ ω, ∑ x, |∑ i, σ ω i * m x i| := by
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun x _ => point_le σ orth cap (m x) (r x)

include orth cap in
/-- The same sample is used at every position. Weights and costs may be signed. -/
theorem exists_net [Nonempty Ω] (cost : Ω → ℝ) :
    ∃ ω, (∑ x, m x (r x)) - (∑ u, cost u) / (Fintype.card Ω : ℝ) ≤
      (∑ x, |∑ i, σ ω i * m x i|) - cost ω := by
  let F : Ω → ℝ := fun ω => (∑ x, |∑ i, σ ω i * m x i|) - cost ω
  obtain ⟨ω, _, hω⟩ := univ.exists_max_image F univ_nonempty
  have hp : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨ω, ?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_sum]
  refine (sub_le_sub (total_le σ orth cap m r) (le_refl (∑ u, cost u))).trans ?_
  rw [← sum_sub_distrib]
  simpa only [sum_const, card_univ, nsmul_eq_mul, F] using
    sum_le_sum (s := univ) (fun u hu => hω u hu)

end SignWitness

end GoldbachCircleToolkit.DivisorProfile
