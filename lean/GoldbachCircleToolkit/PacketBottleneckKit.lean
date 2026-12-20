/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs

/-!
# Bottleneck certificates for finite packet families

A query may be satisfied by any one of its rows. Each branch adds a chosen
row to the path. At a leaf, prices must pay for every packet, including those
absent from the restricted optimization. A separate crossing argument treats
trajectories in a bounded partial order.

Main entry points: crossing_lower, crossing_minimax.
See docs/attribution.d/PacketBottleneckKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.PacketBottleneck

variable {H J Ω : Type*} [Fintype H] [Fintype J] [Fintype Ω]

private theorem transpose (v : J → ℝ) (c : J → Ω → ℝ) (u : Ω → ℝ) :
    (∑ i, v i * ∑ ω, c i ω * u ω) = ∑ ω, (∑ i, v i * c i ω) * u ω := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

section Pricing

variable (a : J → Ω → ℝ) (b : H → Ω → ℝ) (u : Ω → ℝ) (w p : H → ℝ)
    (μ : J → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hu : ∀ ω, 0 ≤ u ω)
    (cap : ∀ h, (∑ ω, b h ω * u ω) ≤ w h)
    (cover : ∀ j, θ ≤ ∑ ω, a j ω * u ω)
    (hp : ∀ h, 0 ≤ p h) (hμ : ∀ j, 0 ≤ μ j) (mass : 1 ≤ ∑ j, μ j)

include hθ hu cap cover hp hμ mass

/-- A single candidate needs price inequalities only on its positive support.
The nonnegative threshold permits dual mass greater than one. -/
theorem supported_bound
    (price : ∀ ω, 0 < u ω → (∑ j, μ j * a j ω) ≤ ∑ h, p h * b h ω) :
    θ ≤ ∑ h, p h * w h := by
  calc
    θ = 1 * θ := (one_mul θ).symm
    _ ≤ (∑ j, μ j) * θ := mul_le_mul_of_nonneg_right mass hθ
    _ = ∑ j, μ j * θ := Finset.sum_mul _ _ _
    _ ≤ ∑ j, μ j * ∑ ω, a j ω * u ω :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cover j) (hμ j)
    _ = ∑ ω, (∑ j, μ j * a j ω) * u ω := transpose μ a u
    _ ≤ ∑ ω, (∑ h, p h * b h ω) * u ω :=
      Finset.sum_le_sum fun ω _ => by
        rcases (hu ω).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_right (price ω hpos) hpos.le
    _ = ∑ h, p h * ∑ ω, b h ω * u ω := (transpose p b u).symm
    _ ≤ _ := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (cap h) (hp h)

/-- A candidate exceeding the proposed bound uses an underpriced packet. -/
theorem violation (excess : (∑ h, p h * w h) < θ) :
    ∃ ω, 0 < u ω ∧ (∑ h, p h * b h ω) < ∑ j, μ j * a j ω := by
  by_contra h
  exact excess.not_ge (supported_bound a b u w p μ hθ hu cap cover hp hμ mass
    (fun ω hpos => le_of_not_gt fun ht => h ⟨ω, hpos, ht⟩))

end Pricing

section Branching

variable {Q R : Type*} (rows : Q → Finset R) (a : R → Ω → ℝ)
    (b : H → Ω → ℝ) (w : H → ℝ)

/-- Feasible thresholds for the max-min problem. One allocation is shared by
all queries, with a separate existential choice of row for each query. -/
def achievable : Set ℝ :=
  {θ | 0 ≤ θ ∧ ∃ u : Ω → ℝ, (∀ ω, 0 ≤ u ω) ∧
    (∀ h, (∑ ω, b h ω * u ω) ≤ w h) ∧
    ∀ q, ∃ r ∈ rows q, θ ≤ ∑ ω, a r ω * u ω}

/-- A finite branching proof indexed by the path of selected rows, newest
first. Each leaf has its own dual weights, indexed by positions to allow
repeated rows. Splitting requires a child for every permitted choice. -/
inductive Certified (upper : ℝ) : List R → Prop where
  | leaf (path : List R) (p : H → ℝ) (μ : Fin path.length → ℝ)
      (hp : ∀ h, 0 ≤ p h) (hμ : ∀ i, 0 ≤ μ i) (mass : 1 ≤ ∑ i, μ i)
      (price : ∀ ω, (∑ i, μ i * a (path.get i) ω) ≤ ∑ h, p h * b h ω)
      (cost : (∑ h, p h * w h) ≤ upper) : Certified upper path
  | split (path : List R) (q : Q)
      (children : ∀ r ∈ rows q, Certified upper (r :: path)) : Certified upper path

variable {rows a b w} {upper θ : ℝ}

/-- Every candidate follows a branch whose entire path it satisfies. -/
theorem branch_bound (tree : Certified rows a b w upper [])
    (feasible : θ ∈ achievable rows a b w) : θ ≤ upper := by
  obtain ⟨hθ, u, hu, cap, choose⟩ := feasible
  suffices go : ∀ path, Certified rows a b w upper path →
      (∀ r ∈ path, θ ≤ ∑ ω, a r ω * u ω) → θ ≤ upper from
    go [] tree (by simp)
  intro path cert
  induction cert with
  | leaf path p μ hp hμ mass price cost =>
    intro hit
    exact (supported_bound (fun i => a (path.get i)) b u w p μ hθ hu cap
      (fun i => hit _ (List.get_mem path i)) hp hμ mass (fun ω _ => price ω)).trans cost
  | split path q _ ih =>
    intro hit
    obtain ⟨r, hr, good⟩ := choose q
    apply ih r hr
    intro s hs
    rcases List.mem_cons.mp hs with rfl | old
    · exact good
    · exact hit s old

/-- A matching feasible witness and a closed proof tree determine the optimum. -/
theorem branch_optimal (tree : Certified rows a b w upper [])
    (attained : upper ∈ achievable rows a b w) :
    IsGreatest (achievable rows a b w) upper :=
  ⟨attained, fun _ h => branch_bound tree h⟩

end Branching

section Crossing

variable {S : Type*} [PartialOrder S] [BoundedOrder S] (P : ℕ → S)
    {m : ℕ} (start : P 0 = ⊥) (finish : P m = ⊤)

include start finish

/-- The first exit from a proper principal lower set comes with the entire
prefix inside it. The path need not be monotone. -/
theorem first_crossing (Q : S) (hq : Q ≠ ⊤) :
    ∃ n < m, (∀ i ≤ n, P i ≤ Q) ∧ ¬ P (n + 1) ≤ Q := by
  classical
  have out : ¬ P m ≤ Q := by rw [finish]; exact fun h => hq (top_le_iff.mp h)
  have ex : ∃ i, ¬ P i ≤ Q := ⟨m, out⟩
  have last := Nat.find_min' ex out
  have bad := Nat.find_spec ex
  cases hf : Nat.find ex with
  | zero => rw [hf, start] at bad; exact (bad bot_le).elim
  | succ n =>
    rw [hf] at last bad
    refine ⟨n, last, ?_, bad⟩
    intro i hi
    exact not_not.mp (Nat.find_min ex (hf.symm ▸ Nat.lt_succ_of_le hi))

variable (val : ℕ → ℝ) (score : S → ℝ) {θ : ℝ}
    (project : ∀ n < m, ∀ Q, Q ≠ ⊤ → (∀ i ≤ n, P i ≤ Q) →
      ¬ P (n + 1) ≤ Q → val n ≤ score Q)
    (high : ∀ n < m, θ ≤ val n)

include project high

/-- First-exit domination transfers a path floor to every proper state. -/
theorem crossing_lower (Q : S) (hq : Q ≠ ⊤) : θ ≤ score Q := by
  obtain ⟨n, hn, hin, hout⟩ := first_crossing P start finish Q hq
  exact (high n hn).trans (project n hn Q hq hin hout)

/-- Realizing the score at one bottleneck step identifies both minima.
No optimality hypothesis on the other moves is needed. -/
theorem crossing_minimax {k : ℕ} (hk : k < m) (proper : P k ≠ ⊤)
    (hit : val k = θ) (realize : score (P k) = val k) :
    IsLeast (val '' {n : ℕ | n < m}) θ ∧ IsLeast (score '' {Q : S | Q ≠ ⊤}) θ := by
  refine ⟨⟨⟨k, hk, hit⟩, ?_⟩, ⟨⟨P k, proper, realize.trans hit⟩, ?_⟩⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact high n hn
  · rintro _ ⟨Q, hQ, rfl⟩
    exact crossing_lower P start finish val score project high Q hQ

end Crossing

end GoldbachCircleToolkit.PacketBottleneck
