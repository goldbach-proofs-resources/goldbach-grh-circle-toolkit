/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Bounds for the Goldbach singular-series factor

Goldbach-type statements write the singular series as
`∏_{p ∣ m, p > 2} (p - 1) / (p - 2)`. This file collects the elementary
bounds that every such statement needs: the factor is at least one, hence
positive, it is one at `m = 1`, and it is monotone under divisibility.

None of these facts needs the convergence of the twin-prime product; they
only use that each factor is at least one and that `m ∣ n` makes the index
set of `m` a subset of the index set of `n`.
-/

namespace GoldbachCircleToolkit.SingularSeriesBoundsKit

open Finset

/-- The Goldbach singular-series factor `∏_{p ∣ m, p > 2} (p - 1) / (p - 2)`. -/
noncomputable def singularSeries (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Every factor of the singular series is at least one, since `p ≥ 3` gives
`p - 1 ≥ p - 2 > 0`. -/
theorem one_le_singularSeries (m : ℕ) : 1 ≤ singularSeries m := by
  refine Finset.one_le_prod ?_
  intro p hp
  rw [Finset.mem_filter] at hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
  have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- The singular series is positive. -/
theorem singularSeries_pos (m : ℕ) : 0 < singularSeries m :=
  lt_of_lt_of_le zero_lt_one (one_le_singularSeries m)

/-- At `m = 1` the product is empty. -/
@[simp]
theorem singularSeries_one : singularSeries 1 = 1 := by
  simp [singularSeries]

/-- The singular series is monotone under divisibility: `m ∣ n` makes the prime
factors of `m` a subset of those of `n`, and every factor is at least one. -/
theorem singularSeries_mono {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    singularSeries m ≤ singularSeries n := by
  have hsub : m.primeFactors.filter (fun p : ℕ => 2 < p)
      ⊆ n.primeFactors.filter (fun p : ℕ => 2 < p) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono h hn)
  refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    exact div_nonneg (by linarith) (le_of_lt hpos)
  · intro p hp _hp
    rw [Finset.mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [le_div_iff₀ hpos]
    linarith

/-- The singular series is multiplicative on coprime arguments: the prime factors of
`m * n` are the union of those of `m` and `n`, and for coprime arguments that union is
disjoint, so the product splits. -/
theorem singularSeries_mul_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    singularSeries (m * n) = singularSeries m * singularSeries n := by
  have hdisj : Disjoint (m.primeFactors.filter (fun p : ℕ => 2 < p))
      (n.primeFactors.filter (fun p : ℕ => 2 < p)) :=
    (Nat.Coprime.disjoint_primeFactors hcop).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold singularSeries
  rw [Nat.primeFactors_mul hm hn, Finset.filter_union, Finset.prod_union hdisj]

end GoldbachCircleToolkit.SingularSeriesBoundsKit
