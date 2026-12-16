import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflected correlation sums: symmetry, congruence and gcd slices, Möbius expansion, and
discrete Abel summation

This module collects unconditional, pure-Mathlib finite identities for reflected
correlation sums

`∑ k ∈ Finset.Ioo 0 N, f k * g (N - k)`

together with exact gcd-slice decompositions, a Möbius inversion expansion of the
coprimality condition on each gcd slice, and a discrete summation-by-parts identity
removing the logarithmic weight `Real.log k` from a finite sum in favour of unweighted
prefix sums.

Main declarations:

* `reflectedSum`, `reflectedSum_comm`, `reflectedSum_even_odd_split`,
  `reflectedSum_evenPart_comm`, `reflectedSum_oddPart_comm`,
  `reflectedSum_partition_mod_six`, `reflectedSum_residueClass_reflect`,
  `reflectedSum_mod_six_pairing`;
* `reflected_gcd_slice_identity`, `coprime_indicator_eq_sum_moebius`,
  `reflected_coprime_mobius_expansion`;
* `prefixSum`, `abel_summation_reflected_unweight`,
  `abel_summation_reflected_unweight_bound`.

The results are unconditional finite identities: no unproved conjecture, no extra
assumption, and no import of the full Mathlib library. -/

noncomputable section

open Finset

namespace GoldbachCircleToolkit.ReflectedCorrelation

/-! ## 1. Reflection symmetry, parity, and residue classes modulo six -/

/-- The reflected correlation sum `∑ k ∈ (0, N), f k * g (N - k)`. -/
def reflectedSum (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioo 0 N, f k * g (N - k)

/-- If a finite index set `s` is closed under the reflection `k ↦ N - k` and all its
elements lie below `N`, the reflected correlation sum over `s` is unchanged when the
two factors are interchanged together with the reflection. -/
lemma sum_reflect_comm {N : ℕ} (s : Finset ℕ) (hs : ∀ k ∈ s, N - k ∈ s)
    (hN : ∀ k ∈ s, k ≤ N) (f g : ℕ → ℝ) :
    (∑ k ∈ s, f k * g (N - k)) = ∑ k ∈ s, g k * f (N - k) := by
  refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
  · intro k hk
    exact hs k hk
  · intro a ha b hb h
    have haN : a ≤ N := hN a ha
    have hbN : b ≤ N := hN b hb
    omega
  · intro b hb
    refine ⟨N - b, hs b hb, ?_⟩
    have hbN : b ≤ N := hN b hb
    omega
  · intro k hk
    have hk_le : k ≤ N := hN k hk
    rw [Nat.sub_sub_self hk_le]
    ring

/-- Reflection symmetry of the reflected correlation sum. -/
theorem reflectedSum_comm (N : ℕ) (f g : ℕ → ℝ) :
    reflectedSum N f g = reflectedSum N g f := by
  unfold reflectedSum
  refine sum_reflect_comm (Finset.Ioo 0 N) ?_ ?_ f g
  · intro k hk
    rw [Finset.mem_Ioo] at hk ⊢
    omega
  · intro k hk
    exact (Finset.mem_Ioo.mp hk).2.le

/-- The even indices in `(0, N)`. -/
def evenPart (N : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter (fun k => k % 2 = 0)

/-- The odd indices in `(0, N)`. -/
def oddPart (N : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter (fun k => k % 2 = 1)

lemma mem_evenPart {N k : ℕ} :
    k ∈ evenPart N ↔ 0 < k ∧ k < N ∧ k % 2 = 0 := by
  simp [evenPart, and_assoc]

lemma mem_oddPart {N k : ℕ} :
    k ∈ oddPart N ↔ 0 < k ∧ k < N ∧ k % 2 = 1 := by
  simp [oddPart, and_assoc]

/-- For even `N`, the reflection `k ↦ N - k` preserves the even indices in `(0, N)`. -/
lemma evenPart_reflect_mem {N : ℕ} (hN : N % 2 = 0) {k : ℕ} (hk : k ∈ evenPart N) :
    N - k ∈ evenPart N := by
  rw [mem_evenPart] at hk ⊢
  omega

/-- For even `N`, the reflection `k ↦ N - k` preserves the odd indices in `(0, N)`. -/
lemma oddPart_reflect_mem {N : ℕ} (hN : N % 2 = 0) {k : ℕ} (hk : k ∈ oddPart N) :
    N - k ∈ oddPart N := by
  rw [mem_oddPart] at hk ⊢
  omega

/-- Splitting a reflected correlation sum into its even and odd index parts. -/
theorem reflectedSum_even_odd_split (N : ℕ) (f g : ℕ → ℝ) :
    reflectedSum N f g =
      (∑ k ∈ evenPart N, f k * g (N - k)) +
        ∑ k ∈ oddPart N, f k * g (N - k) := by
  unfold reflectedSum evenPart oddPart
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 N)
    (fun k => k % 2 = 0) (fun k => f k * g (N - k))]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hk, hk2⟩
    exact ⟨hk, by omega⟩
  · rintro ⟨hk, hk2⟩
    exact ⟨hk, by omega⟩

/-- On even `N`, the even part of the reflected sum is symmetric under exchanging the
two factors. -/
theorem reflectedSum_evenPart_comm {N : ℕ} (hN : N % 2 = 0) (f g : ℕ → ℝ) :
    (∑ k ∈ evenPart N, f k * g (N - k)) =
      ∑ k ∈ evenPart N, g k * f (N - k) := by
  refine sum_reflect_comm (evenPart N) ?_ ?_ f g
  · intro k hk
    exact evenPart_reflect_mem hN hk
  · intro k hk
    exact (mem_evenPart.mp hk).2.1.le

/-- On even `N`, the odd part of the reflected sum is symmetric under exchanging the
two factors. -/
theorem reflectedSum_oddPart_comm {N : ℕ} (hN : N % 2 = 0) (f g : ℕ → ℝ) :
    (∑ k ∈ oddPart N, f k * g (N - k)) =
      ∑ k ∈ oddPart N, g k * f (N - k) := by
  refine sum_reflect_comm (oddPart N) ?_ ?_ f g
  · intro k hk
    exact oddPart_reflect_mem hN hk
  · intro k hk
    exact (mem_oddPart.mp hk).2.1.le

/-- The indices in `(0, N)` congruent to `r` modulo six. -/
def residueClass (N r : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter (fun k => k % 6 = r)

lemma mem_residueClass {N r k : ℕ} :
    k ∈ residueClass N r ↔ 0 < k ∧ k < N ∧ k % 6 = r := by
  simp [residueClass, and_assoc]

/-- Partitioning a reflected correlation sum by the residue class modulo six. -/
theorem reflectedSum_partition_mod_six (N : ℕ) (f g : ℕ → ℝ) :
    reflectedSum N f g =
      ∑ r ∈ Finset.range 6,
        ∑ k ∈ residueClass N r, f k * g (N - k) := by
  unfold reflectedSum residueClass
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ioo 0 N)
    (t := Finset.range 6) (g := fun k => k % 6)
    (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
    (fun k => f k * g (N - k))]

/-- A more general partition of the reflected correlation sum by residue classes
modulo any positive modulus `m`. -/
theorem reflectedSum_partition_mod (m : ℕ) (hm : 0 < m) (N : ℕ) (f g : ℕ → ℝ) :
    reflectedSum N f g =
      ∑ r ∈ Finset.range m,
        ∑ k ∈ (Finset.Ioo 0 N).filter (fun k => k % m = r), f k * g (N - k) := by
  unfold reflectedSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ioo 0 N)
    (t := Finset.range m) (g := fun k => k % m)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hm)) (fun k => f k * g (N - k))]

/-- Reflection sends the residue class `r` modulo six into the residue class
`(N + 6 - r) % 6`. -/
lemma residueClass_reflect_mem {N r k : ℕ} (hk : k ∈ residueClass N r) :
    N - k ∈ residueClass N ((N + 6 - r) % 6) := by
  rw [mem_residueClass] at hk ⊢
  omega

/-- Reflection pairs the residue class `r` with the residue class `(N + 6 - r) % 6`,
after exchanging the two factors. -/
theorem reflectedSum_residueClass_reflect {N r : ℕ} (hr : r < 6) (f g : ℕ → ℝ) :
    (∑ k ∈ residueClass N r, f k * g (N - k)) =
      ∑ k ∈ residueClass N ((N + 6 - r) % 6), f (N - k) * g k := by
  refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
  · intro k hk
    exact residueClass_reflect_mem hk
  · intro a ha b hb h
    rw [mem_residueClass] at ha hb
    omega
  · intro b hb
    rw [mem_residueClass] at hb
    refine ⟨N - b, ?_, ?_⟩
    · rw [mem_residueClass]
      omega
    · omega
  · intro k hk
    rw [mem_residueClass] at hk
    have hsub : N - (N - k) = k := by omega
    rw [hsub]

/-- For `N ≡ 0` modulo six, reflection pairs residue classes `1 ↔ 5` and `2 ↔ 4`
(and fixes `0` and `3`): the class-`r` block becomes the reflected class-`(6 - r) % 6`
block. -/
theorem reflectedSum_mod_six_pairing {N : ℕ} (hN : N % 6 = 0) {r : ℕ} (hr : r < 6)
    (f g : ℕ → ℝ) :
    (∑ k ∈ residueClass N r, f k * g (N - k)) =
      ∑ k ∈ residueClass N ((6 - r) % 6), f (N - k) * g k := by
  have hmod : (N + 6 - r) % 6 = (6 - r) % 6 := by omega
  simpa [hmod] using reflectedSum_residueClass_reflect (N := N) (r := r) hr f g

/-! ## 2. Exact gcd slices and the Möbius coprime expansion -/

/-- The indices `k ∈ (0, N)` with `Nat.gcd k N = d`. -/
def gcdSlice (N d : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter (fun k => Nat.gcd k N = d)

/-- The positive integers below `q` that are coprime to `q`. -/
def coprimeIndex (q : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 q).filter (fun m => Nat.Coprime m q)

/-- Reindexing a sum over coprime indices `m < N / d` by `k = d * m`; the image is
exactly the exact gcd slice `gcd(k, N) = d`. -/
lemma coprimeIndex_sum_eq_gcdSlice {N d : ℕ} (hd : d ∈ N.divisors)
    (F : ℕ → ℝ) :
    (∑ m ∈ coprimeIndex (N / d), F (d * m)) = ∑ k ∈ gcdSlice N d, F k := by
  have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hNq : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [coprimeIndex, Finset.mem_filter, Finset.mem_Ioo] at hm
    simp only [gcdSlice, Finset.mem_filter, Finset.mem_Ioo]
    obtain ⟨⟨hm0, hmq⟩, hcop⟩ := hm
    refine ⟨⟨Nat.mul_pos hdpos hm0, ?_⟩, ?_⟩
    · rw [← hNq]
      exact Nat.mul_lt_mul_of_pos_left hmq hdpos
    · rw [← hNq, Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one.mp hcop, mul_one]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hdpos hab
  · intro k hk
    simp only [gcdSlice, Finset.mem_filter, Finset.mem_Ioo] at hk
    obtain ⟨⟨hk0, hkN⟩, hgcd⟩ := hk
    have hdvdk : d ∣ k := by
      rw [← hgcd]
      exact Nat.gcd_dvd_left k N
    have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvdk
    refine ⟨k / d, ?_, hmul⟩
    simp only [coprimeIndex, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hk0 hdvdk) hdpos
    · have hlt : d * (k / d) < d * (N / d) := by
        rw [hmul]
        exact hkN.trans_eq hNq.symm
      exact Nat.lt_of_mul_lt_mul_left hlt
    · apply Nat.coprime_iff_gcd_eq_one.mpr
      have hgd : d * Nat.gcd (k / d) (N / d) = d := by
        have h := hgcd
        rw [← hmul, ← hNq, Nat.gcd_mul_left] at h
        exact h
      have hgd' : d * Nat.gcd (k / d) (N / d) = d * 1 := by simpa using hgd
      exact Nat.eq_of_mul_eq_mul_left hdpos hgd'
  · intro m _
    rfl

/-- Exact partition of a reflected correlation sum by `d = gcd(k, N)`: on the slice
`gcd(k, N) = d` one writes `k = d * m` and `N - k = d * (N / d - m)` with
`0 < m < N / d` and `Nat.Coprime m (N / d)`.  Every index of `(0, N)` lies in exactly
one such slice for a divisor `d` of `N`. -/
theorem reflected_gcd_slice_identity {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioo 0 N, f k * g (N - k)) =
      ∑ d ∈ N.divisors, ∑ m ∈ coprimeIndex (N / d),
        f (d * m) * g (d * (N / d - m)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ioo 0 N) (t := N.divisors)
    (g := fun k => Nat.gcd k N)
    (fun k _ => (Nat.mem_divisors).mpr ⟨Nat.gcd_dvd_right k N, Nat.ne_of_gt hN⟩)
    (fun k => f k * g (N - k))]
  refine Finset.sum_congr rfl fun d hd => ?_
  change (∑ k ∈ gcdSlice N d, f k * g (N - k)) =
    ∑ m ∈ coprimeIndex (N / d), f (d * m) * g (d * (N / d - m))
  rw [← coprimeIndex_sum_eq_gcdSlice hd (fun k => f k * g (N - k))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hNq : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hmq : m < N / d := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
  have hsub : N - d * m = d * (N / d - m) := by
    calc
      N - d * m = d * (N / d) - d * m := by rw [hNq]
      _ = d * (N / d - m) := (Nat.mul_sub_left_distrib d (N / d) m).symm
  rw [hsub]

/-! ### Möbius inversion of the coprimality condition -/

/-- The divisors of `m` that also divide `q` are exactly the divisors of `gcd(m, q)`. -/
lemma divisors_filter_dvd_eq_gcd {m q : ℕ} (hm : 0 < m) :
    (Nat.divisors m).filter (fun r => r ∣ q) = Nat.divisors (Nat.gcd m q) := by
  ext r
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hrdvd, _hmne⟩, hrq⟩
    exact ⟨Nat.dvd_gcd hrdvd hrq, Nat.gcd_ne_zero_left (Nat.ne_of_gt hm)⟩
  · rintro ⟨hrg, _hgne⟩
    exact ⟨⟨hrg.trans (Nat.gcd_dvd_left m q), Nat.ne_of_gt hm⟩,
      hrg.trans (Nat.gcd_dvd_right m q)⟩

/-- The Möbius divisor sum: `∑_{d | n} μ(d)` is one at `n = 1` and zero otherwise. -/
lemma sum_moebius_divisors_eq_ite (n : ℕ) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply
    (f := ArithmeticFunction.moebius) (R := ℤ) (x := n)
  rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  exact h.symm

/-- Möbius inversion of the coprimality indicator over the integers:
`[gcd(m, q) = 1] = ∑_{r | m, r | q} μ(r)` for `m > 0`. -/
lemma coprime_indicator_eq_sum_moebius_int (m q : ℕ) (hm : 0 < m) :
    (if Nat.Coprime m q then (1 : ℤ) else 0) =
      ∑ r ∈ (Nat.divisors m).filter (fun r => r ∣ q), ArithmeticFunction.moebius r := by
  rw [divisors_filter_dvd_eq_gcd hm, sum_moebius_divisors_eq_ite (Nat.gcd m q)]

/-- Real-valued form of the Möbius inversion of the coprimality indicator. -/
lemma coprime_indicator_eq_sum_moebius (m q : ℕ) (hm : 0 < m) :
    (if Nat.Coprime m q then (1 : ℝ) else 0) =
      ∑ r ∈ (Nat.divisors m).filter (fun r => r ∣ q),
        (ArithmeticFunction.moebius r : ℝ) := by
  have h := coprime_indicator_eq_sum_moebius_int m q hm
  have hcast : (((∑ r ∈ (Nat.divisors m).filter (fun r => r ∣ q),
      ArithmeticFunction.moebius r) : ℤ) : ℝ) =
      ∑ r ∈ (Nat.divisors m).filter (fun r => r ∣ q),
        (ArithmeticFunction.moebius r : ℝ) := by
    push_cast
    rfl
  rw [← hcast, ← congrArg (fun z : ℤ => (z : ℝ)) h]
  split_ifs <;> simp

/-- Inserting the coprimality indicator into the exact gcd-slice partition. -/
theorem reflectedSum_eq_coprime_indicator {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioo 0 N, f k * g (N - k)) =
      ∑ d ∈ N.divisors, ∑ m ∈ Finset.Ioo 0 (N / d),
        (if Nat.Coprime m (N / d) then (1 : ℝ) else 0) *
          (f (d * m) * g (d * (N / d - m))) := by
  rw [reflected_gcd_slice_identity hN f g]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (∑ m ∈ (Finset.Ioo 0 (N / d)).filter
      (fun m => Nat.Coprime m (N / d)), f (d * m) * g (d * (N / d - m))) =
    ∑ m ∈ Finset.Ioo 0 (N / d),
      (if Nat.Coprime m (N / d) then (1 : ℝ) else 0) *
        (f (d * m) * g (d * (N / d - m)))
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : Nat.Coprime m (N / d) <;> simp [h]

/-- Möbius expansion of the coprime reflected correlation sum: after the exact gcd-slice
partition `k = d * m`, the coprimality condition `Nat.Coprime m (N / d)` is replaced by
the divisor sum `∑_{r | m, r | N/d} μ(r)`. -/
theorem reflected_coprime_mobius_expansion {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioo 0 N, f k * g (N - k)) =
      ∑ d ∈ N.divisors, ∑ m ∈ Finset.Ioo 0 (N / d),
        (∑ r ∈ (Nat.divisors m).filter (fun r => r ∣ N / d),
            (ArithmeticFunction.moebius r : ℝ)) *
          (f (d * m) * g (d * (N / d - m))) := by
  rw [reflectedSum_eq_coprime_indicator hN f g]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m hm => ?_
  have hmpos : 0 < m := (Finset.mem_Ioo.mp hm).1
  rw [coprime_indicator_eq_sum_moebius m (N / d) hmpos]

/-! ## 3. Discrete Abel summation: removing the logarithmic weight -/

/-- The unweighted prefix sum `∑ k ∈ Icc 1 t, a k`; it is `0` at `t = 0`. -/
def prefixSum (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 t, a k

/-- Auxiliary form of discrete summation by parts with the upper endpoint written as
`n + 1`. -/
lemma abel_summation_aux (n : ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), Real.log k * a k) =
      Real.log (n + 1) * prefixSum a (n + 1) -
        ∑ k ∈ Finset.Icc 1 n, prefixSum a k * (Real.log (k + 1) - Real.log k) := by
  induction n with
  | zero =>
      simp [prefixSum]
  | succ n ih =>
      have hP : prefixSum a (n + 2) = prefixSum a (n + 1) + a (n + 2) := by
        unfold prefixSum
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2)]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2)]
      rw [ih]
      rw [hP]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      push_cast
      ring

/-- Discrete summation by parts removing the logarithmic weight: for `1 ≤ M` and any
real sequence `a`,

`∑_{k=1}^{M} (log k) a(k) = (log M) * (∑_{k=1}^{M} a(k))
  - ∑_{k=1}^{M-1} (∑_{j=1}^{k} a(j)) * (log(k+1) - log k)`.

This is an exact identity; no hypothesis on `a` is needed beyond integrability of the
finite sums. -/
theorem abel_summation_reflected_unweight {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 M, Real.log k * a k) =
      Real.log M * prefixSum a M -
        ∑ k ∈ Finset.Icc 1 (M - 1), prefixSum a k * (Real.log (k + 1) - Real.log k) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  simpa using abel_summation_aux n a

/-- Explicit error bound for the logarithmic-weight removal: if all unweighted prefix
sums `prefixSum a t` with `1 ≤ t ≤ M` are bounded in absolute value by `B`, then

`|∑_{k=1}^{M} (log k) a(k) - (log M) * prefixSum a M| ≤ B * log M`.

The bound follows from the exact Abel identity by the triangle inequality and the
telescoping sum `∑_{k<M} (log(k+1) - log k) = log M`. -/
theorem abel_summation_reflected_unweight_bound {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℝ)
    {B : ℝ} (hB : ∀ t, 1 ≤ t → t ≤ M → |prefixSum a t| ≤ B) :
    |(∑ k ∈ Finset.Icc 1 M, Real.log k * a k) -
        Real.log M * prefixSum a M| ≤ B * Real.log M := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (prefixSum a 1)) (hB 1 le_rfl hM)
  have hIcc : Finset.Icc 1 (M - 1) = Finset.Ico 1 M := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have htelescope :
      (∑ k ∈ Finset.Icc 1 (M - 1), (Real.log (k + 1) - Real.log k)) = Real.log M := by
    rw [hIcc]
    have h := Finset.sum_Ico_sub (f := fun k : ℕ => Real.log (k : ℝ)) hM
    simpa [Nat.cast_add, Nat.cast_one, Real.log_one] using h
  have hlogmono : ∀ k ∈ Finset.Icc 1 (M - 1),
      0 ≤ Real.log (k + 1) - Real.log k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlog : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
      apply Real.log_le_log (by exact_mod_cast hk1)
      linarith
    linarith
  rw [abel_summation_reflected_unweight hM a]
  have hdiff :
      (Real.log M * prefixSum a M -
          ∑ k ∈ Finset.Icc 1 (M - 1),
            prefixSum a k * (Real.log (k + 1) - Real.log k)) -
          Real.log M * prefixSum a M =
        -∑ k ∈ Finset.Icc 1 (M - 1),
            prefixSum a k * (Real.log (k + 1) - Real.log k) := by
    ring
  rw [hdiff, abs_neg]
  calc
    |∑ k ∈ Finset.Icc 1 (M - 1),
        prefixSum a k * (Real.log (k + 1) - Real.log k)|
        ≤ ∑ k ∈ Finset.Icc 1 (M - 1),
            |prefixSum a k * (Real.log (k + 1) - Real.log k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.Icc 1 (M - 1),
          |prefixSum a k| * (Real.log (k + 1) - Real.log k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [abs_mul, abs_of_nonneg (hlogmono k hk)]
    _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1),
          B * (Real.log (k + 1) - Real.log k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
        have hBk : |prefixSum a k| ≤ B :=
          hB k hk1 (le_trans hkM (Nat.sub_le M 1))
        exact mul_le_mul_of_nonneg_right hBk (hlogmono k hk)
    _ = B * ∑ k ∈ Finset.Icc 1 (M - 1),
          (Real.log (k + 1) - Real.log k) := by
        rw [Finset.mul_sum]
    _ = B * Real.log M := by rw [htelescope]

end GoldbachCircleToolkit.ReflectedCorrelation
