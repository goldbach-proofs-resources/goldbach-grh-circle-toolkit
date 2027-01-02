/-
Companion to `theoremG-merged.md` (Erdős #1109, Theorem G).

What this file checks, with no `sorry` and no axioms beyond Mathlib's:
* `SqfreeSumSet`, `TheoremGStatement` : the precise target (stated, NOT proved).
* `greedy_sqfree_add`, `greedy_output_admissible` : Lemma 2.1, the deterministic validity of the
  double-kill greedy with random halves, for ANY pick sequence satisfying the greedy invariants.
* `rankin_unroll` : Lemma 7.1, the abstract Rankin unrolling used to solve the potential recursion.
* `fixed_point`, `child_condition` : Lemma 7.2 of `theoremG-completion.md`, the finite fixed point with
  child edges and cross edges that replaces Lemma 7.1 in revision 3.
* `params_*` : the exponent constraints, final set of `theoremG-completion.md` section 9.
* `ginf_*` : the linear exponent constraints of `Ginf-rev3.md` section 7 (g1, g2 are checked numerically
  in `params_ginf.py`).

What it does NOT check: the probabilistic analysis (sections 3-9 of the write-up), Konyagin's
Lemma 10, or the overlap-noise item O1 (closed on paper in `O1-closure.md`). Theorem G is not
proved here. Built with Lean 4.36.0 and Mathlib fc4f59e5.

Build (from a Lake project with Mathlib):  lake env lean TheoremG_Support.lean
-/
import Mathlib

namespace Erdos1109

open Finset

/-! ## 1. The target statement -/

/-- `A` is admissible at scale `N`: every element lies in `[1, N]` and every sum `a + b`
(including `a = b`) is squarefree. `f(N)` of the write-up is the largest card of such an `A`. -/
def SqfreeSumSet (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)

/-- Theorem G (claimed in the write-up, conditional on item O1; NOT proved here):
`f(N) ≫ (log N · log log N)²`. -/
def TheoremGStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ, SqfreeSumSet N A ∧
    c * (Real.log N * Real.log (Real.log N)) ^ 2 ≤ (A.card : ℝ)

/-! ## 2. Validity of the double-kill greedy (Lemma 2.1) -/

/-- A family of "halves": for each prime `p`, a set `B p` of residues mod `p²` such that no two
(possibly equal) members add up to `0 mod p²`. Konyagin's random halves (one class from each
antipodal pair of nonzero classes, `p` odd) satisfy this. -/
structure HalfFamily where
  B : ℕ → Finset ℕ
  no_antipodes : ∀ p, ∀ c ∈ B p, ∀ d ∈ B p, (c + d) % (p ^ 2) ≠ 0

/-- The kill set of one greedy step: survivors `x ∈ R` with `x ≡ ±a (mod q²)` for some `q ∈ P`. -/
def killSet (P R : Finset ℕ) (a : ℕ) : Finset ℕ :=
  R.filter (fun x => ∃ q ∈ P, x % (q ^ 2) = a % (q ^ 2) ∨ q ^ 2 ∣ x + a)

/-- A greedy run of length `k`: sets `R j`, picks `a j ∈ R j`, `R (j+1) = R j \ killSet P (R j) (a j)`. -/
structure GreedyRun (P : Finset ℕ) (k : ℕ) where
  R : ℕ → Finset ℕ
  a : ℕ → ℕ
  pick_mem : ∀ j < k, a j ∈ R j
  step : ∀ j < k, R (j + 1) = R j \ killSet P (R j) (a j)

namespace GreedyRun

variable {P : Finset ℕ} {k : ℕ} (G : GreedyRun P k)

lemma R_succ_subset {j : ℕ} (hj : j < k) : G.R (j + 1) ⊆ G.R j := by
  rw [G.step j hj]; exact sdiff_subset

lemma R_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : G.R j ⊆ G.R i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hin ih => exact (G.R_succ_subset (by omega)).trans (ih (by omega))

lemma pick_mem_R0 {j : ℕ} (hj : j < k) : G.a j ∈ G.R 0 :=
  G.R_mono (Nat.zero_le j) hj.le (G.pick_mem j hj)

/-- The core invariant: a later pick avoids `±` every earlier pick modulo every `q²`, `q ∈ P`. -/
lemma later_pick_avoids {i j : ℕ} (hij : i < j) (hj : j < k) :
    ∀ q ∈ P, ¬ (G.a j % (q ^ 2) = G.a i % (q ^ 2) ∨ q ^ 2 ∣ G.a j + G.a i) := by
  intro q hq hbad
  have hmem : G.a j ∈ G.R (i + 1) := G.R_mono (by omega) hj.le (G.pick_mem j hj)
  rw [G.step i (by omega)] at hmem
  have hRi : G.a j ∈ G.R i := G.R_mono hij.le hj.le (G.pick_mem j hj)
  have hkill : G.a j ∈ killSet P (G.R i) (G.a i) := by
    simp only [killSet, mem_filter]; exact ⟨hRi, q, hq, hbad⟩
  exact (mem_sdiff.mp hmem).2 hkill

/-- Picks are pairwise distinct as soon as `P` is nonempty. -/
lemma pick_injective (hP : P.Nonempty) {i j : ℕ} (hi : i < k) (hj : j < k) (h : G.a i = G.a j) :
    i = j := by
  obtain ⟨q, hq⟩ := hP
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd (Or.inl (by rw [h])) (G.later_pick_avoids hij hj q hq)
  · exact hij
  · exact absurd (Or.inl (by rw [h])) (G.later_pick_avoids hij hi q hq)

end GreedyRun

/-- Hypotheses on the start set `R 0 = D` (the random-halves set `S₂`). -/
def StartOK (N z : ℕ) (H : HalfFamily) (D : Finset ℕ) : Prop :=
  ∀ x ∈ D, 1 ≤ x ∧ x ≤ N ∧ x % 4 = 1 ∧
    ∀ p, p.Prime → p ≠ 2 → p < z → x % (p ^ 2) ∈ H.B p

lemma not_sq_dvd_of_mod4 {x y : ℕ} (hx : x % 4 = 1) (hy : y % 4 = 1) : ¬ 2 * 2 ∣ x + y := by
  omega

/-- **Lemma 2.1, pair part.** For `i ≠ j`, `a i + a j` is squarefree, provided `P` contains every
prime `q` with `z ≤ q` and `q² ≤ 2N`. -/
theorem greedy_sqfree_add (N z k : ℕ) (H : HalfFamily) (P : Finset ℕ)
    (hP : ∀ q, q.Prime → z ≤ q → q ^ 2 ≤ 2 * N → q ∈ P)
    (G : GreedyRun P k) (hD : StartOK N z H (G.R 0))
    {i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    Squarefree (G.a i + G.a j) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  obtain ⟨hi1, hiN, hi4, hiB⟩ := hD _ (G.pick_mem_R0 hi)
  obtain ⟨hj1, hjN, hj4, hjB⟩ := hD _ (G.pick_mem_R0 hj)
  by_cases hp2 : p = 2
  · subst hp2; exact not_sq_dvd_of_mod4 hi4 hj4 hdvd
  have hsq : p ^ 2 ∣ G.a i + G.a j := by rw [pow_two]; exact hdvd
  by_cases hpz : p < z
  · -- small odd prime: the halves are antipode-free
    have h := H.no_antipodes p _ (hiB p hp hp2 hpz) _ (hjB p hp hp2 hpz)
    apply h
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hsq
  · push Not at hpz
    by_cases hbig : p ^ 2 ≤ 2 * N
    · have hqP := hP p hp hpz hbig
      rcases lt_or_gt_of_ne hij with h | h
      · exact G.later_pick_avoids h hj p hqP (Or.inr (by rw [add_comm]; exact hsq))
      · exact G.later_pick_avoids h hi p hqP (Or.inr hsq)
    · push Not at hbig
      have hpos : 0 < G.a i + G.a j := by omega
      exact absurd (Nat.le_of_dvd hpos hsq) (by omega)

/-- **Lemma 2.1, diagonal part.** If a pick is squarefree, so is twice it (picks are odd). -/
theorem greedy_sqfree_double (N z k : ℕ) (H : HalfFamily) (P : Finset ℕ)
    (G : GreedyRun P k) (hD : StartOK N z H (G.R 0)) {i : ℕ} (hi : i < k)
    (hsf : Squarefree (G.a i)) : Squarefree (G.a i + G.a i) := by
  obtain ⟨_, _, hi4, _⟩ := hD _ (G.pick_mem_R0 hi)
  rw [Nat.squarefree_iff_prime_squarefree] at hsf ⊢
  intro p hp hdvd
  by_cases hp2 : p = 2
  · subst hp2; omega
  · have hcop : Nat.Coprime (p ^ 2) 2 :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
    have h2 : p ^ 2 ∣ 2 * G.a i := by rw [two_mul, pow_two]; exact hdvd
    have h3 := hcop.dvd_of_dvd_mul_left h2
    rw [pow_two] at h3
    exact hsf p hp h3

/-- **Lemma 2.1, output.** The squarefree picks form an admissible set, of card equal to the
number of squarefree picks (when `P` is nonempty). -/
theorem greedy_output_admissible (N z k : ℕ) (H : HalfFamily) (P : Finset ℕ)
    (hP : ∀ q, q.Prime → z ≤ q → q ^ 2 ≤ 2 * N → q ∈ P) (hPne : P.Nonempty)
    (G : GreedyRun P k) (hD : StartOK N z H (G.R 0)) :
    let J := (range k).filter (fun j => Squarefree (G.a j))
    SqfreeSumSet N (J.image G.a) ∧ (J.image G.a).card = J.card := by
  intro J
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hx
    have hj : j < k := mem_range.mp (mem_filter.mp hjJ).1
    obtain ⟨h1, hN, _, _⟩ := hD _ (G.pick_mem_R0 hj)
    exact ⟨h1, hN⟩
  · intro x hx y hy
    obtain ⟨i, hiJ, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hy
    have hi : i < k := mem_range.mp (mem_filter.mp hiJ).1
    have hj : j < k := mem_range.mp (mem_filter.mp hjJ).1
    by_cases hij : i = j
    · subst hij; exact greedy_sqfree_double N z k H P G hD hi (mem_filter.mp hiJ).2
    · exact greedy_sqfree_add N z k H P hP G hD hi hj hij
  · apply card_image_of_injOn
    intro i hiJ j hjJ h
    exact G.pick_injective hPne (mem_range.mp (mem_filter.mp hiJ).1)
      (mem_range.mp (mem_filter.mp hjJ).1) h

/-! ## 3. Rankin unrolling (Lemma 7.1) -/

/-- **Lemma 7.1.** A recursive inequality on a tree of cells whose children are at least four times
larger, with branching sum `≤ 1/2` at exponent `σ`, a bounded terminal layer above `T`, and inputs
of size `A (M/T)^σ`, gives `Φ C ≤ 2 (A + B) (M C / T)^σ` for every cell. -/
theorem rankin_unroll {α : Type*} (M Φ a : α → ℝ) (ch : α → Finset α) (w : α → α → ℝ)
    (T A B σ : ℝ) (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hσ : 0 ≤ σ)
    (hMpos : ∀ C, 0 < M C) (hw : ∀ C C', 0 ≤ w C C')
    (hgrow : ∀ C, M C ≤ T → ∀ C' ∈ ch C, 4 * M C ≤ M C')
    (hterm : ∀ C, T < M C → Φ C ≤ B)
    (hrec : ∀ C, M C ≤ T → Φ C ≤ a C + ∑ C' ∈ ch C, w C C' * Φ C')
    (ha : ∀ C, M C ≤ T → a C ≤ A * (M C / T) ^ σ)
    (hbranch : ∀ C, M C ≤ T → ∑ C' ∈ ch C, w C C' * (M C' / M C) ^ σ ≤ 1 / 2) :
    ∀ C, Φ C ≤ 2 * (A + B) * (M C / T) ^ σ := by
  -- terminal cells satisfy the bound
  have hterm' : ∀ C, T < M C → Φ C ≤ 2 * (A + B) * (M C / T) ^ σ := by
    intro C hC
    have h1 : 1 ≤ (M C / T) ^ σ :=
      Real.one_le_rpow (by rw [le_div_iff₀ hT]; linarith) hσ
    calc Φ C ≤ B := hterm C hC
      _ ≤ 2 * (A + B) * 1 := by linarith
      _ ≤ 2 * (A + B) * (M C / T) ^ σ := by
          apply mul_le_mul_of_nonneg_left h1; linarith
  have key : ∀ n : ℕ, ∀ C, T < 4 ^ n * M C → Φ C ≤ 2 * (A + B) * (M C / T) ^ σ := by
    intro n
    induction n with
    | zero => intro C hC; simp at hC; exact hterm' C hC
    | succ n ih =>
      intro C hC
      by_cases hCT : T < M C
      · exact hterm' C hCT
      push Not at hCT
      have hMC := hMpos C
      -- every child satisfies the induction hypothesis
      have hchild : ∀ C' ∈ ch C, Φ C' ≤ 2 * (A + B) * (M C' / T) ^ σ := by
        intro C' hC'
        apply ih C'
        have h4 := hgrow C hCT C' hC'
        have hp : (0 : ℝ) ≤ 4 ^ n := by positivity
        calc T < 4 ^ (n + 1) * M C := hC
          _ = 4 ^ n * (4 * M C) := by ring
          _ ≤ 4 ^ n * M C' := mul_le_mul_of_nonneg_left h4 hp
      -- factor (M C'/T)^σ = (M C'/M C)^σ (M C/T)^σ
      have hsplit : ∀ C' ∈ ch C, (M C' / T) ^ σ = (M C' / M C) ^ σ * (M C / T) ^ σ := by
        intro C' _
        have hC'pos := hMpos C'
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      have hsum : ∑ C' ∈ ch C, w C C' * Φ C'
          ≤ (2 * (A + B) * (M C / T) ^ σ) * ∑ C' ∈ ch C, w C C' * (M C' / M C) ^ σ := by
        rw [mul_sum]
        apply sum_le_sum
        intro C' hC'
        calc w C C' * Φ C' ≤ w C C' * (2 * (A + B) * (M C' / T) ^ σ) :=
              mul_le_mul_of_nonneg_left (hchild C' hC') (hw C C')
          _ = 2 * (A + B) * (M C / T) ^ σ * (w C C' * (M C' / M C) ^ σ) := by
              rw [hsplit C' hC']; ring
      have hpow : 0 ≤ (M C / T) ^ σ := by positivity
      have hbr := hbranch C hCT
      have hfac : 0 ≤ 2 * (A + B) * (M C / T) ^ σ := by positivity
      calc Φ C ≤ a C + ∑ C' ∈ ch C, w C C' * Φ C' := hrec C hCT
        _ ≤ A * (M C / T) ^ σ + (2 * (A + B) * (M C / T) ^ σ) * (1 / 2) := by
            have := mul_le_mul_of_nonneg_left hbr hfac
            linarith [ha C hCT]
        _ ≤ 2 * (A + B) * (M C / T) ^ σ := by nlinarith
  intro C
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / M C) (by norm_num : (1 : ℝ) < 4)
  apply key n C
  have hMC := hMpos C
  rwa [div_lt_iff₀ hMC] at hn

/-! ## 3b. Fixed point with cross-edges (Lemma 7.2 of `theoremG-completion.md`) -/

/-- **Lemma 7.2.** On a finite set of cells, a recursive inequality with child edges of weighted
`B`-sum `≤ 1/2`, cross edges of weighted `B`-sum `≤ 1/4`, input `≤ λ_a B`, and `Φ ≤ B` on terminal
cells, gives `Φ ≤ max 1 (4 λ_a) · B` everywhere. -/
theorem fixed_point {α : Type*} [Fintype α] [Nonempty α] (Φ B : α → ℝ) (term : α → Prop)
    (ch cr : α → Finset α) (w w' : α → α → ℝ) (la : ℝ)
    (hB : ∀ C, 0 < B C) (hw : ∀ C C', 0 ≤ w C C') (hw' : ∀ C C', 0 ≤ w' C C')
    (hterm : ∀ C, term C → Φ C ≤ B C)
    (hrec : ∀ C, ¬ term C →
      Φ C ≤ la * B C + ∑ C' ∈ ch C, w C C' * Φ C' + ∑ C' ∈ cr C, w' C C' * Φ C')
    (hch : ∀ C, ¬ term C → ∑ C' ∈ ch C, w C C' * B C' ≤ 1 / 2 * B C)
    (hcr : ∀ C, ¬ term C → ∑ C' ∈ cr C, w' C C' * B C' ≤ 1 / 4 * B C) :
    ∀ C, Φ C ≤ max 1 (4 * la) * B C := by
  classical
  set Θ := Finset.univ.sup' Finset.univ_nonempty (fun C => Φ C / B C) with hΘdef
  have hΘ : ∀ C, Φ C ≤ Θ * B C := by
    intro C
    have h1 : Φ C / B C ≤ Θ := Finset.le_sup' (fun C => Φ C / B C) (Finset.mem_univ C)
    rwa [div_le_iff₀ (hB C)] at h1
  -- the key bound on Θ
  have hkey : Θ ≤ max 1 (4 * la) := by
    obtain ⟨C₀, -, hC₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun C => Φ C / B C)
    rw [← hΘdef] at hC₀
    have hB0 := hB C₀
    by_cases hneg : Θ < 0
    · exact le_trans hneg.le (le_trans zero_le_one (le_max_left _ _))
    push Not at hneg
    by_cases ht : term C₀
    · have : Θ ≤ 1 := by rw [hC₀, div_le_one hB0]; exact hterm C₀ ht
      exact le_trans this (le_max_left _ _)
    · have hs1 : ∑ C' ∈ ch C₀, w C₀ C' * Φ C' ≤ Θ * (1 / 2 * B C₀) := by
        calc ∑ C' ∈ ch C₀, w C₀ C' * Φ C' ≤ ∑ C' ∈ ch C₀, w C₀ C' * (Θ * B C') :=
              Finset.sum_le_sum fun C' _ => mul_le_mul_of_nonneg_left (hΘ C') (hw C₀ C')
          _ = Θ * ∑ C' ∈ ch C₀, w C₀ C' * B C' := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ Θ * (1 / 2 * B C₀) := mul_le_mul_of_nonneg_left (hch C₀ ht) hneg
      have hs2 : ∑ C' ∈ cr C₀, w' C₀ C' * Φ C' ≤ Θ * (1 / 4 * B C₀) := by
        calc ∑ C' ∈ cr C₀, w' C₀ C' * Φ C' ≤ ∑ C' ∈ cr C₀, w' C₀ C' * (Θ * B C') :=
              Finset.sum_le_sum fun C' _ => mul_le_mul_of_nonneg_left (hΘ C') (hw' C₀ C')
          _ = Θ * ∑ C' ∈ cr C₀, w' C₀ C' * B C' := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ Θ * (1 / 4 * B C₀) := mul_le_mul_of_nonneg_left (hcr C₀ ht) hneg
      have hΦ0 : Φ C₀ = Θ * B C₀ := by rw [hC₀]; field_simp
      have h := hrec C₀ ht
      have : Θ * B C₀ ≤ (la + 3 / 4 * Θ) * B C₀ := by nlinarith
      have : Θ ≤ la + 3 / 4 * Θ := le_of_mul_le_mul_right this hB0
      exact le_trans (by linarith) (le_max_right _ _)
  intro C
  have hB' := hB C
  calc Φ C ≤ Θ * B C := hΘ C
    _ ≤ max 1 (4 * la) * B C := mul_le_mul_of_nonneg_right hkey hB'.le

/-- The target `B C = α (M C / T)^σ + E` satisfies the child condition of `fixed_point` as soon as
children are no smaller and the Rankin branching sum is `≤ 1/2`. -/
theorem child_condition {α' : Type*} (M : α' → ℝ) (ch : Finset α') (w : α' → ℝ) (C : α')
    (T a E σ : ℝ) (hT : 0 < T) (ha : 0 ≤ a) (hE : 0 ≤ E) (hσ : 0 ≤ σ)
    (hM : 0 < M C) (hMc : ∀ C' ∈ ch, M C ≤ M C') (hw : ∀ C' ∈ ch, 0 ≤ w C')
    (hbr : ∑ C' ∈ ch, w C' * (M C' / M C) ^ σ ≤ 1 / 2) :
    ∑ C' ∈ ch, w C' * (a * (M C' / T) ^ σ + E) ≤ 1 / 2 * (a * (M C / T) ^ σ + E) := by
  have hge : ∀ C' ∈ ch, 1 ≤ (M C' / M C) ^ σ := fun C' hC' =>
    Real.one_le_rpow (by rw [le_div_iff₀ hM]; linarith [hMc C' hC']) hσ
  have hsplit : ∀ C' ∈ ch, (M C' / T) ^ σ = (M C' / M C) ^ σ * (M C / T) ^ σ := by
    intro C' hC'
    have hpos : 0 < M C' := lt_of_lt_of_le hM (hMc C' hC')
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hwsum : ∑ C' ∈ ch, w C' ≤ 1 / 2 := by
    refine le_trans (Finset.sum_le_sum fun C' hC' => ?_) hbr
    simpa using mul_le_mul_of_nonneg_left (hge C' hC') (hw C' hC')
  have hP : 0 ≤ a * (M C / T) ^ σ := by positivity
  calc ∑ C' ∈ ch, w C' * (a * (M C' / T) ^ σ + E)
      = a * (M C / T) ^ σ * ∑ C' ∈ ch, w C' * (M C' / M C) ^ σ + E * ∑ C' ∈ ch, w C' := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun C' hC' => by rw [hsplit C' hC']; ring
    _ ≤ a * (M C / T) ^ σ * (1 / 2) + E * (1 / 2) := by
        gcongr
    _ = 1 / 2 * (a * (M C / T) ^ σ + E) := by ring

/-! ## 4. Exponent constraints (final parameter set, `theoremG-completion.md` section 9) -/

noncomputable section

/-- `δ₅ = δ₄ ln 2` with `δ₄ = 0.0289`. -/
def δ₅ : ℝ := 0.0289 * Real.log 2
/-- `c′ = 0.3 δ₄`. -/
def cP : ℝ := 0.3 * 0.0289
/-- `c″ = c′ / 0.69` (class budget `n_q ≥ 0.69 q²`). -/
def cPP : ℝ := cP / 0.69
/-- `a = δ₅ + c″`: `|R_j| ≥ N^{1-a-o(1)}` before the stopping time. -/
def aExp : ℝ := δ₅ + cPP
/-- `log_N M_top = 1 - 3a - 5ε`, with `ε = 10⁻³`. -/
def mTop : ℝ := 1 - 3 * aExp - 5 / 1000
/-- Rankin gain `ρ`. -/
def ρ : ℝ := mTop / 2 - 2 * aExp
/-- Stopping thresholds `N^{-κ}`. -/
def κ : ℝ := 0.045
/-- `Q₁ = N^β`. -/
def β : ℝ := 0.1
/-- `Y = N^y`, the modulus range of the per-class stopping condition (S0′). -/
def yExp : ℝ := 0.035

lemma δ₅_bounds : 0.0200 < δ₅ ∧ δ₅ < 0.02004 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  unfold δ₅; constructor <;> nlinarith

lemma aExp_bounds : 0.0325 < aExp ∧ aExp < 0.0327 := by
  obtain ⟨h1, h2⟩ := δ₅_bounds
  unfold aExp cPP cP; constructor <;> norm_num <;> linarith

lemma params_n1 : 0 < yExp - 2 * cPP := by unfold yExp cPP cP; norm_num
lemma params_n2 : 0 < 0.19 - aExp := by obtain ⟨_, h2⟩ := aExp_bounds; linarith
lemma params_n3 : 0 < 1 - δ₅ - 2.5 * 0.38 := by obtain ⟨_, h2⟩ := δ₅_bounds; linarith
lemma params_n4 : 0 < mTop / 2 - 2 * aExp - 2 * yExp := by
  obtain ⟨_, h2⟩ := aExp_bounds; unfold mTop yExp; linarith
lemma params_n5 : 0 < β - aExp - 1.5 * yExp := by
  obtain ⟨_, h2⟩ := aExp_bounds; unfold β yExp; linarith
lemma params_s1 : 0 < β - aExp - κ := by
  obtain ⟨_, h2⟩ := aExp_bounds; unfold β κ; linarith
lemma params_c6 : 0 < ρ - κ := by
  obtain ⟨_, h2⟩ := aExp_bounds; unfold ρ mTop κ; linarith
lemma params_o1 : 0 < 2 * aExp - (2 * δ₅ + 2 * mTop + 2 * β + 3 / 1000 - 2) := by
  obtain ⟨h1, _⟩ := aExp_bounds; obtain ⟨_, h4⟩ := δ₅_bounds; unfold mTop β; linarith
lemma params_b1 : 0 < (1 - aExp) / 2 - β := by
  obtain ⟨_, h2⟩ := aExp_bounds; unfold β; linarith

/-- The constant in Theorem G: `c′ δ₄ / 2 ≥ 1.25 · 10⁻⁴`. -/
lemma params_constant : (1.25e-4 : ℝ) ≤ cP * 0.0289 / 2 := by unfold cP; norm_num

/-! ## 5. Exponent constraints for Theorem G∞ (`Ginf-rev3.md` section 7) -/

/-- `c′_∞ = 0.15 δ₄`. -/
def cPinf : ℝ := 0.15 * 0.0289
/-- `c″_∞ = c′_∞ (1/0.79 + (1/0.39)/2)`: kill mass of stage-`j` steps plus all old steps. -/
def cPPinf : ℝ := cPinf * (1 / 0.79 + 1 / 0.39 / 2)
/-- `a_∞ = δ₅ + c″_∞`. -/
def aInf : ℝ := δ₅ + cPPinf
/-- `log M_top = 1 - 3 a_∞ - 5ε`. -/
def mTopInf : ℝ := 1 - 3 * aInf - 5 / 1000
/-- Rankin exponent `σ = 0.46`. -/
def σInf : ℝ := 0.46

lemma aInf_bounds : 0.0310 < aInf ∧ aInf < 0.0312 := by
  obtain ⟨h1, h2⟩ := δ₅_bounds
  unfold aInf cPPinf cPinf; constructor <;> norm_num <;> linarith

lemma ginf_n1 : 0 < yExp - 2 * cPPinf := by unfold yExp cPPinf cPinf; norm_num
lemma ginf_n1' : 0 < 0.66 * yExp - cPPinf := by unfold yExp cPPinf cPinf; norm_num
lemma ginf_n2 : 0 < 0.19 - aInf := by obtain ⟨_, h⟩ := aInf_bounds; linarith
lemma ginf_n4σ : 0 < σInf * mTopInf - 2 * aInf - (1.5 + σInf) * yExp := by
  obtain ⟨_, h⟩ := aInf_bounds; unfold σInf mTopInf yExp; nlinarith
lemma ginf_n5 : 0 < β - aInf - 1.5 * yExp := by
  obtain ⟨_, h⟩ := aInf_bounds; unfold β yExp; linarith
lemma ginf_s1 : 0 < β - aInf - κ := by obtain ⟨_, h⟩ := aInf_bounds; unfold β κ; linarith
lemma ginf_c6σ : 0 < (σInf * mTopInf - 2 * aInf) - κ := by
  obtain ⟨_, h⟩ := aInf_bounds; unfold σInf mTopInf κ; nlinarith
lemma ginf_o1 : 0 < 2 * aInf - (2 * δ₅ + 2 * mTopInf + 2 * β + 3 / 1000 - 2) := by
  obtain ⟨h1, _⟩ := aInf_bounds; obtain ⟨_, h4⟩ := δ₅_bounds; unfold mTopInf β; linarith
lemma ginf_b1 : 0 < (1 - aInf) / 2 - β := by obtain ⟨_, h⟩ := aInf_bounds; unfold β; linarith
lemma ginf_σ : σInf < 1 / 2 := by unfold σInf; norm_num
/-- (Bi) repair, Ginf-rev3 §4.4: branching per old step is ≤ N_i^{-bi} with θ = N_i^{-1/5}. -/
lemma ginf_bi : 0 < (1 - σInf) * (1 - aInf - 2 / 1000) - aInf - 1 / 5 := by
  obtain ⟨h1, h2⟩ := aInf_bounds; unfold σInf; nlinarith
/-- Kill range w_i = L_i²(ln L_i)³ makes ∏_{q ≤ w_i}(1 + C q^{σ-1}) = N_i^{o(1)} iff 2σ < 1. -/
lemma ginf_wK : 0 < 1 - 2 * σInf := by unfold σInf; norm_num
lemma ginf_sw : 0 < 1 / 4 - σInf / 2 := by unfold σInf; norm_num
lemma ginf_dpw : 0 < aInf + 2 * (1 / 1000) - 2 / 100 := by
  obtain ⟨h1, h2⟩ := aInf_bounds; linarith

end

end Erdos1109
