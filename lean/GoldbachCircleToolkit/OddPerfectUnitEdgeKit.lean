/-
The d = 3 cyclotomic output and unit-edge chain termination.

Formalizes the `d = 3` case of Fathi v16 Proposition 5.15 — unit-edge monotonicity and
termination of unit-edge chains through exact exponent-2 components, plus a weak
(non-exclusive) cyclotomic output trichotomy.  Unit-edge chains through exact exponent-2
components of an odd perfect number are strictly increasing, hence must terminate inside a
finite prime-factor set.

For an odd prime `q`, put `Φ₃(q) = q²+q+1` and
`C₃(q) = Φ₃(q) / gcd(Φ₃(q), 3)`; a *unit edge* `q → r` is the case `C₃(q) = r` prime.
Every unit edge from an odd prime is strictly increasing (`C3_gt`), so no infinite chain of
unit edges through exact exponent-2 components can exist inside a finite prime-factor set
(`no_infinite_unit_edge_chain`).  The weak output trichotomy is `C3_trichotomy`.

Main results: `C3`, `unitEdge`, `C3_dvd_phi3`, `C3_gt`, `unitEdge_chain_strict`,
`sigma_sq_dvd_two_n`, `unitEdge_into_primeFactors`, `no_infinite_unit_edge_chain`,
`C3_trichotomy`.

Attribution: adapted (not an independent rewrite) from the workspace-local
goldbach-proofs module `Conjectures.OddPerfect.RedBUnitEdgeChain` (Apache-2.0, see the
repository LICENSE), which is an original Lean formalization of Fathi Proposition 5.15 (a weak,
non-exclusive trichotomy) from Fathi's Zenodo preprints
(records 21794507 / 21776157 / 21970592) and BVZ arXiv:1908.09420v3.  No
third-party source is copied wholesale; full attribution lives in
`docs/attribution.d/OddPerfectUnitEdgeKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.OddPerfectUnitEdgeKit

open scoped BigOperators

/-- `C₃(q) = Φ₃(q)/gcd(Φ₃(q),3)`; for an odd prime `q` this is `(q²+q+1)/3` when `q ≡ 1
(mod 3)` and `q²+q+1` otherwise. -/
def C3 (q : ℕ) : ℕ := (q ^ 2 + q + 1) / Nat.gcd (q ^ 2 + q + 1) 3

/-- A unit edge `q → r`: `r` is prime and equals `C₃(q)`. -/
def unitEdge (q r : ℕ) : Prop := r.Prime ∧ C3 q = r

/-- `C₃(q)` divides `Φ₃(q) = q²+q+1`. -/
lemma C3_dvd_phi3 (q : ℕ) : C3 q ∣ q ^ 2 + q + 1 := by
  dsimp [C3]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (q ^ 2 + q + 1) 3)

/-- **`C₃` grows**: for an odd prime `q`, `q < C₃(q)`. -/
lemma C3_gt {q : ℕ} (hq : q.Prime) (hodd : Odd q) : q < C3 q := by
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := hq.two_le
    have hqne2 : q ≠ 2 := by
      intro h; subst h; norm_num at hodd
    omega
  have hgdvd : Nat.gcd (q ^ 2 + q + 1) 3 ∣ 3 := Nat.gcd_dvd_right (q ^ 2 + q + 1) 3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hgdvd with hg1 | hg3
  · -- gcd = 1, so C3 q = q^2+q+1 > q
    dsimp [C3]
    rw [hg1, Nat.div_one]
    nlinarith [sq_nonneg q]
  · -- gcd = 3, so C3 q = (q^2+q+1)/3 > q (needs q >= 3)
    dsimp [C3]
    rw [hg3]
    have hq_sq : 3 * q ≤ q ^ 2 := by
      simpa [pow_two] using (Nat.mul_le_mul_right q hq3)
    have h3qle : 3 * (q + 1) ≤ q ^ 2 + q + 1 := by
      calc 3 * (q + 1) = 3 * q + 3 := by ring
        _ ≤ q ^ 2 + 3 := Nat.add_le_add_right hq_sq 3
        _ ≤ q ^ 2 + q + 1 := by omega
    have hqle : q + 1 ≤ (q ^ 2 + q + 1) / 3 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).2 (by simpa [Nat.mul_comm] using h3qle)
    omega

/-- **A unit edge from an odd prime is strictly increasing**: `unitEdge p r ⟹ p < r`. -/
lemma unitEdge_chain_strict {p r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hue : unitEdge p r) : p < r := by
  rcases hue with ⟨_hr, hCr⟩
  simpa [hCr] using C3_gt hp hodd

/-! ## Unit-edge chains terminate inside a finite prime-factor set -/

/-- `σ(p²) = p²+p+1` divides `2n` when `p` is a prime factor of the perfect `n` with
`v_p(n) = 2`. -/
lemma sigma_sq_dvd_two_n {n p : ℕ} (hperf : n.Perfect) (hp_mem : p ∈ n.primeFactors)
    (hfp : n.factorization p = 2) : (p ^ 2 + p + 1) ∣ 2 * n := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp2_dvd : p ^ 2 ∣ n := by rw [← hfp]; exact Nat.ordProj_dvd n p
  have hcop : Nat.Coprime (p ^ 2) (n / p ^ 2) := by
    have hcop_p : Nat.Coprime p (n / p ^ 2) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hp3 : p ^ 3 ∣ n := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [show n = p ^ 2 * (n / p ^ 2) by exact (Nat.mul_div_cancel' hp2_dvd).symm, hk]
        ring
      have hle := (hp.pow_dvd_iff_le_factorization hn_ne).1 hp3
      rw [hfp] at hle
      omega
    exact hcop_p.pow_left 2
  have hsig : ∑ d ∈ n.divisors, d =
      (∑ d ∈ (p ^ 2).divisors, d) * (∑ d ∈ (n / p ^ 2).divisors, d) := by
    conv_lhs => rw [show n = p ^ 2 * (n / p ^ 2) by exact (Nat.mul_div_cancel' hp2_dvd).symm]
    exact Nat.Coprime.sum_divisors_mul hcop
  have hsig_n : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
  have hsig_p2 : ∑ d ∈ (p ^ 2).divisors, d = p ^ 2 + p + 1 := by
    rw [Nat.divisors_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  have hsig' : (p ^ 2 + p + 1) * (∑ d ∈ (n / p ^ 2).divisors, d) = 2 * n := by
    rw [← hsig_n, hsig, hsig_p2]
  exact ⟨∑ d ∈ (n / p ^ 2).divisors, d, hsig'.symm⟩

/-- A unit edge from an exponent-2 prime factor `p` of a perfect `n` lands in
`n.primeFactors`. -/
lemma unitEdge_into_primeFactors {n p r : ℕ} (hperf : n.Perfect) (hn_odd : Odd n)
    (hp_mem : p ∈ n.primeFactors) (hfp : n.factorization p = 2)
    (hue : unitEdge p r) : r ∈ n.primeFactors := by
  rcases hue with ⟨hr_prime, hCr⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
  have hrdvd_phi : r ∣ p ^ 2 + p + 1 := by
    rw [← hCr]
    exact C3_dvd_phi3 p
  have hphi_dvd : p ^ 2 + p + 1 ∣ 2 * n := sigma_sq_dvd_two_n hperf hp_mem hfp
  have hrdvd_2n : r ∣ 2 * n := dvd_trans hrdvd_phi hphi_dvd
  -- r is odd (it divides the odd number p^2+p+1), so r | n
  have hr_odd : Odd r := by
    have hp2_odd : Odd (p ^ 2) := Odd.pow hp_odd
    have hphi_odd : Odd (p ^ 2 + p + 1) := (hp2_odd.add_odd hp_odd).add_one
    exact hphi_odd.of_dvd_nat hrdvd_phi
  have hcop2 : Nat.Coprime r 2 := by
    rw [hr_prime.coprime_iff_not_dvd]
    intro hd
    have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr_prime (by decide : Nat.Prime 2)).1 hd
    rw [hr2] at hr_odd
    norm_num at hr_odd
  have hrdvd_n : r ∣ n := hcop2.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hrdvd_2n)
  have hn_ne : n ≠ 0 := hperf.2.ne'
  exact (Nat.mem_primeFactors_of_ne_zero (n := n) hn_ne).mpr ⟨hr_prime, hrdvd_n⟩

/-- **No infinite unit-edge chain**: any `f : ℕ → ℕ` whose consecutive terms are unit edges
through exact exponent-2 prime factors of a perfect `n` is impossible, because it is strictly
increasing yet all its values lie in the finite set `n.primeFactors`. -/
theorem no_infinite_unit_edge_chain {n : ℕ} (_hperf : n.Perfect) (hn_odd : Odd n)
    (f : ℕ → ℕ)
    (hchain : ∀ k, f k ∈ n.primeFactors ∧ n.factorization (f k) = 2 ∧
      unitEdge (f k) (f (k + 1))) : False := by
  have hstrict : ∀ k, f k < f (k + 1) := by
    intro k
    rcases hchain k with ⟨hmem, _hf, hue⟩
    have hprime : (f k).Prime := Nat.prime_of_mem_primeFactors hmem
    have hodd : Odd (f k) := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    exact unitEdge_chain_strict hprime hodd hue
  have hf_ge : ∀ k, f 0 + k ≤ f k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep := hstrict k
        omega
  let M := n.primeFactors.sup id
  have hM : ∀ p ∈ n.primeFactors, p ≤ M := by
    intro p hp
    exact Finset.le_sup (f := id) hp
  have hf_le_M : ∀ k, f k ≤ M := fun k => hM (f k) (hchain k).1
  have hcontra : f 0 + (M + 1) ≤ M := by
    calc f 0 + (M + 1) ≤ f (M + 1) := hf_ge (M + 1)
      _ ≤ M := hf_le_M (M + 1)
  omega

/-! ## The d = 3 cyclotomic output trichotomy

Fathi Prop 5.15, d = 3 case: since `C3(q) > 1`, `C3(q)` is prime, or divisible by a prime
square, or has two distinct prime divisors (a weak trichotomy; these cases are not claimed
to be mutually exclusive). -/

/-- A weak d = 3 output trichotomy (the three cases need not be mutually exclusive):
`C3(q)` is prime, or divisible by a prime square, or has two distinct prime divisors. -/
lemma C3_trichotomy (q : ℕ) (hq : q.Prime) (hodd : Odd q) :
    (∃ r : ℕ, r.Prime ∧ C3 q = r) ∨
    (∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ C3 q) ∨
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ C3 q ∧ s ∣ C3 q) := by
  have hgt : 1 < C3 q := by
    have hC3 := C3_gt hq hodd
    have hq3 : 3 ≤ q := by
      have h2 : 2 ≤ q := hq.two_le
      have hqne2 : q ≠ 2 := by intro h; subst h; norm_num at hodd
      omega
    omega
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : C3 q ≠ 1)
  by_cases hprime : C3 q = r
  · exact Or.inl ⟨r, hr, hprime⟩
  · right
    have hmul : r * (C3 q / r) = C3 q := Nat.mul_div_cancel' hrdvd
    have hquot_ne1 : C3 q / r ≠ 1 := by
      intro h
      have hC3r : C3 q = r := by rw [← hmul, h, Nat.mul_one]
      exact hprime hC3r
    obtain ⟨s, hs, hsdvd⟩ := Nat.exists_prime_and_dvd hquot_ne1
    have hsdvd_m : s ∣ C3 q := by
      exact dvd_trans hsdvd ⟨r, by simpa [Nat.mul_comm] using hmul.symm⟩
    by_cases hsr : s = r
    · left
      refine ⟨r, hr, ?_⟩
      have hrdvd_quot : r ∣ C3 q / r := by simpa [hsr] using hsdvd
      refine ⟨C3 q / r / r, ?_⟩
      rw [pow_two]
      calc C3 q = r * (C3 q / r) := hmul.symm
        _ = r * (r * (C3 q / r / r)) := by rw [Nat.mul_div_cancel' hrdvd_quot]
        _ = r * r * (C3 q / r / r) := by ring
    · right
      exact ⟨r, s, hr, hs, Ne.symm hsr, hrdvd, hsdvd_m⟩

end GoldbachCircleToolkit.OddPerfectUnitEdgeKit
