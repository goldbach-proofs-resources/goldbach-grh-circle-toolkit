/-
Odd perfect numbers: sigma-cut identity and the directed sigma graph (Fathi v16
Definition 3.3, Theorem 3.4 (4)–(5) complete, Corollary 3.5 with every vertex and every
edge on a directed cycle), in the Euler-form setting.  The module covers the cut identity,
strict orientation, strong connectivity, and that every vertex lies on a directed cycle.

For an odd perfect number `n` with special prime `p` we set, for every prime component
`q ^ (n.factorization q)` of `n`:

* `epsilon p q = if q = p then 1 else 0`
* `s n p q = sigma1 (q ^ n.factorization q) / 2 ^ epsilon p q`
* `w n p q r = (s n p q).factorization r`

Here `sigma1 m` is the divisor sum. The two basic identities are

* `prod_s_eq_n : ∏ q ∈ n.primeFactors, s n p q = n`
* `column_balance : ∑ q ∈ n.primeFactors, w n p q r = n.factorization r`

and the exact sigma-cut identity (Fathi (4), in multiplicative form) is

* `cut_identity : E n p U * (∏ q ∈ U, q ^ n.factorization q) =
    D n p U * (∏ q ∈ U, s n p q)`

together with the strict orientation `strict_orientation : E n p U > D n p U`
whenever `U` is nonempty and does not contain the special prime `p`, together with the
lower bound `strict_orientation_ge_three` and its complement form
`strict_orientation_of_mem_p`.  The directed sigma graph (`edge`) is then shown to
satisfy `out_edge` / `in_edge`, `every_vertex_reaches_p` / `p_reaches_every_vertex` /
`strongly_connected`, `every_vertex_on_cycle` (Corollary 3.5), and `every_edge_on_cycle`.
Every normalized component sum `s_q` is odd (`s_odd`), using the mod-4 Euler-form data.

Attribution: adapted (not an independent rewrite) from the workspace-local
goldbach-proofs modules `Conjectures.OddPerfect.RedBWeightedCutIdentity`,
`Conjectures.OddPerfect.RedBOddPerfectStructure` and
`Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0, see the repository LICENSE),
which are original Lean formalizations of the mathematics in Fathi's Zenodo preprints
(records 21794507 / 21776157 / 21970592) and BVZ arXiv:1908.09420v3.  The parity lemma
`sum_divisors_prime_pow_odd_iff_even` and the geometric-sum lemma
`sigma_prime_pow_eq_geom_sum` are inlined from those two source modules.  No third-party
source is copied wholesale; full attribution lives in
`docs/attribution.d/OddPerfectSigmaGraphKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.OddPerfectSigmaGraphKit

open scoped BigOperators

/-- The divisor-sum function, `sigma1 m = ∑ d ∈ m.divisors, d`. -/
def sigma1 (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- `σ(p^e)` is the geometric sum `1 + p + ⋯ + p^e` (inlined from
`Conjectures.OddPerfect.RedBPhi3Primitive`). -/
lemma sigma_prime_pow_eq_geom_sum {p e : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, d = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [Nat.divisors_prime_pow hp]
  simp

/-- The geometric sum `1 + p + ⋯ + p^e` is odd iff `e` is even, for an odd `p`
(inlined from `Conjectures.OddPerfect.RedBOddPerfectStructure`). -/
lemma geom_sum_odd_iff_even {p e : ℕ} (hp : Odd p) :
    Odd (∑ k ∈ Finset.range (e + 1), p ^ k) ↔ Even e := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  have hfilter : (Finset.range (e + 1)).filter (fun k => Odd (p ^ k)) = Finset.range (e + 1) := by
    refine Finset.filter_true_of_mem ?_
    intro k hk
    exact Odd.pow hp
  rw [hfilter, Finset.card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

/-- `σ(p^e)` is odd iff `e` is even, for an odd prime `p` (inlined from
`Conjectures.OddPerfect.RedBOddPerfectStructure`). -/
lemma sum_divisors_prime_pow_odd_iff_even {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Odd (∑ d ∈ (p ^ e).divisors, d) ↔ Even e := by
  rw [Nat.divisors_prime_pow hp]
  simp
  exact geom_sum_odd_iff_even hodd

/-- The special-component indicator: `epsilon p q = 1` if `q = p`, else `0`. -/
def epsilon (p q : ℕ) : ℕ := if q = p then 1 else 0

/-- The normalized component sum `s_q = sigma1(q^e) / 2^{epsilon p q}`,
where `e = n.factorization q`. -/
def s (n p q : ℕ) : ℕ := (sigma1 (q ^ n.factorization q)) / 2 ^ epsilon p q

/-- The weight `w(q, r) = v_r(s_q)`. -/
def w (n p q r : ℕ) : ℕ := (s n p q).factorization r

/-- The outgoing odd cut product `E(U) = ∏_{r ∉ U} r^{∑_{q ∈ U} w(q,r)}`. -/
def E (n p : ℕ) (U : Finset ℕ) : ℕ :=
  ∏ r ∈ n.primeFactors \ U, r ^ (∑ q ∈ U, w n p q r)

/-- The incoming odd cut product `D(U) = ∏_{r ∈ U} r^{∑_{q ∉ U} w(q,r)}`. -/
def D (n p : ℕ) (U : Finset ℕ) : ℕ :=
  ∏ r ∈ U, r ^ (∑ q ∈ n.primeFactors \ U, w n p q r)

/-- The Euler form of an odd perfect number: `n = p^α * m^2` with `p` prime,
`p ∤ m`, `α` odd, `n` odd and perfect.  The congruences `p % 4 = 1` and
`α % 4 = 1` are Euler's classical conclusion for the special prime; they are
included as explicit fields rather than derived here, so that this module stays
independent of a formalization of Euler's odd-perfect-number theorem. -/
structure EulerForm where
  n : ℕ
  p : ℕ
  α : ℕ
  m : ℕ
  hn_odd : Odd n
  hn_perf : n.Perfect
  hp : p.Prime
  hα_odd : Odd α
  hp_mod4 : p % 4 = 1
  hα_mod4 : α % 4 = 1
  hform : n = p ^ α * m ^ 2
  hp_cop : ¬ p ∣ m

namespace EulerForm

variable (S : EulerForm)

/-- The special prime divides `n`. -/
lemma p_dvd_n : S.p ∣ S.n := by
  rw [S.hform]
  have hαne : S.α ≠ 0 := by
    rcases S.hα_odd with ⟨k, hk⟩
    omega
  exact dvd_mul_of_dvd_left (dvd_pow_self S.p hαne) (S.m ^ 2)

/-- The exponent of the special prime in `n` is `α`. -/
lemma factorization_special : S.n.factorization S.p = S.α := by
  have hn_ne : S.n ≠ 0 := Nat.ne_of_gt S.hn_perf.2
  have hm_ne : S.m ≠ 0 := by
    intro h0
    have : S.n = 0 := by
      rw [S.hform, h0]
      simp
    exact hn_ne this
  have hpα_ne : S.p ^ S.α ≠ 0 := pow_ne_zero S.α S.hp.ne_zero
  have hm2_ne : S.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  rw [S.hform, Nat.factorization_mul hpα_ne hm2_ne, Finsupp.add_apply]
  have h1 : (S.p ^ S.α).factorization S.p = S.α := by
    rw [S.hp.factorization_pow]
    simp
  have h2 : (S.m ^ 2).factorization S.p = 0 := by
    have hm_fac : S.m.factorization S.p = 0 := Nat.factorization_eq_zero_of_not_dvd S.hp_cop
    rw [Nat.factorization_pow, Finsupp.nsmul_apply, hm_fac]
    simp
  rw [h1, h2]
  simp

/-- Every non-special prime component of `n` has even exponent. -/
lemma even_factorization_of_ne {q : ℕ} (hqp : q ≠ S.p) :
    Even (S.n.factorization q) := by
  have hn_ne : S.n ≠ 0 := Nat.ne_of_gt S.hn_perf.2
  have hm_ne : S.m ≠ 0 := by
    intro h0
    have : S.n = 0 := by
      rw [S.hform, h0]
      simp
    exact hn_ne this
  have hpα_ne : S.p ^ S.α ≠ 0 := pow_ne_zero S.α S.hp.ne_zero
  have hm2_ne : S.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  rw [S.hform, Nat.factorization_mul hpα_ne hm2_ne, Finsupp.add_apply]
  have h1 : (S.p ^ S.α).factorization q = 0 := by
    rw [S.hp.factorization_pow]
    simp [hqp]
  have h2 : (S.m ^ 2).factorization q = 2 * S.m.factorization q := by
    rw [Nat.factorization_pow, Finsupp.nsmul_apply, Nat.nsmul_eq_mul]
  rw [h1, h2]
  simpa using even_two_mul (S.m.factorization q)

/-- `sigma1 (p ^ α)` is even for the special component. -/
lemma even_sigma1_special : Even (sigma1 (S.p ^ S.n.factorization S.p)) := by
  have hp_odd : Odd S.p := S.hn_odd.of_dvd_nat S.p_dvd_n
  have hα : S.n.factorization S.p = S.α := S.factorization_special
  have hsum_iff : Odd (sigma1 (S.p ^ S.n.factorization S.p)) ↔
      Even (S.n.factorization S.p) :=
    sum_divisors_prime_pow_odd_iff_even S.hp hp_odd
  have hnot_even_α : ¬ Even (S.n.factorization S.p) := by
    rw [hα]
    exact Nat.not_even_iff_odd.mpr S.hα_odd
  have hnot_odd : ¬ Odd (sigma1 (S.p ^ S.n.factorization S.p)) := by
    intro ho
    exact hnot_even_α (hsum_iff.mp ho)
  exact Nat.not_odd_iff_even.mp hnot_odd

/-- The divisor sum of `n` is the product of the divisor sums of its prime powers. -/
lemma sigma1_eq_prod :
    sigma1 S.n = ∏ q ∈ S.n.primeFactors, sigma1 (q ^ S.n.factorization q) := by
  have hn_ne : S.n ≠ 0 := Nat.ne_of_gt S.hn_perf.2
  dsimp [sigma1]
  rw [Nat.sum_divisors hn_ne]
  apply Finset.prod_congr rfl
  intro q hq
  exact (sigma_prime_pow_eq_geom_sum (Nat.prime_of_mem_primeFactors hq)).symm

/-- Every normalized component sum divides `n`. -/
lemma s_dvd_n {q : ℕ} (hq : q ∈ S.n.primeFactors) : s S.n S.p q ∣ S.n := by
  have hσ_dvd : sigma1 (q ^ S.n.factorization q) ∣ sigma1 S.n := by
    rw [S.sigma1_eq_prod]
    exact Finset.dvd_prod_of_mem (fun r => sigma1 (r ^ S.n.factorization r)) hq
  have hσ_eq : sigma1 S.n = 2 * S.n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul S.hn_perf.2).1 S.hn_perf
  have hσ_dvd_2n : sigma1 (q ^ S.n.factorization q) ∣ 2 * S.n := by
    rwa [hσ_eq] at hσ_dvd
  by_cases hqp : q = S.p
  · subst hqp
    have h2dvd : 2 ∣ sigma1 (S.p ^ S.n.factorization S.p) :=
      even_iff_two_dvd.mp S.even_sigma1_special
    have hs2 : 2 * s S.n S.p S.p = sigma1 (S.p ^ S.n.factorization S.p) := by
      dsimp [s]
      rw [epsilon, if_pos rfl]
      exact Nat.mul_div_cancel' h2dvd
    have h2sp : 2 * s S.n S.p S.p ∣ 2 * S.n := by
      simpa [hs2] using hσ_dvd_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2sp
  · have hqne : q ≠ S.p := hqp
    have hs_eq : s S.n S.p q = sigma1 (q ^ S.n.factorization q) := by
      dsimp [s]
      rw [epsilon, if_neg hqne]
      simp [Nat.div_one]
    have hs_dvd_2n : s S.n S.p q ∣ 2 * S.n := by
      simpa [hs_eq] using hσ_dvd_2n
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := S.hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have he_even : Even (S.n.factorization q) := S.even_factorization_of_ne hqne
    have hs_odd : Odd (s S.n S.p q) := by
      rw [hs_eq]
      exact (sum_divisors_prime_pow_odd_iff_even hq_prime hq_odd).2 he_even
    have hcop2 : Nat.Coprime 2 (s S.n S.p q) :=
      (by decide : (2 : ℕ).Prime).coprime_iff_not_dvd.mpr (by
        intro h2
        exact Nat.not_even_iff_odd.mpr hs_odd (even_iff_two_dvd.mpr h2))
    exact hcop2.symm.dvd_of_dvd_mul_left hs_dvd_2n

/-- Every normalized component sum is nonzero. -/
lemma s_ne_zero {q : ℕ} (hq : q ∈ S.n.primeFactors) : s S.n S.p q ≠ 0 := by
  intro h0
  have : 0 ∣ S.n := by
    simpa [h0] using S.s_dvd_n hq
  have : S.n = 0 := Nat.zero_dvd.mp this
  exact Nat.ne_of_gt S.hn_perf.2 this

/-- For every `q`, the divisor sum of the prime power is exactly `2^epsilon * s_q`. -/
lemma sigma1_pow_eq_two_mul_s (q : ℕ) :
    sigma1 (q ^ S.n.factorization q) = 2 ^ epsilon S.p q * s S.n S.p q := by
  dsimp [s]
  by_cases hqp : q = S.p
  · subst hqp
    have hdvd : 2 ∣ sigma1 (S.p ^ S.n.factorization S.p) :=
      even_iff_two_dvd.mp S.even_sigma1_special
    simp [epsilon, Nat.mul_div_cancel' hdvd]
  · simp [epsilon, hqp, Nat.div_one]

/-- Basic identity 1: the product of the normalized component sums is `n`. -/
lemma prod_s_eq_n : (∏ q ∈ S.n.primeFactors, s S.n S.p q) = S.n := by
  have hn_pos : 0 < S.n := S.hn_perf.2
  have hn_ne : S.n ≠ 0 := Nat.ne_of_gt hn_pos
  have hp_mem : S.p ∈ S.n.primeFactors :=
    S.hp.mem_primeFactors S.p_dvd_n hn_ne
  have h2 : (∏ q ∈ S.n.primeFactors, 2 ^ epsilon S.p q) = 2 := by
    rw [Finset.prod_eq_single_of_mem S.p hp_mem]
    · simp [epsilon]
    · intro q hq hqp
      simp [epsilon, hqp]
  have hσ_prod : sigma1 S.n = ∏ q ∈ S.n.primeFactors, sigma1 (q ^ S.n.factorization q) :=
    S.sigma1_eq_prod
  have hσ_2n : sigma1 S.n = 2 * S.n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 S.hn_perf
  have hprod : (∏ q ∈ S.n.primeFactors, sigma1 (q ^ S.n.factorization q)) =
      2 * (∏ q ∈ S.n.primeFactors, s S.n S.p q) := by
    calc
      (∏ q ∈ S.n.primeFactors, sigma1 (q ^ S.n.factorization q))
          = ∏ q ∈ S.n.primeFactors, (2 ^ epsilon S.p q) * (s S.n S.p q) := by
              apply Finset.prod_congr rfl
              intro q hq
              exact S.sigma1_pow_eq_two_mul_s q
      _ = (∏ q ∈ S.n.primeFactors, 2 ^ epsilon S.p q) * (∏ q ∈ S.n.primeFactors, s S.n S.p q) := by
              rw [Finset.prod_mul_distrib]
      _ = 2 * (∏ q ∈ S.n.primeFactors, s S.n S.p q) := by rw [h2]
  have h2n : 2 * S.n = 2 * (∏ q ∈ S.n.primeFactors, s S.n S.p q) := by
    calc
      2 * S.n = sigma1 S.n := hσ_2n.symm
      _ = ∏ q ∈ S.n.primeFactors, sigma1 (q ^ S.n.factorization q) := hσ_prod
      _ = 2 * (∏ q ∈ S.n.primeFactors, s S.n S.p q) := hprod
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2n.symm

/-- Basic identity 2 (column balance): the sum of the `w` column equals the exponent. -/
lemma column_balance (r : ℕ) :
    (∑ q ∈ S.n.primeFactors, w S.n S.p q r) = S.n.factorization r := by
  have hfac : (∏ q ∈ S.n.primeFactors, s S.n S.p q).factorization r =
      ∑ q ∈ S.n.primeFactors, (s S.n S.p q).factorization r :=
    Nat.factorization_prod_apply (S := S.n.primeFactors) (g := fun q => s S.n S.p q)
      (fun q hq => S.s_ne_zero hq)
  calc
    (∑ q ∈ S.n.primeFactors, w S.n S.p q r)
        = ∑ q ∈ S.n.primeFactors, (s S.n S.p q).factorization r := by
            apply Finset.sum_congr rfl
            intro q hq
            rfl
    _ = (∏ q ∈ S.n.primeFactors, s S.n S.p q).factorization r := hfac.symm
    _ = S.n.factorization r := by rw [S.prod_s_eq_n]

end EulerForm

/-- A factorization vanishes outside a number's prime factors. -/
lemma factorization_eq_zero_of_not_mem_primeFactors {n m t : ℕ} (hn : n ≠ 0)
    (hm : m ∣ n) (ht : t ∉ n.primeFactors) : m.factorization t = 0 := by
  by_cases ht_prime : t.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro htd
    have htn : t ∣ n := dvd_trans htd hm
    have : t ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨ht_prime, htn⟩
    exact ht this
  · exact Nat.factorization_eq_zero_of_not_prime m ht_prime

/-- The factorization of a product of prime powers `∏_{x ∈ s} x^(f x)` at `t`
is `f t` if `t ∈ s` and `0` otherwise. -/
lemma factorization_prod_pow_primes (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x.Prime) (t : ℕ) :
    (∏ x ∈ s, x ^ f x).factorization t = if t ∈ s then f t else 0 := by
  classical
  by_cases ht : t ∈ s
  · rw [if_pos ht]
    rw [Nat.factorization_prod_apply]
    · rw [Finset.sum_eq_single t]
      · rw [Nat.factorization_pow, Finsupp.nsmul_apply, Nat.nsmul_eq_mul,
          (hs t ht).factorization_self]
        simp
      · intro x hx hxt
        rw [Nat.factorization_pow, Finsupp.nsmul_apply, Nat.nsmul_eq_mul]
        have hx_fac : x.factorization t = 0 := by
          rw [(hs x hx).factorization]
          simp [hxt.symm]
        rw [hx_fac]
        simp
      · intro ht_notmem
        exact (ht_notmem ht).elim
    · intro x hx
      exact pow_ne_zero (f x) (hs x hx).ne_zero
  · rw [if_neg ht]
    rw [Nat.factorization_prod_apply]
    · rw [Finset.sum_eq_zero]
      intro x hx
      rw [Nat.factorization_pow, Finsupp.nsmul_apply, Nat.nsmul_eq_mul]
      have hx_fac : x.factorization t = 0 := by
        rw [(hs x hx).factorization]
        simp [show t ≠ x from by intro h; exact ht (h ▸ hx)]
      rw [hx_fac]
      simp
    · intro x hx
      exact pow_ne_zero (f x) (hs x hx).ne_zero

/-- The key factorization identity used to compare the two sides of the cut identity. -/
lemma cut_factors_eq (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors) (t : ℕ) :
    (if t ∈ S.n.primeFactors \ U then ∑ q ∈ U, w S.n S.p q t else 0) +
      (if t ∈ U then S.n.factorization t else 0) =
    (if t ∈ U then ∑ q ∈ S.n.primeFactors \ U, w S.n S.p q t else 0) +
      (∑ q ∈ U, w S.n S.p q t) := by
  by_cases htU : t ∈ U
  · have ht_sdiff : t ∉ S.n.primeFactors \ U := by
      intro h
      exact (Finset.mem_sdiff.mp h).2 htU
    simp [htU, ht_sdiff]
    have hcol : (∑ q ∈ S.n.primeFactors, w S.n S.p q t) = S.n.factorization t :=
      S.column_balance t
    have hsplit : (∑ q ∈ S.n.primeFactors, w S.n S.p q t) =
        (∑ q ∈ S.n.primeFactors \ U, w S.n S.p q t) + (∑ q ∈ U, w S.n S.p q t) := by
      exact (Finset.sum_sdiff hU).symm
    rw [← hcol]
    exact hsplit
  · by_cases htPF : t ∈ S.n.primeFactors
    · have ht_sdiff : t ∈ S.n.primeFactors \ U := Finset.mem_sdiff.mpr ⟨htPF, htU⟩
      simp [htU, ht_sdiff]
    · have ht_sdiff : t ∉ S.n.primeFactors \ U := by
        intro h
        exact htPF (Finset.mem_sdiff.mp h).1
      simp [htU, ht_sdiff]
      rw [Finset.sum_eq_zero]
      intro q hq
      exact factorization_eq_zero_of_not_mem_primeFactors (Nat.ne_of_gt S.hn_perf.2)
        (S.s_dvd_n (hU hq)) htPF

/-- Fathi Theorem 3.4, equation (4), in multiplicative form:
`E(U) * ∏_{q ∈ U} q^{e_q} = D(U) * ∏_{q ∈ U} s_q`. -/
lemma cut_identity (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors) :
    E S.n S.p U * (∏ q ∈ U, q ^ S.n.factorization q) =
      D S.n S.p U * (∏ q ∈ U, s S.n S.p q) := by
  dsimp [E, D]
  have hE_ne : (∏ r ∈ S.n.primeFactors \ U, r ^ (∑ q ∈ U, w S.n S.p q r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).ne_zero)
  have hP_ne : (∏ q ∈ U, q ^ S.n.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hU hq)).ne_zero)
  have hD_ne : (∏ r ∈ U, r ^ (∑ q ∈ S.n.primeFactors \ U, w S.n S.p q r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hU hr)).ne_zero)
  have hQ_ne : (∏ q ∈ U, s S.n S.p q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => S.s_ne_zero (hU hq))
  apply Nat.eq_of_factorization_eq (mul_ne_zero hE_ne hP_ne) (mul_ne_zero hD_ne hQ_ne)
  intro t
  rw [Nat.factorization_mul hE_ne hP_ne, Finsupp.add_apply,
      Nat.factorization_mul hD_ne hQ_ne, Finsupp.add_apply]
  have hEfac : (∏ r ∈ S.n.primeFactors \ U, r ^ (∑ q ∈ U, w S.n S.p q r)).factorization t =
      if t ∈ S.n.primeFactors \ U then ∑ q ∈ U, w S.n S.p q t else 0 :=
    factorization_prod_pow_primes (S.n.primeFactors \ U) (fun r => ∑ q ∈ U, w S.n S.p q r)
      (fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1) t
  have hDfac : (∏ r ∈ U, r ^ (∑ q ∈ S.n.primeFactors \ U, w S.n S.p q r)).factorization t =
      if t ∈ U then ∑ q ∈ S.n.primeFactors \ U, w S.n S.p q t else 0 :=
    factorization_prod_pow_primes U (fun r => ∑ q ∈ S.n.primeFactors \ U, w S.n S.p q r)
      (fun r hr => Nat.prime_of_mem_primeFactors (hU hr)) t
  have hPfac : (∏ q ∈ U, q ^ S.n.factorization q).factorization t =
      if t ∈ U then S.n.factorization t else 0 :=
    factorization_prod_pow_primes U (fun q => S.n.factorization q)
      (fun q hq => Nat.prime_of_mem_primeFactors (hU hq)) t
  have hQfac : (∏ q ∈ U, s S.n S.p q).factorization t = ∑ q ∈ U, w S.n S.p q t :=
    Nat.factorization_prod_apply (S := U) (g := fun q => s S.n S.p q)
      (fun q hq => S.s_ne_zero (hU hq))
  rw [hEfac, hDfac, hPfac, hQfac]
  exact cut_factors_eq S hU t

/-- For a nonempty set of naturals with pointwise strict inequality, the products are strict. -/
lemma prod_lt_prod_of_nonempty {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hne : s.Nonempty) (hfg : ∀ i ∈ s, f i < g i) (hpos : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, f i) < (∏ i ∈ s, g i) := by
  classical
  rcases hne with ⟨a, ha⟩
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem ha (fun i => f i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem ha (fun i => g i)]
  have hRpos : 0 < ∏ i ∈ s \ {a}, f i :=
    Finset.prod_pos (fun i hi => hpos i (Finset.mem_sdiff.mp hi).1)
  have hRle : (∏ i ∈ s \ {a}, f i) ≤ (∏ i ∈ s \ {a}, g i) :=
    Finset.prod_le_prod (fun i hi => le_of_lt (hfg i (Finset.mem_sdiff.mp hi).1))
  have h1 : f a * (∏ i ∈ s \ {a}, f i) < g a * (∏ i ∈ s \ {a}, f i) :=
    Nat.mul_lt_mul_of_pos_right (hfg a ha) hRpos
  have h2 : g a * (∏ i ∈ s \ {a}, f i) ≤ g a * (∏ i ∈ s \ {a}, g i) :=
    Nat.mul_le_mul_left (g a) hRle
  exact lt_of_lt_of_le h1 h2

/-- `sigma1(q^e) > q^e` for a prime `q` and positive exponent `e`. -/
lemma sigma1_prime_pow_gt {q e : ℕ} (hq : q.Prime) (he : 0 < e) :
    q ^ e < sigma1 (q ^ e) := by
  have hgeom : sigma1 (q ^ e) = ∑ i ∈ Finset.range (e + 1), q ^ i :=
    sigma_prime_pow_eq_geom_sum hq
  rw [hgeom]
  rw [Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i hi => pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  have hsum_ge : 1 ≤ ∑ i ∈ Finset.range e, q ^ i := Nat.succ_le_iff.mpr hsum_pos
  omega

/-- Fathi Theorem 3.4, equation (5): if `U` is nonempty and does not contain the
special prime `p`, then `E(U) > D(U)`. -/
lemma strict_orientation (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors)
    (hne : U.Nonempty) (hp_notin : S.p ∉ U) :
    E S.n S.p U > D S.n S.p U := by
  have hsq_gt : ∀ q ∈ U, q ^ S.n.factorization q < s S.n S.p q := by
    intro q hq
    have hqp : q ≠ S.p := by
      intro h
      exact hp_notin (h ▸ hq)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hU hq)
    have he_pos : 0 < S.n.factorization q :=
      hq_prime.factorization_pos_of_dvd (Nat.ne_of_gt S.hn_perf.2)
        (Nat.dvd_of_mem_primeFactors (hU hq))
    have hs_eq : s S.n S.p q = sigma1 (q ^ S.n.factorization q) := by
      dsimp [s]
      rw [epsilon, if_neg hqp]
      simp [Nat.div_one]
    rw [hs_eq]
    exact sigma1_prime_pow_gt hq_prime he_pos
  have hprod_lt : (∏ q ∈ U, q ^ S.n.factorization q) < (∏ q ∈ U, s S.n S.p q) := by
    refine prod_lt_prod_of_nonempty hne hsq_gt ?_
    intro q hq
    exact pow_pos (Nat.prime_of_mem_primeFactors (hU hq)).pos _
  have hcut := cut_identity S hU
  have hP_pos : 0 < (∏ q ∈ U, q ^ S.n.factorization q) :=
    Finset.prod_pos (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (hU hq)).pos _)
  have hD_pos : 0 < D S.n S.p U := by
    dsimp [D]
    exact Finset.prod_pos (fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (hU hr)).pos _)
  have hDQ : D S.n S.p U * (∏ q ∈ U, s S.n S.p q) >
      D S.n S.p U * (∏ q ∈ U, q ^ S.n.factorization q) :=
    Nat.mul_lt_mul_of_pos_left hprod_lt hD_pos
  have hEP : E S.n S.p U * (∏ q ∈ U, q ^ S.n.factorization q) >
      D S.n S.p U * (∏ q ∈ U, q ^ S.n.factorization q) := by
    rwa [← hcut] at hDQ
  exact (Nat.mul_lt_mul_right hP_pos).mp hEP

/-- The directed edge `q → r` of the normalized sigma graph: `w(q, r) > 0`. -/
def edge (S : EulerForm) (q r : ℕ) : Prop :=
  q ∈ S.n.primeFactors ∧ r ∈ S.n.primeFactors ∧ 0 < w S.n S.p q r

/-- Every nonempty subset `U` of the vertex set that avoids the special prime `p` has an
outgoing arrow: some `q ∈ U` points to some `r ∉ U`. -/
lemma out_edge (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors)
    (hne : U.Nonempty) (hp_notin : S.p ∉ U) :
    ∃ q ∈ U, ∃ r ∈ S.n.primeFactors \ U, edge S q r := by
  have hstrict := strict_orientation S hU hne hp_notin
  have hD_ge : 1 ≤ D S.n S.p U := by
    dsimp [D]
    exact Finset.one_le_prod (fun r hr =>
      one_le_pow₀ (Nat.prime_of_mem_primeFactors (hU hr)).one_lt.le)
  have hE_gt : 1 < E S.n S.p U := lt_of_le_of_lt hD_ge hstrict
  dsimp [E] at hE_gt
  have hex_r : ∃ r ∈ S.n.primeFactors \ U, 0 < ∑ q ∈ U, w S.n S.p q r := by
    by_contra h
    have hE_one : (∏ r ∈ S.n.primeFactors \ U, r ^ (∑ q ∈ U, w S.n S.p q r)) = 1 := by
      apply Finset.prod_eq_one
      intro r hr
      have hnotpos : ¬ 0 < ∑ q ∈ U, w S.n S.p q r := by
        intro hpos
        exact h ⟨r, hr, hpos⟩
      have hsum0 : ∑ q ∈ U, w S.n S.p q r = 0 := by omega
      rw [hsum0]
      simp
    rw [hE_one] at hE_gt
    norm_num at hE_gt
  rcases hex_r with ⟨r, hr, hsum_pos⟩
  have hex_q : ∃ q ∈ U, 0 < w S.n S.p q r := by
    by_contra hq
    have hsum0 : ∑ q ∈ U, w S.n S.p q r = 0 := by
      apply Finset.sum_eq_zero
      intro q hqmem
      have hnotpos : ¬ 0 < w S.n S.p q r := by
        intro hpos
        exact hq ⟨q, hqmem, hpos⟩
      omega
    omega
  rcases hex_q with ⟨q, hq, hw⟩
  exact ⟨q, hq, r, hr, ⟨hU hq, (Finset.mem_sdiff.mp hr).1, hw⟩⟩

/-- The symmetric incoming-arrow version: a nonempty proper subset `U` containing `p` has an
incoming arrow (some `q ∉ U` points to some `r ∈ U`). -/
lemma in_edge (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors)
    (hne : U.Nonempty) (hp_mem : S.p ∈ U) (hproper : U ≠ S.n.primeFactors) :
    ∃ q ∈ S.n.primeFactors \ U, ∃ r ∈ U, edge S q r := by
  have hVU_sub : S.n.primeFactors \ U ⊆ S.n.primeFactors := Finset.sdiff_subset
  have hVU_ne : (S.n.primeFactors \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hVU_empty
    have hV : S.n.primeFactors = (S.n.primeFactors \ U) ∪ U :=
      (Finset.sdiff_union_of_subset hU).symm
    have hV' : S.n.primeFactors = U := by
      rw [hV, hVU_empty, Finset.empty_union]
    exact hproper hV'.symm
  have hp_notin_VU : S.p ∉ S.n.primeFactors \ U := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 hp_mem
  rcases out_edge S hVU_sub hVU_ne hp_notin_VU with ⟨q, hqVU, r, hrVU, h_edge⟩
  refine ⟨q, hqVU, r, ?_, h_edge⟩
  have hrV : r ∈ S.n.primeFactors := (Finset.mem_sdiff.mp hrVU).1
  have hr_notin_VU : r ∉ S.n.primeFactors \ U := (Finset.mem_sdiff.mp hrVU).2
  by_contra hrnotU
  exact hr_notin_VU (Finset.mem_sdiff.mpr ⟨hrV, hrnotU⟩)

/-- Every vertex reaches the special prime `p` along the normalized sigma graph. -/
lemma every_vertex_reaches_p (S : EulerForm) {q : ℕ} (hq : q ∈ S.n.primeFactors) :
    Relation.ReflTransGen (edge S) q S.p := by
  classical
  by_contra hnot
  let R : Finset ℕ := S.n.primeFactors.filter (fun x => Relation.ReflTransGen (edge S) q x)
  have hR_sub : R ⊆ S.n.primeFactors := Finset.filter_subset _ _
  have hqR : q ∈ R := by
    rw [Finset.mem_filter]
    exact ⟨hq, Relation.ReflTransGen.refl⟩
  have hR_ne : R.Nonempty := ⟨q, hqR⟩
  have hp_notin_R : S.p ∉ R := by
    intro hpR
    exact hnot (Finset.mem_filter.mp hpR).2
  have hR_closed : ∀ x ∈ R, ∀ y, edge S x y → y ∈ R := by
    intro x hx y hxy
    rw [Finset.mem_filter]
    refine ⟨hxy.2.1, ?_⟩
    have hqx : Relation.ReflTransGen (edge S) q x := (Finset.mem_filter.mp hx).2
    exact hqx.trans (Relation.ReflTransGen.single hxy)
  rcases out_edge S hR_sub hR_ne hp_notin_R with ⟨a, haR, b, hb, h_edge⟩
  have hbR : b ∈ R := hR_closed a haR b h_edge
  have hb_notin : b ∉ R := (Finset.mem_sdiff.mp hb).2
  exact hb_notin hbR

/-- For the special component, `2 * s_p > p^α`. -/
lemma two_mul_s_special_gt (S : EulerForm) :
    S.p ^ S.n.factorization S.p < 2 * s S.n S.p S.p := by
  have hσ : sigma1 (S.p ^ S.n.factorization S.p) = 2 * s S.n S.p S.p := by
    simpa [epsilon] using (S.sigma1_pow_eq_two_mul_s S.p)
  have hα_pos : 0 < S.n.factorization S.p := by
    have hα : S.n.factorization S.p = S.α := S.factorization_special
    rw [hα]
    rcases S.hα_odd with ⟨k, hk⟩
    omega
  have hgt : S.p ^ S.n.factorization S.p < sigma1 (S.p ^ S.n.factorization S.p) :=
    sigma1_prime_pow_gt S.hp hα_pos
  rwa [hσ] at hgt

/-- For a non-special vertex `q`, the normalized sum strictly exceeds the component. -/
lemma s_gt_of_ne (S : EulerForm) {q : ℕ} (hq : q ∈ S.n.primeFactors) (hqp : q ≠ S.p) :
    q ^ S.n.factorization q < s S.n S.p q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have he_pos : 0 < S.n.factorization q :=
    hq_prime.factorization_pos_of_dvd (Nat.ne_of_gt S.hn_perf.2) (Nat.dvd_of_mem_primeFactors hq)
  have hs_eq : s S.n S.p q = sigma1 (q ^ S.n.factorization q) := by
    dsimp [s]
    rw [epsilon, if_neg hqp]
    simp [Nat.div_one]
  rw [hs_eq]
  exact sigma1_prime_pow_gt hq_prime he_pos

/-- The ratio inequality over a set containing the special prime:
`2 * ∏_{q ∈ R} s_q > ∏_{q ∈ R} q^{e_q}`. -/
lemma two_mul_prod_s_gt_prod_pow (S : EulerForm) {R : Finset ℕ} (hR : R ⊆ S.n.primeFactors)
    (hpR : S.p ∈ R) :
    2 * (∏ q ∈ R, s S.n S.p q) > (∏ q ∈ R, q ^ S.n.factorization q) := by
  have hsplit_s : (∏ q ∈ R, s S.n S.p q) = s S.n S.p S.p * (∏ q ∈ R \ {S.p}, s S.n S.p q) :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hpR (fun q => s S.n S.p q)
  have hsplit_p : (∏ q ∈ R, q ^ S.n.factorization q) =
      S.p ^ S.n.factorization S.p * (∏ q ∈ R \ {S.p}, q ^ S.n.factorization q) :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hpR (fun q => q ^ S.n.factorization q)
  have htwo_sp : S.p ^ S.n.factorization S.p < 2 * s S.n S.p S.p := two_mul_s_special_gt S
  have hrest_p_pos : 0 < ∏ q ∈ R \ {S.p}, q ^ S.n.factorization q :=
    Finset.prod_pos (fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hR (Finset.mem_sdiff.mp hq).1)).pos _)
  have hrest_le : (∏ q ∈ R \ {S.p}, q ^ S.n.factorization q) ≤
      (∏ q ∈ R \ {S.p}, s S.n S.p q) :=
    Finset.prod_le_prod (fun q hq =>
      le_of_lt (s_gt_of_ne S (hR (Finset.mem_sdiff.mp hq).1)
        (show q ≠ S.p from by simpa using (Finset.mem_sdiff.mp hq).2)))
  have h1 : (2 * s S.n S.p S.p) * (∏ q ∈ R \ {S.p}, s S.n S.p q) ≥
      (2 * s S.n S.p S.p) * (∏ q ∈ R \ {S.p}, q ^ S.n.factorization q) :=
    Nat.mul_le_mul_left (2 * s S.n S.p S.p) hrest_le
  have h2 : (2 * s S.n S.p S.p) * (∏ q ∈ R \ {S.p}, q ^ S.n.factorization q) >
      (S.p ^ S.n.factorization S.p) * (∏ q ∈ R \ {S.p}, q ^ S.n.factorization q) :=
    Nat.mul_lt_mul_of_pos_right htwo_sp hrest_p_pos
  have h3 : (2 * s S.n S.p S.p) * (∏ q ∈ R \ {S.p}, s S.n S.p q) >
      (S.p ^ S.n.factorization S.p) * (∏ q ∈ R \ {S.p}, q ^ S.n.factorization q) :=
    lt_of_lt_of_le h2 h1
  rw [hsplit_s, hsplit_p, ← mul_assoc]
  exact h3

/-- The special prime `p` reaches every vertex. -/
lemma p_reaches_every_vertex (S : EulerForm) {r : ℕ} (hr : r ∈ S.n.primeFactors) :
    Relation.ReflTransGen (edge S) S.p r := by
  classical
  by_contra hnot
  let R : Finset ℕ := S.n.primeFactors.filter (fun x => Relation.ReflTransGen (edge S) S.p x)
  let U : Finset ℕ := S.n.primeFactors.filter (fun x => ¬ Relation.ReflTransGen (edge S) S.p x)
  have hn_ne : S.n ≠ 0 := Nat.ne_of_gt S.hn_perf.2
  have hpV : S.p ∈ S.n.primeFactors := S.hp.mem_primeFactors S.p_dvd_n hn_ne
  have hR_sub : R ⊆ S.n.primeFactors := Finset.filter_subset _ _
  have hU_sub : U ⊆ S.n.primeFactors := Finset.filter_subset _ _
  have hpR : S.p ∈ R := by
    rw [Finset.mem_filter]
    exact ⟨hpV, Relation.ReflTransGen.refl⟩
  have hrU : r ∈ U := by
    rw [Finset.mem_filter]
    exact ⟨hr, hnot⟩
  have hU_ne : U.Nonempty := ⟨r, hrU⟩
  have hp_notin_U : S.p ∉ U := by
    intro hpU
    exact (Finset.mem_filter.mp hpU).2 Relation.ReflTransGen.refl
  have hR_closed : ∀ x ∈ R, ∀ y, edge S x y → y ∈ R := by
    intro x hx y hxy
    rw [Finset.mem_filter]
    refine ⟨hxy.2.1, ?_⟩
    have hpx : Relation.ReflTransGen (edge S) S.p x := (Finset.mem_filter.mp hx).2
    exact hpx.trans (Relation.ReflTransGen.single hxy)
  have hE_one : E S.n S.p R = 1 := by
    dsimp [E]
    apply Finset.prod_eq_one
    intro x hx
    have hxV : x ∈ S.n.primeFactors := (Finset.mem_sdiff.mp hx).1
    have hx_notin_R : x ∉ R := (Finset.mem_sdiff.mp hx).2
    have hsum0 : ∑ q ∈ R, w S.n S.p q x = 0 := by
      apply Finset.sum_eq_zero
      intro q hqR
      have hqV : q ∈ S.n.primeFactors := hR_sub hqR
      by_contra hw_ne
      have hw_pos : 0 < w S.n S.p q x := Nat.pos_of_ne_zero hw_ne
      have h_edge : edge S q x := ⟨hqV, hxV, hw_pos⟩
      have hxR : x ∈ R := hR_closed q hqR x h_edge
      exact hx_notin_R hxR
    rw [hsum0]
    simp
  have hP_DQ : (∏ q ∈ R, q ^ S.n.factorization q) = D S.n S.p R * (∏ q ∈ R, s S.n S.p q) := by
    simpa [hE_one] using (cut_identity S hR_sub)
  rcases out_edge S hU_sub hU_ne hp_notin_U with ⟨q, hqU, y, hyVU, h_edge⟩
  have hqV : q ∈ S.n.primeFactors := (Finset.mem_filter.mp hqU).1
  have hq_notR : q ∉ R := by
    intro hqR
    exact (Finset.mem_filter.mp hqU).2 (Finset.mem_filter.mp hqR).2
  have hqVR : q ∈ S.n.primeFactors \ R := Finset.mem_sdiff.mpr ⟨hqV, hq_notR⟩
  have hyV : y ∈ S.n.primeFactors := (Finset.mem_sdiff.mp hyVU).1
  have hy_notU : y ∉ U := (Finset.mem_sdiff.mp hyVU).2
  have hyR : y ∈ R := by
    rw [Finset.mem_filter]
    refine ⟨hyV, ?_⟩
    by_contra hnotreach
    exact hy_notU (by rw [Finset.mem_filter]; exact ⟨hyV, hnotreach⟩)
  have hw_pos : 0 < w S.n S.p q y := h_edge.2.2
  have hey : 1 ≤ ∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y := by
    have hw_ge : 1 ≤ w S.n S.p q y := Nat.succ_le_iff.mpr hw_pos
    have hsum_split : (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) =
        w S.n S.p q y + ∑ x ∈ (S.n.primeFactors \ R) \ {q}, w S.n S.p x y :=
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem hqVR (fun x => w S.n S.p x y)
    rw [hsum_split]
    omega
  have hD_ge_two : 2 ≤ D S.n S.p R := by
    dsimp [D]
    have hy_prime : y.Prime := Nat.prime_of_mem_primeFactors hyV
    have hy_ge2 : 2 ≤ y := hy_prime.two_le
    have hy_pow_ge : y ≤ y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) := by
      calc
        y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) :=
            pow_le_pow_right₀ (le_trans (by decide : 1 ≤ 2) hy_ge2) hey
    have hrest_ge : 1 ≤ ∏ x ∈ R \ {y}, x ^ (∑ z ∈ S.n.primeFactors \ R, w S.n S.p z x) :=
      Finset.one_le_prod (fun x hx =>
        one_le_pow₀ (Nat.prime_of_mem_primeFactors (hR_sub (Finset.mem_sdiff.mp hx).1)).one_lt.le)
    have hpow_le_mul : y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) ≤
        y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) *
          (∏ x ∈ R \ {y}, x ^ (∑ z ∈ S.n.primeFactors \ R, w S.n S.p z x)) := by
      have h := Nat.mul_le_mul_left (y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y)) hrest_ge
      simpa using h
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hyR
      (fun x => x ^ (∑ z ∈ S.n.primeFactors \ R, w S.n S.p z x))]
    calc
      2 ≤ y := hy_ge2
      _ ≤ y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) := hy_pow_ge
      _ ≤ y ^ (∑ x ∈ S.n.primeFactors \ R, w S.n S.p x y) *
          (∏ x ∈ R \ {y}, x ^ (∑ z ∈ S.n.primeFactors \ R, w S.n S.p z x)) := hpow_le_mul
  have hratio : 2 * (∏ q ∈ R, s S.n S.p q) > (∏ q ∈ R, q ^ S.n.factorization q) :=
    two_mul_prod_s_gt_prod_pow S hR_sub hpR
  have hQ_pos : 0 < ∏ q ∈ R, s S.n S.p q :=
    Finset.prod_pos (fun q hq => Nat.pos_of_ne_zero (S.s_ne_zero (hR_sub hq)))
  have h2Q_gt_DQ : 2 * (∏ q ∈ R, s S.n S.p q) > D S.n S.p R * (∏ q ∈ R, s S.n S.p q) := by
    rwa [hP_DQ] at hratio
  have hD_lt_two : D S.n S.p R < 2 := (Nat.mul_lt_mul_right hQ_pos).mp h2Q_gt_DQ
  omega

/-- The normalized sigma graph is strongly connected: every vertex reaches every vertex. -/
lemma strongly_connected (S : EulerForm) {q r : ℕ} (hq : q ∈ S.n.primeFactors)
    (hr : r ∈ S.n.primeFactors) :
    Relation.ReflTransGen (edge S) q r :=
  (every_vertex_reaches_p S hq).trans (p_reaches_every_vertex S hr)

/-- Every normalized component sum is strictly greater than `1`. -/
lemma s_gt_one (S : EulerForm) {q : ℕ} (hq : q ∈ S.n.primeFactors) : 1 < s S.n S.p q := by
  by_cases hqp : q = S.p
  · subst hqp
    have htwo : S.p ^ S.n.factorization S.p < 2 * s S.n S.p S.p := two_mul_s_special_gt S
    have hα_pos : 0 < S.n.factorization S.p := by
      have hα : S.n.factorization S.p = S.α := S.factorization_special
      rw [hα]
      rcases S.hα_odd with ⟨k, hk⟩
      omega
    have hp_ge2 : 2 ≤ S.p := S.hp.two_le
    have hp_le_pow : S.p ≤ S.p ^ S.n.factorization S.p := by
      calc
        S.p = S.p ^ 1 := (pow_one S.p).symm
        _ ≤ S.p ^ S.n.factorization S.p :=
            pow_le_pow_right₀ (le_trans (by decide : 1 ≤ 2) hp_ge2)
              (Nat.succ_le_iff.mpr hα_pos)
    have htwo_gt : 2 < 2 * s S.n S.p S.p :=
      lt_of_le_of_lt (le_trans hp_ge2 hp_le_pow) htwo
    omega
  · have hqp' : q ≠ S.p := hqp
    have hgt : q ^ S.n.factorization q < s S.n S.p q := s_gt_of_ne S hq hqp'
    have hq_ge2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have he_pos : 0 < S.n.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (Nat.ne_of_gt S.hn_perf.2)
        (Nat.dvd_of_mem_primeFactors hq)
    have hq_le_pow : q ≤ q ^ S.n.factorization q := by
      calc
        q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ S.n.factorization q :=
            pow_le_pow_right₀ (le_trans (by decide : 1 ≤ 2) hq_ge2)
              (Nat.succ_le_iff.mpr he_pos)
    have h2 : 2 < s S.n S.p q := lt_of_le_of_lt hq_ge2 (lt_of_le_of_lt hq_le_pow hgt)
    omega

/-- Every normalized component sum is an odd integer. -/
lemma s_odd (S : EulerForm) {q : ℕ} (hq : q ∈ S.n.primeFactors) : Odd (s S.n S.p q) := by
  by_cases hqp : q = S.p
  · subst hqp
    have hσ_even : Even (sigma1 (S.p ^ S.n.factorization S.p)) := S.even_sigma1_special
    have hσ_mul : 2 * (sigma1 (S.p ^ S.n.factorization S.p) / 2) =
        sigma1 (S.p ^ S.n.factorization S.p) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp hσ_even)
    have hp4 : S.p ≡ 1 [MOD 4] := by
      rw [Nat.ModEq, S.hp_mod4]
    have hα1_4 : S.α + 1 ≡ 2 [MOD 4] := by
      have hα4 : S.α ≡ 1 [MOD 4] := by
        rw [Nat.ModEq, S.hα_mod4]
      exact hα4.add (Nat.ModEq.refl 1)
    have hsum : sigma1 (S.p ^ S.n.factorization S.p) ≡ S.n.factorization S.p + 1 [MOD 4] := by
      change ∑ d ∈ (S.p ^ S.n.factorization S.p).divisors, d ≡ S.n.factorization S.p + 1 [MOD 4]
      rw [sigma_prime_pow_eq_geom_sum S.hp]
      have hpow : ∀ i, S.p ^ i ≡ 1 [MOD 4] := fun i => by
        simpa only [one_pow] using (hp4.pow i)
      simpa [Finset.sum_const, Finset.card_range] using
        (Nat.ModEq.sum (s := Finset.range (S.n.factorization S.p + 1))
          (f := fun i => S.p ^ i) (g := fun _ => 1) (fun i hi => hpow i))
    have hsum' : sigma1 (S.p ^ S.n.factorization S.p) ≡ S.α + 1 [MOD 4] := by
      simpa [S.factorization_special] using hsum
    have hσ_mod4 : sigma1 (S.p ^ S.n.factorization S.p) ≡ 2 [MOD 4] := hsum'.trans hα1_4
    have hodd_half : Odd (sigma1 (S.p ^ S.n.factorization S.p) / 2) := by
      rw [Nat.odd_iff]
      have h2 : 2 * (sigma1 (S.p ^ S.n.factorization S.p) / 2) % 4 = 2 := by
        rw [hσ_mul]
        rw [Nat.ModEq] at hσ_mod4
        norm_num at hσ_mod4
        exact hσ_mod4
      omega
    have hs : s S.n S.p S.p = sigma1 (S.p ^ S.n.factorization S.p) / 2 := by
      dsimp [s]
      rw [epsilon, if_pos rfl]
      simp
    rwa [hs]
  · have hs_eq : s S.n S.p q = sigma1 (q ^ S.n.factorization q) := by
      dsimp [s]
      rw [epsilon, if_neg hqp]
      simp [Nat.div_one]
    rw [hs_eq]
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := S.hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have he_even : Even (S.n.factorization q) := S.even_factorization_of_ne hqp
    exact (sum_divisors_prime_pow_odd_iff_even hq_prime hq_odd).2 he_even

/-- Every vertex has an outgoing arrow. -/
lemma exists_out_edge (S : EulerForm) {q : ℕ} (hq : q ∈ S.n.primeFactors) :
    ∃ r, edge S q r := by
  have hsq_gt : 1 < s S.n S.p q := s_gt_one S hq
  have hsq_ne : s S.n S.p q ≠ 1 := ne_of_gt hsq_gt
  have hsq_ne0 : s S.n S.p q ≠ 0 := ne_of_gt (lt_trans (by decide : 0 < 1) hsq_gt)
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hsq_ne
  have hrV : r ∈ S.n.primeFactors := by
    have hrn : r ∣ S.n := dvd_trans hr_dvd (S.s_dvd_n hq)
    exact (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt S.hn_perf.2)).mpr ⟨hr_prime, hrn⟩
  have hw_pos : 0 < w S.n S.p q r := by
    have h1 : 1 ≤ (s S.n S.p q).factorization r :=
      (hr_prime.dvd_iff_one_le_factorization hsq_ne0).mp hr_dvd
    simpa [w] using Nat.lt_of_lt_of_le (by decide : 0 < 1) h1
  exact ⟨r, ⟨hq, hrV, hw_pos⟩⟩

/-- Every vertex lies on a directed cycle (Corollary 3.5). -/
lemma every_vertex_on_cycle (S : EulerForm) {q : ℕ} (hq : q ∈ S.n.primeFactors) :
    Relation.TransGen (edge S) q q := by
  rcases exists_out_edge S hq with ⟨r, hqr⟩
  have hr : r ∈ S.n.primeFactors := hqr.2.1
  exact Relation.TransGen.head' hqr (strongly_connected S hr hq)

/-- A reflexive-transitive path from outside `U` into `U` contains an edge crossing into `U`. -/
lemma exists_crossing_edge (S : EulerForm) {U : Finset ℕ} {a b : ℕ}
    (h : Relation.ReflTransGen (edge S) a b) :
    a ∉ U → b ∈ U → ∃ x y, x ∉ U ∧ y ∈ U ∧ edge S x y := by
  refine @Relation.ReflTransGen.recOn ℕ (edge S) a
    (fun b h => a ∉ U → b ∈ U → ∃ x y, x ∉ U ∧ y ∈ U ∧ edge S x y) b h ?_ ?_
  · intro haa hba
    exact (haa hba).elim
  · intro b c h₁ h₂ ih
    intro ha hbc
    by_cases hbU : b ∈ U
    · exact ih ha hbU
    · exact ⟨b, c, hbU, hbc, h₂⟩

/-- A product of odd-prime powers `∏ r ∈ s, r ^ e r` is at least 3 whenever some factor
has positive exponent (and all bases are primes of the odd perfect number `n`). -/
lemma prod_ge_three (S : EulerForm) (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : s ⊆ S.n.primeFactors) (h : ∃ r ∈ s, 1 ≤ e r) :
    3 ≤ ∏ r ∈ s, r ^ e r := by
  rcases h with ⟨a, ha, hea⟩
  have haV : a ∈ S.n.primeFactors := hs ha
  have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors haV
  have ha_odd : Odd a := S.hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors haV)
  have ha_ge3 : 3 ≤ a := by
    have h2 : 2 ≤ a := ha_prime.two_le
    have hmod : a % 2 = 1 := Nat.odd_iff.mp ha_odd
    omega
  have hfactor : a ≤ a ^ e a := by
    calc
      a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ e a := pow_le_pow_right₀ ha_prime.one_lt.le hea
  have hrest : 1 ≤ ∏ x ∈ s \ {a}, x ^ e x :=
    Finset.one_le_prod (fun x hx =>
      one_le_pow₀ (Nat.prime_of_mem_primeFactors (hs (Finset.mem_sdiff.mp hx).1)).one_lt.le)
  have hmul : a ^ e a ≤ a ^ e a * (∏ x ∈ s \ {a}, x ^ e x) := by
    simpa using Nat.mul_le_mul_left (a ^ e a) hrest
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem ha (fun x => x ^ e x)]
  calc
    3 ≤ a := ha_ge3
    _ ≤ a ^ e a := hfactor
    _ ≤ a ^ e a * (∏ x ∈ s \ {a}, x ^ e x) := hmul

/-- The incoming cut product of the complement equals the outgoing cut product of the set. -/
lemma D_sdiff (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors) :
    D S.n S.p (S.n.primeFactors \ U) = E S.n S.p U := by
  dsimp [D, E]
  rw [Finset.sdiff_sdiff_eq_self hU]

/-- The outgoing cut product of the complement equals the incoming cut product of the set. -/
lemma E_sdiff (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors) :
    E S.n S.p (S.n.primeFactors \ U) = D S.n S.p U := by
  dsimp [D, E]
  rw [Finset.sdiff_sdiff_eq_self hU]

/-- Strict orientation gives both cut products at least 3. -/
lemma strict_orientation_ge_three (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors)
    (hne : U.Nonempty) (hp_notin : S.p ∉ U) :
    D S.n S.p U ≥ 3 ∧ E S.n S.p U ≥ 3 := by
  constructor
  · dsimp [D]
    refine prod_ge_three S U (fun r => ∑ q ∈ S.n.primeFactors \ U, w S.n S.p q r) hU ?_
    rcases hne with ⟨r0, hr0⟩
    have hpath : Relation.ReflTransGen (edge S) S.p r0 := p_reaches_every_vertex S (hU hr0)
    rcases exists_crossing_edge S hpath hp_notin hr0 with ⟨x, y, hxU, hyU, hxy⟩
    have hxV : x ∈ S.n.primeFactors := hxy.1
    have hxVU : x ∈ S.n.primeFactors \ U := Finset.mem_sdiff.mpr ⟨hxV, hxU⟩
    have hw : 0 < w S.n S.p x y := hxy.2.2
    refine ⟨y, hyU, ?_⟩
    have hw_ge : 1 ≤ w S.n S.p x y := Nat.succ_le_iff.mpr hw
    have hsplit : (∑ q ∈ S.n.primeFactors \ U, w S.n S.p q y) =
        w S.n S.p x y + ∑ q ∈ (S.n.primeFactors \ U) \ {x}, w S.n S.p q y :=
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem hxVU (fun q => w S.n S.p q y)
    rw [hsplit]
    omega
  · dsimp [E]
    refine prod_ge_three S (S.n.primeFactors \ U) (fun r => ∑ q ∈ U, w S.n S.p q r)
      Finset.sdiff_subset ?_
    rcases out_edge S hU hne hp_notin with ⟨q, hqU, r, hrVU, h_edge⟩
    have hw : 0 < w S.n S.p q r := h_edge.2.2
    refine ⟨r, hrVU, ?_⟩
    have hw_ge : 1 ≤ w S.n S.p q r := Nat.succ_le_iff.mpr hw
    have hsplit : (∑ q' ∈ U, w S.n S.p q' r) =
        w S.n S.p q r + ∑ q' ∈ U \ {q}, w S.n S.p q' r :=
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem hqU (fun q' => w S.n S.p q' r)
    rw [hsplit]
    omega

/-- Strict orientation in the complement: when `U` contains `p` and is a proper subset,
the incoming cut product strictly exceeds the outgoing one and is at least 3. -/
lemma strict_orientation_of_mem_p (S : EulerForm) {U : Finset ℕ} (hU : U ⊆ S.n.primeFactors)
    (hpU : S.p ∈ U) (hproper : U ≠ S.n.primeFactors) :
    D S.n S.p U > E S.n S.p U ∧ E S.n S.p U ≥ 3 := by
  have hVU_sub : S.n.primeFactors \ U ⊆ S.n.primeFactors := Finset.sdiff_subset
  have hVU_ne : (S.n.primeFactors \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hVU_empty
    have hV : S.n.primeFactors = (S.n.primeFactors \ U) ∪ U :=
      (Finset.sdiff_union_of_subset hU).symm
    have hV' : S.n.primeFactors = U := by
      rw [hV, hVU_empty, Finset.empty_union]
    exact hproper hV'.symm
  have hp_notin_VU : S.p ∉ S.n.primeFactors \ U := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 hpU
  have hstrict : E S.n S.p (S.n.primeFactors \ U) > D S.n S.p (S.n.primeFactors \ U) :=
    strict_orientation S hVU_sub hVU_ne hp_notin_VU
  have hge : D S.n S.p (S.n.primeFactors \ U) ≥ 3 ∧
      E S.n S.p (S.n.primeFactors \ U) ≥ 3 :=
    strict_orientation_ge_three S hVU_sub hVU_ne hp_notin_VU
  have hDE : E S.n S.p (S.n.primeFactors \ U) = D S.n S.p U := E_sdiff S hU
  have hED : D S.n S.p (S.n.primeFactors \ U) = E S.n S.p U := D_sdiff S hU
  constructor
  · rwa [hDE, hED] at hstrict
  · rw [hED] at hge
    exact hge.1

/-- Every edge lies on a directed cycle: the edge `q → r` followed by a return path
`r →* q` gives a nonempty closed walk through the edge. -/
lemma every_edge_on_cycle (S : EulerForm) {q r : ℕ} (hqr : edge S q r) :
    Relation.TransGen (edge S) q q :=
  Relation.TransGen.head' hqr (strongly_connected S hqr.2.1 hqr.1)

end GoldbachCircleToolkit.OddPerfectSigmaGraphKit
