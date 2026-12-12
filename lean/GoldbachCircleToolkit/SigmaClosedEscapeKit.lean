/-
σ-closed prime sets and explicit escape lower bounds (pure Mathlib).

A finite set `S` of primes is `sigmaClosed` when it is nonempty and closed under
`p ↦ (prime divisors of p ^ 2 + p + 1)`.  Starting from `3`, that closure rule forces the
σ-chain

    3 → 13 → 61 → 97 → 3169 → 3348577 → 3737657091169 → 987900542491 →
      35762279071487989 → 373187005832371976587241443 → 8829080212055109653815815331 →
      13482162740838759256170048511960598899759,

where each arrow `p → q` means `q ∣ p ^ 2 + p + 1`.  Every nonempty `sigmaClosed` set
contains every member of this chain, so no such set can be contained in the primes `≤ n - 1`
for each chain member `n`; these are the explicit bounds `no_sigmaClosed_below (n - 1)`
recorded below, the last one being
`no_sigmaClosed_below 13482162740838759256170048511960598899758`.

The chain is not monotone (`987900542491 < 3737657091169`), so the bounds are stated one
chain member at a time rather than through a single "largest member" argument.

The unrestricted statement "there is no finite nonempty σ-closed set at all" is deliberately
*not* stated, restated or exported by this module; only the unconditional finite bounds and
the forced-membership lemmas they rest on are exported here.

Mathematical source: the odd-perfect-number σ-graph development in the workspace-local
platform package `opn-lib` (modules `Conjectures.OddPerfect.RedBPhi3Primitive`,
`RedBReceiverCore` and `RedBSigmaClosedLowerBound`, Apache-2.0, `goldbach-proofs`).  The
mod-3 block and the primality certificates are ported from those files; the proof of
`three_mem` avoids the platform's primitive-divisor lemma and takes the mod-3 reduction
directly.  Full attribution lives in `docs/attribution.d/SigmaClosedEscapeKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.SigmaClosedEscapeKit

/-! ## The σ-closed predicate and its finite escape bounds -/

/-- A finite set of primes is σ-closed when it is nonempty and closed under the σ-map
`p ↦ (prime divisors of p ^ 2 + p + 1)`. -/
def sigmaClosed (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ (∀ p ∈ S, p.Prime) ∧
    ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q ∈ S

/-- No σ-closed set is contained in the primes `≤ N`. -/
def no_sigmaClosed_below (N : ℕ) : Prop :=
  ¬ ∃ S : Finset ℕ, sigmaClosed S ∧ ∀ p ∈ S, p ≤ N

/-! ## Elementary mod-3 helpers (private)

These five lemmas package the reduction behind `three_mem`.  They are `private` because the
same statements are already available in the toolkit (see `SigmaCycleKit` and the
`Φ₃`-arithmetic kit); only the concrete chain consequences below are exported here. -/

/-- `(p ^ 2 + p + 1) % 3` depends only on `p % 3`: for `p = 3 * k + r` it equals
`(r ^ 2 + r + 1) % 3`. -/
private lemma sq_add_self_add_one_mod_three {p k r : ℕ} (hp : p = 3 * k + r) :
    (p ^ 2 + p + 1) % 3 = (r ^ 2 + r + 1) % 3 := by
  rw [hp]
  have h : (3 * k + r) ^ 2 + (3 * k + r) + 1 =
      3 * (3 * k ^ 2 + 2 * k * r + k) + (r ^ 2 + r + 1) := by ring
  rw [h, Nat.mul_add_mod]

/-- `p ^ 2 + p + 1 = (p - 1) * (p + 2) + 3` (for `1 ≤ p`). -/
private lemma sq_add_self_add_one_eq_sub_mul_add_three {p : ℕ} (hp1 : 1 ≤ p) :
    (p - 1) * (p + 2) + 3 = p ^ 2 + p + 1 := by
  set k := p - 1 with hk
  have hpk : p = k + 1 := by
    rw [hk]
    exact (Nat.sub_add_cancel hp1).symm
  rw [hpk]
  ring

/-- `p ^ 3 = (p - 1) * (p ^ 2 + p + 1) + 1` (for `1 ≤ p`). -/
private lemma cube_eq_sub_mul_add_one {p : ℕ} (hp1 : 1 ≤ p) :
    p ^ 3 = (p - 1) * (p ^ 2 + p + 1) + 1 := by
  set k := p - 1 with hk
  have hpk : p = k + 1 := by
    rw [hk]
    exact (Nat.sub_add_cancel hp1).symm
  rw [hpk]
  ring

/-- For a prime `p ≥ 3`, `3 ∣ p ^ 2 + p + 1` iff `p % 3 = 1`. -/
private lemma phi3_three_dvd_iff {p : ℕ} (_hp : p.Prime) (_hp3 : 3 ≤ p) :
    3 ∣ p ^ 2 + p + 1 ↔ p % 3 = 1 := by
  constructor
  · intro h3n
    have hlt : p % 3 < 3 := Nat.mod_lt p (by decide : 0 < 3)
    by_cases h0 : p % 3 = 0
    · have hp_eq0 : p = 3 * (p / 3) + 0 := by
        have h := Nat.div_add_mod p 3
        omega
      have hn_mod1 : (p ^ 2 + p + 1) % 3 = 1 := by
        rw [sq_add_self_add_one_mod_three hp_eq0]
        norm_num
      have : ¬ 3 ∣ p ^ 2 + p + 1 := by
        intro h
        have h0' : (p ^ 2 + p + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
        omega
      exact (this h3n).elim
    · by_cases h2 : p % 3 = 2
      · have hp_eq2 : p = 3 * (p / 3) + 2 := by
          have h := Nat.div_add_mod p 3
          omega
        have hn_mod1 : (p ^ 2 + p + 1) % 3 = 1 := by
          rw [sq_add_self_add_one_mod_three hp_eq2]
          norm_num
        have : ¬ 3 ∣ p ^ 2 + p + 1 := by
          intro h
          have h0' : (p ^ 2 + p + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
          omega
        exact (this h3n).elim
      · omega
  · intro hmod1
    have hp_eq : p = 3 * (p / 3) + 1 := by
      have h := Nat.div_add_mod p 3
      omega
    have hn_mod0 : (p ^ 2 + p + 1) % 3 = 0 := by
      rw [sq_add_self_add_one_mod_three hp_eq]
      norm_num
    exact Nat.dvd_iff_mod_eq_zero.mpr hn_mod0

/-- A prime divisor `q ≠ 3` of `p ^ 2 + p + 1` is congruent to `1` modulo `3` (so `p` has
order `3` in `(ℤ/qℤ)ˣ`). -/
private lemma phi3_prime_factor_mod3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqdvd : q ∣ p ^ 2 + p + 1) (hq3 : q ≠ 3) : q % 3 = 1 := by
  -- `q ∤ p`: otherwise `q ∣ p ^ 2 + p + 1` and `q ∣ p ^ 2 + p` force `q ∣ 1`.
  have hqnp : ¬ q ∣ p := by
    intro hqp
    have hsum : q ∣ p ^ 2 + p := by
      rcases hqp with ⟨d, hd⟩
      refine ⟨d * (p + 1), ?_⟩
      rw [hd]
      ring
    have h1 : q ∣ 1 := (Nat.dvd_add_right hsum).1 hqdvd
    exact hq.not_dvd_one h1
  -- `q ∤ p - 1`: otherwise `q ∣ (p ^ 2 + p + 1) - (p - 1) * (p + 2) = 3`, forcing `q = 3`.
  have hqnp1 : ¬ q ∣ p - 1 := by
    intro hqp1
    have hprod : q ∣ (p - 1) * (p + 2) := dvd_mul_of_dvd_left hqp1 (p + 2)
    have heq : (p - 1) * (p + 2) + 3 = p ^ 2 + p + 1 :=
      sq_add_self_add_one_eq_sub_mul_add_three hp.one_lt.le
    have hsum' : q ∣ (p - 1) * (p + 2) + 3 := by simpa [heq] using hqdvd
    have h3 : q ∣ 3 := (Nat.dvd_add_right hprod).1 hsum'
    have hqeq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).1 h3
    exact hq3 hqeq3
  -- Fermat's little theorem and the order-3 structure of `p` modulo `q`.
  have hpcop : p.Coprime q := Nat.coprime_comm.mp ((hq.coprime_iff_not_dvd).2 hqnp)
  have hfermat : p ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hpcop
  have h0 : p ^ 2 + p + 1 ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).2 hqdvd
  have hp3mod : p ^ 3 ≡ 1 [MOD q] := by
    have hprod0 : (p - 1) * (p ^ 2 + p + 1) ≡ 0 [MOD q] := by
      simpa using h0.mul_left (p - 1)
    have hsum1 : (p - 1) * (p ^ 2 + p + 1) + 1 ≡ 1 [MOD q] := by
      have hrefl : 1 ≡ 1 [MOD q] := Nat.ModEq.rfl
      simpa using hprod0.add hrefl
    rw [cube_eq_sub_mul_add_one hp.one_lt.le]
    exact hsum1
  have hpne1 : ¬ p ≡ 1 [MOD q] := by
    intro hp1
    have hqp1 : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).1 hp1.symm
    exact hqnp1 hqp1
  -- `p` has order `3` mod `q`, so `3 ∣ q - 1`.
  have h3dvd : 3 ∣ q - 1 := by
    have hdiv := Nat.div_add_mod (q - 1) 3
    have hdecomp : p ^ (q - 1) = (p ^ 3) ^ ((q - 1) / 3) * p ^ ((q - 1) % 3) := by
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul]
    have hpr : p ^ ((q - 1) % 3) ≡ 1 [MOD q] := by
      have hA : (p ^ 3) ^ ((q - 1) / 3) ≡ 1 [MOD q] := by
        simpa using hp3mod.pow ((q - 1) / 3)
      have hB : (p ^ 3) ^ ((q - 1) / 3) * p ^ ((q - 1) % 3) ≡ p ^ ((q - 1) % 3) [MOD q] := by
        have hrefl : p ^ ((q - 1) % 3) ≡ p ^ ((q - 1) % 3) [MOD q] := Nat.ModEq.rfl
        simpa using hA.mul hrefl
      have hC : p ^ (q - 1) ≡ p ^ ((q - 1) % 3) [MOD q] := by
        rw [hdecomp]
        exact hB
      exact hC.symm.trans hfermat
    have hr_lt : (q - 1) % 3 < 3 := Nat.mod_lt (q - 1) (by decide : 0 < 3)
    by_cases hr1 : (q - 1) % 3 = 1
    · have hp1 : p ≡ 1 [MOD q] := by simpa [hr1] using hpr
      exact (hpne1 hp1).elim
    · by_cases hr2 : (q - 1) % 3 = 2
      · have hp2 : p ^ 2 ≡ 1 [MOD q] := by simpa [hr2] using hpr
        have hp1 : p ≡ 1 [MOD q] := by
          have hmult : p * p ^ 2 ≡ p [MOD q] := by simpa using hp2.mul_left p
          have heq : p * p ^ 2 = p ^ 3 := by ring
          have hp3p : p ^ 3 ≡ p [MOD q] := by simpa [heq] using hmult
          exact hp3p.symm.trans hp3mod
        exact (hpne1 hp1).elim
      · have hr0 : (q - 1) % 3 = 0 := by omega
        rwa [Nat.dvd_iff_mod_eq_zero]
  -- `q ≡ 1 (mod 3)`.
  rcases h3dvd with ⟨k, hk⟩
  have hq_eq : q = 3 * k + 1 := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    omega
  rw [hq_eq, Nat.mul_add_mod]

/-! ## Forced chain membership -/

/-- **Every nonempty σ-closed set contains `3`.**  This is the entry point of the chain; the
proof reduces the smallest member `p ∈ S` modulo `3`.  If `p = 2` then `7 ∣ 2 ^ 2 + 2 + 1`
and `3 ∣ 7 ^ 2 + 7 + 1`; if `p ≡ 1 (mod 3)` then `3 ∣ p ^ 2 + p + 1`; and if `p ≡ 2 (mod 3)`
then `3 ∤ p ^ 2 + p + 1`, so any prime divisor `q` of it is `≠ 3`, hence `q ≡ 1 (mod 3)`, and
`3 ∣ q ^ 2 + q + 1` again. -/
lemma three_mem (S : Finset ℕ) (hclosed : sigmaClosed S) : 3 ∈ S := by
  obtain ⟨p, hp⟩ := hclosed.1
  have hp_prime : p.Prime := hclosed.2.1 p hp
  have hstep := hclosed.2.2
  by_cases hp3 : p = 3
  · simpa [hp3] using hp
  · by_cases hp2 : p = 2
    · subst p
      have h7dvd : (7 : ℕ) ∣ 2 ^ 2 + 2 + 1 := by norm_num
      have h7mem : 7 ∈ S := hstep 2 hp 7 (by decide : Nat.Prime 7) h7dvd
      have h7mod : (7 : ℕ) % 3 = 1 := by norm_num
      have h3dvd : 3 ∣ 7 ^ 2 + 7 + 1 :=
        (phi3_three_dvd_iff (by decide : Nat.Prime 7) (by norm_num : 3 ≤ 7)).2 h7mod
      exact hstep 7 h7mem 3 (by decide : Nat.Prime 3) h3dvd
    · have hp3ge : 3 ≤ p := by
        have h2 : 2 ≤ p := hp_prime.two_le
        omega
      by_cases hmod1 : p % 3 = 1
      · have h3dvd : 3 ∣ p ^ 2 + p + 1 :=
          (phi3_three_dvd_iff hp_prime hp3ge).2 hmod1
        exact hstep p hp 3 (by decide : Nat.Prime 3) h3dvd
      · have hmod2 : p % 3 = 2 := by
          have hlt : p % 3 < 3 := Nat.mod_lt p (by decide : 0 < 3)
          have hne0 : p % 3 ≠ 0 := by
            intro h0
            have h3p : 3 ∣ p := by rwa [Nat.dvd_iff_mod_eq_zero]
            have hpeq3 : p = 3 :=
              ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).1 h3p).symm
            exact hp3 hpeq3
          omega
        have hnot3 : ¬ 3 ∣ p ^ 2 + p + 1 := by
          intro h3
          have hm : p % 3 = 1 := (phi3_three_dvd_iff hp_prime hp3ge).1 h3
          omega
        have hphi_ne1 : p ^ 2 + p + 1 ≠ 1 := by nlinarith [hp3ge]
        obtain ⟨q, hq_prime, hqdvd⟩ := Nat.exists_prime_and_dvd hphi_ne1
        have hq3 : q ≠ 3 := by
          intro h
          subst q
          exact hnot3 hqdvd
        have hqmod : q % 3 = 1 := phi3_prime_factor_mod3 hp_prime hq_prime hqdvd hq3
        have hqmem : q ∈ S := hstep p hp q hq_prime hqdvd
        have hq3ge : 3 ≤ q := by
          have h2 : 2 ≤ q := hq_prime.two_le
          have hqne2 : q ≠ 2 := by
            intro h
            subst q
            norm_num at hqmod
          omega
        have h3dvd : 3 ∣ q ^ 2 + q + 1 :=
          (phi3_three_dvd_iff hq_prime hq3ge).2 hqmod
        exact hstep q hqmem 3 (by decide : Nat.Prime 3) h3dvd

/-- Any nonempty σ-closed set contains `13` (via `3 → 13`, `13 ∣ 3 ^ 2 + 3 + 1`). -/
lemma thirteen_mem (S : Finset ℕ) (hclosed : sigmaClosed S) : 13 ∈ S := by
  have h3 : 3 ∈ S := three_mem S hclosed
  have hdvd : (13 : ℕ) ∣ 3 ^ 2 + 3 + 1 := by norm_num
  exact hclosed.2.2 3 h3 13 (by decide : Nat.Prime 13) hdvd

/-- Any nonempty σ-closed set contains `61` (via `3 → 13 → 61`, `61 ∣ 13 ^ 2 + 13 + 1`). -/
lemma sixty_one_mem (S : Finset ℕ) (hclosed : sigmaClosed S) : 61 ∈ S := by
  have h13 : 13 ∈ S := thirteen_mem S hclosed
  have hdvd : (61 : ℕ) ∣ 13 ^ 2 + 13 + 1 := by norm_num
  exact hclosed.2.2 13 h13 61 (by decide : Nat.Prime 61) hdvd

/-- Any nonempty σ-closed set contains `97` (via `3 → 13 → 61 → 97`,
`97 ∣ 61 ^ 2 + 61 + 1`). -/
lemma ninety_seven_mem (S : Finset ℕ) (hclosed : sigmaClosed S) : 97 ∈ S := by
  have h61 : 61 ∈ S := sixty_one_mem S hclosed
  have hdvd : (97 : ℕ) ∣ 61 ^ 2 + 61 + 1 := by norm_num
  exact hclosed.2.2 61 h61 97 (by decide : Nat.Prime 97) hdvd

/-- Any nonempty σ-closed set contains `3169` (via `3 → 13 → 61 → 97 → 3169`,
`3169 ∣ 97 ^ 2 + 97 + 1`). -/
lemma three_thousand_sixty_nine_mem (S : Finset ℕ) (hclosed : sigmaClosed S) : 3169 ∈ S := by
  have h97 : 97 ∈ S := ninety_seven_mem S hclosed
  have hdvd : (3169 : ℕ) ∣ 97 ^ 2 + 97 + 1 := by norm_num
  exact hclosed.2.2 97 h97 3169 (by norm_num : Nat.Prime 3169) hdvd

/-- Any nonempty σ-closed set contains `3348577` (via `3169 → 3348577`,
`3348577 ∣ 3169 ^ 2 + 3169 + 1`). -/
lemma three_million_three_hundred_forty_eight_thousand_five_hundred_seventy_seven_mem
    (S : Finset ℕ) (hclosed : sigmaClosed S) : 3348577 ∈ S := by
  have h3169 : 3169 ∈ S := three_thousand_sixty_nine_mem S hclosed
  have hdvd : (3348577 : ℕ) ∣ 3169 ^ 2 + 3169 + 1 := by norm_num
  exact hclosed.2.2 3169 h3169 3348577 (by norm_num : Nat.Prime 3348577) hdvd

/-- **No σ-closed set is contained in the primes `≤ 3348576`**: it must contain `3348577`
(by the chain `3 → 13 → 61 → 97 → 3169 → 3348577`), which exceeds `3348576`. -/
lemma no_sigmaClosed_below_3348577 : no_sigmaClosed_below 3348576 := by
  rintro ⟨S, hclosed, hle⟩
  have hbig : 3348577 ∈ S :=
    three_million_three_hundred_forty_eight_thousand_five_hundred_seventy_seven_mem S hclosed
  have hle' : 3348577 ≤ 3348576 := hle 3348577 hbig
  norm_num at hle'

/-- `3737657091169` is prime, by a Lucas certificate:
`3737657091169 - 1 = 2 ^ 5 * 3 ^ 2 * 7 * 11 * 13 * 19 * 151 * 4519` with primitive root `37`,
and `4519 - 1 = 2 * 3 ^ 2 * 251` with primitive root `3`. -/
lemma prime_3737657091169 : Nat.Prime 3737657091169 := by
  primality (cert := .witnesses [
    .lucas { root := 37, primeFactors := [2, 3, 7, 11, 13, 19, 151, 4519] },
    .lucas { root := 3, primeFactors := [2, 3, 251] }
  ])

/-- Any nonempty σ-closed set contains `3737657091169` (via `3348577 → 3737657091169`,
`3737657091169 ∣ 3348577 ^ 2 + 3348577 + 1`). -/
lemma three_trillion_seven_hundred_thirty_seven_billion_six_hundred_fifty_seven_million_ninety_one_thousand_one_hundred_sixty_nine_mem
    (S : Finset ℕ) (hclosed : sigmaClosed S) : 3737657091169 ∈ S := by
  have hprev : 3348577 ∈ S :=
    three_million_three_hundred_forty_eight_thousand_five_hundred_seventy_seven_mem S hclosed
  have hdvd : (3737657091169 : ℕ) ∣ 3348577 ^ 2 + 3348577 + 1 := by norm_num
  exact hclosed.2.2 3348577 hprev 3737657091169 prime_3737657091169 hdvd

/-- **No σ-closed set is contained in the primes `≤ 3737657091168`**: it must contain
`3737657091169` (by the chain
`3 → 13 → 61 → 97 → 3169 → 3348577 → 3737657091169`), which exceeds `3737657091168`. -/
lemma no_sigmaClosed_below_3737657091169 :
    no_sigmaClosed_below 3737657091168 := by
  rintro ⟨S, hclosed, hle⟩
  have hbig : 3737657091169 ∈ S :=
    three_trillion_seven_hundred_thirty_seven_billion_six_hundred_fifty_seven_million_ninety_one_thousand_one_hundred_sixty_nine_mem
      S hclosed
  have hle' : 3737657091169 ≤ 3737657091168 := hle 3737657091169 hbig
  norm_num at hle'

/-- `987900542491` is prime, by a Lucas certificate:
`987900542491 - 1 = 2 * 3 * 5 * 101 * 326039783` with primitive root `7`;
`326039783 - 1 = 2 * 37 * 53 * 59 * 1409` with primitive root `5`;
`1409 - 1 = 2 ^ 7 * 11` with primitive root `3`. -/
lemma prime_987900542491 : Nat.Prime 987900542491 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 11] },
    .lucas { root := 5, primeFactors := [2, 37, 53, 59, 1409] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 101, 326039783] }
  ])

/-- Any nonempty σ-closed set contains `987900542491` (via
`3737657091169 → 987900542491`, `987900542491 ∣ 3737657091169 ^ 2 + 3737657091169 + 1`). -/
lemma mem_987900542491 (S : Finset ℕ) (hclosed : sigmaClosed S) : 987900542491 ∈ S := by
  have hprev : 3737657091169 ∈ S :=
    three_trillion_seven_hundred_thirty_seven_billion_six_hundred_fifty_seven_million_ninety_one_thousand_one_hundred_sixty_nine_mem
      S hclosed
  have hdvd : (987900542491 : ℕ) ∣ 3737657091169 ^ 2 + 3737657091169 + 1 := by norm_num
  exact hclosed.2.2 3737657091169 hprev 987900542491 prime_987900542491 hdvd

/-- `35762279071487989` is prime, by a Lucas certificate:
`35762279071487989 - 1 = 2 ^ 2 * 3 * 1470071 * 2027242169` with primitive root `2`;
`1470071 - 1 = 2 * 5 * 7 * 21001` with primitive root `7`;
`2027242169 - 1 = 2 ^ 3 * 7 * 109 * 332117` with primitive root `3`;
`21001 - 1 = 2 ^ 3 * 3 * 5 ^ 3 * 7` with primitive root `11`;
`332117 - 1 = 2 ^ 2 * 79 * 1051` with primitive root `2`;
`1051 - 1 = 2 * 3 * 5 ^ 2 * 7` with primitive root `7`. -/
lemma prime_35762279071487989 : Nat.Prime 35762279071487989 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 2, primeFactors := [2, 79, 1051] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 21001] },
    .lucas { root := 3, primeFactors := [2, 7, 109, 332117] },
    .lucas { root := 2, primeFactors := [2, 3, 1470071, 2027242169] }
  ])

/-- Any nonempty σ-closed set contains `35762279071487989` (via
`987900542491 → 35762279071487989`,
`35762279071487989 ∣ 987900542491 ^ 2 + 987900542491 + 1`). -/
lemma mem_35762279071487989 (S : Finset ℕ) (hclosed : sigmaClosed S) :
    35762279071487989 ∈ S := by
  have hprev : 987900542491 ∈ S := mem_987900542491 S hclosed
  have hdvd : (35762279071487989 : ℕ) ∣ 987900542491 ^ 2 + 987900542491 + 1 := by norm_num
  exact hclosed.2.2 987900542491 hprev 35762279071487989 prime_35762279071487989 hdvd

/-- **No σ-closed set is contained in the primes `≤ 35762279071487988`**: it must contain
`35762279071487989`, which exceeds `35762279071487988`. -/
lemma no_sigmaClosed_below_35762279071487989 :
    no_sigmaClosed_below 35762279071487988 := by
  rintro ⟨S, hclosed, hle⟩
  have hbig : 35762279071487989 ∈ S := mem_35762279071487989 S hclosed
  have hle' : 35762279071487989 ≤ 35762279071487988 := hle 35762279071487989 hbig
  norm_num at hle'

/-- `373187005832371976587241443` is prime, by a Lucas certificate:
`373187005832371976587241443 - 1 = 2 * 3 ^ 2 * 221093 * 598883 * 156580267398151` with
primitive root `19`;
`221093 - 1 = 2 ^ 2 * 31 * 1783` with primitive root `2`;
`598883 - 1 = 2 * 37 * 8093` with primitive root `2`;
`156580267398151 - 1 = 2 * 3 * 5 * 41 * 3307 * 7698883` with primitive root `3`;
`1783 - 1 = 2 * 3 ^ 4 * 11` with primitive root `10`;
`8093 - 1 = 2 ^ 2 * 7 * 17 ^ 2` with primitive root `2`;
`3307 - 1 = 2 * 3 * 19 * 29` with primitive root `2`;
`7698883 - 1 = 2 * 3 * 23 * 47 * 1187` with primitive root `3`;
`1187 - 1 = 2 * 593` with primitive root `2`. -/
lemma prime_373187005832371976587241443 : Nat.Prime 373187005832371976587241443 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 593] },
    .lucas { root := 10, primeFactors := [2, 3, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 29] },
    .lucas { root := 2, primeFactors := [2, 7, 17] },
    .lucas { root := 2, primeFactors := [2, 31, 1783] },
    .lucas { root := 2, primeFactors := [2, 37, 8093] },
    .lucas { root := 3, primeFactors := [2, 3, 23, 47, 1187] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 41, 3307, 7698883] },
    .lucas { root := 19, primeFactors := [2, 3, 221093, 598883, 156580267398151] }
  ])

/-- Any nonempty σ-closed set contains `373187005832371976587241443` (via
`35762279071487989 → 373187005832371976587241443`,
`373187005832371976587241443 ∣ 35762279071487989 ^ 2 + 35762279071487989 + 1`). -/
lemma mem_373187005832371976587241443 (S : Finset ℕ) (hclosed : sigmaClosed S) :
    373187005832371976587241443 ∈ S := by
  have hprev : 35762279071487989 ∈ S := mem_35762279071487989 S hclosed
  have hdvd : (373187005832371976587241443 : ℕ) ∣
      35762279071487989 ^ 2 + 35762279071487989 + 1 := by norm_num
  exact hclosed.2.2 35762279071487989 hprev 373187005832371976587241443
    prime_373187005832371976587241443 hdvd

/-- **No σ-closed set is contained in the primes `≤ 373187005832371976587241442`**: it must
contain `373187005832371976587241443`, which exceeds that bound. -/
lemma no_sigmaClosed_below_373187005832371976587241443 :
    no_sigmaClosed_below 373187005832371976587241442 := by
  rintro ⟨S, hclosed, hle⟩
  have hbig : 373187005832371976587241443 ∈ S :=
    mem_373187005832371976587241443 S hclosed
  have hle' : 373187005832371976587241443 ≤ 373187005832371976587241442 :=
    hle 373187005832371976587241443 hbig
  norm_num at hle'

/-- `8829080212055109653815815331` is prime, by a Lucas certificate:
`8829080212055109653815815331 - 1 = 2 * 3 ^ 2 * 5 * 1619008447961 * 60593192931517` with
primitive root `3`;
`1619008447961 - 1 = 2 * 5 * 37 * 3923 * 278849` with primitive root `3`;
`60593192931517 - 1 = 2 * 3 * 7 * 24043 * 30002393` with primitive root `6`;
`3923 - 1 = 2 * 37 * 53` with primitive root `2`;
`278849 - 1 = 2 ^ 5 * 4357` with primitive root `3`;
`24043 - 1 = 2 * 3 * 4007` with primitive root `2`;
`30002393 - 1 = 2 ^ 3 * 7 * 535757` with primitive root `3`;
`4357 - 1 = 2 ^ 2 * 3 ^ 2 * 11 ^ 2` with primitive root `2`;
`4007 - 1 = 2 * 2003` with primitive root `5`;
`535757 - 1 = 2 ^ 2 * 13 * 10303` with primitive root `2`;
`2003 - 1 = 2 * 7 * 11 * 13` with primitive root `5`;
`10303 - 1 = 2 * 3 * 17 * 101` with primitive root `3`. -/
lemma prime_8829080212055109653815815331 : Nat.Prime 8829080212055109653815815331 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 7, 11, 13] },
    .lucas { root := 2, primeFactors := [2, 37, 53] },
    .lucas { root := 2, primeFactors := [2, 3, 11] },
    .lucas { root := 3, primeFactors := [2, 3, 17, 101] },
    .lucas { root := 5, primeFactors := [2, 2003] },
    .lucas { root := 2, primeFactors := [2, 3, 4007] },
    .lucas { root := 2, primeFactors := [2, 13, 10303] },
    .lucas { root := 3, primeFactors := [2, 4357] },
    .lucas { root := 3, primeFactors := [2, 7, 535757] },
    .lucas { root := 3, primeFactors := [2, 5, 37, 3923, 278849] },
    .lucas { root := 6, primeFactors := [2, 3, 7, 24043, 30002393] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 1619008447961, 60593192931517] }
  ])

/-- Any nonempty σ-closed set contains `8829080212055109653815815331` (via
`373187005832371976587241443 → 8829080212055109653815815331`,
`8829080212055109653815815331 ∣
373187005832371976587241443 ^ 2 + 373187005832371976587241443 + 1`). -/
lemma mem_8829080212055109653815815331 (S : Finset ℕ) (hclosed : sigmaClosed S) :
    8829080212055109653815815331 ∈ S := by
  have hprev : 373187005832371976587241443 ∈ S :=
    mem_373187005832371976587241443 S hclosed
  have hdvd : (8829080212055109653815815331 : ℕ) ∣
      373187005832371976587241443 ^ 2 + 373187005832371976587241443 + 1 := by norm_num
  exact hclosed.2.2 373187005832371976587241443 hprev 8829080212055109653815815331
    prime_8829080212055109653815815331 hdvd

/-- **No σ-closed set is contained in the primes `≤ 8829080212055109653815815330`**: it must
contain `8829080212055109653815815331`, which exceeds that bound. -/
lemma no_sigmaClosed_below_8829080212055109653815815331 :
    no_sigmaClosed_below 8829080212055109653815815330 := by
  rintro ⟨S, hclosed, hle⟩
  have hbig : 8829080212055109653815815331 ∈ S :=
    mem_8829080212055109653815815331 S hclosed
  have hle' : 8829080212055109653815815331 ≤ 8829080212055109653815815330 :=
    hle 8829080212055109653815815331 hbig
  norm_num at hle'

/-- `13482162740838759256170048511960598899759` is prime, by a Lucas certificate:
`13482162740838759256170048511960598899759 - 1 =
2 * 3 * 453066301 * 27017155447 * 183572208391462263719` with primitive root `3`;
`453066301 - 1 = 2 ^ 2 * 3 * 5 ^ 2 * 503407` with primitive root `10`;
`27017155447 - 1 = 2 * 3 * 17 * 3389 * 78157` with primitive root `3`;
`183572208391462263719 - 1 = 2 * 20703191 * 4433427880549` with primitive root `11`;
`503407 - 1 = 2 * 3 * 27967` with primitive root `3`;
`3389 - 1 = 2 ^ 2 * 7 * 11 ^ 2` with primitive root `3`;
`78157 - 1 = 2 ^ 2 * 3 ^ 2 * 13 * 167` with primitive root `6`;
`20703191 - 1 = 2 * 5 * 2070319` with primitive root `11`;
`4433427880549 - 1 = 2 ^ 2 * 3 * 5869 * 62949791` with primitive root `2`;
`27967 - 1 = 2 * 3 * 59 * 79` with primitive root `3`;
`2070319 - 1 = 2 * 3 * 89 * 3877` with primitive root `11`;
`62949791 - 1 = 2 * 5 * 6294979` with primitive root `7`;
`5869 - 1 = 2 ^ 2 * 3 ^ 2 * 163` with primitive root `2`;
`6294979 - 1 = 2 * 3 * 191 * 1831` with primitive root `2`;
`3877 - 1 = 2 ^ 2 * 3 * 17 * 19` with primitive root `2`;
`1831 - 1 = 2 * 3 * 5 * 61` with primitive root `3`. -/
lemma prime_13482162740838759256170048511960598899759 :
    Nat.Prime 13482162740838759256170048511960598899759 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 61] },
    .lucas { root := 3, primeFactors := [2, 3, 59, 79] },
    .lucas { root := 3, primeFactors := [2, 7, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 17, 19] },
    .lucas { root := 2, primeFactors := [2, 3, 163] },
    .lucas { root := 6, primeFactors := [2, 3, 13, 167] },
    .lucas { root := 3, primeFactors := [2, 3, 27967] },
    .lucas { root := 11, primeFactors := [2, 3, 89, 3877] },
    .lucas { root := 2, primeFactors := [2, 3, 191, 1831] },
    .lucas { root := 11, primeFactors := [2, 5, 2070319] },
    .lucas { root := 7, primeFactors := [2, 5, 6294979] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 503407] },
    .lucas { root := 3, primeFactors := [2, 3, 17, 3389, 78157] },
    .lucas { root := 2, primeFactors := [2, 3, 5869, 62949791] },
    .lucas { root := 11, primeFactors := [2, 20703191, 4433427880549] },
    .lucas { root := 3, primeFactors := [2, 3, 453066301, 27017155447, 183572208391462263719] }
  ])

/-- Any nonempty σ-closed set contains `13482162740838759256170048511960598899759` (via
`8829080212055109653815815331 → 13482162740838759256170048511960598899759`,
`13482162740838759256170048511960598899759 ∣
8829080212055109653815815331 ^ 2 + 8829080212055109653815815331 + 1`). -/
lemma mem_13482162740838759256170048511960598899759 (S : Finset ℕ)
    (hclosed : sigmaClosed S) :
    13482162740838759256170048511960598899759 ∈ S := by
  have hprev : 8829080212055109653815815331 ∈ S :=
    mem_8829080212055109653815815331 S hclosed
  have hdvd : (13482162740838759256170048511960598899759 : ℕ) ∣
      8829080212055109653815815331 ^ 2 + 8829080212055109653815815331 + 1 := by
    norm_num
  exact hclosed.2.2 8829080212055109653815815331 hprev
    13482162740838759256170048511960598899759 prime_13482162740838759256170048511960598899759 hdvd

/-- **No σ-closed set is contained in the primes
`≤ 13482162740838759256170048511960598899758`**: it must contain
`13482162740838759256170048511960598899759`, which exceeds that bound.  This is the strongest
explicit finite bound of this module. -/
lemma no_sigmaClosed_below_13482162740838759256170048511960598899759 :
    no_sigmaClosed_below 13482162740838759256170048511960598899758 := by
  rintro ⟨S, hclosed, hle⟩
  have hbig : 13482162740838759256170048511960598899759 ∈ S :=
    mem_13482162740838759256170048511960598899759 S hclosed
  have hle' : 13482162740838759256170048511960598899759 ≤
      13482162740838759256170048511960598899758 :=
    hle 13482162740838759256170048511960598899759 hbig
  norm_num at hle'

end GoldbachCircleToolkit.SigmaClosedEscapeKit
