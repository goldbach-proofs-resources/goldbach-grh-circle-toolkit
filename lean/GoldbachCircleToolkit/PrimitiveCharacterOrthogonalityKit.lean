import Mathlib
import GoldbachCircleToolkit.DirichletMomentParityReductionKit
import GoldbachCircleToolkit.DirichletCharacterArithmeticKit

/-!
# Primitive Dirichlet character orthogonality and divisor-kernel identities

This kit collects pure-Mathlib identities for Dirichlet characters modulo `q`:

* `charOrth q n m` is the signed primitive-character sum
  `∑_{χ primitive mod q} χ(-1) χ(n) conj(χ(m))`.
* `all_char_decomp` decomposes a sum over all characters into sums over primitive
  characters of the divisors of `q`; `primSum_eq_mobius` converts the primitive
  sum into a Möbius/divisor sum.
* `KqR` is the divisor-level kernel
  `K_q(t) = ∑_{d | q, d | t} μ(q/d) φ(d)`, with `sum_Kq_all` and `sum_Kq_ge3`.
* `charOrth_eq_Kq` combines the above:
  `charOrth q n m = K_q(n + m)` for `n` and `m` coprime to `q`.

The file imports Mathlib and two existing toolkit modules and reuses
`GoldbachCircleToolkit.dirichletChar_orthogonality_coprime` and
`GoldbachCircleToolkit.DirichletCharacterArithmetic.changeLevel_natCast`.
The new content is the conductor decomposition of the full character sum into
primitive character sums, its Möbius inversion, and the divisor-kernel identity
`charOrth q n m = K_q(n + m)` (with `K_q` represented by `KqR`; the original
integer-valued `Kq` was removed in favour of a single real kernel definition).
The file is intended as a reusable toolkit for primitive character orthogonality,
conductor decomposition, and Ramanujan/divisor-kernel manipulations.

Authored for the Goldbach Toolkit contribution; released under Apache-2.0.
-/

open Finset Complex ArithmeticFunction

namespace GoldbachCircleToolkit.PrimitiveCharacterOrthogonality

/-! ### Primitive signed character sum and vanishing at non-units -/

/-- Signed primitive-character sum `∑_{χ primitive mod q} χ(-1)χ(n)\barχ(m)`. -/
noncomputable def charOrth (q n m : ℕ) [NeZero q] : ℂ :=
  by
    classical
    exact ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      (χ (-1 : ZMod q) : ℂ) * χ (n : ZMod q) * star (χ (m : ZMod q))

lemma charOrth_eq_zero_of_not_isUnit_left {q n m : ℕ} [NeZero q]
    (h : ¬ IsUnit (n : ZMod q)) : charOrth q n m = 0 := by
  unfold charOrth
  apply Finset.sum_eq_zero
  intro χ hχ
  have h0 : χ (n : ZMod q) = 0 := (MulChar.apply_eq_zero_iff).mpr h
  simp [h0]

lemma charOrth_eq_zero_of_not_isUnit_right {q n m : ℕ} [NeZero q]
    (h : ¬ IsUnit (m : ZMod q)) : charOrth q n m = 0 := by
  unfold charOrth
  apply Finset.sum_eq_zero
  intro χ hχ
  have h0 : χ (m : ZMod q) = 0 := (MulChar.apply_eq_zero_iff).mpr h
  simp [h0]

lemma charOrth_eq_zero_of_not_coprime_left {q n m : ℕ} [NeZero q]
    (h : ¬ Nat.Coprime n q) : charOrth q n m = 0 := by
  apply charOrth_eq_zero_of_not_isUnit_left
  intro hu
  exact h ((ZMod.isUnit_iff_coprime n q).mp hu)

lemma charOrth_eq_zero_of_not_coprime_right {q n m : ℕ} [NeZero q]
    (h : ¬ Nat.Coprime m q) : charOrth q n m = 0 := by
  apply charOrth_eq_zero_of_not_isUnit_right
  intro hu
  exact h ((ZMod.isUnit_iff_coprime m q).mp hu)

/-! ### Conductor decomposition and negation on `ZMod q` -/

/-- Sum over primitive characters mod d. -/
noncomputable def primSum (d : ℕ) (a b : ℕ) : ℂ :=
  by
    classical
    exact ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
      χ (a : ZMod d) * star (χ (b : ZMod d))

lemma all_char_decomp (q a b : ℕ) [NeZero q]
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b q) :
    (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * star (χ (b : ZMod q))) =
      ∑ d ∈ q.divisors, primSum d a b := by
  classical
  unfold primSum
  let S : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    q.divisors.sigma (fun d =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive))
  have hsigma :
      (∑ d ∈ q.divisors, ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
          χ (a : ZMod d) * star (χ (b : ZMod d))) =
        ∑ p ∈ S, p.2 (a : ZMod p.1) * star (p.2 (b : ZMod p.1)) := by
    dsimp [S]
    exact (Finset.sum_sigma q.divisors
      (fun d => Finset.univ.filter
        (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive))
      (fun p => p.2 (a : ZMod p.1) * star (p.2 (b : ZMod p.1)))).symm
  rw [hsigma]
  symm
  refine Finset.sum_bij
    (fun p hp =>
      DirichletCharacter.changeLevel
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp
  · intro p hp p' hp' heq
    rcases p with ⟨d, χ⟩
    rcases p' with ⟨d', χ'⟩
    have hdmem : d ∈ q.divisors := (Finset.mem_sigma.mp hp).1
    have hd'mem : d' ∈ q.divisors := (Finset.mem_sigma.mp hp').1
    have hχprim : χ.IsPrimitive :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hχ'prim : χ'.IsPrimitive :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp').2).2
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hdmem
    have hd'vd : d' ∣ q := Nat.dvd_of_mem_divisors hd'mem
    have hc : (DirichletCharacter.changeLevel hdvd χ).conductor = d := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact (DirichletCharacter.isPrimitive_def χ).mp hχprim
    have hc' : (DirichletCharacter.changeLevel hd'vd χ').conductor = d' := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact (DirichletCharacter.isPrimitive_def χ').mp hχ'prim
    have hcond := congrArg
      (fun ψ : DirichletCharacter ℂ q => DirichletCharacter.conductor ψ) heq
    have hd_eq : d = d' := hc.symm.trans (hcond.trans hc')
    subst d'
    have hχeq : χ = χ' :=
      DirichletCharacter.changeLevel_injective (R := ℂ) hdvd heq
    subst hχeq
    rfl
  · intro ψ hψ
    let d : ℕ := DirichletCharacter.conductor ψ
    let χ0 : DirichletCharacter ℂ d := ψ.primitiveCharacter
    have hdvd : d ∣ q := DirichletCharacter.conductor_dvd_level ψ
    have hdmem : d ∈ q.divisors := by
      exact Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne q⟩
    have hprim : χ0.IsPrimitive :=
      DirichletCharacter.primitiveCharacter_isPrimitive ψ
    refine ⟨⟨d, χ0⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      exact ⟨hdmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩⟩
    · exact DirichletCharacter.changeLevel_primitiveCharacter ψ
  · intro p hp
    rcases p with ⟨d, χ⟩
    have hdmem : d ∈ q.divisors := (Finset.mem_sigma.mp hp).1
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hdmem
    simp only [DirichletCharacterArithmetic.changeLevel_natCast χ hdvd ha,
      DirichletCharacterArithmetic.changeLevel_natCast χ hdvd hb]

/-- Natural representative of `-n` modulo `q`. -/
noncomputable def negNorm (q n : ℕ) [NeZero q] : ℕ := (-(n : ZMod q)).val

lemma negNorm_cast (q n : ℕ) [NeZero q] : (negNorm q n : ZMod q) = -(n : ZMod q) := by
  unfold negNorm
  exact ZMod.natCast_zmod_val _

lemma negNorm_coprime {q n : ℕ} [NeZero q] (hn : Nat.Coprime n q) :
    Nat.Coprime (negNorm q n) q := by
  rw [← ZMod.isUnit_iff_coprime]
  rw [negNorm_cast]
  have hnU : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  exact hnU.neg

lemma negNorm_cast_dvd {q d n : ℕ} [NeZero q] (hd : d ∣ q) :
    (negNorm q n : ZMod d) = -(n : ZMod d) := by
  have h1 : (ZMod.cast (negNorm q n : ZMod q) : ZMod d) = (negNorm q n : ZMod d) :=
    ZMod.cast_natCast hd (negNorm q n)
  rw [negNorm_cast, ZMod.cast_neg hd, ZMod.cast_natCast hd] at h1
  exact h1.symm

lemma negNorm_eq_iff_dvd {q d n m : ℕ} [NeZero q] (hd : d ∣ q) :
    ((negNorm q n : ZMod d) = (m : ZMod d)) ↔ d ∣ n + m := by
  rw [negNorm_cast_dvd hd]
  constructor
  · intro h
    have h2 : (n : ZMod d) + (m : ZMod d) = 0 := by
      have hh := congrArg (fun z : ZMod d => (n : ZMod d) + z) h
      simpa using hh.symm
    have h3 : ((n + m : ℕ) : ZMod d) = 0 := by
      simpa [Nat.cast_add] using h2
    exact (ZMod.natCast_eq_zero_iff (n + m) d).mp h3
  · intro hdvd
    have h3 : ((n + m : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff (n + m) d).mpr hdvd
    have h2 : (n : ZMod d) + (m : ZMod d) = 0 := by
      simpa [Nat.cast_add] using h3
    calc
      (-(n : ZMod d)) = (n : ZMod d) + (m : ZMod d) + (-(n : ZMod d)) := by
        rw [h2, zero_add]
      _ = (m : ZMod d) := by abel

/-! ### Divisor kernel `K_q` and its divisor sums -/

/-- Real-valued divisor kernel `K_q(t)`. -/
noncomputable def KqR (q t : ℕ) : ℝ :=
  ∑ d ∈ q.divisors.filter (fun d => d ∣ t),
    ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) * (Nat.totient d : ℝ)

lemma KqR_eq_sum_divisors (q t : ℕ) :
    KqR q t =
      ∑ d ∈ q.divisors,
        ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          ((Nat.totient d : ℝ) * (if d ∣ t then 1 else 0)) := by
  unfold KqR
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d ∣ t <;> simp [h]

lemma sum_Kq_all (N t : ℕ) :
    ∑ q ∈ N.divisors, KqR q t =
      (Nat.totient N : ℝ) * (if N ∣ t then 1 else 0) := by
  let G : ArithmeticFunction ℝ :=
    ⟨fun d => (Nat.totient d : ℝ) * (if d ∣ t then 1 else 0), by simp⟩
  have hG : G N = (Nat.totient N : ℝ) * (if N ∣ t then 1 else 0) := rfl
  have hK (q : ℕ) : KqR q t = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * G) q := by
    rw [KqR_eq_sum_divisors, ArithmeticFunction.mul_apply]
    simp only [ArithmeticFunction.intCoe_apply]
    rw [Nat.sum_divisorsAntidiagonal' (n := q) (f := fun x y =>
      (ArithmeticFunction.moebius x : ℝ) * G y)]
    apply Finset.sum_congr rfl
    intro d hd
    rfl
  calc
    ∑ q ∈ N.divisors, KqR q t
        = ∑ q ∈ N.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * G) q := by
          apply Finset.sum_congr rfl
          intro q hq
          exact hK q
    _ = (ArithmeticFunction.zeta * ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * G)) N := by
          rw [ArithmeticFunction.coe_zeta_mul_apply]
    _ = ((ArithmeticFunction.zeta * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) * G) N := by
          rw [mul_assoc]
    _ = ((1 : ArithmeticFunction ℝ) * G) N := by
          rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
    _ = G N := by simp
    _ = (Nat.totient N : ℝ) * (if N ∣ t then 1 else 0) := hG

lemma KqR_one (t : ℕ) : KqR 1 t = 1 := by
  unfold KqR
  have hdiv : (1 : ℕ).divisors = {1} := by decide
  rw [hdiv]
  rw [Finset.filter_true_of_mem]
  · simp [Nat.totient_one]
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact one_dvd t

lemma KqR_two (t : ℕ) : KqR 2 t = -1 + (if 2 ∣ t then 1 else 0) := by
  unfold KqR
  rw [show (2 : ℕ).divisors = {1, 2} by decide]
  have h1 : (1 : ℕ) ∣ t := one_dvd t
  by_cases h : 2 ∣ t
  · rw [Finset.filter_true_of_mem]
    · norm_num [h, Nat.totient_one, Nat.totient_two,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · have hx2' : x = 2 := Finset.mem_singleton.mp hx2
        subst hx2'
        exact h
  · have hfilter : ({1, 2} : Finset ℕ).filter (fun d => d ∣ t) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hd⟩
        · rfl
        · exact absurd hd h
      · rintro rfl
        exact ⟨Or.inl rfl, h1⟩
    rw [hfilter, Finset.sum_singleton]
    norm_num [h, Nat.totient_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]

lemma sum_Kq_ge3 (N t : ℕ) (hEven : Even N) (hN2 : 2 < N) :
    ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), KqR q t =
      (Nat.totient N : ℝ) * (if N ∣ t then 1 else 0) -
        (if 2 ∣ t then 1 else 0) := by
  have hN : 0 < N := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := N.divisors)
    (p := fun q => 3 ≤ q) (f := fun q => KqR q t)
  have hfilter : N.divisors.filter (fun q => ¬ 3 ≤ q) = {1, 2} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      have hpos : 1 ≤ q := Nat.pos_of_mem_divisors hq.1
      have hq2 : q ≤ 2 := by omega
      interval_cases q <;> simp
    · intro hq
      rcases hq with rfl | rfl
      · exact ⟨Nat.mem_divisors.mpr ⟨one_dvd N, by omega⟩, by norm_num⟩
      · have h2dvd : 2 ∣ N := even_iff_two_dvd.mp hEven
        exact ⟨Nat.mem_divisors.mpr ⟨h2dvd, by omega⟩, by norm_num⟩
  have hrest : ∑ q ∈ N.divisors.filter (fun q => ¬ 3 ≤ q), KqR q t =
      KqR 1 t + KqR 2 t := by
    rw [hfilter]
    rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  have htotal := sum_Kq_all N t
  rw [← hsplit, hrest] at htotal
  rw [KqR_one, KqR_two] at htotal
  linarith

/-! ### From primitive character sums to `K_q` -/

lemma charOrth_eq_primSum (q n m : ℕ) [NeZero q] :
    charOrth q n m = primSum q (negNorm q n) m := by
  unfold charOrth primSum
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [negNorm_cast]
  have hmul : (-(n : ZMod q)) = (-1 : ZMod q) * (n : ZMod q) := by ring
  rw [hmul, map_mul]

lemma primSum_eq_mobius (q n m : ℕ) [NeZero q]
    (hn : Nat.Coprime n q) (hm : Nat.Coprime m q) :
    primSum q (negNorm q n) m =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if d ∣ n + m then (Nat.totient d : ℂ) else 0) := by
  let P : ℕ → ℂ := fun d => primSum d (negNorm q n) m
  let A : ℕ → ℂ := fun d => if d ∣ n + m then (Nat.totient d : ℂ) else 0
  let s : Set ℕ := {d | d ∣ q}
  have hs : ∀ e d, e ∣ d → d ∈ s → e ∈ s := fun e d hed hd => hed.trans hd
  have hAG : ∀ d > 0, d ∈ s → ∑ e ∈ d.divisors, P e = A d := by
    intro d hd0 hds
    have : NeZero d := ⟨ne_of_gt hd0⟩
    have hdvd : d ∣ q := hds
    have hcopd : Nat.Coprime (negNorm q n) d :=
      (negNorm_coprime hn).coprime_dvd_right hdvd
    have hcpmd : Nat.Coprime m d := hm.coprime_dvd_right hdvd
    have hall := all_char_decomp d (negNorm q n) m hcopd hcpmd
    have hconj := GoldbachCircleToolkit.dirichletChar_orthogonality_coprime
      (N := d) (u := negNorm q n) (v := m) hcopd hcpmd
    have hcond := negNorm_eq_iff_dvd (q := q) (n := n) (m := m) (d := d) hdvd
    have hAeq : (∑ χ : DirichletCharacter ℂ d,
        χ (negNorm q n : ZMod d) * star (χ (m : ZMod d))) = A d := by
      rw [hconj]
      simp only [A]
      exact if_congr hcond rfl rfl
    exact hall.symm.trans hAeq
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (R := ℂ) (f := P) (g := A) s hs).mp hAG
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hPq := hmob q hqpos (dvd_refl q)
  have hreindex :
      (∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.fst : ℂ) * A x.snd) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) * A d := by
    rw [Nat.sum_divisorsAntidiagonal'
      (f := fun x y => (ArithmeticFunction.moebius x : ℂ) * A y)]
  rw [hreindex] at hPq
  simpa [P, A] using hPq.symm

lemma charOrth_eq_Kq (q n m : ℕ) [NeZero q]
    (hn : Nat.Coprime n q) (hm : Nat.Coprime m q) :
    charOrth q n m = (KqR q (n + m) : ℂ) := by
  rw [charOrth_eq_primSum, primSum_eq_mobius q n m hn hm]
  have hK : (KqR q (n + m) : ℂ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
        (if d ∣ n + m then (Nat.totient d : ℂ) else 0) := by
    unfold KqR
    rw [Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d ∣ n + m <;> simp [h]
  exact hK.symm

end GoldbachCircleToolkit.PrimitiveCharacterOrthogonality
