/-
Finite prime-power-product exclusion toolkit (pure Mathlib).

A natural number `M` is excluded from having the shape `∏ t ∈ T, t ^ e t` over a finite set
`T` of natural numbers in two elementary ways:

* if none of the elements of `T` divides `M` and `M ≠ 1`, then `M` has no such shape
  (`ne_prod_pow_of_forall_not_dvd`; no primality of the elements of `T` is needed);
* if a prime `p` outside `T` divides `M`, then `M` has no such shape either
  (`ne_prod_pow_of_prime_dvd_of_not_mem`, which does use that the elements of `T` are prime).

The `private` helper `prime_dvd_prod_of_mem` supplies the Finset induction behind the second
criterion: a prime dividing a product over a Finset divides one of the factors.  Mathlib has the
list version of this fact but not the Finset version, so it is proved here by induction from
`Prime.dvd_mul`.

Mathematical source: classical elementary number theory, the divisibility of a prime into a
finite product.  This module imports only `Mathlib`, restates no residue table and no constant,
and uses no odd-perfect-number hypothesis: it is a reusable pure-`Mathlib` core.
-/
import Mathlib

namespace GoldbachCircleToolkit.SmoothNumberExclusionKit

/-- A positive exponent gives a divisor: `p ∣ p ^ m` whenever `0 < m`. -/
lemma self_pow_dvd_of_pos (p m : ℕ) (hm : 0 < m) : p ∣ p ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pow_succ]
  exact dvd_mul_left p (p ^ k)

/-- If no element of `T` divides `M` and `M ≠ 1`, then `M` is not a finite power product
`∏ t ∈ T, t ^ e t` over `T`.  The elements of `T` need not be prime. -/
lemma ne_prod_pow_of_forall_not_dvd {T : Finset ℕ} {e : ℕ → ℕ} {M : ℕ}
    (hnot : ∀ t ∈ T, ¬ t ∣ M) (hM : M ≠ 1) :
    M ≠ ∏ t ∈ T, t ^ e t := by
  intro h
  have hprod : ∏ t ∈ T, t ^ e t = M := h.symm
  have hzero : ∀ t ∈ T, e t = 0 := by
    intro t ht
    by_contra het
    have hdvd : t ∣ ∏ s ∈ T, s ^ e s :=
      dvd_trans (self_pow_dvd_of_pos t (e t) (Nat.pos_of_ne_zero het))
        (Finset.dvd_prod_of_mem (fun s => s ^ e s) ht)
    exact hnot t ht (hprod ▸ hdvd)
  have hone : ∏ t ∈ T, t ^ e t = 1 :=
    Finset.prod_eq_one (s := T) (f := fun t => t ^ e t) (fun t ht => by
      rw [hzero t ht, pow_zero])
  exact hM (hprod ▸ hone)

/-- A prime dividing a product over a Finset divides one of the factors. -/
private lemma prime_dvd_prod_of_mem {T : Finset ℕ} {f : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ t ∈ T, f t) : ∃ t ∈ T, p ∣ f t := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty] at h
      exact (hp.not_dvd_one h).elim
  | insert a s has ih =>
      rw [Finset.prod_insert has] at h
      rcases hp.dvd_mul.mp h with hleft | hright
      · exact ⟨a, Finset.mem_insert_self a s, hleft⟩
      · obtain ⟨t, ht, hpt⟩ := ih hright
        exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩

/-- If a prime `p` outside `T` divides `M`, and every element of `T` is prime, then `M` is not a
finite power product `∏ t ∈ T, t ^ e t` over `T`. -/
lemma ne_prod_pow_of_prime_dvd_of_not_mem {T : Finset ℕ} {e : ℕ → ℕ} {p M : ℕ}
    (hp : p.Prime) (hnotmem : p ∉ T) (hprime : ∀ t ∈ T, t.Prime) (hdvd : p ∣ M) :
    M ≠ ∏ t ∈ T, t ^ e t := by
  intro h
  have hpd : p ∣ ∏ t ∈ T, t ^ e t := by simpa [h] using hdvd
  obtain ⟨t, ht, hpt⟩ := prime_dvd_prod_of_mem hp hpd
  have hpt' : p ∣ t := hp.dvd_of_dvd_pow hpt
  have hp_eq_t : p = t := (Nat.prime_dvd_prime_iff_eq hp (hprime t ht)).mp hpt'
  exact hnotmem (hp_eq_t.symm ▸ ht)

end GoldbachCircleToolkit.SmoothNumberExclusionKit
