import GoldbachCircleToolkit.PolynomialProgressionPreimageKit

/-!
# Prime power step

For natural inputs, use at most d input progressions of length
controlled by P. For integer inputs, the cardinality bound 2 d² H
is uniform in all the coefficients.
-/

open Polynomial Finset
open GoldbachCircleToolkit.PolynomialProgressionPreimage

namespace GoldbachCircleToolkit.PolynomialProgressionPreimageDemo

variable {P : ℤ[X]} {A : Finset ℕ} {p k H q : ℕ} {t : ℤ}

theorem progressionDemo (qp : 0 < q)
    (sub : ∀ x ∈ A,∃ i : ℕ,i < H^P.natDegree ∧ P.eval (x:ℤ)=t+(q:ℤ)*i) :
    flat P A q H := by
  intro x hx y hy
  obtain ⟨i,hi,ex⟩ := sub x hx
  obtain ⟨j,hj,ey⟩ := sub y hy
  rw [ex,ey,show t+(q:ℤ)*i-(t+(q:ℤ)*j)=(q:ℤ)*(i-j) by ring]
  refine ⟨dvd_mul_right ..,?_⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_lt_mul_of_pos_left (by omega) qp

theorem primePowerDemo (hd : 0 < P.natDegree) (hp : p.Prime) (hk : 0 < k) :
    ∃ M : ℕ,0 < M ∧ M ∣ p^k ∧ ∀ (t : ℤ) (H : ℕ) (A : Finset ℕ),
      (∀ x ∈ A,∃ i : ℕ,i < H^P.natDegree ∧ P.eval (x:ℤ)=t+((p^k:ℕ):ℤ)*i) →
      ∃ E ⊆ A,E.card ≤ P.natDegree ∧
        A ⊆ E.biUnion fun z => row z M (dilation P*H) := by
  have qp := pow_pos hp.pos k
  obtain ⟨M,h⟩ := step_exists hd qp
  refine ⟨M,h.1,h.2.1,?_⟩
  intro t H A sub
  simpa only [Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_one] using
    pullback hd qp h (progressionDemo qp sub)

theorem primePowerIntegerDemo (hd : 0 < P.natDegree) (hp : p.Prime) (hk : 0 < k)
    {S : Finset ℤ} (sub : ∀ x ∈ S,∃ i : ℤ,i.natAbs < H^P.natDegree ∧
      P.eval x=t+((p^k:ℕ):ℤ)*i) :
    S.card ≤ 2*P.natDegree^2*H := by
  have qp := pow_pos hp.pos k
  have fit (x) (hx : x ∈ S) :
      ((p^k:ℕ):ℤ) ∣ P.eval x-t ∧ (P.eval x-t).natAbs < p^k*H^P.natDegree := by
    obtain ⟨i,hi,eq⟩ := sub x hx
    rw [eq,add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast]
    exact ⟨dvd_mul_right ..,Nat.mul_lt_mul_of_pos_left hi qp⟩
  apply (progression_count hd qp fit).trans_eq
  rw [Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_one]
  ring

end GoldbachCircleToolkit.PolynomialProgressionPreimageDemo
