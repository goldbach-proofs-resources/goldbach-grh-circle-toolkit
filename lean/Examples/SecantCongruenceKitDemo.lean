import GoldbachCircleToolkit.SecantCongruenceKit

/-!
# Two uses of the polynomial difference list

A quadratic gives a unique residue for every additional polynomial
on a squarefree modulus coprime to twice its leading coefficient.
A monic cubic modulo 25 gives at most two residues modulo 5.
-/

open Finset Polynomial

namespace GoldbachCircleToolkit.SecantCongruenceDemo

open SecantCongruence

variable {Q : ℤ[X]} {n : ℕ} {h t a b c d : ℤ}

theorem quadratic_transfer (deg : Q.natDegree = 2) (np : 0 < n)
    (sf : Squarefree n) (good : n.Coprime (2*Q.leadingCoeff.natAbs))
    (lin : a-b ≡ h [ZMOD (n:ℤ)]) (pol : Q.eval a-Q.eval b ≡ t [ZMOD (n:ℤ)])
    (lin' : c-d ≡ h [ZMOD (n:ℤ)]) (pol' : Q.eval c-Q.eval d ≡ t [ZMOD (n:ℤ)])
    (F : ℤ[X]) : F.eval a-F.eval b ≡ F.eval c-F.eval d [ZMOD (n:ℤ)] := by
  have step := squarefree_spacing (Q:=Q) (by omega) sf (by rwa [deg])
  have bound := residues_card (by omega) np step F h t
  rw [deg,show 2-1=1 by decide,one_pow] at bound
  exact card_le_one.mp bound _ (residues_mem np step F lin pol) _
    (residues_mem np step F lin' pol')

theorem two_classes_mod_five (deg : Q.natDegree = 3) (lc : Q.Monic)
    (h t : ℤ) (F : ℤ[X]) :
    ∃ A : Finset ℤ,A.card ≤ 2 ∧ ∀ a b : ℤ,a-b ≡ h [ZMOD 25] →
      Q.eval a-Q.eval b ≡ t [ZMOD 25] → (F.eval a-F.eval b) % 5 ∈ A := by
  have step : Spacing Q 25 5 := by
    refine ⟨by decide,?_⟩
    intro m hm
    rw [deg,lc.leadingCoeff,Int.natAbs_one,mul_one] at hm
    have dv := (show Nat.Coprime 25 3 by decide).dvd_of_dvd_mul_left hm
    exact (show Nat.Prime 5 by decide).dvd_of_dvd_pow ((show 5 ∣ 25 by decide).trans dv)
  have bound := residues_card (by omega) (by decide) step F h t
  rw [deg,show (25:ℕ).primeFactors.card=1 by
    rw [show (25:ℕ)=5^2 by decide,Nat.primeFactors_prime_pow (by decide) (by decide),card_singleton]] at bound
  exact ⟨_,bound,fun _ _ u v => residues_mem (by decide) step F u v⟩

end GoldbachCircleToolkit.SecantCongruenceDemo
