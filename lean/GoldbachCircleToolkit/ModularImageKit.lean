import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.Ring

/-!
# Uniform annihilators for polynomial images of congruence roots

Given a nonzero univariate integer polynomial for each variable, fix
any multivariate integer polynomial. There is one nonzero univariate
integer polynomial annihilating all its values on simultaneous roots,
for every modulus at once. The modulus can be composite, zero or one.
No leading coefficient has to be a unit modulo the modulus.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.ModularImage

open Finset

open Polynomial

variable {A : Type} [CommRing A] {x y : A} {P : ℤ[X]}

/-- An integer multiple by a nonzero scalar is integral. This allows
torsion in the target ring and does not require a field of fractions. -/
def Scalable (x : A) := ∃ a : ℤ,a ≠ 0 ∧ IsIntegral ℤ (a • x)

theorem root_scalable (nz : P ≠ 0) (h : aeval x P = 0) : Scalable x :=
  ⟨P.leadingCoeff,leadingCoeff_ne_zero.mpr nz,isIntegral_leadingCoeff_smul P x h⟩

theorem scalable_add (hx : Scalable x) (hy : Scalable y) : Scalable (x+y) := by
  obtain ⟨a,ha,h⟩ := hx
  obtain ⟨b,hb,k⟩ := hy
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  rw [smul_add,mul_smul _ _ y,mul_comm a b,mul_smul]
  exact (h.zsmul b).add (k.zsmul a)

theorem scalable_mul (hx : Scalable x) (hy : Scalable y) : Scalable (x*y) := by
  obtain ⟨a,ha,h⟩ := hx
  obtain ⟨b,hb,k⟩ := hy
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  convert h.mul k using 1
  simp only [zsmul_eq_mul,Int.cast_mul]
  ring

theorem annihilator (hx : Scalable x) : ∃ F : ℤ[X],F ≠ 0 ∧ aeval x F=0 := by
  obtain ⟨a,ha,f,mon,van⟩ := hx
  refine ⟨f.comp (C a*X),?_,?_⟩
  · exact mt (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero ha)).mp mon.ne_zero
  rw [aeval_comp,map_mul,aeval_X,aeval_C,←Algebra.smul_def]
  exact van

variable {Γ ι : Type} (m : Γ → ℕ)

def residue (a : Γ → ℤ) : ∀ i,ZMod (m i) := fun i => (a i:ZMod (m i))

theorem at_residue (a : Γ → ℤ) (P : ℤ[X]) :
    aeval (residue m a) P=residue m (fun i => P.eval (a i)) := by
  funext i
  let f := Pi.evalAlgHom ℤ (fun j => ZMod (m j)) i
  change f (aeval (residue m a) P)=_
  rw [←aeval_algHom_apply]
  exact eval₂_at_apply (algebraMap ℤ (ZMod (m i))) (a i)

/-- A single polynomial works for an arbitrary indexed collection of
solutions, with different moduli permitted at every index. -/
theorem family {R : ι → ℤ[X]} (nz : ∀ i,R i ≠ 0) (x : Γ → ι → ℤ)
    (van : ∀ j i,(m j:ℤ) ∣ (R i).eval (x j i)) (p : MvPolynomial ι ℤ) :
    ∃ F : ℤ[X],F ≠ 0 ∧ ∀ j,(m j:ℤ) ∣ F.eval (MvPolynomial.eval (x j) p) := by
  have on (q : MvPolynomial ι ℤ) :
      Scalable (residue m (fun j => MvPolynomial.eval (x j) q)) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      have e : residue m (fun j => MvPolynomial.eval (x j) (MvPolynomial.C a)) =
          algebraMap ℤ (∀ j,ZMod (m j)) a := by
        funext j
        simp [residue]
      rw [e]
      exact ⟨1,one_ne_zero,by rw [one_smul];exact isIntegral_algebraMap⟩
    | add p q hp hq =>
      have e : residue m (fun j => MvPolynomial.eval (x j) (p+q)) =
          residue m (fun j => MvPolynomial.eval (x j) p) +
          residue m (fun j => MvPolynomial.eval (x j) q) := by
        funext j
        simp [residue]
      rw [e]
      exact scalable_add hp hq
    | mul_X p i hp =>
      have e : residue m (fun j => MvPolynomial.eval (x j) (p*MvPolynomial.X i)) =
          residue m (fun j => MvPolynomial.eval (x j) p) * residue m (fun j => x j i) := by
        funext j
        simp [residue]
      rw [e]
      apply scalable_mul hp
      apply root_scalable (nz i)
      erw [at_residue m (fun j => x j i) (R i)]
      exact funext fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (van j i)
  obtain ⟨F,hF,eq⟩ := annihilator (on p)
  erw [at_residue m (fun j => MvPolynomial.eval (x j) p) F] at eq
  exact ⟨F,hF,fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun eq j)⟩

/-- Choose the annihilator before the modulus and all the inputs. -/
theorem eliminate {R : ι → ℤ[X]} (nz : ∀ i,R i ≠ 0) (p : MvPolynomial ι ℤ) :
    ∃ F : ℤ[X],F ≠ 0 ∧ ∀ (n : ℕ) (y : ι → ℤ),
      (∀ i,(n:ℤ) ∣ (R i).eval (y i)) → (n:ℤ) ∣ F.eval (MvPolynomial.eval y p) := by
  let J := {a : ℕ × (ι → ℤ) // ∀ i,(a.1:ℤ) ∣ (R i).eval (a.2 i)}
  obtain ⟨F,hF,h⟩ := family (fun a : J => a.val.1) nz
    (fun a => a.val.2) (fun a => a.property) p
  exact ⟨F,hF,fun n y v => h ⟨(n,y),v⟩⟩

end GoldbachCircleToolkit.ModularImage
