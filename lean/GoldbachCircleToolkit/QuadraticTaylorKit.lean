/-
Construct an étale parameter chart for a quadratic algebra by square-zero Taylor lifting.
Main results include QuadraticTaylor.taylor, QuadraticTaylor.represent, QuadraticTaylor.implicit_lift, QuadraticTaylor.chart_et.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

namespace GoldbachCircleToolkit

section
namespace QuadraticTaylor
variable {R A T B S : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B] [CommRing S]

abbrev Q {B : Type} (a b : B) := QuadraticAlgebra B a b
abbrev inc (a b : B) : B →+* Q a b := algebraMap B _
abbrev rt (a b : B) : Q a b := QuadraticAlgebra.omega

def Sol (base : R →+* A) (γ G : A) (e : R →+* T) (t : T) (α : T →+* B)
    (a b : B) (F : A →+* Q a b) : Prop :=
  (∀ r, F (base r) = inc a b (α (e r))) ∧ F γ = rt a b ∧ F G = inc a b (α t)

def Accept (α : T →+* B) (a b : B) (F : A →+* Q a b) (s : T →+* S)
    (u v : S) (f : A →+* Q u v) (φ : B →+* S) : Prop :=
  (∀ t, φ (α t) = s t) ∧ φ a = u ∧ φ b = v ∧
    ∀ x, (f x).re = φ (F x).re ∧ (f x).im = φ (F x).im

def Universal (base : R →+* A) (γ G : A) (e : R →+* T) (t : T) (α : T →+* B)
    (a b : B) (F : A →+* Q a b) : Prop :=
  Sol base γ G e t α a b F ∧ ∀ (S : Type) [CommRing S] (s : T →+* S)
    (u v : S) (f : A →+* Q u v), Sol base γ G e t s u v f →
    ∃! φ : B →+* S, Accept α a b F s u v f φ

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {B S : Type} [CommRing B] [CommRing S] {a b : B} {u v : S}

/-- Transport Mathlib's coefficient map along the two parameter equalities.
The copy keeps both coordinate projections computable by reduction. -/
def push (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) : Q a b →+* Q u v :=
  let m : Q a b →+* Q u v := ha ▸ hb ▸ QuadraticAlgebra.mapRingHom φ a b
  m.copy (fun x => ⟨φ x.re, φ x.im⟩) (by subst u v; rfl)

private theorem push_re (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : Q a b) :
    (push φ ha hb x).re = φ x.re := rfl

private theorem push_im (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : Q a b) :
    (push φ ha hb x).im = φ x.im := rfl

private theorem push_inc (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : B) :
    push φ ha hb (inc a b x) = inc u v (φ x) := by
  ext <;> simp [push_re, push_im, inc]

theorem push_sq (φ : B →+* S) (ha : φ a = u) (hb : φ b = v)
    (h2 : ∀ x y, φ x = 0 → φ y = 0 → x*y = 0) :
    ∀ x y, push φ ha hb x = 0 → push φ ha hb y = 0 → x*y = 0 := by
  intro x y hx hy
  have hxr : φ x.re = 0 := congrArg QuadraticAlgebra.re hx
  have hxi : φ x.im = 0 := congrArg QuadraticAlgebra.im hx
  have hyr : φ y.re = 0 := congrArg QuadraticAlgebra.re hy
  have hyi : φ y.im = 0 := congrArg QuadraticAlgebra.im hy
  ext <;> simp [mul_assoc,h2 _ _ hxr hyr,h2 _ _ hxi hyi,h2 _ _ hxr hyi,h2 _ _ hxi hyr]

end QuadraticTaylor
end

section
namespace QuadraticTaylor
variable {R A T B S : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B] [CommRing S]
abbrev Dual (B : Type) [CommRing B] := Q (0 : B) 0
abbrev Thick (a b : B) := Q (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)
abbrev ct (a b : B) := (inc (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)).comp (inc 0 0)
abbrev gen (a b : B) := rt (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)

def line (B : Type) [CommRing B] : Dual B →+* B where
  toFun x := x.re
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := rfl
  map_mul' x y := by simp

abbrev trunc (a b : B) : Thick a b →+* Q a b :=
  push (line B) (a := (⟨a,1⟩ : Dual B)) (b := (⟨b,0⟩ : Dual B)) rfl rfl

def slope {a b : B} (x : Thick a b) : Q a b := ⟨x.re.im,x.im.im⟩

def Taylor (base : R →+* A) (γ : A) (ρ : R →+* B) (a b : B)
    (F : A →+* Q a b) (D : A →+* Thick a b) : Prop :=
  (∀ r, D (base r) = ct a b (ρ r)) ∧ D γ = gen a b ∧ ∀ x, trunc a b (D x) = F x

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {B S : Type} [CommRing B] [CommRing S]

def defect (a b : B) (φ : B →+* S) (z : S) := z^2 - φ a - φ b * z

private def qeval (a b : B) (φ : B →+* S) (z : S) (h : defect a b φ z = 0) :
    Q a b →+* S where
  toFun x := φ x.re + φ x.im * z
  map_one' := by
    change φ 1 + φ 0 * z = 1
    simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    have hz : z^2 = φ b * z + φ a := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
    simp
    calc
      _ = φ x.re * φ y.re + (φ x.re * φ y.im + φ x.im * φ y.re) * z +
          φ x.im * φ y.im * z^2 := by rw [hz]; ring
      _ = _ := by ring

private theorem qeval_apply (a b : B) (φ : B →+* S) (z : S) (h : defect a b φ z = 0)
    (x : Q a b) : qeval a b φ z h x = φ x.re + φ x.im * z := rfl

def evalT (a b : B) (φ : B →+* S) (z : S)
    (h : defect a b φ z * defect a b φ z = 0) : Thick a b →+* S :=
  qeval (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)
    (qeval 0 0 φ (defect a b φ z) (by
      rw [defect, map_zero, sub_zero, zero_mul, sub_zero, pow_two, h])) z
    (by simp [defect, qeval_apply]; ring)

theorem evalT_apply (a b : B) (φ : B →+* S) (z : S)
    (h : defect a b φ z * defect a b φ z = 0) (x : Thick a b) :
    evalT a b φ z h x =
      (φ x.re.re + φ x.im.re * z) + (φ x.re.im + φ x.im.im * z) * defect a b φ z := by
  simp only [evalT, qeval_apply]
  ring

theorem evalT_ct (a b : B) (φ : B →+* S) (z : S)
    (h : defect a b φ z * defect a b φ z = 0) (x : B) :
    evalT a b φ z h (ct a b x) = φ x := by
  rw [evalT_apply]
  change (φ x + φ 0 * z) + (φ 0 + φ 0 * z) * defect a b φ z = φ x
  simp

theorem evalT_gen (a b : B) (φ : B →+* S) (z : S)
    (h : defect a b φ z * defect a b φ z = 0) :
    evalT a b φ z h (gen a b) = z := by
  rw [evalT_apply]
  change (φ 0 + φ 1 * z) + (φ 0 + φ 0 * z) * defect a b φ z = z
  simp

end QuadraticTaylor
end

section
namespace QuadraticTaylor

private theorem lift_et {R A B S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
    (p : R →+* A) (hp : p.Etale) (π : B →+* S) (hs : Function.Surjective π)
    (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0) (b : R →+* B) (f : A →+* S)
    (hc : ∀ r, f (p r) = π (b r)) :
    ∃! g : A →+* B, (∀ r, g (p r) = b r) ∧ (∀ a, π (g a) = f a) := by
  let := p.toAlgebra
  let := b.toAlgebra
  let := (π.comp b).toAlgebra
  have : Algebra.Etale R A := hp
  let P : B →ₐ[R] S := ⟨π, fun _ => rfl⟩
  let F : A →ₐ[R] S := ⟨f, hc⟩
  let I := RingHom.ker π
  have hI : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff]
    exact Ideal.mul_le.mpr fun x hx y hy => h2 x y hx hy
  let e : (B ⧸ I) ≃ₐ[R] S := Ideal.quotientKerAlgEquivOfSurjective (f := P) hs
  have hbij := Algebra.FormallyEtale.comp_bijective R A I hI
  obtain ⟨G, hG⟩ := hbij.2 (e.symm.toAlgHom.comp F)
  have he (a : A) : π (G a) = f a := by
    exact (congrArg e (AlgHom.congr_fun hG a)).trans (e.apply_symm_apply (F a))
  refine ⟨G.toRingHom, ⟨G.commutes, he⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  let G' : A →ₐ[R] B := ⟨g, hg⟩
  have h : G' = G := by
    apply hbij.1
    apply AlgHom.ext
    intro a
    apply e.injective
    exact (hg' a).trans (he a).symm
  exact congrArg AlgHom.toRingHom h

private theorem et_of_lift {R A : Type} [CommRing R] [CommRing A]
    (p : R →+* A) (hf : p.FinitePresentation)
    (h : ∀ (B S : Type) [CommRing B] [CommRing S] (π : B →+* S),
      Function.Surjective π → (∀ x y, π x = 0 → π y = 0 → x*y = 0) →
      ∀ (b : R →+* B) (f : A →+* S), (∀ r, f (p r) = π (b r)) →
      ∃! g : A →+* B, (∀ r, g (p r) = b r) ∧ (∀ a, π (g a) = f a)) : p.Etale := by
  let := p.toAlgebra
  change Algebra.Etale R A
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, hf⟩
  intro B _ _ I hI
  apply (Function.bijective_iff_existsUnique _).mpr
  intro f
  have h2 : ∀ x y, Ideal.Quotient.mk I x = 0 → Ideal.Quotient.mk I y = 0 → x*y = 0 := by
    intro x y hx hy
    have he : x * y ∈ I * I := Ideal.mul_mem_mul
      (Ideal.Quotient.eq_zero_iff_mem.mp hx) (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    rw [← sq, hI] at he
    exact he
  obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := h B (B ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective h2
    (algebraMap R B) f.toRingHom f.commutes
  refine ⟨⟨g, hg⟩, AlgHom.ext hg', ?_⟩
  intro G hG
  have h' := hu G.toRingHom ⟨G.commutes, AlgHom.congr_fun hG⟩
  exact AlgHom.ext (fun a => DFunLike.congr_fun h' a)

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {R A B S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]

theorem lift_p (p : Polynomial R →+* A) (hp : p.Etale) (π : B →+* S)
    (hs : Function.Surjective π) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (ρ : R →+* B) (z : B) (f : A →+* S)
    (hc : ∀ r, f (p (Polynomial.C r)) = π (ρ r)) (hx : f (p Polynomial.X) = π z) :
    ∃! g : A →+* B, (∀ r, g (p (Polynomial.C r)) = ρ r) ∧ g (p Polynomial.X) = z ∧
      (∀ a, π (g a) = f a) := by
  let b := Polynomial.eval₂RingHom ρ z
  have hb (r : R) : b (Polynomial.C r) = ρ r := Polynomial.eval₂_C ..
  have hbX : b Polynomial.X = z := Polynomial.eval₂_X ..
  have he : f.comp p = π.comp b := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.comp_apply, hb, hc]
    · rw [RingHom.comp_apply, RingHom.comp_apply, hbX, hx]
  obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := lift_et p hp π hs h2 b f (RingHom.congr_fun he)
  refine ⟨g, ⟨fun r => (hg _).trans (hb r), (hg _).trans hbX, hg'⟩, ?_⟩
  rintro g' ⟨hc', hx', h'⟩
  have he' : g'.comp p = b :=
    Polynomial.ringHom_ext (fun r => (hc' r).trans (hb r).symm) (hx'.trans hbX.symm)
  exact hu g' ⟨RingHom.congr_fun he', h'⟩

theorem taylor (p : Polynomial R →+* A) (hp : p.Etale) (ρ : R →+* B)
    (a b : B) (F : A →+* Q a b)
    (hc : ∀ r, F (p (Polynomial.C r)) = inc a b (ρ r)) (hx : F (p Polynomial.X) = rt a b) :
    ∃! D : A →+* Thick a b, Taylor (p.comp Polynomial.C) (p Polynomial.X) ρ a b F D := by
  have hs : Function.Surjective (line B) := fun y => ⟨⟨y,0⟩,rfl⟩
  have h2 : ∀ x y, line B x = 0 → line B y = 0 → x*y = 0 := by
    intro x y hx hy
    change x.re = 0 at hx
    change y.re = 0 at hy
    ext <;> simp [hx,hy]
  refine lift_p p hp (trunc a b) (QuadraticAlgebra.mapRingHom_surjective (line B) (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B) hs) (push_sq (line B) _ _ h2)
    ((ct a b).comp ρ) (gen a b) F ?_ ?_
  · intro r
    rw [hc]
    rfl
  · rw [hx]
    rfl

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {R A T B S : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B] [CommRing S]
    {a b : B} {u v : S}

def pushT (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) : Thick a b →+* Thick u v :=
  push (push φ (map_zero φ) (map_zero φ))
    (a := (⟨a,1⟩ : Dual B)) (b := (⟨b,0⟩ : Dual B))
    (u := (⟨u,1⟩ : Dual S)) (v := (⟨v,0⟩ : Dual S))
    (QuadraticAlgebra.ext ha (map_one φ)) (QuadraticAlgebra.ext hb (map_zero φ))

theorem slope_push (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : Thick a b) :
    slope (pushT φ ha hb x) = push φ ha hb (slope x) := rfl

theorem taylor_push {base : R →+* A} {γ : A} {ρ : R →+* B}
    {F : A →+* Q a b} {D : A →+* Thick a b}
    (h : Taylor base γ ρ a b F D) (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) :
    Taylor base γ (φ.comp ρ) u v ((push φ ha hb).comp F) ((pushT φ ha hb).comp D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    simp only [RingHom.comp_apply, h.1, pushT, ct, push_inc]
  · rw [RingHom.comp_apply, h.2.1]
    let ψ := push φ (a := 0) (b := 0) (map_zero φ) (map_zero φ)
    exact QuadraticAlgebra.ext (map_zero ψ) (map_one ψ)
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← h.2.2 x]
    rfl

theorem sol_push {base : R →+* A} {γ G : A} {e : R →+* T} {t : T}
    {α : T →+* B} {F : A →+* Q a b}
    (h : Sol base γ G e t α a b F) (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) :
    Sol base γ G e t (φ.comp α) u v ((push φ ha hb).comp F) := by
  exact ⟨fun r => by rw [RingHom.comp_apply, h.1, push_inc, RingHom.comp_apply],
    by rw [RingHom.comp_apply, h.2.1]; subst u v; exact QuadraticAlgebra.mapRingHom_omega φ a b,
    by rw [RingHom.comp_apply, h.2.2, push_inc, RingHom.comp_apply]⟩

end QuadraticTaylor
end

section
namespace QuadraticTaylor

open MvPolynomial

variable {R A T B S D : Type} [CommRing R] [CommRing A] [CommRing T]
  [CommRing B] [CommRing S] [CommRing D]

private def OpenSol (base : R →+* D) (e : R →+* T) (α : T →+* B)
    (a b : B) (F : D →+* Q a b) : Prop :=
  (∀ r, F (base r) = inc a b (α (e r))) ∧
  ∀ (S : Type) [CommRing S] (s : T →+* S) (u v : S) (f : D →+* Q u v),
    (∀ r, f (base r) = inc u v (s (e r))) → ∃! φ : B →+* S, Accept α a b F s u v f φ

private theorem free_poly (e : R →+* T) (n : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (α : T →+* B) (a b : B)
      (F : MvPolynomial (Fin n) R →+* Q a b), α.FinitePresentation ∧ OpenSol C e α a b F := by
  let I := Option (Fin n) × Bool
  let B := MvPolynomial I T
  let α : T →+* B := C
  let a : B := X (none, false)
  let b : B := X (none, true)
  let g : Fin n → Q a b := fun i => ⟨X (some i, false), X (some i, true)⟩
  let F : MvPolynomial (Fin n) R →+* Q a b := eval₂Hom ((inc a b).comp (α.comp e)) g
  have hF (r : R) : F (C r) = inc a b (α (e r)) := eval₂Hom_C _ _ _
  have hX (i : Fin n) : F (X i) = g i := eval₂Hom_X' _ _ _
  refine ⟨B,inferInstance,α,a,b,F,?_,hF,?_⟩
  · exact (RingHom.finitePresentation_algebraMap (A := T) (B := B)).mpr
      (by unfold B I; infer_instance)
  intro S _ s u v f hf
  let w : I → S := fun z => match z with
    | (none, false) => u
    | (none, true) => v
    | (some i, false) => (f (X i)).re
    | (some i, true) => (f (X i)).im
  let φ : B →+* S := eval₂Hom s w
  have hφ (t : T) : φ (α t) = s t := eval₂Hom_C _ _ _
  have hw (z : I) : φ (X z) = w z := eval₂Hom_X' _ _ _
  have ha : φ a = u := hw (none,false)
  have hb : φ b = v := hw (none,true)
  have he : f = (push φ ha hb).comp F := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [hf, RingHom.comp_apply, hF, push_inc, hφ]
    · intro i
      rw [RingHom.comp_apply, hX]
      exact QuadraticAlgebra.ext (hw (some i,false)).symm (hw (some i,true)).symm
  refine ⟨φ, ⟨hφ,ha,hb, fun x => QuadraticAlgebra.ext_iff.mp (DFunLike.congr_fun he x)⟩, ?_⟩
  rintro ψ ⟨hψ,hψa,hψb,hψf⟩
  apply MvPolynomial.ringHom_ext
  · intro t
    exact (hψ t).trans (hφ t).symm
  · intro z
    rw [hw]
    rcases z with ⟨_|i, _|_⟩
    · exact hψa
    · exact hψb
    · have h := (hψf (X i)).1.symm
      rw [hX] at h
      exact h
    · have h := (hψf (X i)).2.symm
      rw [hX] at h
      exact h

private theorem coord_cut (a b : B) (Z : Set (Q a b)) (hZ : Z.Finite) :
    ∃ (Y : Type) (_ : CommRing Y) (q : B →+* Y),
    Function.Surjective q ∧ q.FinitePresentation ∧
    ∀ (S : Type) [CommRing S] (ψ : B →+* S) (u v : S) (ha : ψ a = u) (hb : ψ b = v),
      RingHom.ker q ≤ RingHom.ker ψ ↔ ∀ z ∈ Z, push ψ ha hb z = 0 := by
  let J := Ideal.span (QuadraticAlgebra.re '' Z ∪ QuadraticAlgebra.im '' Z)
  refine ⟨B ⧸ J, inferInstance, Ideal.Quotient.mk J, Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · apply RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker]
    exact Submodule.fg_span ((hZ.image _).union (hZ.image _))
  intro S _ ψ u v ha hb
  rw [Ideal.mk_ker]
  unfold J
  rw [Ideal.span_le]
  constructor
  · intro he z hz
    exact QuadraticAlgebra.ext (he (Or.inl ⟨z,hz,rfl⟩)) (he (Or.inr ⟨z,hz,rfl⟩))
  · rintro he _ (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · exact congrArg QuadraticAlgebra.re (he z hz)
    · exact congrArg QuadraticAlgebra.im (he z hz)

private theorem descend (base : R →+* D) (e : R →+* T) (t : T)
    (α : T →+* B) (a b : B) (F : D →+* Q a b) (hα : α.FinitePresentation)
    (hF : OpenSol base e α a b F) (π : D →+* A) (hs : Function.Surjective π)
    (hker : (RingHom.ker π).FG) (γ G : A) :
    ∃ (Y : Type) (_ : CommRing Y) (β : T →+* Y) (c d : Y) (H : A →+* Q c d),
      β.FinitePresentation ∧ Universal (π.comp base) γ G e t β c d H := by
  obtain ⟨x,hx⟩ := hs γ
  obtain ⟨y,hy⟩ := hs G
  obtain ⟨E,hE,he⟩ := Submodule.fg_def.mp hker
  change Ideal.span E = RingHom.ker π at he
  let Z : Set (Q a b) := F '' E ∪ {F x - rt a b, F y - inc a b (α t)}
  have hZ : Z.Finite := (hE.image _).union (Set.finite_insert.mpr (Set.finite_singleton _))
  obtain ⟨Y,_,q,hq,hfin,hcut⟩ := coord_cut a b Z hZ
  let L : Q a b →+* Q (q a) (q b) := push q rfl rfl
  have hL : ∀ z ∈ Z, L z = 0 := (hcut Y q _ _ rfl rfl).mp le_rfl
  have hle : RingHom.ker π ≤ RingHom.ker (L.comp F) := by
    rw [← he, Ideal.span_le]
    exact fun z hz => hL (F z) (Or.inl ⟨z,hz,rfl⟩)
  let H : A →+* Q (q a) (q b) := π.liftOfSurjective hs ⟨L.comp F,hle⟩
  have hH (z : D) : H (π z) = L (F z) :=
    π.liftOfSurjective_comp_apply hs ⟨L.comp F,hle⟩ z
  refine ⟨Y,inferInstance,q.comp α,q a,q b,H,hfin.comp hα,⟨?_,?_,?_⟩,?_⟩
  · intro r
    rw [RingHom.comp_apply, hH, hF.1]
    exact push_inc q rfl rfl _
  · have h := hL (F x - rt a b) (Or.inr (by simp))
    rw [map_sub, sub_eq_zero] at h
    rw [← hx,hH,h]
    exact QuadraticAlgebra.mapRingHom_omega q a b
  · have h := hL (F y - inc a b (α t)) (Or.inr (by simp))
    rw [map_sub, sub_eq_zero] at h
    rw [← hy,hH,h]
    exact push_inc q rfl rfl _
  intro S _ s u v f hf
  obtain ⟨ψ,⟨hψ,ha,hb,hψf⟩,hu⟩ := hF.2 S s u v (f.comp π) hf.1
  have hv (z : D) : push ψ ha hb (F z) = f (π z) :=
    (QuadraticAlgebra.ext_iff.mpr (hψf z)).symm
  have hh : RingHom.ker q ≤ RingHom.ker ψ := by
    apply (hcut S ψ u v ha hb).mpr
    rintro z (⟨w,hw,rfl⟩ | hz)
    · have hπ : π w = 0 := RingHom.mem_ker.mp (he ▸ Ideal.subset_span hw)
      rw [hv, hπ, map_zero]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [map_sub, hv, hx, hf.2.1, sub_eq_zero]
        ext <;> simp [rt, push_re, push_im]
      · rw [map_sub,hv,hy,hf.2.2,push_inc,hψ,sub_self]
  let φ : Y →+* S := q.liftOfSurjective hq ⟨ψ,hh⟩
  have hφ (z : B) : φ (q z) = ψ z := q.liftOfSurjective_comp_apply hq ⟨ψ,hh⟩ z
  refine ⟨φ,⟨fun t => (hφ _).trans (hψ t),(hφ _).trans ha,(hφ _).trans hb,?_⟩,?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := hs z
    rw [hH]
    exact ⟨(hψf w).1.trans (hφ _).symm,(hψf w).2.trans (hφ _).symm⟩
  · rintro θ ⟨hθ,hθa,hθb,hθf⟩
    have hθq : θ.comp q = ψ := by
      apply hu
      refine ⟨hθ,hθa,hθb,?_⟩
      intro z
      have h := hθf (π z)
      rw [hH] at h
      exact h
    apply RingHom.ext
    intro z
    obtain ⟨w,rfl⟩ := hq z
    exact (DFunLike.congr_fun hθq w).trans (hφ w).symm

theorem represent (p : Polynomial R →+* A) (hp : p.Etale) (G : A) (e : R →+* T) (t : T) :
    ∃ (B : Type) (_ : CommRing B) (α : T →+* B) (a b : B) (F : A →+* Q a b),
      α.FinitePresentation ∧
        Universal (p.comp Polynomial.C) (p Polynomial.X) G e t α a b F := by
  let base := p.comp Polynomial.C
  have hp' := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hp).2.2
  have hC : (Polynomial.C : R →+* Polynomial R).FinitePresentation :=
    (RingHom.finitePresentation_algebraMap (A := R) (B := Polynomial R)).mpr inferInstance
  let := base.toAlgebra
  have : Algebra.FinitePresentation R A := hp'.comp hC
  obtain ⟨n,π,hπ,hker⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  have hbase : π.toRingHom.comp C = base := RingHom.ext (fun r => π.commutes r)
  obtain ⟨B,_,α,a,b,F,hα,hF⟩ := free_poly e n
  have hu := descend C e t α a b F hα hF π.toRingHom hπ hker (p Polynomial.X) G
  rw [hbase] at hu
  exact hu

end QuadraticTaylor
end

section
namespace QuadraticTaylor

private theorem unit_lift {C S : Type} [CommRing C] [CommRing S] (π : C →+* S)
    (hs : Function.Surjective π) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (x : C) (h : IsUnit (π x)) : IsUnit x := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨y,rfl⟩ := hs z
  have he : π (1 - x*y) = 0 := by rw [map_sub, map_one, map_mul, hz, sub_self]
  refine isUnit_iff_exists_inv.mpr ⟨y * (2 - x*y), ?_⟩
  calc
    x * (y * (2 - x*y)) = 1 - (1 - x*y)*(1 - x*y) := by ring
    _ = 1 := by rw [h2 _ _ he he, sub_zero]

theorem local_et {T B : Type} [CommRing T] [CommRing B] (α : T →+* B)
    (hf : α.FinitePresentation) (n : B)
    (h : ∀ (C S : Type) [CommRing C] [CommRing S] (π : C →+* S),
      Function.Surjective π → (∀ x y, π x = 0 → π y = 0 → x*y = 0) →
      ∀ (s : T →+* C) (φ : B →+* S), (∀ t, φ (α t) = π (s t)) →
      IsUnit (φ n) → ∃! g : B →+* C, (∀ t, g (α t) = s t) ∧ (∀ x, π (g x) = φ x)) :
    ((algebraMap B (Localization.Away n)).comp α).Etale := by
  let j := algebraMap B (Localization.Away n)
  have hj : j.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation n)
  apply et_of_lift _ (hj.comp hf)
  intro C S _ _ π hs h2 s φ hφ
  have hn : IsUnit (j n) := IsLocalization.Away.algebraMap_isUnit n
  obtain ⟨g,⟨hg,hgπ⟩,hu⟩ := h C S π hs h2 s (φ.comp j) hφ (hn.map φ)
  have hgn : IsUnit (g n) := unit_lift π hs h2 _ (by rw [hgπ]; exact hn.map φ)
  let G : Localization.Away n →+* C := IsLocalization.Away.lift n hgn
  have hG (x : B) : G (j x) = g x := IsLocalization.Away.lift_eq n hgn x
  have hGπ : π.comp G = φ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers n)
    exact RingHom.ext fun x => (congrArg π (hG x)).trans (hgπ x)
  refine ⟨G,⟨fun t => (hG _).trans (hg t), DFunLike.congr_fun hGπ⟩,?_⟩
  rintro F ⟨hF,hFπ⟩
  have he : F.comp j = g := hu _ ⟨hF, fun x => hFπ (j x)⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers n)
  exact he.trans (RingHom.ext hG).symm

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {B S : Type} [CommRing B] [CommRing S]

private theorem adjust_defect (a b p q : B) :
    defect a b (inc p q) (rt p q) = (⟨p-a,q-b⟩ : Q p q) := by
  ext <;> simp [defect, inc, rt, pow_two]

theorem defsq (π : B →+* S) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (a b p q : B) (ha : π p = π a) (hb : π q = π b) :
    defect a b (inc p q) (rt p q) * defect a b (inc p q) (rt p q) = 0 := by
  rw [adjust_defect]
  apply push_sq π ha hb h2 <;> ext <;> simp [push_re, push_im, ha, hb]

def adjust (π : B →+* S) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (a b p q : B) (ha : π p = π a) (hb : π q = π b) : Thick a b →+* Q p q :=
  evalT a b (inc p q) (rt p q) (defsq π h2 a b p q ha hb)

private theorem adjust_coords (π : B →+* S) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (a b p q : B) (ha : π p = π a) (hb : π q = π b) (x : Thick a b) :
    adjust π h2 a b p q ha hb x =
      (let y := trunc a b x + slope x * (⟨p-a,q-b⟩ : Q a b)
       (⟨y.re, y.im⟩ : Q p q)) := by
  have h : π (x.im.im * (q-b)) = 0 := by simp [hb]
  have hp : p * (x.im.im * (q-b)) = a * (x.im.im * (q-b)) := by
    rw [← sub_eq_zero, ← sub_mul]
    exact h2 _ _ (by simp [ha]) h
  have hq : q * (x.im.im * (q-b)) = b * (x.im.im * (q-b)) := by
    rw [← sub_eq_zero, ← sub_mul]
    exact h2 _ _ (by simp [hb]) h
  rw [adjust, evalT_apply, adjust_defect]
  ext <;> simp [inc, rt, slope, mul_assoc, hp, hq] <;> rfl

theorem adjust_ok (π : B →+* S) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (a b p q : B) (ha : π p = π a) (hb : π q = π b) (x : Thick a b) (z : B) :
    adjust π h2 a b p q ha hb x = inc p q z ↔
      trunc a b x + slope x * (⟨p-a,q-b⟩ : Q a b) = inc a b z := by
  rw [adjust_coords, QuadraticAlgebra.ext_iff, QuadraticAlgebra.ext_iff]
  rfl

theorem adjust_red (π : B →+* S) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (a b p q : B) (ha : π p = π a) (hb : π q = π b) (x : Thick a b) :
    π (adjust π h2 a b p q ha hb x).re = π (trunc a b x).re ∧
    π (adjust π h2 a b p q ha hb x).im = π (trunc a b x).im := by
  rw [adjust_coords]
  simp [ha, hb]

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {R A C S : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing S]
    {u v : S}

def Above (p : Polynomial R →+* A) (ρ : R →+* C) (π : C →+* S)
    (f : A →+* Q u v) {a b : C} (ha : π a = u) (hb : π b = v)
    (F : A →+* Q a b) : Prop :=
  (∀ r, F (p (Polynomial.C r)) = inc a b (ρ r)) ∧ F (p Polynomial.X) = rt a b ∧
    ∀ x, push π ha hb (F x) = f x

theorem above_exists (p : Polynomial R →+* A) (hp : p.Etale) (ρ : R →+* C) (π : C →+* S)
    (hs : Function.Surjective π) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (f : A →+* Q u v)
    (hc : ∀ r, f (p (Polynomial.C r)) = inc u v (π (ρ r)))
    (hx : f (p Polynomial.X) = rt u v)
    {a b : C} (ha : π a = u) (hb : π b = v) :
    ∃! F : A →+* Q a b, Above p ρ π f ha hb F := by
  refine lift_p p hp (push π ha hb) (by subst u v; exact QuadraticAlgebra.mapRingHom_surjective π a b hs) (push_sq _ _ _ h2)
    ((inc a b).comp ρ) (rt a b) f ?_ ?_
  · intro r
    rw [hc, RingHom.comp_apply, push_inc]
  · rw [hx]
    subst u v
    exact (QuadraticAlgebra.mapRingHom_omega π a b).symm

theorem above_translate (p : Polynomial R →+* A) (hp : p.Etale) (ρ : R →+* C)
    (π : C →+* S) (hs : Function.Surjective π)
    (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (f : A →+* Q u v) (hc : ∀ r, f (p (Polynomial.C r)) = inc u v (π (ρ r)))
    (hx : f (p Polynomial.X) = rt u v)
    {a b : C} (ha : π a = u) (hb : π b = v) {F : A →+* Q a b}
    (hF : Above p ρ π f ha hb F) {D : A →+* Thick a b}
    (hD : Taylor (p.comp Polynomial.C) (p Polynomial.X) ρ a b F D)
    {m n : C} (hm : π m = u) (hn : π n = v) {L : A →+* Q m n}
    (hL : Above p ρ π f hm hn L) (G : A) (z : C) :
    L G = inc m n z ↔ F G + slope (D G) * (⟨m-a,n-b⟩ : Q a b) = inc a b z := by
  let w := adjust π h2 a b m n (hm.trans ha.symm) (hn.trans hb.symm)
  have hw : Above p ρ π f hm hn (w.comp D) := by
    refine ⟨?_, ?_, ?_⟩
    · intro r
      change w (D ((p.comp Polynomial.C) r)) = _
      rw [hD.1]
      exact evalT_ct _ _ _ _ _ _
    · rw [RingHom.comp_apply, hD.2.1]
      exact evalT_gen _ _ _ _ _
    · intro x
      rw [RingHom.comp_apply, ← hF.2.2 x, ← hD.2.2 x]
      have h := adjust_red π h2 a b m n (hm.trans ha.symm) (hn.trans hb.symm) (D x)
      exact QuadraticAlgebra.ext h.1 h.2
  have he := (above_exists p hp ρ π hs h2 f hc hx hm hn).unique hL hw
  rw [he, RingHom.comp_apply, ← hD.2.2 G]
  exact adjust_ok π h2 a b m n (hm.trans ha.symm) (hn.trans hb.symm) (D G) z

private theorem linear_correction {E : Type} [CommRing E] (x h z : E) (hh : IsUnit h) :
    ∃! d, x + h*d = z := by
  obtain ⟨w,rfl⟩ := hh
  refine ⟨↑w⁻¹ * (z-x), ?_, ?_⟩
  · dsimp only
    rw [← mul_assoc, Units.mul_inv, one_mul]
    abel
  · intro d hd
    rw [← hd, add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]

end QuadraticTaylor
end

section
namespace QuadraticTaylor

variable {R A C S : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing S]
    {u v : S}

/-- The invertible derivative in the rank-two algebra gives a unique correction
    of both coefficients, even over a nonreduced base. -/
theorem implicit_lift (p : Polynomial R →+* A) (hp : p.Etale) (G : A)
    (ρ : R →+* C) (z : C) (π : C →+* S) (hs : Function.Surjective π)
    (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (f : A →+* Q u v) (hc : ∀ r, f (p (Polynomial.C r)) = inc u v (π (ρ r)))
    (hx : f (p Polynomial.X) = rt u v) (hg : f G = inc u v (π z))
    (D₀ : A →+* Thick u v)
    (hD₀ : Taylor (p.comp Polynomial.C) (p Polynomial.X) (π.comp ρ) u v f D₀)
    (hunit : IsUnit (slope (D₀ G))) :
    ∃ (m n : C) (hm : π m = u) (hn : π n = v) (L : A →+* Q m n),
      Above p ρ π f hm hn L ∧ L G = inc m n z ∧
      ∀ (r s : C) (hr : π r = u) (ht : π s = v) (H : A →+* Q r s),
        Above p ρ π f hr ht H → H G = inc r s z → r = m ∧ s = n := by
  obtain ⟨a,ha⟩ := hs u
  obtain ⟨b,hb⟩ := hs v
  obtain ⟨F,hF,_⟩ := above_exists p hp ρ π hs h2 f hc hx ha hb
  obtain ⟨D,hD,_⟩ := taylor p hp ρ a b F hF.1 hF.2.1
  have hred : (push π ha hb).comp F = f := RingHom.ext hF.2.2
  have hjet := taylor_push hD π ha hb
  rw [hred] at hjet
  have he := (taylor p hp (π.comp ρ) u v f hc hx).unique hjet hD₀
  have hu : IsUnit (slope (D G)) := by
    apply unit_lift (push π ha hb) (by subst u v; exact QuadraticAlgebra.mapRingHom_surjective π a b hs) (push_sq _ _ _ h2)
    rw [← slope_push]
    change IsUnit (slope (((pushT π ha hb).comp D) G))
    rw [he]
    exact hunit
  obtain ⟨d,hd,huniq⟩ := linear_correction (F G) (slope (D G)) (inc a b z) hu
  have hd0 : push π ha hb d = 0 := by
    have hh := congrArg (push π ha hb) hd
    simp only [map_add, map_mul, hF.2.2, hg, push_inc] at hh
    apply (linear_correction (inc u v (π z)) (push π ha hb (slope (D G)))
      (inc u v (π z)) (hu.map (push π ha hb))).unique hh
    rw [mul_zero,add_zero]
  have hdr : π d.re = 0 := congrArg QuadraticAlgebra.re hd0
  have hdi : π d.im = 0 := congrArg QuadraticAlgebra.im hd0
  have hm : π (a+d.re) = u := by rw [map_add,hdr,add_zero,ha]
  have hn : π (b+d.im) = v := by rw [map_add,hdi,add_zero,hb]
  obtain ⟨L,hL,_⟩ := above_exists p hp ρ π hs h2 f hc hx hm hn
  refine ⟨_,_,hm,hn,L,hL,?_,?_⟩
  · apply (above_translate p hp ρ π hs h2 f hc hx ha hb hF hD hm hn hL G z).mpr
    rw [add_sub_cancel_left,add_sub_cancel_left]
    exact hd
  · intro r s hr ht H hH hG
    have hd' := huniq _ ((above_translate p hp ρ π hs h2 f hc hx ha hb hF hD
      hr ht hH G z).mp hG)
    have h₁ : r - a = d.re := congrArg QuadraticAlgebra.re hd'
    have h₂ : s - b = d.im := congrArg QuadraticAlgebra.im hd'
    rw [← h₁, ← h₂, add_sub_cancel, add_sub_cancel]
    exact ⟨rfl,rfl⟩

end QuadraticTaylor
end

section
namespace QuadraticTaylor

theorem chart_et {R A : Type} [CommRing R] [CommRing A]
    (p : Polynomial R →+* A) (hp : p.Etale) (G : A)
    {T B : Type} [CommRing T] [CommRing B]
    (e : R →+* T) (t : T) (α : T →+* B) (a b : B) (F : A →+* Q a b)
    (hfp : α.FinitePresentation)
    (hu : Universal (p.comp Polynomial.C) (p Polynomial.X) G e t α a b F)
    (D : A →+* Thick a b)
    (hD : Taylor (p.comp Polynomial.C) (p Polynomial.X) (α.comp e) a b F D) :
    ((algebraMap B (Localization.Away (QuadraticAlgebra.norm (slope (D G))))).comp α).Etale := by
  apply local_et α hfp
  intro C S _ _ π hs h2 s φ hc hn
  let f := (push φ (a := a) (b := b) rfl rfl).comp F
  let d := (pushT φ (a := a) (b := b) rfl rfl).comp D
  have he : φ.comp α = π.comp s := RingHom.ext hc
  have hsol : Sol (p.comp Polynomial.C) (p Polynomial.X) G e t (π.comp s) (φ a) (φ b) f := by
    rw [← he]
    exact sol_push hu.1 φ rfl rfl
  have hd : Taylor (p.comp Polynomial.C) (p Polynomial.X)
      (π.comp (s.comp e)) (φ a) (φ b) f d := by
    change Taylor _ _ ((π.comp s).comp e) _ _ _ _
    rw [← he]
    exact taylor_push hD φ rfl rfl
  have hw : IsUnit (slope (d G)) := by
    unfold d
    rw [RingHom.comp_apply, slope_push, QuadraticAlgebra.isUnit_iff_norm_isUnit]
    change IsUnit (QuadraticAlgebra.norm (QuadraticAlgebra.mapRingHom φ a b (slope (D G))))
    rw [QuadraticAlgebra.norm_mapRingHom]
    exact hn
  obtain ⟨m,n,hm,hn',L,hL,hG,uniq⟩ := implicit_lift p hp G (s.comp e) (s t) π hs h2
    f hsol.1 hsol.2.1 hsol.2.2 d hd hw
  have hL' : Sol (p.comp Polynomial.C) (p Polynomial.X) G e t s m n L :=
    ⟨hL.1,hL.2.1,hG⟩
  obtain ⟨g,hg,hgu⟩ := hu.2 C s m n L hL'
  have hpg : π.comp g = φ := by
    apply (hu.2 S (π.comp s) (φ a) (φ b) f hsol).unique
    · refine ⟨fun y => congrArg π (hg.1 y), (congrArg π hg.2.1).trans hm,
        (congrArg π hg.2.2.1).trans hn', ?_⟩
      intro y
      have hy := hL.2.2 y
      exact ⟨(congrArg QuadraticAlgebra.re hy).symm.trans
        (congrArg π (hg.2.2.2 y).1), (congrArg QuadraticAlgebra.im hy).symm.trans
        (congrArg π (hg.2.2.2 y).2)⟩
    · exact ⟨hc,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  refine ⟨g,⟨hg.1,RingHom.congr_fun hpg⟩,?_⟩
  rintro j ⟨hj,hjπ⟩
  have hjs : j.comp α = s := RingHom.ext hj
  have aux (r w : C) (hr : j a = r) (hw' : j b = w)
      (hr' : π r = φ a) (hw'' : π w = φ b) :
      Above p (s.comp e) π f hr' hw'' ((push j hr hw').comp F) ∧
        ((push j hr hw').comp F) G = inc r w (s t) := by
    have hu' := sol_push hu.1 j hr hw'
    rw [hjs] at hu'
    refine ⟨⟨hu'.1,hu'.2.1,fun x => ?_⟩,hu'.2.2⟩
    exact QuadraticAlgebra.ext (hjπ _) (hjπ _)
  have hl := aux _ _ rfl rfl (hjπ a) (hjπ b)
  obtain ⟨ha,hb⟩ := uniq _ _ (hjπ a) (hjπ b) _ hl.1 hl.2
  have he' := (above_exists p hp (s.comp e) π hs h2 f hsol.1 hsol.2.1 hm hn').unique
    hL (aux _ _ ha hb hm hn').1
  apply hgu
  refine ⟨hj,ha,hb,fun y => ?_⟩
  rw [he']
  exact ⟨rfl,rfl⟩

end QuadraticTaylor
end

end GoldbachCircleToolkit
