import Mathlib

/-!
# `QuadraticInertPrimeKit` --- the inert branch of the norm criterion

`QuadraticNormPrimeKit` proves that a **prime norm** forces a prime element in an arbitrary
quadratic order `Z[omega]`, `omega^2 = a + b*omega`.  It leaves open the other way a rational
prime can behave: when `p` is *inert* (the discriminant is not a square modulo `p`), the
rational prime `p` itself is a prime element, of norm `p^2`.  This kit closes that branch.

Main results:

* `prime_intCast_of_not_isSquare` --- if `p` is odd and `discr a b` is not a square in `ZMod p`,
  then `p`, viewed in `QuadraticAlgebra Z a b`, is prime.
* `mapRingHom_re_apply`, `mapRingHom_im_apply`, `mapRingHom_eq_zero_iff` --- the base-change
  map computed on the two coordinates, and the resulting characterisation of its kernel.

The proof needs **no** `NoZeroDivisors`, `IsDomain` or `IsCancelMulZero` instance on the
base-changed algebra: those are not available for `QuadraticAlgebra (ZMod p) a b` in current
Mathlib, so we use the structure projection `IsField.mul_inv_cancel` directly instead.
-/

namespace GoldbachCircleToolkit.QuadraticInertPrime

/-! ### The base-change map on coordinates -/

/-- `mapRingHom` 的实部投影（定义性等式）。 -/
theorem mapRingHom_re_apply {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a b : R) (z : QuadraticAlgebra R a b) :
    (QuadraticAlgebra.mapRingHom f a b z).re = f z.re := rfl

/-- `mapRingHom` 的虚部投影（定义性等式）。 -/
theorem mapRingHom_im_apply {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a b : R) (z : QuadraticAlgebra R a b) :
    (QuadraticAlgebra.mapRingHom f a b z).im = f z.im := rfl

/-- 由两个投影引理得到：`mapRingHom` 把 `z` 送到零当且仅当两个坐标都被 `f` 送到零。 -/
theorem mapRingHom_eq_zero_iff {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a b : R) (z : QuadraticAlgebra R a b) :
    QuadraticAlgebra.mapRingHom f a b z = 0 ↔ f z.re = 0 ∧ f z.im = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun t => t.re) h
      rwa [mapRingHom_re_apply] at this
    · have := congrArg (fun t => t.im) h
      rwa [mapRingHom_im_apply] at this
  · rintro ⟨h1, h2⟩
    apply QuadraticAlgebra.ext
    · rw [mapRingHom_re_apply]; exact h1
    · rw [mapRingHom_im_apply]; exact h2


/-- **Inert 素元判据**：若 `p` 在 `ℤ[ω]` 里 inert（判别式不是 `ZMod p` 中的平方），
则 `p` 本身是素元（范数 `p²` 分支）。

关键是直接用 `IsField.mul_inv_cancel`（结构投影，不需要 `NoZeroDivisors` 之类的实例，
本机 Mathlib 的 `QuadraticAlgebra (ZMod p)` 上没有那些实例链）。 -/
theorem prime_intCast_of_not_isSquare {a b : ℤ} (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h : ¬ IsSquare ((QuadraticAlgebra.discr a b : ℤ) : ZMod p)) :
    Prime ((p : ℤ) : QuadraticAlgebra ℤ a b) := by
  classical
  have hp : p.Prime := Fact.out
  have hpge : 2 ≤ p := hp.two_le
  have hpgeZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hpge
  -- `2 ≠ 0` in `ZMod p`
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℤ) : ZMod p) = 0 := by push_cast; exact h0
    have hd : (p : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0'
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hd
    omega
  have htwo : NeZero (2 : ZMod p) := ⟨h2ne⟩
  -- the discriminant, and inertness, pushed into `ZMod p`
  have hdiscr : QuadraticAlgebra.discr ((a : ℤ) : ZMod p) ((b : ℤ) : ZMod p)
      = ((QuadraticAlgebra.discr a b : ℤ) : ZMod p) := by
    simp only [QuadraticAlgebra.discr_def]
    push_cast
    ring
  have hIsField : IsField (QuadraticAlgebra (ZMod p) ((a : ℤ) : ZMod p) ((b : ℤ) : ZMod p)) :=
    (@QuadraticAlgebra.isField_iff_not_isSquare_discr (ZMod p) _ htwo
      ((a : ℤ) : ZMod p) ((b : ℤ) : ZMod p)).mpr (by rw [hdiscr]; exact h)
  -- `p` maps to zero under the base-change hom
  have hphi_p : QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b
      ((p : ℤ) : QuadraticAlgebra ℤ a b) = 0 := by
    apply QuadraticAlgebra.ext
    · rw [mapRingHom_re_apply]
      show ((p : ℤ) : ZMod p) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd p p).mpr (Int.dvd_refl (p : ℤ))
    · rw [mapRingHom_im_apply]
      show ((0 : ℤ) : ZMod p) = 0
      simp
  -- the kernel of the base change is exactly `(p)`
  have hker : ∀ x : QuadraticAlgebra ℤ a b,
      QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b x = 0 ↔
        ((p : ℤ) : QuadraticAlgebra ℤ a b) ∣ x := by
    intro x
    constructor
    · intro hx
      have hpx := hx
      rw [mapRingHom_eq_zero_iff] at hpx
      have h1 : ((x.re : ℤ) : ZMod p) = 0 := hpx.1
      have h2 : ((x.im : ℤ) : ZMod p) = 0 := hpx.2
      have hd1 : (p : ℤ) ∣ x.re := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re p).mp h1
      have hd2 : (p : ℤ) ∣ x.im := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im p).mp h2
      obtain ⟨u, hu⟩ := hd1
      obtain ⟨v, hv⟩ := hd2
      refine ⟨⟨u, v⟩, ?_⟩
      ext <;> simp [hu, hv]
    · rintro ⟨w, rfl⟩
      rw [map_mul, hphi_p, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · -- `(p : Q) ≠ 0`
    intro h0
    have hre : ((p : ℤ) : QuadraticAlgebra ℤ a b).re = 0 := by rw [h0]; rfl
    simp at hre
    omega
  · -- `(p : Q)` is not a unit: its norm is `p ^ 2`
    intro hu
    have hnu : IsUnit (QuadraticAlgebra.norm ((p : ℤ) : QuadraticAlgebra ℤ a b)) :=
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
    rw [QuadraticAlgebra.norm_intCast, Int.isUnit_iff] at hnu
    have hge : ((2 : ℕ) : ℤ) ≤ ((p : ℕ) : ℤ) := by exact_mod_cast hpge
    have h4 : (4 : ℤ) ≤ ((p : ℕ) : ℤ) ^ 2 := by nlinarith
    have hnu' : ((p : ℕ) : ℤ) ^ 2 = 1 ∨ ((p : ℕ) : ℤ) ^ 2 = -1 := by simpa using hnu
    rcases hnu' with h1 | h1 <;> nlinarith [h4, h1]
  · -- the divisibility property, via `IsField.mul_inv_cancel` (no typeclass detour)
    intro x y hxy
    have h0 : QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b x *
        QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b y = 0 := by
      rw [← map_mul, (hker (x * y)).mpr hxy]
    by_cases hx : QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b x = 0
    · exact Or.inl ((hker x).mp hx)
    · refine Or.inr ((hker y).mp ?_)
      obtain ⟨u, hu⟩ := hIsField.mul_inv_cancel hx
      have hz : u * (QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b x *
          QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b y) = 0 := by
        rw [h0, mul_zero]
      rw [← mul_assoc, mul_comm u (QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) a b x),
        hu, one_mul] at hz
      exact hz


end GoldbachCircleToolkit.QuadraticInertPrime
