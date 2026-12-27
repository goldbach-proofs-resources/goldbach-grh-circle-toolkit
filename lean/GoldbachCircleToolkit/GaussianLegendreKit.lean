/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import Mathlib

/-!
# Gaussian Legendre descent

A ternary diagonal quadratic form with Gaussian integer coefficients has a
nonzero integral zero if it has primitive zeros to all precisions away from
the prime above two. The proof uses Gaussian division, transferring local
zeros through the same transformations as the integral descent.
-/

namespace GoldbachCircleToolkit.GaussianLegendre

abbrev G := GaussianInt

/-- The local condition is expressed only in terms of divisibility. -/
def Local (A B : G) : Prop :=
  ∀ p : G, Prime p → ¬ p ∣ 2 → ∀ n : ℕ,
    ∃ x y z : G, ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) ∧ p ^ n ∣ x^2 - A*y^2 - B*z^2

/-- A nonzero integral solution, with no primitivity requirement. -/
def Soluble (A B : G) : Prop :=
  ∃ x y z : G, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ x^2 - A*y^2 = B*z^2

variable {A B C p : G}

theorem Local.swap (h : Local A B) : Local B A := by
  intro p hp ho n
  obtain ⟨x,y,z,h₀,h₁⟩ := h p hp ho n
  exact ⟨x,z,y,fun ⟨hx,hz,hy⟩ => h₀ ⟨hx,hy,hz⟩, by rwa [sub_right_comm]⟩

theorem Soluble.swap (h : Soluble A B) : Soluble B A := by
  obtain ⟨x,y,z,h₀,h₁⟩ := h
  exact ⟨x,z,y,fun ⟨hx,hz,hy⟩ => h₀ ⟨hx,hy,hz⟩, by linear_combination h₁⟩

private def size (x : G) : ℕ := x.norm.natAbs

private lemma size_mul (x y : G) : size (x*y) = size x * size y := by
  simp only [size, Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma size_pow (x : G) (n : ℕ) : size (x^n) = size x ^ n := by
  induction n with
  | zero => simp [size, Zsqrtd.norm_one]
  | succ n ih => rw [pow_succ, size_mul, ih, pow_succ]

private lemma size_pos (h : A ≠ 0) : 0 < size A := by
  simpa [size, GaussianInt.norm_eq_zero] using h

private lemma size_big (h : A ≠ 0) (hu : ¬ IsUnit A) : 1 < size A := by
  have h₀ := size_pos h
  have h₁ : size A ≠ 1 := fun hs => hu (Zsqrtd.norm_eq_one_iff.mp hs)
  omega

private lemma size_decrease (h : A * B ≠ 0) (hu : ¬ IsUnit A) :
    size B < size (A*B) := by
  rw [size_mul]
  exact lt_mul_of_one_lt_left (size_pos (right_ne_zero_of_mul h))
    (size_big (left_ne_zero_of_mul h) hu)

private lemma bounded (hp : Prime p) (hc : C ≠ 0) :
    ∃ k : ℕ, ¬ p ^ k ∣ C := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (size C) (size_big hp.ne_zero hp.not_isUnit)
  refine ⟨k, fun ⟨d,hd⟩ => ?_⟩
  have hd₀ : d ≠ 0 := right_ne_zero_of_mul (hd ▸ hc : p^k * d ≠ 0)
  rw [hd, size_mul, size_pow] at hk
  exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (size_pos hd₀))) hk

/-- Remove a common factor until primitivity is reached. -/
private lemma primitive (hp : Prime p) (n k : ℕ) (x y z : G)
    (h : p^(n+2*k) ∣ x^2 - A*y^2 - B*z^2)
    (h₀ : ¬ (p^k ∣ x ∧ p^k ∣ y ∧ p^k ∣ z)) :
    ∃ x y z : G, ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) ∧ p^n ∣ x^2 - A*y^2 - B*z^2 := by
  induction k generalizing x y z with
  | zero => simp at h₀
  | succ k ih =>
    by_cases hd : p ∣ x ∧ p ∣ y ∧ p ∣ z
    case neg => exact ⟨x,y,z,hd,(pow_dvd_pow p (by omega : n ≤ n+2*(k+1))).trans h⟩
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := hd
    apply ih a b c
    · rw [show n+2*(k+1) = 2+(n+2*k) by omega,pow_add,
        show (p*a)^2-A*(p*b)^2-B*(p*c)^2 = p^2*(a^2-A*b^2-B*c^2) by ring] at h
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h
    · simpa only [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] using h₀

private lemma Local.descend {C : G} (h : Local A B) (hC : C ≠ 0)
    {F G' H : G → G → G → G} {B' : G}
    (hm : ∀ x y z : G, x^2-A*y^2-B*z^2 ∣
      (F x y z)^2 - A*(G' x y z)^2 - B'*(H x y z)^2)
    (hr : ∀ d x y z : G, d ∣ F x y z → d ∣ G' x y z → d ∣ H x y z →
      d ∣ C*x ∧ d ∣ C*y ∧ d ∣ C*z) :
    Local A B' := by
  intro p hp ho n
  obtain ⟨k,hk⟩ := bounded hp hC
  obtain ⟨x,y,z,h₀,h₁⟩ := h p hp ho (n+2*k)
  apply primitive hp n k _ _ _ (h₁.trans (hm x y z))
  rintro ⟨hx,hy,hz⟩
  obtain ⟨hₓ,hᵧ,hz'⟩ := hr _ x y z hx hy hz
  have aux (a : G) (ha : p^k ∣ C*a) : p ∣ a := by
    by_contra hn
    exact hk (((hp.coprime_iff_not_dvd.mpr hn).pow_left (m := k)).dvd_of_dvd_mul_right ha)
  exact h₀ ⟨aux x hₓ, aux y hᵧ, aux z hz'⟩

/-- A square factor can be discarded locally, even when it is not a unit. -/
theorem Local.removeSquare {d : G} (h : Local A (d*d*B)) (hd : d ≠ 0) :
    Local A B := by
  apply Local.descend (F := fun x _ _ => x) (G' := fun _ y _ => y)
    (H := fun _ _ z => d*z) h hd
  · intro x y z
    convert dvd_refl (x^2 - A*y^2 - d*d*B*z^2) using 1
    ring
  · intro e x y z hx hy hz
    exact ⟨dvd_mul_of_dvd_right hx _,dvd_mul_of_dvd_right hy _,hz⟩

theorem Soluble.restoreSquare {d : G} (h : Soluble A B) (hd : d ≠ 0) :
    Soluble A (d*d*B) := by
  obtain ⟨x,y,z,h₀,h₁⟩ := h
  refine ⟨d*x,d*y,z,?_,?_⟩
  · rintro ⟨hx,hy,hz⟩
    exact h₀ ⟨(mul_eq_zero.mp hx).resolve_left hd,(mul_eq_zero.mp hy).resolve_left hd,hz⟩
  · linear_combination d^2*h₁

/-- Multiplication by t + √A as a two by two matrix. -/
theorem Local.pivot {t : G} (h : Local A B) (ht : t^2-A = B*C) (hne : B*C ≠ 0) :
    Local A C := by
  apply Local.descend (F := fun x y _ => t*x+A*y) (G' := fun x y _ => x+t*y)
    (H := fun _ _ z => B*z) h hne
  · intro x y z
    refine ⟨B*C,?_⟩
    linear_combination (x^2-A*y^2)*ht
  · intro d x y z hx hy hz
    refine ⟨?_,?_,?_⟩
    · convert dvd_sub (dvd_mul_of_dvd_right hx t) (dvd_mul_of_dvd_right hy A) using 1
      linear_combination -x*ht
    · convert dvd_sub (dvd_mul_of_dvd_right hy t) hx using 1
      linear_combination -y*ht
    · convert dvd_mul_of_dvd_left hz C using 1
      ring

theorem Soluble.pivot {t : G} (h : Soluble A B) (ht : t^2-A = B*C) (hne : B*C ≠ 0) :
    Soluble A C := by
  obtain ⟨x,y,z,h₀,h₁⟩ := h
  refine ⟨t*x+A*y,x+t*y,B*z,?_,?_⟩
  · rintro ⟨hx,hy,hz⟩
    have hy' : B*C*y = 0 := by linear_combination t*hy - hx - y*ht
    have hy₀ := (mul_eq_zero.mp hy').resolve_left hne
    exact h₀ ⟨by simpa [hy₀] using hy,hy₀,(mul_eq_zero.mp hz).resolve_left
      (left_ne_zero_of_mul hne)⟩
  · linear_combination (x^2-A*y^2)*ht + B*C*h₁

theorem Soluble.of_square (h : IsSquare A) (B : G) : Soluble A B := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq A).mp h
  exact ⟨x,1,0,by simp,by simp [hx]⟩

theorem Soluble.nonsquare (h : Soluble A B) (ha : ¬ IsSquare A) :
    ∃ x y z : G, z ≠ 0 ∧ x^2 - A*y^2 = B*z^2 := by
  obtain ⟨x,y,z,h₀,h₁⟩ := h
  refine ⟨x,y,z,?_,h₁⟩
  rintro rfl
  have he : x^2 = A*y^2 := sub_eq_zero.mp (by simpa using h₁)
  have hy : y ≠ 0 := by
    rintro rfl
    exact h₀ ⟨by simpa using he,rfl,rfl⟩
  have hd : y^2 ∣ x^2 := by rw [he]; exact dvd_mul_left _ _
  obtain ⟨d,rfl⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hd
  apply ha
  apply (isSquare_iff_exists_sq A).mpr
  refine ⟨d, mul_left_cancel₀ (pow_ne_zero 2 hy) ?_⟩
  linear_combination -he

private def I : G := ⟨0,1⟩

private lemma dvd_sub_sq {m x y : G} (h : m ∣ x-y) : m ∣ x^2-y^2 := by
  rw [sq_sub_sq]
  exact dvd_mul_of_dvd_right h _

private lemma root_mod_two (hp : Prime p) (h2 : p ∣ 2) (A : G) :
    ∃ t : G, p ∣ t^2-A := by
  have hi : p ∣ 1+I := hp.dvd_of_dvd_pow (n := 2)
    (by rw [show (1+I)^2 = 2*I by decide]; exact dvd_mul_of_dvd_left h2 _)
  let a := A.re - A.im
  have ha : p ∣ A-(a:G) := by
    rw [show A-(a:G) = A.im*(1+I) by
      ext <;> simp [a,I]]
    exact dvd_mul_of_dvd_right hi _
  obtain ⟨n, hn⟩ := Int.even_mul_pred_self a
  have hn' : (a:G)*((a:G)-1) = n+n := by exact_mod_cast hn
  refine ⟨(a:G),?_⟩
  have he : p ∣ (a:G)^2-(a:G) := by
    rw [show (a:G)^2-(a:G) = (a:G)*((a:G)-1) by ring, hn', ← two_mul]
    exact dvd_mul_of_dvd_left h2 _
  convert dvd_sub he ha using 1
  ring

private lemma root_mod_prime (h : Local A B) (hs : Squarefree B)
    (hp : Prime p) (hd : p ∣ B) : ∃ t : G, p ∣ t^2-A := by
  by_cases h2 : p ∣ 2
  · exact root_mod_two hp h2 _
  obtain ⟨x,y,z,h₀,h₁⟩ := h p hp h2 2
  have hxy : p ∣ x^2 - A*y^2 := by
    have h' : p ∣ x^2 - A*y^2 - B*z^2 :=
      (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans h₁
    exact (dvd_sub_left (dvd_mul_of_dvd_left hd _)).mp h'
  have hy : ¬ p ∣ y := by
    intro hy
    have hx : p ∣ x := hp.dvd_of_dvd_pow (n:=2)
      ((dvd_sub_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : (2:ℕ) ≠ 0)) A)).mp hxy)
    have hzz : p^2 ∣ B*z^2 := by
      apply (dvd_sub_right (dvd_sub (pow_dvd_pow_of_dvd hx 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) A))).mp h₁
    obtain ⟨d,hd'⟩ := hd
    have hd₀ : ¬ p ∣ d := by
      intro hd₀
      apply hp.not_isUnit
      apply hs p
      rw [hd']
      exact mul_dvd_mul dvd_rfl hd₀
    rw [hd',mul_assoc,pow_two,mul_dvd_mul_iff_left hp.ne_zero] at hzz
    exact h₀ ⟨hx,hy,hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hzz).resolve_left hd₀)⟩
  obtain ⟨r,s,he⟩ := hp.coprime_iff_not_dvd.mpr hy
  refine ⟨s*x,?_⟩
  convert dvd_sub (dvd_mul_of_dvd_right hxy (s^2))
    (dvd_mul_right p (A*r*(s*y+1))) using 1
  linear_combination A*(s*y+1)*he

private lemma root_mod_squarefree {B : G} (hb : B ≠ 0) (hs : Squarefree B)
    (h : ∀ p : G, Prime p → p ∣ B → ∃ t : G, p ∣ t^2-A) :
    ∃ t : G, B ∣ t^2-A := by
  by_cases hu : IsUnit B
  · exact ⟨0,hu.dvd⟩
  obtain ⟨p,hi,d,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hb
  have hp : Prime p := irreducible_iff_prime.mp hi
  have hpd : p*d ≠ 0 := by rwa [← hd]
  have hd₀ := right_ne_zero_of_mul hpd
  have hd₁ : d ∣ B := hd.symm ▸ dvd_mul_left d p
  have hs' : Squarefree d := fun x hx => hs x (hx.trans hd₁)
  have hcop : IsCoprime p d := hp.coprime_iff_not_dvd.mpr (by
    intro hd'
    apply hp.not_isUnit
    apply hs p
    rw [hd]
    exact mul_dvd_mul dvd_rfl hd')
  obtain ⟨x,hx⟩ := h p hp ⟨d,hd⟩
  obtain ⟨y,hy⟩ := root_mod_squarefree hd₀ hs' (fun q hq hqd => h q hq (hqd.trans hd₁))
  obtain ⟨a,b,he⟩ := (show IsCoprime p d from hcop)
  let t := b*d*x+a*p*y
  have ht₁ : p ∣ t-x := ⟨a*(y-x),by dsimp [t];linear_combination x*he⟩
  have ht₂ : d ∣ t-y := ⟨b*(x-y),by dsimp [t];linear_combination y*he⟩
  refine ⟨t,?_⟩
  rw [hd]
  apply hcop.mul_dvd
  · convert dvd_add (dvd_sub_sq ht₁) hx using 1
    ring
  · convert dvd_add (dvd_sub_sq ht₂) hy using 1
    ring
termination_by size B
decreasing_by
  rw [hd]
  exact size_decrease hpd hp.not_isUnit

private lemma sq_norm_size (x : G) : ‖(x:ℂ)‖^2 = (size x : ℝ) := by
  rw [Complex.sq_norm, ←GaussianInt.intCast_real_norm]
  exact (GaussianInt.natCast_natAbs_norm x).symm

/-- Gaussian division rounds the two real coordinates independently. -/
private lemma size_mod (s B : G) (hb : B ≠ 0) :
    ‖((s % B : G):ℂ)‖^2 ≤ ‖(B:ℂ)‖^2 / 2 := by
  have hb' : (B:ℂ) ≠ 0 := by simpa using hb
  have bound (x : ℝ) : (x - ↑(round x))^2 ≤ (1/2:ℝ)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; exact abs_sub_round x)
  have hd : ‖(s:ℂ)/B - ((s / B : G):ℂ)‖^2 ≤ 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      GaussianInt.toComplex_re_div,GaussianInt.toComplex_im_div]
    nlinarith [bound ((s:ℂ)/B).re, bound ((s:ℂ)/B).im]
  have he : ((s % B : G):ℂ) = (B:ℂ)*((s:ℂ)/B - ((s / B : G):ℂ)) := by
    rw [GaussianInt.mod_def, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul,
      mul_sub, mul_div_cancel₀ _ hb']
  rw [he,norm_mul,mul_pow]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hd (sq_nonneg ‖(B:ℂ)‖)

private lemma small_quotient {t : G} (hab : size A ≤ size B) (hb : 4 < size B)
    (ht : t^2-A = B*C) (hr : ‖(t:ℂ)‖^2 ≤ ‖(B:ℂ)‖^2 / 2) :
    size C < size B := by
  have h₁ : ‖(A:ℂ)‖^2 ≤ ‖(B:ℂ)‖^2 := by
    rw [sq_norm_size,sq_norm_size]
    exact_mod_cast hab
  have h₂ : 4 < ‖(B:ℂ)‖^2 := by
    rw [sq_norm_size]
    exact_mod_cast hb
  have h₃ : ‖(B:ℂ)‖*‖(C:ℂ)‖ ≤ ‖(t:ℂ)‖^2 + ‖(A:ℂ)‖ := by
    rw [← norm_mul, ← GaussianInt.toComplex_mul, ← ht,GaussianInt.toComplex_sub,
      map_pow, ← norm_pow]
    exact norm_sub_le _ _
  have h₄ : ‖(A:ℂ)‖ ≤ ‖(B:ℂ)‖ := by nlinarith [norm_nonneg (B:ℂ)]
  have h₅ : 2 < ‖(B:ℂ)‖ := by nlinarith [norm_nonneg (B:ℂ)]
  have h₆ : ‖(C:ℂ)‖ < ‖(B:ℂ)‖ := by
    apply lt_of_mul_lt_mul_left _ (norm_nonneg (B:ℂ))
    nlinarith
  have h₇ : ‖(C:ℂ)‖^2 < ‖(B:ℂ)‖^2 := by nlinarith [norm_nonneg (C:ℂ)]
  rw [sq_norm_size,sq_norm_size] at h₇
  exact_mod_cast h₇

private lemma smaller (hab : size A ≤ size B) (hb : B ≠ 0) (hb' : 4 < size B)
    (ha : ¬ IsSquare A) (hs : Squarefree B) (h : Local A B) :
    ∃ C : G, C ≠ 0 ∧ size C < size B ∧ Local A C ∧ (Soluble A C → Soluble A B) := by
  obtain ⟨s,h₀⟩ := root_mod_squarefree hb hs (fun _ => root_mod_prime h hs)
  let t := s % B
  have hdiv : B ∣ t-s := ⟨-(s/B),by dsimp [t];rw [GaussianInt.mod_def];ring⟩
  have hh : B ∣ t^2-A := by
    convert dvd_add (dvd_sub_sq hdiv) h₀ using 1
    ring
  obtain ⟨C,hC⟩ := hh
  have hne : B*C ≠ 0 := by
    rw [←hC,sub_ne_zero]
    exact fun he => ha ((isSquare_iff_exists_sq A).mpr ⟨t,he.symm⟩)
  refine ⟨C,right_ne_zero_of_mul hne,small_quotient hab hb' hC (size_mod s B hb),
    h.pivot hC hne, fun hc => ?_⟩
  rw [mul_comm B C] at hC hne
  exact hc.pivot hC hne

private def π : G := ⟨1,1⟩

private def Basic (a : G) : Prop := a = 1 ∨ a = I ∨ a = π ∨ a = I*π

/-- Representatives modulo square factors in the closed disk of radius two. -/
private lemma classify_small (ha : A ≠ 0) (hs : size A ≤ 4) :
    ∃ a d : G, Basic a ∧ d ≠ 0 ∧ A = d*d*a := by
  obtain ⟨x,y⟩ := A
  have hxy : x*x + y*y ≤ 4 := by
    have h' : (size (⟨x,y⟩:G) : ℤ) ≤ 4 := by exact_mod_cast hs
    unfold size at h'
    rw [GaussianInt.abs_natCast_norm] at h'
    simpa [Zsqrtd.norm] using h'
  have hx : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith [sq_nonneg y]
  have hy : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  have h : (⟨x,y⟩:G) = ⟨1,0⟩ ∨
      (⟨x,y⟩:G) = ⟨-1,0⟩ ∨
      (⟨x,y⟩:G) = ⟨0,1⟩ ∨
      (⟨x,y⟩:G) = ⟨0,-1⟩ ∨
      (⟨x,y⟩:G) = ⟨1,1⟩ ∨
      (⟨x,y⟩:G) = ⟨-1,-1⟩ ∨
      (⟨x,y⟩:G) = ⟨-1,1⟩ ∨
      (⟨x,y⟩:G) = ⟨1,-1⟩ ∨
      (⟨x,y⟩:G) = ⟨0,2⟩ ∨
      (⟨x,y⟩:G) = ⟨0,-2⟩ ∨
      (⟨x,y⟩:G) = ⟨-2,0⟩ ∨
      (⟨x,y⟩:G) = ⟨2,0⟩ := by
    interval_cases x <;> interval_cases y <;> first
      | decide
      | exact False.elim (ha (by decide))
      | norm_num at hxy
  rcases h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> rw [hh]
  · exact ⟨1,1,by simp [Basic],by decide,by decide⟩
  · exact ⟨1,I,by simp [Basic],by decide,by decide⟩
  · exact ⟨I,1,by simp [Basic],by decide,by decide⟩
  · exact ⟨I,I,by simp [Basic],by decide,by decide⟩
  · exact ⟨π,1,by simp [Basic],by decide,by decide⟩
  · exact ⟨π,I,by simp [Basic],by decide,by decide⟩
  · exact ⟨I*π,1,by simp [Basic],by decide,by decide⟩
  · exact ⟨I*π,I,by simp [Basic],by decide,by decide⟩
  · exact ⟨1,π,by simp [Basic],by decide,by decide⟩
  · exact ⟨1,I*π,by simp [Basic],by decide,by decide⟩
  · exact ⟨I,π,by simp [Basic],by decide,by decide⟩
  · exact ⟨I,I*π,by simp [Basic],by decide,by decide⟩

private lemma basic_pair (ha : Basic A) (hb : Basic B) : Soluble A B := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨1,1,0,by decide,by decide⟩
  · exact ⟨1,1,0,by decide,by decide⟩
  · exact ⟨1,1,0,by decide,by decide⟩
  · exact ⟨1,1,0,by decide,by decide⟩
  · exact ⟨1,0,1,by decide,by decide⟩
  · exact ⟨0,I,1,by decide,by decide⟩
  · exact ⟨1,I,1,by decide,by decide⟩
  · exact ⟨I,I,1,by decide,by decide⟩
  · exact ⟨1,0,1,by decide,by decide⟩
  · exact ⟨1,1,I,by decide,by decide⟩
  · exact ⟨0,I,1,by decide,by decide⟩
  · exact ⟨π,1,1,by decide,by decide⟩
  · exact ⟨1,0,1,by decide,by decide⟩
  · exact ⟨I,1,I,by decide,by decide⟩
  · exact ⟨π,1,1,by decide,by decide⟩
  · exact ⟨0,I,1,by decide,by decide⟩

private lemma small_case (ha : A ≠ 0) (hb : B ≠ 0)
    (ha' : size A ≤ 4) (hb' : size B ≤ 4) : Soluble A B := by
  obtain ⟨a,d,h₁,hd,rfl⟩ := classify_small ha ha'
  obtain ⟨b,e,h₂,he,rfl⟩ := classify_small hb hb'
  exact (((basic_pair h₁ h₂).swap.restoreSquare hd).swap.restoreSquare he)

private lemma step (ha : A ≠ 0) (hb : B ≠ 0) (h : Local A B) (hab : size A ≤ size B)
    (ih : ∀ C : G, C ≠ 0 → size C < size B → Local A C → Soluble A C) :
    Soluble A B := by
  by_cases hsmall : size B ≤ 4
  · exact small_case ha hb (hab.trans hsmall) hsmall
  by_cases hsq : IsSquare A
  · exact Soluble.of_square hsq B
  by_cases hs : Squarefree B
  · obtain ⟨C,hC,hlt,hc,hrev⟩ := smaller hab hb (lt_of_not_ge hsmall) hsq hs h
    exact hrev (ih C hC hlt hc)
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨d,⟨C,hC⟩,hd⟩ := hs
  subst B
  have hd₀ : d ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hb)
  have hd₁ : ¬ IsUnit (d*d) := fun hd' => hd (isUnit_of_mul_isUnit_left hd')
  exact (ih C (right_ne_zero_of_mul hb) (size_decrease hb hd₁)
    (h.removeSquare hd₀)).restoreSquare hd₀

/-- Gaussian Legendre descent. The odd prime conditions suffice. -/
theorem legendre {A B : G} (ha : A ≠ 0) (hb : B ≠ 0) (h : Local A B) :
    ∃ x y z : G, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ x^2 - A*y^2 = B*z^2 := by
  rcases le_total (size A) (size B) with hab | hba
  · exact step ha hb h hab (fun C hC _ hc => legendre ha hC hc)
  · exact (step hb ha h.swap hba (fun C hC _ hc => legendre hb hC hc)).swap
termination_by size A + size B
decreasing_by all_goals omega

/-- When the first coefficient is not a square, the last coordinate is nonzero. -/
theorem legendre_nonsquare (ha : A ≠ 0) (hb : B ≠ 0) (h : Local A B)
    (hns : ¬ IsSquare A) :
    ∃ x y z : G, z ≠ 0 ∧ x^2 - A*y^2 = B*z^2 :=
  Soluble.nonsquare (legendre ha hb h) hns

end GoldbachCircleToolkit.GaussianLegendre
