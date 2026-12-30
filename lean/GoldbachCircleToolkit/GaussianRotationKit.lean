/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import Mathlib

/-!
# Bounded denominators for Gaussian binary norms

A Gaussian continued fraction gives a short nonzero vector in the
orientation lattice. Multiplication by the square root of D supplies
a second independent vector. Reducing a prescribed congruence class
against both vectors bounds a norm-one rotation on the affine conic.
-/

namespace GoldbachCircleToolkit.GaussianRotation

abbrev G := GaussianInt

variable {S d D t A B a b x y H J F : G}

private noncomputable def mag (x : G) : ℝ := ‖(x:ℂ)‖

private lemma mag_nonneg (x : G) : 0 ≤ mag x := norm_nonneg _

private lemma mag_pos (hx : x ≠ 0) : 0 < mag x := by
  simpa [mag] using hx

private lemma mag_sq (x : G) : mag x ^ 2 = (x.norm.natAbs : ℝ) := by
  rw [mag,Complex.sq_norm,← GaussianInt.intCast_real_norm]
  exact (GaussianInt.natCast_natAbs_norm x).symm

private lemma mag_one_le (hx : x ≠ 0) : 1 ≤ mag x := by
  have hn : 0 < x.norm.natAbs := by simpa using hx
  have hns : 1 ≤ mag x ^ 2 := by rw [mag_sq]; exact_mod_cast hn
  nlinarith [mag_nonneg x]

private lemma mag_mul (a b : G) : mag (a*b) = mag a * mag b := by
  simp only [mag,GaussianInt.toComplex_mul,norm_mul]

private lemma mag_neg (a : G) : mag (-a) = mag a := by
  simp only [mag,GaussianInt.toComplex_neg,norm_neg]

private lemma mag_add (a b : G) : mag (a+b) ≤ mag a + mag b := by
  rw [mag,GaussianInt.toComplex_add]
  exact norm_add_le _ _

private lemma mag_sub (a b : G) : mag (a-b) ≤ mag a + mag b := by
  rw [sub_eq_add_neg]
  exact (mag_add _ _).trans (by rw [mag_neg])

/-- The gain from Gaussian rounding is 1/√2 in absolute value. -/
private lemma mag_mod (A : G) (ha : a ≠ 0) : 2*mag (A % a)^2 ≤ mag a ^ 2 := by
  have ha' : (a:ℂ) ≠ 0 := by simpa using ha
  have bound (x : ℝ) : (x - ↑(round x))^2 ≤ (1/2:ℝ)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; exact abs_sub_round x)
  have hd : ‖(A:ℂ)/a - ((A / a : G):ℂ)‖^2 ≤ 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      GaussianInt.toComplex_re_div,GaussianInt.toComplex_im_div]
    nlinarith [bound ((A:ℂ)/a).re, bound ((A:ℂ)/a).im]
  have he : ((A % a : G):ℂ) = (a:ℂ)*((A:ℂ)/a - ((A / a : G):ℂ)) := by
    rw [GaussianInt.mod_def,GaussianInt.toComplex_sub,GaussianInt.toComplex_mul,
      mul_sub,mul_div_cancel₀ _ ha']
  unfold mag
  rw [he,norm_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖(a:ℂ)‖)]

private lemma mag_mod_le (A : G) (ha : a ≠ 0) : mag (A % a) ≤ mag a := by
  nlinarith [mag_mod A ha, mag_nonneg a]

/-- In the continued fraction chain the determinant is invariant in modulus.
Two consecutive divisions together contract by at least a factor of two. -/
private lemma next_short {A B a b : G} (hd : d ≠ 0)
    (hA : d ∣ A-t*B) (ha : d ∣ a-t*b)
    (hdet : mag (A*b-a*B) = mag d)
    (h₁ : 2*mag a^2 ≤ mag A^2)
    (h₂ : mag A * mag b ≤ 2 * mag d)
    (h₃ : Real.sqrt (mag d) ≤ mag A) :
    ∃ x y : G, ¬ (x = 0 ∧ y = 0) ∧ d ∣ x-t*y ∧
      mag x ≤ Real.sqrt (mag d) ∧ mag y ≤ 2*Real.sqrt (mag d) := by
  have hds := Real.sqrt_pos.mpr (mag_pos hd)
  have hdsq := Real.sq_sqrt (mag_nonneg d)
  by_cases hsmall : mag a ≤ Real.sqrt (mag d)
  · refine ⟨a,b,?_,ha,hsmall,?_⟩
    · rintro ⟨rfl,rfl⟩
      have hz : mag d = 0 := by simpa [mag] using hdet.symm
      exact (mag_pos hd).ne' hz
    · apply le_of_mul_le_mul_left _ hds
      nlinarith [mul_le_mul_of_nonneg_right h₃ (mag_nonneg b)]
  have hne : a ≠ 0 := by
    rintro rfl
    simp [mag] at hsmall
  let r := A % a
  let s := B-(A/a)*b
  have hr : d ∣ r-t*s := by
    convert dvd_sub hA (dvd_mul_of_dvd_right ha (A/a)) using 1
    dsimp [r,s]
    rw [GaussianInt.mod_def]
    ring
  have he : a*s-r*b = -(A*b-a*B) := by
    dsimp [r,s]
    rw [GaussianInt.mod_def]
    ring
  have hdet' : mag (a*s-r*b) = mag d := by rw [he,mag_neg,hdet]
  have hr₁ : 2*mag r^2 ≤ mag a^2 := mag_mod A hne
  have hr₀ : 2*mag r ≤ mag A := by nlinarith [mag_nonneg A]
  have hr₂ : mag a * mag s ≤ 2*mag d := by
    have ht := mag_add (a*s-r*b) (r*b)
    rw [sub_add_cancel,hdet',mag_mul,mag_mul] at ht
    nlinarith [mul_le_mul_of_nonneg_right hr₀ (mag_nonneg b)]
  exact next_short hd ha hr hdet' hr₁ hr₂ (le_of_not_ge hsmall)
termination_by a.norm.natAbs
decreasing_by exact GaussianInt.natAbs_norm_mod_lt A hne

private lemma short (hd : d ≠ 0) (t : G) :
    ∃ x y : G, ¬ (x = 0 ∧ y = 0) ∧ d ∣ x-t*y ∧
      mag x ≤ Real.sqrt (mag d) ∧ mag y ≤ 2*Real.sqrt (mag d) := by
  apply next_short (A:=d) (B:=0) (a:=t % d) (b:=1) hd
  · simp
  · exact ⟨-(t/d),by rw [GaussianInt.mod_def];ring⟩
  · simp
  · exact mag_mod t hd
  · have hone : mag 1 = 1 := by simp [mag]
    rw [hone,mul_one]
    linarith [mag_nonneg d]
  · nlinarith [Real.sq_sqrt (mag_nonneg d), mag_one_le hd]

private lemma norm_ne_zero (hD : ¬ IsSquare D) (hxy : ¬ (x = 0 ∧ y = 0)) :
    x^2-D*y^2 ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  have hy : y ≠ 0 := by
    rintro rfl
    exact hxy ⟨by simpa using hh,rfl⟩
  have hd : y^2 ∣ x^2 := by rw [hh]; exact dvd_mul_left _ _
  obtain ⟨c,rfl⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hd
  apply hD
  apply (isSquare_iff_exists_sq D).mpr
  refine ⟨c,mul_left_cancel₀ (pow_ne_zero 2 hy) ?_⟩
  linear_combination -hh

private lemma lin_bound {N U V : G} (hn : N ≠ 0)
    (hu : mag U ≤ mag (S*N)) (hv : mag V ≤ mag (S*N))
    (he : N*x = U*a+V*b) : mag x ≤ mag S*(mag a+mag b) := by
  apply le_of_mul_le_mul_left _ (mag_pos hn)
  rw [←mag_mul,he]
  calc
    _ ≤ mag (U*a) + mag (V*b) := mag_add _ _
    _ ≤ mag (S*N)*mag a+mag (S*N)*mag b := by
      rw [mag_mul U,mag_mul V]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (mag_nonneg a))
        (mul_le_mul_of_nonneg_right hv (mag_nonneg b))
    _ = _ := by rw [mag_mul]; ring

private lemma small_in_class (hd : d ≠ 0) (hSd : IsCoprime S d) (hS₀ : S ≠ 0)
    (hD : ¬ IsSquare D) (ht : d ∣ t^2-D) :
    ∃ x y : G, S ∣ x-1 ∧ S ∣ y ∧ d ∣ x-t*y ∧
      mag x ≤ 3*mag S*mag D*Real.sqrt (mag d) ∧
      mag y ≤ 3*mag S*Real.sqrt (mag d) := by
  obtain ⟨a,b,hab,had,ha,hb⟩ := short hd t
  have hbd : d ∣ D*b-t*a := by
    convert dvd_sub (dvd_mul_of_dvd_right had (-t)) (dvd_mul_of_dvd_left ht b) using 1
    ring
  let N := a^2-D*b^2
  have hn : N ≠ 0 := norm_ne_zero hD hab
  obtain ⟨c,e,hce⟩ := hSd
  let w := d*e
  let P := (w*a)/(S*N)
  let Q := (-w*b)/(S*N)
  let U := (w*a)%(S*N)
  let V := (-w*b)%(S*N)
  let x := w-S*(P*a+Q*(D*b))
  let y := -S*(P*b+Q*a)
  have hx : N*x = U*a+V*(D*b) := by
    dsimp [x,U,V,P,Q]
    rw [GaussianInt.mod_def,GaussianInt.mod_def]
    dsimp [N]
    ring
  have hy : N*y = U*b+V*a := by
    dsimp [y,U,V,P,Q]
    rw [GaussianInt.mod_def,GaussianInt.mod_def]
    ring
  have hu : mag U ≤ mag (S*N) := mag_mod_le _ (mul_ne_zero hS₀ hn)
  have hv : mag V ≤ mag (S*N) := mag_mod_le _ (mul_ne_zero hS₀ hn)
  have hD₀ : D ≠ 0 := fun h => hD (h.symm ▸ IsSquare.zero)
  have hD₁ := mag_one_le hD₀
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  · exact ⟨-c-(P*a+Q*(D*b)),by dsimp [x,w];linear_combination hce⟩
  · exact ⟨-(P*b+Q*a),by dsimp [y];ring⟩
  · have h := dvd_add (dvd_mul_of_dvd_right had P) (dvd_mul_of_dvd_right hbd Q)
    convert dvd_sub (dvd_mul_right d e) (dvd_mul_of_dvd_right h S) using 1
    dsimp [x,y,w]
    ring
  · have hsum : mag a + mag (D*b) ≤ 3*mag D*Real.sqrt (mag d) := by
      rw [mag_mul]
      nlinarith [mul_le_mul_of_nonneg_left hb (mag_nonneg D),
        mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg (mag d))]
    exact (lin_bound hn hu hv hx).trans ((mul_le_mul_of_nonneg_left hsum
      (mag_nonneg S)).trans_eq (by ring))
  · have hsum : mag b + mag a ≤ 3*Real.sqrt (mag d) := by linarith
    exact (lin_bound hn hu hv hy).trans ((mul_le_mul_of_nonneg_left hsum
      (mag_nonneg S)).trans_eq (by ring))

private lemma quotient_bound {k : G} (hd : d ≠ 0) (hD : D ≠ 0)
    (hx : mag x ≤ 3*mag S*mag D*Real.sqrt (mag d))
    (hy : mag y ≤ 3*mag S*Real.sqrt (mag d))
    (he : x^2-D*y^2 = d*k) :
    k.norm.natAbs ≤ 324*S.norm.natAbs^2*D.norm.natAbs^2 := by
  have hx' : mag x^2 ≤ 9*mag S^2*mag D^2*mag d := by
    convert pow_le_pow_left₀ (mag_nonneg x) hx 2 using 1
    rw [mul_pow,Real.sq_sqrt (mag_nonneg d)]
    ring
  have hy' : mag y^2 ≤ 9*mag S^2*mag d := by
    convert pow_le_pow_left₀ (mag_nonneg y) hy 2 using 1
    rw [mul_pow,Real.sq_sqrt (mag_nonneg d)]
    ring
  have hD' : mag D ≤ mag D^2 := by nlinarith [mag_one_le hD]
  have hbd : mag k ≤ 18*mag S^2*mag D^2 := by
    apply le_of_mul_le_mul_left _ (mag_pos hd)
    rw [←mag_mul,←he]
    refine (mag_sub _ _).trans ?_
    rw [sq x,sq y,mag_mul,mag_mul,mag_mul]
    have hy'' := mul_le_mul_of_nonneg_left hy' (mag_nonneg D)
    have hx'' := mul_le_mul_of_nonneg_right hD'
      (mul_nonneg (sq_nonneg (mag S)) (mag_nonneg d))
    nlinarith
  have h : mag k^2 ≤ 324*(mag S^2)^2*(mag D^2)^2 := by
    convert pow_le_pow_left₀ (mag_nonneg k) hbd 2 using 1
    ring
  rw [mag_sq k,mag_sq S,mag_sq D] at h
  exact_mod_cast h

/-- A short vector in the prescribed orientation class whose norm gives
a bounded complementary quotient. -/
theorem small_lift (hd : d ≠ 0) (hSd : IsCoprime S d) (hS₀ : S ≠ 0)
    (hS : ¬ IsUnit S) (hD : ¬ IsSquare D) (ht : d ∣ t^2-D) :
    ∃ x y k : G, S ∣ x-1 ∧ S ∣ y ∧ d ∣ x-t*y ∧
      x^2-D*y^2 = d*k ∧ k ≠ 0 ∧ IsCoprime S k ∧
      k.norm.natAbs ≤ 324*S.norm.natAbs^2*D.norm.natAbs^2 := by
  obtain ⟨x,y,hx,hy,hxy,hx',hy'⟩ := small_in_class hd hSd hS₀ hD ht
  have hne : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl,_⟩
    exact hS (isUnit_iff_dvd_one.mpr (by simpa using hx))
  have he : d ∣ x^2-D*y^2 := by
    convert dvd_add (dvd_mul_of_dvd_left hxy (x+t*y))
      (dvd_mul_of_dvd_left ht (y^2)) using 1
    ring
  obtain ⟨k,hk⟩ := he
  have hk₀ : k ≠ 0 := right_ne_zero_of_mul
    (show d*k ≠ 0 by rw [←hk];exact norm_ne_zero hD hne)
  have hunit : S ∣ d*k-1 := by
    rw [←hk]
    convert dvd_sub (dvd_mul_of_dvd_left hx (x+1))
      (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) D) using 1
    ring
  obtain ⟨s,hs⟩ := hunit
  have hcop : IsCoprime S k := ⟨-s,d,by linear_combination hs⟩
  exact ⟨x,y,k,hx,hy,hxy,hk,hk₀,hcop,
    quotient_bound hd (fun h => hD (h.symm ▸ IsSquare.zero)) hx' hy' hk⟩

private lemma orientation (hJ : IsCoprime d J) (hn : H^2-D*J^2 = F*d^2) :
    ∃ t : G, d ∣ H+t*J ∧ d ∣ t^2-D := by
  obtain ⟨a,b,he⟩ := (show IsCoprime d J from hJ)
  let t := -b*H
  have ht : d ∣ H+t*J := ⟨a*H,by dsimp [t];linear_combination -H*he⟩
  refine ⟨t,ht,(hJ.pow_right (n:=2)).dvd_of_dvd_mul_left ?_⟩
  convert dvd_sub (dvd_mul_right d (F*d))
    (dvd_mul_of_dvd_left ht (H-t*J)) using 1
  linear_combination hn

private lemma divisible_rotation (hJ : IsCoprime d J)
    (hn : H^2-D*J^2 = F*d^2) (hv : d ∣ x*J+y*H) :
    ∃ H' J' : G, d^2*H' = H*(x^2+D*y^2)+2*D*J*x*y ∧
      d^2*J' = J*(x^2+D*y^2)+2*H*x*y := by
  have hJ' : d^2 ∣ J*(x^2+D*y^2)+2*H*x*y := by
    apply hJ.pow_left.dvd_of_dvd_mul_left
    convert dvd_sub (pow_dvd_pow_of_dvd hv 2) (dvd_mul_right (d^2) (F*y^2)) using 1
    linear_combination -y^2*hn
  have hH' : d^2 ∣ H*(x^2+D*y^2)+2*D*J*x*y := by
    apply hJ.pow_left.dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_right hJ' H) (dvd_mul_right (d^2) (2*F*x*y)) using 1
    linear_combination -2*x*y*hn
  obtain ⟨h,hh⟩ := hH'
  obtain ⟨j,hj⟩ := hJ'
  exact ⟨h,j,hh.symm,hj.symm⟩

private lemma norm_rotation {k H' J' : G} (hd : d ≠ 0)
    (hn : H^2-D*J^2 = F*d^2) (hk : x^2-D*y^2 = d*k)
    (hH : d^2*H' = H*(x^2+D*y^2)+2*D*J*x*y)
    (hJ : d^2*J' = J*(x^2+D*y^2)+2*H*x*y) :
    H'^2-D*J'^2 = F*k^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hd)
  calc
    d^4*(H'^2-D*J'^2) = (d^2*H')^2-D*(d^2*J')^2 := by ring
    _ = (H^2-D*J^2)*(x^2-D*y^2)^2 := by rw [hH,hJ]; ring
    _ = d^4*(F*k^2) := by rw [hn,hk];ring

/-- Rotate a norm with a primitive denominator. The coefficients x,y
give the rotation element (x + y√D)/(x - y√D). -/
theorem rotate (hd : d ≠ 0) (hSd : IsCoprime S d) (hS₀ : S ≠ 0)
    (hS : ¬ IsUnit S) (hD : ¬ IsSquare D) (hJ : IsCoprime d J)
    (hn : H^2-D*J^2 = F*d^2) :
    ∃ x y k H' J' : G, S ∣ x-1 ∧ S ∣ y ∧ x^2-D*y^2 = d*k ∧
      k ≠ 0 ∧ IsCoprime S k ∧
      k.norm.natAbs ≤ 324*S.norm.natAbs^2*D.norm.natAbs^2 ∧
      d^2*H' = H*(x^2+D*y^2)+2*D*J*x*y ∧
      d^2*J' = J*(x^2+D*y^2)+2*H*x*y ∧
      H'^2-D*J'^2 = F*k^2 ∧ S ∣ d*H'-k*H ∧ S ∣ d*J'-k*J := by
  obtain ⟨t,ht,ht'⟩ := orientation hJ hn
  obtain ⟨x,y,k,hx,hy,hxy,hk,hk₀,hcop,hbd⟩ := small_lift hd hSd hS₀ hS hD ht'
  have hv : d ∣ x*J+y*H := by
    convert dvd_add (dvd_mul_of_dvd_left hxy J) (dvd_mul_of_dvd_left ht y) using 1
    ring
  obtain ⟨H',J',hH',hJ'⟩ := divisible_rotation hJ hn hv
  refine ⟨x,y,k,H',J',hx,hy,hk,hk₀,hcop,hbd,hH',hJ',
    norm_rotation hd hn hk hH' hJ',?_,?_⟩
  · apply hSd.dvd_of_dvd_mul_left
    convert dvd_mul_of_dvd_left hy (2*D*(H*y+J*x)) using 1
    linear_combination hH' + H*hk
  · apply hSd.dvd_of_dvd_mul_left
    convert dvd_mul_of_dvd_left hy (2*(D*J*y+H*x)) using 1
    linear_combination hJ' + J*hk

private lemma simplify (hd : d ≠ 0) (hn : H^2-D*J^2 = F*d^2) :
    ∃ g d₀ H₀ J₀ : G, d = g*d₀ ∧ H = g*H₀ ∧ J = g*J₀ ∧
      IsCoprime d₀ J₀ ∧ H₀^2-D*J₀^2 = F*d₀^2 := by
  let g := EuclideanDomain.gcd d J
  have hgd : g ∣ d := EuclideanDomain.gcd_dvd_left _ _
  have hgj : g ∣ J := EuclideanDomain.gcd_dvd_right _ _
  have hgh : g ∣ H := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp
    rw [sub_eq_iff_eq_add.mp hn]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgd 2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgj 2) _)
  obtain ⟨d₀,hd₀⟩ := hgd
  obtain ⟨H₀,hH₀⟩ := hgh
  obtain ⟨J₀,hJ₀⟩ := hgj
  have hg : g ≠ 0 := left_ne_zero_of_mul (hd₀ ▸ hd : g*d₀ ≠ 0)
  refine ⟨g,d₀,H₀,J₀,hd₀,hH₀,hJ₀,?_,?_⟩
  · refine ⟨EuclideanDomain.gcdA d J,EuclideanDomain.gcdB d J,?_⟩
    apply mul_left_cancel₀ hg
    have h := EuclideanDomain.gcd_eq_gcd_ab d J
    change g = d*EuclideanDomain.gcdA d J + J*EuclideanDomain.gcdB d J at h
    linear_combination -h - EuclideanDomain.gcdA d J*hd₀ - EuclideanDomain.gcdB d J*hJ₀
  · rw [hd₀,hH₀,hJ₀] at hn
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    linear_combination hn

/-- Bounded denominator reduction with the rotation recorded, without
any restriction on common factors of the initial representation. -/
theorem reduce (hd : d ≠ 0) (hSd : IsCoprime S d) (hS₀ : S ≠ 0)
    (hS : ¬ IsUnit S) (hD : ¬ IsSquare D)
    (hn : H^2-D*J^2 = F*d^2) :
    ∃ k H' J' : G, k ≠ 0 ∧ IsCoprime S k ∧
      k.norm.natAbs ≤ 324*S.norm.natAbs^2*D.norm.natAbs^2 ∧
      H'^2-D*J'^2 = F*k^2 ∧ S ∣ d*H'-k*H ∧ S ∣ d*J'-k*J ∧
      ∃ x y : G, S ∣ x-1 ∧ S ∣ y ∧ x^2-D*y^2 ≠ 0 ∧
        d*(x^2-D*y^2)*H' = k*(H*(x^2+D*y^2)+2*D*J*x*y) ∧
        d*(x^2-D*y^2)*J' = k*(J*(x^2+D*y^2)+2*H*x*y) := by
  obtain ⟨g,d₀,H₀,J₀,rfl,rfl,rfl,hcop,hn₀⟩ := simplify hd hn
  have hd₀ := right_ne_zero_of_mul hd
  have hs := hSd.of_mul_right_right
  obtain ⟨x,y,k,H',J',hx,hy,hk,hk₀,hcop',hbd,hH',hJ',hn',hc,hc'⟩ :=
    rotate hd₀ hs hS₀ hS hD hcop hn₀
  refine ⟨k,H',J',hk₀,hcop',hbd,hn',?_,?_,x,y,hx,hy,?_,?_,?_⟩
  · convert dvd_mul_of_dvd_right hc g using 1
    ring
  · convert dvd_mul_of_dvd_right hc' g using 1
    ring
  · rw [hk]
    exact mul_ne_zero hd₀ hk₀
  · rw [hk]
    linear_combination g*k*hH'
  · rw [hk]
    linear_combination g*k*hJ'

/-- Primitive version, with no common factor remaining in the denominator
and the second numerator. -/
theorem reduce_primitive (hd : d ≠ 0) (hSd : IsCoprime S d) (hS₀ : S ≠ 0)
    (hS : ¬ IsUnit S) (hD : ¬ IsSquare D)
    (hn : H^2-D*J^2 = F*d^2) :
    ∃ k H' J' : G, k ≠ 0 ∧ IsCoprime S k ∧ IsCoprime k J' ∧
      k.norm.natAbs ≤ 324*S.norm.natAbs^2*D.norm.natAbs^2 ∧
      H'^2-D*J'^2 = F*k^2 ∧ S ∣ d*H'-k*H ∧ S ∣ d*J'-k*J := by
  obtain ⟨k,U,V,hk,hsk,hb,hN,hH,hJ,_⟩ := reduce hd hSd hS₀ hS hD hn
  obtain ⟨g,k',H',J',rfl,rfl,rfl,hcop,hn'⟩ := simplify hk hN
  have hg := left_ne_zero_of_mul hk
  have hsg := hsk.of_mul_right_left
  refine ⟨k',H',J',right_ne_zero_of_mul hk,hsk.of_mul_right_right,hcop,?_,hn',?_,?_⟩
  · apply le_trans _ hb
    rw [mul_comm g k']
    exact GaussianInt.norm_le_norm_mul_left _ hg
  · apply hsg.dvd_of_dvd_mul_left
    convert hH using 1
    ring
  · apply hsg.dvd_of_dvd_mul_left
    convert hJ using 1
    ring

end GoldbachCircleToolkit.GaussianRotation

/-!
# Principal powers of oriented split factors over the Gaussian integers

Consider the lattices with basis d and t + √D where d divides t² − D.
A small vector x + y√D of norm d c identifies the lattice, after
multiplication by (x − y√D)/d, with a sublattice of index N(c). We
record the images of the two basis vectors modulo c. A repetition of
this finite data provides an integral generator of a power, with the
prescribed orientation and congruences at the original modulus.
-/

namespace GoldbachCircleToolkit.GaussianRotation

variable {S D t d k c x y a b X Y A B : G}

private abbrev Box (n : ℕ) := {z : G // z.norm.natAbs ≤ n}

private def packInt (n : ℕ) (x : ℤ) (h : x.natAbs ≤ n) : Fin (2*n+1) :=
  ⟨(x+n).toNat,by omega⟩

private def pack (n : ℕ) (z : Box n) : Fin (2*n+1) × Fin (2*n+1) := by
  have h := z.property
  rw [GaussianInt.natAbs_norm_eq] at h
  have hl : z.val.re.natAbs ≤ n := by nlinarith
  have hr : z.val.im.natAbs ≤ n := by nlinarith
  exact (packInt n z.val.re hl,packInt n z.val.im hr)

private noncomputable abbrev finiteBox (n : ℕ) : Fintype (Box n) :=
  Fintype.ofInjective (pack n) (by
    rintro ⟨z,hz⟩ ⟨w,hw⟩ he
    simp only [pack, packInt, Prod.mk.injEq, Fin.mk.injEq] at he
    rw [GaussianInt.natAbs_norm_eq] at hz hw
    have hz₁ : z.re.natAbs ≤ n := by nlinarith
    have hz₂ : z.im.natAbs ≤ n := by nlinarith
    have hw₁ : w.re.natAbs ≤ n := by nlinarith
    have hw₂ : w.im.natAbs ≤ n := by nlinarith
    exact Subtype.ext (Zsqrtd.ext (by dsimp; omega) (by dsimp; omega)))

private lemma rem_sub {z w : G} (he : z % c = w % c) : c ∣ z-w := by
  rw [GaussianInt.mod_def,GaussianInt.mod_def] at he
  exact ⟨z/c-w/c,by linear_combination he⟩

private lemma aux_row (hd : d ≠ 0) (he : x^2-D*y^2=d*c)
    (ha : x-t*y=d*a) (hb : t*x-D*y=d*b) : a*x+b*y=c := by
  apply mul_left_cancel₀ hd
  linear_combination he - x*ha - y*hb

private lemma row_dvd (h : a*x+b*y=c) (hx : c ∣ X-x) (hy : c ∣ Y-y) :
    c ∣ a*X+b*Y := by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_right hx a) (dvd_mul_of_dvd_right hy b))
    (dvd_refl c) using 1
  linear_combination h

private lemma move_lattice (hd : d ≠ 0) (hc : c ≠ 0)
    (ht : IsCoprime d (2*t)) (hs : IsCoprime S d) (hs' : IsCoprime S c)
    (hx : S ∣ x-1) (hy : S ∣ y) (hX : S ∣ X-1) (hY : S ∣ Y)
    (hn : x^2-D*y^2=d*c) (hN : X^2-D*Y^2=(d*k)*c)
    (ha : x-t*y=d*a) (hb : t*x-D*y=d*b)
    (hA : X-t*Y=d*k*A) (hB : t*X-D*Y=d*k*B)
    (rx : c ∣ X-x) (ry : c ∣ Y-y) (ra : c ∣ A-a) (rb : c ∣ B-b) :
    ∃ u v : G, S ∣ u-1 ∧ S ∣ v ∧ u^2-D*v^2=k ∧ k ∣ u-t*v := by
  have hd' := mul_ne_zero hd hc
  have hx' := aux_row hd hn ha hb
  obtain ⟨r,hr⟩ := row_dvd hx' rx ry
  have hl : c ∣ A*x+B*y := by
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left ra x) (dvd_mul_of_dvd_left rb y))
      (dvd_refl c) using 1
    linear_combination hx'
  obtain ⟨l,hl⟩ := hl
  let V := x*Y-y*X
  let U := x*X-D*y*Y
  have e₁ : U+t*V=d*c*r := by
    dsimp [U,V]
    linear_combination X*ha + Y*hb + d*hr
  have e₂ : U-t*V=d*c*(k*l) := by
    dsimp [U,V]
    linear_combination x*hA + y*hB + d*k*hl
  have hv₁ : d*c ∣ (2*t)*V := ⟨r-k*l,by linear_combination e₁-e₂⟩
  have hv₂ : d*c ∣ d*V := by
    apply mul_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_right ry x) (dvd_mul_of_dvd_right rx y) using 1
    dsimp [V]; ring
  have hv : d*c ∣ V := by
    obtain ⟨i,j,hij⟩ := ht
    convert dvd_add (dvd_mul_of_dvd_right hv₂ i) (dvd_mul_of_dvd_right hv₁ j) using 1
    linear_combination -V*hij
  obtain ⟨v,hv⟩ := hv
  let u := k*l+t*v
  have hu : U=d*c*u := by
    dsimp [u]
    linear_combination e₂+t*hv
  refine ⟨u,v,?_,?_,?_,⟨l,by dsimp [u]; ring⟩⟩
  · apply (hs.mul_right hs').dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_right (dvd_sub hX hx) x)
      (dvd_mul_of_dvd_right hy (D*(Y-y))) using 1
    dsimp [U] at hu
    linear_combination hn - hu
  · apply (hs.mul_right hs').dvd_of_dvd_mul_left
    rw [← hv]
    exact dvd_sub (dvd_mul_of_dvd_right hY x) (dvd_mul_of_dvd_left hy X)
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    calc
      (d*c)^2 * (u^2-D*v^2) = U^2-D*V^2 := by rw [hu,hv]; ring
      _ = (x^2-D*y^2)*(X^2-D*Y^2) := by dsimp [U,V]; ring
      _ = _ := by rw [hn,hN]; ring

private lemma collision (n : ℕ) : ∃ N : ℕ, ∀ x y a b c : Fin (N+1) → G,
    (∀ i, c i ≠ 0) → (∀ i, (c i).norm.natAbs ≤ n) →
    ∃ i j, i < j ∧ c j = c i ∧
      c i ∣ x j-x i ∧ c i ∣ y j-y i ∧ c i ∣ a j-a i ∧ c i ∣ b j-b i := by
  classical
  let _ := finiteBox n
  let T := Box n × Box n × Box n × Box n × Box n
  let N := Fintype.card T
  refine ⟨N,?_⟩
  intro x y a b c hn hs
  let rem (i : Fin (N+1)) (z : G) : Box n :=
    ⟨z % c i,(GaussianInt.natAbs_norm_mod_lt z (hn i)).le.trans (hs i)⟩
  let f : Fin (N+1) → T := fun i =>
    (⟨c i,hs i⟩,rem i (x i),rem i (y i),rem i (a i),rem i (b i))
  obtain ⟨i,j,he,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self N)
  wlog hij : i < j generalizing i j
  · exact this j i (Ne.symm he) hf.symm (lt_of_le_of_ne (le_of_not_gt hij) he.symm)
  have h : c i = c j := congrArg (fun r : T => r.1.val) hf
  have hx : x i % c i = x j % c j := congrArg (fun r : T => r.2.1.val) hf
  have hy : y i % c i = y j % c j := congrArg (fun r : T => r.2.2.1.val) hf
  have ha : a i % c i = a j % c j := congrArg (fun r : T => r.2.2.2.1.val) hf
  have hb : b i % c i = b j % c j := congrArg (fun r : T => r.2.2.2.2.val) hf
  rw [← h] at hx hy ha hb
  exact ⟨i,j,hij,h.symm,rem_sub hx.symm,rem_sub hy.symm,rem_sub ha.symm,rem_sub hb.symm⟩

/-- A bound independent of the lifted square root or the split modulus. -/
theorem principal_power (hS₀ : S ≠ 0) (hS : ¬ IsUnit S) (hD : ¬ IsSquare D) :
    ∃ N : ℕ, ∀ k t : G, k ≠ 0 → IsCoprime S k → IsCoprime k (2*t) →
      k^N ∣ t^2-D → ∃ h : ℕ, 0 < h ∧ h ≤ N ∧
        ∃ u v : G, S ∣ u-1 ∧ S ∣ v ∧ u^2-D*v^2=k^h ∧ k^h ∣ u-t*v := by
  obtain ⟨N,hN⟩ := collision (324*S.norm.natAbs^2*D.norm.natAbs^2)
  refine ⟨N,?_⟩
  intro k t hk hs ht he
  have data (i : Fin (N+1)) : ∃ x y a b c : G,
      S ∣ x-1 ∧ S ∣ y ∧ x-t*y=k^i.val*a ∧ t*x-D*y=k^i.val*b ∧
      x^2-D*y^2=k^i.val*c ∧ c ≠ 0 ∧ IsCoprime S c ∧
      c.norm.natAbs ≤ 324*S.norm.natAbs^2*D.norm.natAbs^2 := by
    have hi := (pow_dvd_pow k (Nat.le_of_lt_succ i.isLt)).trans he
    obtain ⟨x,y,c,hx,hy,ha,hc,hc₀,hsc,hB⟩ :=
      small_lift (pow_ne_zero i.val hk) hs.pow_right hS₀ hS hD hi
    have hb : k^i.val ∣ t*x-D*y := by
      convert dvd_add (dvd_mul_of_dvd_right ha t) (dvd_mul_of_dvd_left hi y) using 1
      ring
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨x,y,a,b,c,hx,hy,ha,hb,hc,hc₀,hsc,hB⟩
  choose x y a b c hx hy ha hb hc hc₀ hsc hB using data
  obtain ⟨i,j,hij,hc',rx,ry,ra,rb⟩ := hN x y a b c hc₀ hB
  have hj : k^j.val = k^i.val*k^(j.val-i.val) := by
    rw [← pow_add,Nat.add_sub_of_le (Fin.le_def.mp hij.le)]
  have hn := hc j
  have hA := ha j
  have hB' := hb j
  rw [hj,hc'] at hn
  rw [hj] at hA hB'
  refine ⟨j.val-i.val, Nat.sub_pos_of_lt hij, (Nat.sub_le _ _).trans
    (Nat.le_of_lt_succ j.isLt),?_⟩
  exact move_lattice (pow_ne_zero i.val hk) (hc₀ i) ht.pow_left hs.pow_right (hsc i)
    (hx i) (hy i) (hx j) (hy j) (hc i) hn (ha i) (hb i) hA hB' rx ry ra rb

end GoldbachCircleToolkit.GaussianRotation
