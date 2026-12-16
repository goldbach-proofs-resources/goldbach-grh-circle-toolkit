import GoldbachCircleToolkit.ChebyshevPolyPrimeLawKit

/-
  ChebyshevCompositeSquareReduction.lean
  --------------------------------------
  Lean 4.36.0 module (imports the shared ChebyshevPolyPrimeLawKit core) (no Mathlib, no Real, no sorry, no native_decide).

  Entry 056: composite odd-index reduction for square values of odd Chebyshev quotients
    `chebWk k y = W_{2k+1}(y) = T_{2k+1}(y) / y`   (repository k-index convention).

  Main new results:
  1. `chebW_mul`: for odd indices `2k+1` and `2l+1`,
       W_{(2k+1)(2l+1)}(y) = W_{2k+1}(T_{2l+1}(y)) * W_{2l+1}(y),
     i.e. `chebWk (2*k*l + k + l) y = chebWk k (chebT (2*l+1) y) * chebWk l y`.
  2. `common_dvd_chebW_mul`: any common divisor of the two composite factors
     `W_{2k+1}(T_{2l+1}(y))` and `W_{2l+1}(y)` divides `2k+1`.
  3. `mul_eq_square_gcd_squares`: elementary gcd-square structure for positive integers:
     if `x*y = u^2`, then `x = gcd(x,y) * r^2` and `y = gcd(x,y) * s^2`.
  4. Positivity, parity and mod-8/16 structure of `chebWk`.
  5. Composite square reduction: if `|y| >= 2`, `W_{2k+1}(T_{2l+1} y) * W_{2l+1}(y) = u^2`,
     then both factors are the common gcd times squares, and the common gcd divides `2k+1`.
     If additionally that gcd is coprime to `2k+1`, both factors are genuine squares;
     for an odd prime outer index `p = 2k+1` the common squarefree factor is `1` or `p`.
  6. Batch exclusions: for even `y`, `W_k(y)` is `5 mod 8` when `k = 1,2 (mod 4)` and
     is never a square; for odd `y`, `W_k(y) = 1 mod 16`.  In particular, if `p = 2k+1`
     is a prime `3 (mod 4)` and `b = 2l+1` has `b = 3,5 (mod 8)`, then no square value
     `W_{pq}(y)==v^2` exists for even `y`.

  The file imports the shared `ChebyshevPolyPrimeLawKit` core; Chebyshev composition
  and basic gcd lemmas are reused from that core.
  Adapted for goldbach-grh-circle-toolkit from GhostXia/GX-Math (commit 4eace813b1454f3b90e12a40dc7fd7c5e7eb31b2) by @GhostXia.
  License: Apache-2.0.

-/

set_option maxRecDepth 100000

namespace GoldbachCircleToolkit
open ChebyshevPolyPrimeLaw
namespace ChebyshevCompositeSquareReduction

/-! ### 4. Universal Odd-Prime Coprime Splitting of `T_q(y) = y * W_{(q-1)/2}(y)` -/

/-! ### 2. Zero, evenness, and the composite decomposition -/

theorem chebW_zero (k : Nat) :
    chebWk k 0 = (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebWk]
    | 1 => simp [chebWk]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [chebWk]
      rw [h1, h0]
      have hs1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by
        rw [Int.pow_succ]
        grind
      have hs2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by
        rw [Int.pow_succ, hs1]
        grind
      rw [hs2, hs1]
      grind

theorem chebW_neg (k : Nat) (y : Int) : chebWk k (-y) = chebWk k y := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => simp [chebWk]; grind
    | k + 2 =>
      simp only [chebWk]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h : 4 * (-y) ^ 2 - 2 = 4 * y ^ 2 - 2 := by grind
      rw [h]

theorem neg_one_pow_two_mul (n : Nat) : (-1 : Int) ^ (2 * n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h, Int.pow_add, ih]
    decide

theorem chebW_mul (k l : Nat) (y : Int) :
    chebWk (2 * k * l + k + l) y =
      chebWk k (chebT (2 * l + 1) y) * chebWk l y := by
  have hidx : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by
    grind
  have hTleft : chebT ((2 * k + 1) * (2 * l + 1)) y =
      y * chebWk (2 * k * l + k + l) y := by
    rw [hidx]
    exact chebT_odd (2 * k * l + k + l) y
  have hTmid : chebT ((2 * k + 1) * (2 * l + 1)) y =
      chebT (2 * k + 1) (chebT (2 * l + 1) y) :=
    chebT_mul_compose y (2 * l + 1) (2 * k + 1)
  have hTright : chebT (2 * k + 1) (chebT (2 * l + 1) y) =
      chebT (2 * l + 1) y * chebWk k (chebT (2 * l + 1) y) :=
    chebT_odd k (chebT (2 * l + 1) y)
  have hTb : chebT (2 * l + 1) y = y * chebWk l y :=
    chebT_odd l y
  have heq : y * chebWk (2 * k * l + k + l) y =
      y * (chebWk k (chebT (2 * l + 1) y) * chebWk l y) := by
    rw [← hTleft, hTmid, hTright, hTb]
    grind
  by_cases hy : y = 0
  · subst y
    have hT0 : chebT (2 * l + 1) 0 = 0 := by
      rw [chebT_odd]
      simp
    rw [hT0, chebW_zero (2 * k * l + k + l), chebW_zero k, chebW_zero l]
    have hidx2 : 2 * (2 * k * l + k + l) + 1 = (2 * k + 1) * (2 * l + 1) := by
      grind
    have hexp : (-1 : Int) ^ (2 * k * l + k + l) = (-1 : Int) ^ k * (-1 : Int) ^ l := by
      have h : 2 * k * l + k + l = 2 * (k * l) + k + l := by grind
      rw [h, Int.pow_add, Int.pow_add, neg_one_pow_two_mul, Int.one_mul]
    rw [hidx2, hexp]
    rw [Int.natCast_mul]
    grind
  · exact Int.eq_of_mul_eq_mul_left hy heq

/-! ### 3. Common divisors of the two composite factors -/

theorem common_dvd_chebW_mul {d : Int} {k l : Nat} {y : Int}
    (hF : d ∣ chebWk k (chebT (2 * l + 1) y))
    (hG : d ∣ chebWk l y) :
    d ∣ ((2 * k + 1 : Nat) : Int) := by
  have hTb : d ∣ chebT (2 * l + 1) y := by
    rcases hG with ⟨c, hc⟩
    refine ⟨y * c, ?_⟩
    rw [chebT_odd l y, hc]
    grind
  exact common_dvd_y_chebW_dvd_odd hTb hF

/-! ### 4. Positivity for non-small arguments -/

theorem chebT_pos_succ_le {y : Int} (hy : 2 ≤ y) :
    ∀ n : Nat, 0 < chebT n y ∧ chebT n y ≤ chebT (n + 1) y := by
  intro n
  induction n with
  | zero =>
      simp only [chebT]
      omega
  | succ n ih =>
      have hTn : 0 < chebT n y := ih.1
      have hle : chebT n y ≤ chebT (n + 1) y := ih.2
      have hpos1 : 0 < chebT (n + 1) y := by omega
      have h4 : (4 : Int) * chebT (n + 1) y ≤ 2 * y * chebT (n + 1) y := by
        have hy4 : (4 : Int) ≤ 2 * y := by omega
        exact Int.mul_le_mul_of_nonneg_right hy4 (by omega)
      have hrec : chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := rfl
      constructor
      · exact hpos1
      · rw [hrec]
        omega

theorem chebW_pos_of_two_le {k : Nat} {y : Int} (hy : 2 ≤ y) : 0 < chebWk k y := by
  have hT : 0 < chebT (2 * k + 1) y := (chebT_pos_succ_le hy (2 * k + 1)).1
  have hTeq : chebT (2 * k + 1) y = y * chebWk k y := chebT_odd k y
  rw [hTeq] at hT
  have hypos : 0 < y := by omega
  exact Int.pos_of_mul_pos_right hT hypos

theorem chebW_pos_of_abs_ge_two {k : Nat} {y : Int} (hy : 2 ≤ y.natAbs) :
    0 < chebWk k y := by
  have hcast : (2 : Int) ≤ (y.natAbs : Int) := Int.ofNat_le.mpr hy
  have hcases : 2 ≤ y ∨ y ≤ -2 := by
    by_cases hnonneg : 0 ≤ y
    · left
      have h : (y.natAbs : Int) = y := Int.ofNat_natAbs_of_nonneg hnonneg
      omega
    · right
      have hle : y ≤ 0 := by omega
      have h : (y.natAbs : Int) = -y := Int.ofNat_natAbs_of_nonpos hle
      omega
  rcases hcases with hpos | hneg
  · exact chebW_pos_of_two_le (k := k) (y := y) hpos
  · have hposneg : 2 ≤ -y := by omega
    have h := chebW_pos_of_two_le (k := k) (y := -y) hposneg
    rwa [chebW_neg] at h

/-! ### 5. Elementary square/gcd structure -/

/-- Elementary square structure: if `x * y = u^2` with `x,y > 0`, then
    `x = gcd(x,y) * r^2` and `y = gcd(x,y) * s^2`. -/
theorem mul_eq_square_gcd_squares {x y u : Nat} (hx : 0 < x) (hy : 0 < y)
    (heq : x * y = u ^ 2) :
    ∃ r s : Nat, x = Nat.gcd x y * r ^ 2 ∧ y = Nat.gcd x y * s ^ 2 := by
  have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
  have hu_pos : 0 < u := by
    cases u with
    | zero => simp at heq; omega
    | succ n => omega
  let g := Nat.gcd x u
  let x1 := x / g
  let u1 := u / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hx
  have hx_eq : x = g * x1 := by
    have hd := Nat.gcd_dvd_left x u
    dsimp only [x1, g]
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel hd).symm
  have hu_eq : u = g * u1 := by
    have hd := Nat.gcd_dvd_right x u
    dsimp only [u1, g]
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel hd).symm
  have hcop_xu : Nat.gcd x1 u1 = 1 := by
    dsimp only [x1, u1, g]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_left hx
  have hx1_pos : 0 < x1 := by
    have hx' : 0 < g * x1 := by rw [← hx_eq]; exact hx
    exact Nat.pos_of_mul_pos_left hx'
  have hdiv : x ∣ u ^ 2 := ⟨y, heq.symm⟩
  have hx1_dvd_gu : x1 ∣ g * u1 ^ 2 := by
    rcases hdiv with ⟨k, hk⟩
    have h1 : g * (x1 * k) = g * (g * u1 ^ 2) := by
      calc
        g * (x1 * k) = (g * x1) * k := by rw [Nat.mul_assoc]
        _ = x * k := by rw [hx_eq]
        _ = u ^ 2 := hk.symm
        _ = (g * u1) ^ 2 := by rw [hu_eq]
        _ = g * (g * u1 ^ 2) := by rw [Nat.mul_pow]; grind
    have h2 : x1 * k = g * u1 ^ 2 := Nat.eq_of_mul_eq_mul_left hg_pos h1
    exact ⟨k, h2.symm⟩
  have hcop_xu1 : Nat.gcd x1 (u1 ^ 2) = 1 := by
    simpa using (Nat.gcd_pow_right_of_gcd_eq_one (k := 2) (n := x1) (m := u1) hcop_xu)
  have hx1_dvd_gu' : x1 ∣ u1 ^ 2 * g := by rwa [Nat.mul_comm] at hx1_dvd_gu
  have hx1_dvd_g : x1 ∣ g := dvd_mul_of_coprime_nat hcop_xu1 hx1_dvd_gu'
  rcases hx1_dvd_g with ⟨h, hg_eq⟩
  have h_pos : 0 < h := by
    have hg' : 0 < x1 * h := by rw [← hg_eq]; exact hg_pos
    exact Nat.pos_of_mul_pos_left hg'
  have hx_eq2 : x = x1 ^ 2 * h := by
    rw [hx_eq, hg_eq]
    rw [Nat.pow_two]
    grind
  have hu_eq2 : u = x1 * h * u1 := by
    rw [hu_eq, hg_eq]
  have hy_eq : y = h * u1 ^ 2 := by
    have h1 : x1 ^ 2 * h * y = x1 ^ 2 * h * (h * u1 ^ 2) := by
      calc
        x1 ^ 2 * h * y = x * y := by rw [hx_eq2]
        _ = u ^ 2 := heq
        _ = (x1 * h * u1) ^ 2 := by rw [hu_eq2]
        _ = x1 ^ 2 * h * (h * u1 ^ 2) := by rw [Nat.mul_pow]; grind
    have hx1sqh_pos : 0 < x1 ^ 2 * h := by
      have : 0 < x1 ^ 2 := Nat.pow_pos hx1_pos
      exact Nat.mul_pos this h_pos
    exact Nat.eq_of_mul_eq_mul_left hx1sqh_pos h1
  have hcop_sq : Nat.gcd (x1 ^ 2) (u1 ^ 2) = 1 := by
    rw [Nat.pow_gcd_pow, hcop_xu, Nat.one_pow]
  have hgcd : Nat.gcd x y = h := by
    have hx' : x = h * (x1 ^ 2) := by rw [hx_eq2, Nat.mul_comm]
    rw [hx', hy_eq, Nat.gcd_mul_left, hcop_sq, Nat.mul_one]
  refine ⟨x1, u1, ?_, ?_⟩
  · calc
      x = x1 ^ 2 * h := hx_eq2
      _ = h * x1 ^ 2 := by rw [Nat.mul_comm]
      _ = Nat.gcd x y * x1 ^ 2 := by rw [hgcd]
  · calc
      y = h * u1 ^ 2 := hy_eq
      _ = Nat.gcd x y * u1 ^ 2 := by rw [hgcd]

theorem int_mul_eq_square_gcd_squares {x y u : Int} (hx : 0 < x) (hy : 0 < y)
    (heq : x * y = u ^ 2) :
    ∃ r s : Int,
      x = (Nat.gcd x.natAbs y.natAbs : Int) * r ^ 2 ∧
      y = (Nat.gcd x.natAbs y.natAbs : Int) * s ^ 2 := by
  have hnat : x.natAbs * y.natAbs = u.natAbs ^ 2 := by
    have h := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hxpos : 0 < x.natAbs := Int.natAbs_pos.mpr (by omega)
  have hypos : 0 < y.natAbs := Int.natAbs_pos.mpr (by omega)
  rcases mul_eq_square_gcd_squares hxpos hypos hnat with ⟨r0, s0, hr, hs⟩
  let h := Nat.gcd x.natAbs y.natAbs
  have hr' : x.natAbs = h * r0 ^ 2 := hr
  have hs' : y.natAbs = h * s0 ^ 2 := hs
  refine ⟨(r0 : Int), (s0 : Int), ?_, ?_⟩
  · change x = (h : Int) * (r0 : Int) ^ 2
    calc
      x = (x.natAbs : Int) := Int.eq_natAbs_of_nonneg (a := x) (by omega)
      _ = ↑(h * r0 ^ 2) := by rw [hr']
      _ = (h : Int) * (r0 : Int) ^ 2 := by rw [Int.natCast_mul, Int.natCast_pow]
  · change y = (h : Int) * (s0 : Int) ^ 2
    calc
      y = (y.natAbs : Int) := Int.eq_natAbs_of_nonneg (a := y) (by omega)
      _ = ↑(h * s0 ^ 2) := by rw [hs']
      _ = (h : Int) * (s0 : Int) ^ 2 := by rw [Int.natCast_mul, Int.natCast_pow]

/-! ### 5b. Growth of odd Chebyshev values -/

theorem chebT_odd_ge_two {l : Nat} {y : Int} (hy : 2 ≤ y) :
    2 ≤ chebT (2 * l + 1) y := by
  have hstep : ∀ n : Nat, chebT n y ≤ chebT (n + 1) y := by
    intro n
    exact (chebT_pos_succ_le hy n).2
  have hle : chebT 1 y ≤ chebT (2 * l + 1) y := by
    induction l with
    | zero => simp [chebT]
    | succ l ih =>
        have h1 := hstep (2 * l + 1)
        have h2 := hstep (2 * l + 2)
        have h3 : 2 * (l + 1) + 1 = 2 * l + 3 := by omega
        have h4 : 2 * l + 2 + 1 = 2 * l + 3 := by omega
        have h5 : 2 * l + 1 + 1 = 2 * l + 2 := by omega
        rw [h3]
        rw [h4] at h2
        rw [h5] at h1
        omega
  have h1 : chebT 1 y = y := rfl
  omega

theorem chebT_odd_natAbs_ge_two {l : Nat} {y : Int} (hy : 2 ≤ y.natAbs) :
    2 ≤ (chebT (2 * l + 1) y).natAbs := by
  have hcast : (2 : Int) ≤ (y.natAbs : Int) := Int.ofNat_le.mpr hy
  have hcases : 2 ≤ y ∨ y ≤ -2 := by
    by_cases hnonneg : 0 ≤ y
    · left
      have h : (y.natAbs : Int) = y := Int.ofNat_natAbs_of_nonneg hnonneg
      omega
    · right
      have hle : y ≤ 0 := by omega
      have h : (y.natAbs : Int) = -y := Int.ofNat_natAbs_of_nonpos hle
      omega
  rcases hcases with hpos | hneg
  · have hT : 2 ≤ chebT (2 * l + 1) y := chebT_odd_ge_two (l := l) hpos
    have hnonneg : 0 ≤ chebT (2 * l + 1) y := by omega
    have h : ((chebT (2 * l + 1) y).natAbs : Int) = chebT (2 * l + 1) y :=
      Int.ofNat_natAbs_of_nonneg hnonneg
    have h2 : (2 : Int) ≤ ((chebT (2 * l + 1) y).natAbs : Int) := by omega
    exact Int.ofNat_le.mp h2
  · have hposneg : 2 ≤ -y := by omega
    have hT : 2 ≤ chebT (2 * l + 1) (-y) := chebT_odd_ge_two (l := l) hposneg
    have hnegT : chebT (2 * l + 1) y = -chebT (2 * l + 1) (-y) := by
      rw [chebT_odd l y, chebT_odd l (-y), chebW_neg]
      grind
    have hTneg : chebT (2 * l + 1) y ≤ -2 := by omega
    have hnonpos : chebT (2 * l + 1) y ≤ 0 := by omega
    have h : ((chebT (2 * l + 1) y).natAbs : Int) = -chebT (2 * l + 1) y :=
      Int.ofNat_natAbs_of_nonpos hnonpos
    have h2 : (2 : Int) ≤ ((chebT (2 * l + 1) y).natAbs : Int) := by omega
    exact Int.ofNat_le.mp h2

/-! ### 6. Composite square reduction theorems -/

/-- Outer factor `W_{2k+1}(T_{2l+1}(y))` in the composite decomposition. -/
def compositeOuter (k l : Nat) (y : Int) : Int :=
  chebWk k (chebT (2 * l + 1) y)

/-- Inner factor `W_{2l+1}(y)` in the composite decomposition. -/
def compositeInner (l : Nat) (y : Int) : Int := chebWk l y

/-- The common gcd of the two composite factors. -/
def compositeGcd (k l : Nat) (y : Int) : Nat :=
  Nat.gcd (compositeOuter k l y).natAbs (compositeInner l y).natAbs

theorem chebW_mul_factors (k l : Nat) (y : Int) :
    chebWk (2 * k * l + k + l) y = compositeOuter k l y * compositeInner l y :=
  chebW_mul k l y

/-- **Composite square structure.**  If `|y| >= 2` and
    `W_{(2k+1)(2l+1)}(y) = u^2`, then the two factors are equal to the common gcd
    times integer squares, and that gcd divides the outer odd index `2k+1`. -/
theorem chebW_composite_square_structure {k l : Nat} {y u : Int}
    (hy : 2 ≤ y.natAbs)
    (heq : chebWk (2 * k * l + k + l) y = u ^ 2) :
    ∃ r s : Int,
      compositeOuter k l y = (compositeGcd k l y : Int) * r ^ 2 ∧
      compositeInner l y = (compositeGcd k l y : Int) * s ^ 2 ∧
      compositeGcd k l y ∣ 2 * k + 1 := by
  let F := compositeOuter k l y
  let G := compositeInner l y
  let h := compositeGcd k l y
  have hFpos : 0 < F := chebW_pos_of_abs_ge_two (k := k)
    (chebT_odd_natAbs_ge_two (l := l) hy)
  have hGpos : 0 < G := chebW_pos_of_abs_ge_two (k := l) hy
  have hprod : F * G = u ^ 2 := by
    have hm := chebW_mul k l y
    dsimp only [F, G, compositeOuter, compositeInner]
    rw [← hm]
    exact heq
  rcases int_mul_eq_square_gcd_squares hFpos hGpos hprod with ⟨r, s, hr, hs⟩
  have hdvdF : (h : Int) ∣ F := by
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left F.natAbs G.natAbs)
  have hdvdG : (h : Int) ∣ G := by
    exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right F.natAbs G.natAbs)
  have hdvdInt : (h : Int) ∣ ((2 * k + 1 : Nat) : Int) := by
    exact common_dvd_chebW_mul (k := k) (l := l) (y := y) hdvdF hdvdG
  have hdvdNat : h ∣ 2 * k + 1 := Int.ofNat_dvd.mp hdvdInt
  refine ⟨r, s, ?_, ?_, ?_⟩
  · simpa [F, G, h, compositeOuter, compositeInner, compositeGcd] using hr
  · simpa [F, G, h, compositeOuter, compositeInner, compositeGcd] using hs
  · simpa [h, compositeGcd] using hdvdNat

/-! ### 7. Mod-8 structure for even arguments -/

theorem four_y_sq_mod_eight_eq_zero {y : Int} (hy : 2 ∣ y) : (4 * y ^ 2) % 8 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rcases hy with ⟨z, rfl⟩
  refine ⟨2 * z * z, ?_⟩
  grind

theorem chebW_one_mod8_of_even {y : Int} (hy : 2 ∣ y) : chebWk 1 y % 8 = 5 := by
  have h4 := four_y_sq_mod_eight_eq_zero hy
  simp only [chebWk]
  rw [Int.sub_emod, h4]
  decide

theorem chebW_coeff_mod8_of_even {y : Int} (hy : 2 ∣ y) : (4 * y ^ 2 - 2) % 8 = 6 := by
  have h4 := four_y_sq_mod_eight_eq_zero hy
  rw [Int.sub_emod, h4]
  decide

theorem chebW_step_mod8_of_even {n : Nat} {y : Int} (hy : 2 ∣ y) :
    chebWk (n + 2) y % 8 = (6 * chebWk (n + 1) y - chebWk n y) % 8 := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hdiff : chebWk (n + 2) y - (6 * chebWk (n + 1) y - chebWk n y) =
      (4 * y * y - 8) * chebWk (n + 1) y := by
    simp only [chebWk]
    grind
  rw [hdiff]
  apply Int.emod_eq_zero_of_dvd
  rcases hy with ⟨z, rfl⟩
  refine ⟨(2 * z * z - 1) * chebWk (n + 1) (2 * z), ?_⟩
  grind

/-- Residue table for `chebWk k y mod 8` when `y` is even. -/
def evenMod8 (k : Nat) : Int :=
  match k % 4 with
  | 0 => 1
  | 1 => 5
  | 2 => 5
  | _ => 1

theorem emod_six_mul_sub_congr {a b c d m : Int}
    (ha : a % m = c) (hb : b % m = d) :
    (6 * a - b) % m = (6 * c - d) % m := by
  have hc : c % m = c := by rw [← ha, Int.emod_emod]
  have hd : d % m = d := by rw [← hb, Int.emod_emod]
  have h1 : (a - c) % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [ha, hc]
  have h2 : (b - d) % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [hb, hd]
  have h1d : m ∣ a - c := Int.dvd_of_emod_eq_zero h1
  have h2d : m ∣ b - d := Int.dvd_of_emod_eq_zero h2
  rcases h1d with ⟨u, hu⟩
  rcases h2d with ⟨v, hv⟩
  have hdiff : (6 * a - b) - (6 * c - d) = 6 * (a - c) - (b - d) := by grind
  have hdvd : m ∣ (6 * a - b) - (6 * c - d) := by
    rw [hdiff, hu, hv]
    exact ⟨6 * u - v, by grind⟩
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr ((Int.dvd_iff_emod_eq_zero).mp hdvd)

theorem evenMod8_mod8 (k : Nat) : evenMod8 k % 8 = evenMod8 k := by
  unfold evenMod8
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h <;> rw [h] <;> decide

theorem evenMod8_step (k : Nat) :
    (6 * evenMod8 (k + 1) - evenMod8 k) % 8 = evenMod8 (k + 2) := by
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h
  · have h1 : (k + 1) % 4 = 1 := by omega
    have h2 : (k + 2) % 4 = 2 := by omega
    simp only [evenMod8, h, h1, h2]
    decide
  · have h1 : (k + 1) % 4 = 2 := by omega
    have h2 : (k + 2) % 4 = 3 := by omega
    simp only [evenMod8, h, h1, h2]
    decide
  · have h1 : (k + 1) % 4 = 3 := by omega
    have h2 : (k + 2) % 4 = 0 := by omega
    simp only [evenMod8, h, h1, h2]
    decide
  · have h1 : (k + 1) % 4 = 0 := by omega
    have h2 : (k + 2) % 4 = 1 := by omega
    simp only [evenMod8, h, h1, h2]
    decide

theorem chebW_mod8_even (k : Nat) {y : Int} (hy : 2 ∣ y) :
    chebWk k y % 8 = evenMod8 k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebWk, evenMod8]
    | 1 => simpa [evenMod8] using chebW_one_mod8_of_even hy
    | k + 2 =>
        have hrec := chebW_step_mod8_of_even (n := k) hy
        have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        rw [hrec]
        rw [emod_six_mul_sub_congr (m := 8) h1 h0]
        exact evenMod8_step k

theorem sq_mod_eight_ne_five (v : Int) : v ^ 2 % 8 ≠ 5 := by
  have hmod : v ^ 2 % 8 = (v % 8) ^ 2 % 8 := by
    have hv2 : v ^ 2 = v * v := by rw [Int.pow_succ, Int.pow_one]
    have hv2' : (v % 8) ^ 2 = (v % 8) * (v % 8) := by rw [Int.pow_succ, Int.pow_one]
    rw [hv2, hv2', Int.mul_emod]
  rw [hmod]
  have hnn : 0 ≤ v % 8 := Int.emod_nonneg v (by decide)
  have hlt : v % 8 < 8 := Int.emod_lt_of_pos v (by decide)
  have hv : v % 8 = 0 ∨ v % 8 = 1 ∨ v % 8 = 2 ∨ v % 8 = 3 ∨
      v % 8 = 4 ∨ v % 8 = 5 ∨ v % 8 = 6 ∨ v % 8 = 7 := by omega
  rcases hv with h | h | h | h | h | h | h | h <;> (rw [h]; decide)

theorem chebW_not_square_of_even_y_mod4 {k : Nat} {y v : Int}
    (hy : 2 ∣ y) (hk : k % 4 = 1 ∨ k % 4 = 2) : chebWk k y ≠ v ^ 2 := by
  intro heq
  have h5 : chebWk k y % 8 = 5 := by
    rw [chebW_mod8_even k hy]
    unfold evenMod8
    rcases hk with h | h <;> rw [h] <;> decide
  rw [heq] at h5
  exact sq_mod_eight_ne_five v h5

theorem two_dvd_chebT_odd_of_two_dvd {l : Nat} {y : Int} (hy : 2 ∣ y) :
    2 ∣ chebT (2 * l + 1) y := by
  rw [chebT_odd l y]
  rcases hy with ⟨z, hz⟩
  refine ⟨z * chebWk l y, ?_⟩
  rw [hz]
  grind

theorem mul_sq_mod8_not_five_of_mod3 {p r : Int} (hp : p % 8 = 3) :
    p * r ^ 2 % 8 ≠ 5 := by
  intro h
  have hpr : p * r ^ 2 % 8 = ((p % 8) * (r ^ 2 % 8)) % 8 := by
    rw [Int.mul_emod]
  rw [hpr, hp] at h
  rcases cube_sq_mod8_cases r with h0 | h1 | h4
  · rw [h0] at h
    exact absurd h (by decide)
  · rw [h1] at h
    exact absurd h (by decide)
  · rw [h4] at h
    exact absurd h (by decide)

theorem mul_sq_mod8_not_one_of_mod7 {p r : Int} (hp : p % 8 = 7) :
    p * r ^ 2 % 8 ≠ 1 := by
  intro h
  have hpr : p * r ^ 2 % 8 = ((p % 8) * (r ^ 2 % 8)) % 8 := by
    rw [Int.mul_emod]
  rw [hpr, hp] at h
  rcases cube_sq_mod8_cases r with h0 | h1 | h4
  · rw [h0] at h
    exact absurd h (by decide)
  · rw [h1] at h
    exact absurd h (by decide)
  · rw [h4] at h
    exact absurd h (by decide)

theorem chebW_composite_square_factors_of_coprime {k l : Nat} {y u : Int}
    (hy : 2 ≤ y.natAbs)
    (hcop : compositeGcd k l y = 1)
    (heq : chebWk (2 * k * l + k + l) y = u ^ 2) :
    (∃ r : Int, compositeOuter k l y = r ^ 2) ∧
    (∃ s : Int, compositeInner l y = s ^ 2) := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  rw [hcop] at hr hs
  refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · simpa using hr
  · simpa using hs

theorem chebW_composite_square_factors_of_coprime_outer {k l : Nat} {y u : Int}
    (hy : 2 ≤ y.natAbs)
    (hcop : Nat.gcd (2 * k + 1) (compositeInner l y).natAbs = 1)
    (heq : chebWk (2 * k * l + k + l) y = u ^ 2) :
    (∃ r : Int, compositeOuter k l y = r ^ 2) ∧
    (∃ s : Int, compositeInner l y = s ^ 2) := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  have hGdvd : compositeGcd k l y ∣ (compositeInner l y).natAbs :=
    Nat.gcd_dvd_right (compositeOuter k l y).natAbs (compositeInner l y).natAbs
  have hOne : compositeGcd k l y ∣ 1 := by
    have h := Nat.dvd_gcd hdvd hGdvd
    rw [hcop] at h
    exact h
  have hg1 : compositeGcd k l y = 1 := Nat.dvd_one.mp hOne
  rw [hg1] at hr hs
  refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · simpa using hr
  · simpa using hs

theorem compositeGcd_eq_one_or_outer_of_prime {k l : Nat} {y u : Int}
    (hp : IsPrime (2 * k + 1)) (hy : 2 ≤ y.natAbs)
    (heq : chebWk (2 * k * l + k + l) y = u ^ 2) :
    compositeGcd k l y = 1 ∨ compositeGcd k l y = 2 * k + 1 := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  exact hp.2 _ hdvd

theorem chebW_odd_prime_outer_not_square_of_even_y
    {k l : Nat} {y v : Int}
    (hp : IsPrime (2 * k + 1))
    (hpmod : (2 * k + 1) % 4 = 3)
    (hy : 2 ≤ y.natAbs)
    (hy2 : 2 ∣ y)
    (hl : l % 4 = 1 ∨ l % 4 = 2) :
    chebWk (2 * k * l + k + l) y ≠ v ^ 2 := by
  intro heq
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := v) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  have hgcases : compositeGcd k l y = 1 ∨ compositeGcd k l y = 2 * k + 1 :=
    hp.2 _ hdvd
  have hk : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases hgcases with hg | hg
  · have hGsq : compositeInner l y = s ^ 2 := by
      rw [hg] at hs
      simpa using hs
    have hGmod : compositeInner l y % 8 = 5 := by
      have h := chebW_mod8_even l hy2
      unfold compositeInner
      rw [h]
      unfold evenMod8
      rcases hl with h | h <;> rw [h] <;> decide
    have h5 : s ^ 2 % 8 = 5 := by
      rw [← hGsq]
      exact hGmod
    exact sq_mod_eight_ne_five s h5
  · have hFsrc : compositeOuter k l y = ((2 * k + 1 : Nat) : Int) * r ^ 2 := by
      rw [hg] at hr
      exact hr
    have hTeven : 2 ∣ chebT (2 * l + 1) y := two_dvd_chebT_odd_of_two_dvd (l := l) hy2
    have hFmod0 := chebW_mod8_even k hTeven
    rcases hk with hk1 | hk3
    · have hp8 : ((2 * k + 1 : Nat) : Int) % 8 = 3 := by omega
      have hFmod : compositeOuter k l y % 8 = 5 := by
        unfold compositeOuter
        rw [hFmod0]
        unfold evenMod8
        rw [hk1]
        decide
      have hpr : ((2 * k + 1 : Nat) : Int) * r ^ 2 % 8 = 5 := by
        rw [← hFsrc, hFmod]
      exact mul_sq_mod8_not_five_of_mod3 hp8 hpr
    · have hp8 : ((2 * k + 1 : Nat) : Int) % 8 = 7 := by omega
      have hFmod : compositeOuter k l y % 8 = 1 := by
        unfold compositeOuter
        rw [hFmod0]
        unfold evenMod8
        rw [hk3]
        decide
      have hpr : ((2 * k + 1 : Nat) : Int) * r ^ 2 % 8 = 1 := by
        rw [← hFsrc, hFmod]
      exact mul_sq_mod8_not_one_of_mod7 hp8 hpr

/-! ### 8. Mod-16 structure for odd arguments -/

theorem odd_represent {y : Int} (hy : y % 2 = 1) : ∃ z : Int, y = 2 * z + 1 := by
  refine ⟨y / 2, ?_⟩
  have h := Int.mul_ediv_add_emod y 2
  rw [hy] at h
  omega

theorem emod_const_mul_sub_congr (c : Int) {a b c' d m : Int}
    (ha : a % m = c') (hb : b % m = d) :
    (c * a - b) % m = (c * c' - d) % m := by
  have hc : c' % m = c' := by rw [← ha, Int.emod_emod]
  have hd : d % m = d := by rw [← hb, Int.emod_emod]
  have h1 : (a - c') % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [ha, hc]
  have h2 : (b - d) % m = 0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [hb, hd]
  have h1d : m ∣ a - c' := Int.dvd_of_emod_eq_zero h1
  have h2d : m ∣ b - d := Int.dvd_of_emod_eq_zero h2
  rcases h1d with ⟨u, hu⟩
  rcases h2d with ⟨v, hv⟩
  have hdiff : (c * a - b) - (c * c' - d) = c * (a - c') - (b - d) := by grind
  have hdvd : m ∣ (c * a - b) - (c * c' - d) := by
    rw [hdiff, hu, hv]
    exact ⟨c * u - v, by grind⟩
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr ((Int.dvd_iff_emod_eq_zero).mp hdvd)

theorem chebW_one_mod16_of_odd {y : Int} (hy : y % 2 = 1) : chebWk 1 y % 16 = 1 := by
  rcases odd_represent hy with ⟨z, rfl⟩
  simp only [chebWk]
  have h : 4 * (2 * z + 1) ^ 2 - 3 = 1 + 16 * (z * z + z) := by grind
  rw [h, Int.mul_comm 16 (z * z + z)]
  rw [Int.add_mul_emod_self_right]
  decide

theorem chebW_step_mod16_of_odd {n : Nat} {y : Int} (hy : y % 2 = 1) :
    chebWk (n + 2) y % 16 = (2 * chebWk (n + 1) y - chebWk n y) % 16 := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hdiff : chebWk (n + 2) y - (2 * chebWk (n + 1) y - chebWk n y) =
      (4 * y * y - 4) * chebWk (n + 1) y := by
    simp only [chebWk]
    grind
  rw [hdiff]
  apply Int.emod_eq_zero_of_dvd
  rcases odd_represent hy with ⟨z, rfl⟩
  refine ⟨z * (z + 1) * chebWk (n + 1) (2 * z + 1), ?_⟩
  grind

theorem chebW_mod16_odd (k : Nat) {y : Int} (hy : y % 2 = 1) :
    chebWk k y % 16 = 1 := by
  have hbase := chebW_one_mod16_of_odd hy
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => simp [chebWk]
    | 1 => simpa [chebWk] using hbase
    | k + 2 =>
        have hrec := chebW_step_mod16_of_odd (n := k) hy
        have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        rw [hrec]
        rw [emod_const_mul_sub_congr (c := 2) (m := 16) h1 h0]
        decide

/-- Prime outer index: the common squarefree factor is `1` or the outer odd prime. -/
theorem chebW_composite_square_prime_outer_options {k l : Nat} {y u : Int}
    (hp : IsPrime (2 * k + 1)) (hy : 2 ≤ y.natAbs)
    (heq : chebWk (2 * k * l + k + l) y = u ^ 2) :
    (∃ r s : Int,
      compositeOuter k l y = r ^ 2 ∧ compositeInner l y = s ^ 2) ∨
    (∃ r s : Int,
      compositeOuter k l y = ((2 * k + 1 : Nat) : Int) * r ^ 2 ∧
      compositeInner l y = ((2 * k + 1 : Nat) : Int) * s ^ 2) := by
  rcases chebW_composite_square_structure (k := k) (l := l) (y := y) (u := u) hy heq with
    ⟨r, s, hr, hs, hdvd⟩
  have hg := hp.2 _ hdvd
  rcases hg with hg1 | hgp
  · left
    rw [hg1] at hr hs
    refine ⟨r, s, ?_, ?_⟩
    · simpa using hr
    · simpa using hs
  · right
    rw [hgp] at hr hs
    exact ⟨r, s, hr, hs⟩

/-- Batch exclusion in odd-index form: for even `y`, `W_n(y)` is not a square when
    `n = 3` or `5 (mod 8)`. -/
theorem chebW_odd_index_not_square_of_even_y {n : Nat} {y v : Int}
    (hn : n % 2 = 1) (hn8 : n % 8 = 3 ∨ n % 8 = 5) (hy : 2 ∣ y) :
    chebWk (n / 2) y ≠ v ^ 2 := by
  apply chebW_not_square_of_even_y_mod4 (k := n / 2) (y := y) hy
  have hdiv : n = 2 * (n / 2) + 1 := by
    have h := Nat.div_add_mod n 2
    omega
  omega

/-- **Composite descent at a prime outer index congruent to `3 mod 4`**:
    for even `y` with `|y| >= 2` and an odd inner index `b = 3,5 (mod 8)`,
    no square `W_{p b}(y) = v^2` exists. -/
theorem chebW_odd_index_odd_prime_outer_not_square_of_even_y
    {p b : Nat} {y v : Int}
    (hp : IsPrime p) (hp4 : p % 4 = 3) (hb : b % 2 = 1)
    (hb8 : b % 8 = 3 ∨ b % 8 = 5)
    (hy : 2 ≤ y.natAbs) (hy2 : 2 ∣ y) :
    chebWk ((p * b) / 2) y ≠ v ^ 2 := by
  let k := p / 2
  let l := b / 2
  have hp_eq : p = 2 * k + 1 := by dsimp only [k]; omega
  have hb_eq : b = 2 * l + 1 := by dsimp only [l]; omega
  have hprod : (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1 := by grind
  have hidx : (p * b) / 2 = 2 * k * l + k + l := by
    rw [hp_eq, hb_eq, hprod]
    omega
  have hp' : IsPrime (2 * k + 1) := by rwa [← hp_eq]
  have hpmod : (2 * k + 1) % 4 = 3 := by omega
  have hl : l % 4 = 1 ∨ l % 4 = 2 := by omega
  have hmain := chebW_odd_prime_outer_not_square_of_even_y (k := k) (l := l)
    (y := y) (v := v) hp' hpmod hy hy2 hl
  simpa [hidx] using hmain


end ChebyshevCompositeSquareReduction

end GoldbachCircleToolkit
