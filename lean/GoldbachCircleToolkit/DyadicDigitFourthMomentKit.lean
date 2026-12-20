/- Copyright (c) 2026 hoot22. Released under Apache-2.0. See LICENSE. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Digits.Defs

/-!
# A fourth moment for the binary digit generating polynomial

The grid has one point for each binary word of length n. The sum in
`digits_bound` omits the constant frequency and uses counting measure.
Pairing opposite roots keeps three Fourier coefficients at each step.
Their row sums differ from one by the fourth power of the bias.
-/

namespace GoldbachCircleToolkit.DyadicDigitFourthMoment
open ComplexConjugate Finset
noncomputable section

structure Moments where
  a : ℂ
  b : ℂ
  c : ℂ

private def initial : Moments := ⟨1,1,1⟩

private def u (z : ℂ) := 2 * (1 + z * conj z)
private def y (z : ℂ) := (1-z)*(1+conj z)
private def w (z : ℂ) := (1+z)*(1-conj z)

private def step (z : ℂ) (v : Moments) : Moments :=
  ⟨((u z ^ 2 + 2 * y z * w z) * v.a + y z ^ 2 * v.b + w z ^ 2 * v.c) / 8,
    (2*u z*w z*v.a + 2*u z*y z*v.b) / 8,
    (2*u z*y z*v.a + 2*u z*w z*v.c) / 8⟩

private def iterate (z : ℂ) : ℕ → Moments
  | 0 => initial
  | n+1 => step z (iterate z n)

private theorem rows (z : ℂ) (v : Moments) :
    (step z v).a = (1 + (z * conj z)^2)*v.a +
      (y z ^ 2 / 8)*(v.b-v.a) + (w z ^ 2 / 8)*(v.c-v.a) ∧
    (step z v).b = (1 - (z * conj z)^2)*v.a + (u z * y z / 4)*(v.b-v.a) ∧
    (step z v).c = (1 - (z * conj z)^2)*v.a + (u z * w z / 4)*(v.c-v.a) := by
  simp only [step,u,y,w]
  constructor
  · ring
  constructor <;> ring

private theorem controls (z : ℂ) (hz : ‖z‖ ≤ 1/100) :
    ‖y z ^ 2 / 8‖ ≤ 7/50 ∧ ‖w z ^ 2 / 8‖ ≤ 7/50 ∧
    ‖u z * y z / 4‖ ≤ 27/50 ∧ ‖u z * w z / 4‖ ≤ 27/50 := by
  have ha (t : ℂ) (ht : ‖t‖ ≤ 1/100) : ‖1+t‖ ≤ 101/100 ∧ ‖1-t‖ ≤ 101/100 := by
    constructor
    · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hc := ha (conj z) (by rwa [RCLike.norm_conj])
  have hy : ‖y z‖ ≤ 103/100 := by
    rw [y,norm_mul]
    exact (mul_le_mul (ha z hz).2 hc.1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hw : ‖w z‖ ≤ 103/100 := by
    rw [w,norm_mul]
    exact (mul_le_mul (ha z hz).1 hc.2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hu : ‖u z‖ ≤ 202/100 := by
    rw [u,norm_mul,Complex.norm_ofNat]
    have hx : ‖z * conj z‖ ≤ 1/100 := by
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_mul hz hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [(ha _ hx).1]
  simp only [norm_div,norm_pow,norm_mul,Complex.norm_ofNat]
  refine ⟨?_,?_,?_,?_⟩
  · linarith [pow_le_pow_left₀ (norm_nonneg _) hy 2]
  · linarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]
  · linarith [mul_le_mul hu hy (norm_nonneg _) (by norm_num)]
  · linarith [mul_le_mul hu hw (norm_nonneg _) (by norm_num)]

private def Stable (v : Moments) (r B : ℝ) : Prop :=
  ‖v.a‖ ≤ B ∧ ‖v.b - v.a‖ ≤ 12*r*B ∧ ‖v.c - v.a‖ ≤ 12*r*B

private theorem advance (z : ℂ) (hz : ‖z‖ ≤ 1/100) (v : Moments) (B : ℝ)
    (h : Stable v (‖z‖^4) B) :
    Stable (step z v) (‖z‖^4) ((1+5*‖z‖^4)*B) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ea,eb,ec⟩ := rows z v
  obtain ⟨ay,aw,by',bw⟩ := controls z hz
  have hB := (norm_nonneg _).trans ha
  have hr : 0 ≤ ‖z‖^4 * B := by positivity
  have ht : ‖(z * conj z)^2 * v.a‖ ≤ ‖z‖^4 * B := by
    rw [norm_mul,norm_pow,norm_mul,RCLike.norm_conj,← sq,← pow_mul]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have da : ‖(step z v).a - v.a‖ ≤ (109/25)*‖z‖^4*B := by
    rw [ea,show ∀ x : ℂ, (1+x)*v.a + y z ^ 2 / 8 * (v.b-v.a) +
      w z ^ 2 / 8 * (v.c-v.a) - v.a =
      x*v.a + y z ^ 2 / 8 * (v.b-v.a) + w z ^ 2 / 8 * (v.c-v.a) from by intro; ring]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul (y z ^ 2 / 8),norm_mul (w z ^ 2 / 8)]
    linarith [mul_le_mul ay hb (norm_nonneg _) (by norm_num),
      mul_le_mul aw hc (norm_nonneg _) (by norm_num)]
  have aux (x t : ℂ) (hx : ‖x‖ ≤ 27/50) (ht' : ‖t‖ ≤ 12*‖z‖^4*B) :
      ‖(1-(z*conj z)^2)*v.a + x*t - (step z v).a‖ ≤
        12*‖z‖^4*((1+5*‖z‖^4)*B) := by
    rw [show (1-(z*conj z)^2)*v.a + x*t - (step z v).a =
      x*t - (z*conj z)^2*v.a - ((step z v).a-v.a) by ring]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [norm_mul x]
    linarith [mul_le_mul hx ht' (norm_nonneg _) (by norm_num),
      show 0 ≤ ‖z‖^4*(‖z‖^4*B) by positivity]
  refine ⟨?_,eb.symm ▸ ?_,ec.symm ▸ ?_⟩
  · have := norm_add_le ((step z v).a-v.a) v.a
    rw [sub_add_cancel] at this
    linarith
  · exact aux _ _ by' hb
  · exact aux _ _ bw hc

private theorem moment_bound (z : ℂ) (hz : ‖z‖ ≤ 1/100) (n : ℕ) :
    ‖(iterate z n).a‖ ≤ (1+5*‖z‖^4)^n := by
  suffices Stable (iterate z n) (‖z‖^4) ((1+5*‖z‖^4)^n) from this.1
  induction n with
  | zero =>
    simp [Stable,iterate,initial]
  | succ n ih =>
    rw [iterate,pow_succ' (1+5*‖z‖^4) n]
    exact advance _ hz _ _ ih

def root (n j : ℕ) := Complex.exp (j * (2*Real.pi*Complex.I) / 2^n)
def factor (z t : ℂ) := ((1+z)+(1-z)*t)/2
def prodF (z : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n+1, t => factor z t * prodF z n (t^2)

private def test (z : ℂ) (n : ℕ) (f : ℂ → ℂ) :=
  ∑ j ∈ range (2^n), (‖prodF z n (root n j)‖ : ℂ)^4 * f (root n j)

private theorem root_neg (n j : ℕ) : root (n+1) (2^n+j) = -root (n+1) j := by
  unfold root
  push_cast
  rw [show ((2:ℂ)^n+j)*(2*Real.pi*Complex.I)/2^(n+1) =
    Real.pi*Complex.I + j*(2*Real.pi*Complex.I)/2^(n+1) by
      rw [pow_succ];field_simp,Complex.exp_add, Complex.exp_pi_mul_I,neg_one_mul]

private theorem root_sq (n j : ℕ) : root (n+1) j ^ 2 = root n j := by
  unfold root
  rw [sq,← Complex.exp_add,pow_succ]
  congr 1
  ring

private theorem unit_root (n j : ℕ) : root n j * conj (root n j) = 1 := by
  have hn : ‖root n j‖ = 1 := by
    unfold root
    rw [Complex.norm_exp]
    have him : ((2 : ℂ)^n).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_im]
    simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im,him]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]

private theorem fourth (z t : ℂ) (ht : t * conj t = 1) :
    (‖factor z t‖ : ℂ)^4 = (u z + y z*t + w z*conj t)^2 / 16 := by
  rw [show 4=2*2 by rfl,pow_mul,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  have h : factor z t * conj (factor z t) = (u z + y z*t + w z*conj t)/4 := by
    simp only [factor,u,y,w,map_div₀,map_add,map_sub,map_one,map_ofNat,map_mul]
    linear_combination ((1-z)*(1-conj z)/4) * ht
  rw [h];ring

private theorem pair (z t : ℂ) (ht : t * conj t = 1) :
    let a := (‖factor z t‖ : ℂ)^4
    let b := (‖factor z (-t)‖ : ℂ)^4
    a+b = ((u z ^ 2 + 2 * y z * w z) + y z ^ 2 * t^2 + w z ^ 2 * conj (t^2)) / 8 ∧
    a*t+b*(-t) = (2*u z*w z + 2*u z*y z*t^2) / 8 ∧
    a*conj t+b*conj (-t) = (2*u z*y z + 2*u z*w z*conj (t^2)) / 8 := by
  dsimp only
  rw [fourth _ _ ht,fourth _ _ (by rw [map_neg,neg_mul_neg,ht]),map_neg,map_pow]
  constructor
  · linear_combination (y z*w z/4) * ht
  constructor
  · linear_combination (u z*w z/4) * ht
  · linear_combination (u z*y z/4) * ht

private theorem lift_test (z : ℂ) (n : ℕ) (f g : ℂ → ℂ)
    (h : ∀ t : ℂ, t * conj t = 1 →
      (‖factor z t‖ : ℂ)^4*f t + (‖factor z (-t)‖ : ℂ)^4*f (-t) = g (t^2)) :
    test z (n+1) f = test z n g := by
  unfold test
  rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [root_neg,prodF,prodF,neg_sq,← root_sq n j,← h _ (unit_root _ _)]
  simp only [norm_mul,Complex.ofReal_mul,mul_pow]
  ring

private theorem grid_aux (z : ℂ) (n : ℕ) :
    test z n (fun _ => 1) = (iterate z n).a ∧
    test z n id = (iterate z n).b ∧
    test z n (fun t => conj t) = (iterate z n).c := by
  induction n with
  | zero => simp [test,root,prodF,iterate,initial]
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [iterate,step,← ha,← hb,← hc]

    constructor
    · rw [lift_test z n _ (fun t => ((u z ^ 2 + 2 * y z * w z) +
          y z ^ 2 * t + w z ^ 2 * conj t) / 8)
          (by intro t ht; simpa only [mul_one] using (pair z t ht).1)]
      simp only [test,id_eq,mul_one,Finset.mul_sum,← Finset.sum_add_distrib,
        div_eq_mul_inv,Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    constructor
    · rw [lift_test z n _ (fun t => (2*u z*w z + 2*u z*y z*t) / 8)
          (by intro t ht; exact (pair z t ht).2.1)]
      simp only [test,id_eq,mul_one,Finset.mul_sum,← Finset.sum_add_distrib,
        div_eq_mul_inv,Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    · rw [lift_test z n _ (fun t => (2*u z*y z + 2*u z*w z*conj t) / 8)
          (by intro t ht; exact (pair z t ht).2.2)]
      simp only [test,mul_one,Finset.mul_sum,← Finset.sum_add_distrib,
        div_eq_mul_inv,Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      ring

/-- Fourth moment including the unit contribution at zero frequency. -/
theorem grid_bound (z : ℂ) (hz : ‖z‖ ≤ 1/100) (n : ℕ) :
    (∑ j ∈ range (2^n), ‖prodF z n (root n j)‖^4) ≤ (1+5*‖z‖^4)^n := by
  have ha := moment_bound _ hz n
  rw [← (grid_aux z n).1] at ha
  have hn : 0 ≤ ∑ j ∈ range (2^n), ‖prodF z n (root n j)‖^4 := by positivity
  simpa only [test,mul_one,← Complex.ofReal_pow,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] using ha

private theorem prodF_one (z : ℂ) (n : ℕ) : prodF z n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodF,one_pow,ih,factor]
    ring

/-- Fourth moment at the nonconstant characters of the cyclic group. -/
def offZero (z : ℂ) (n : ℕ) :=
  ∑ j ∈ (range (2^n)).erase 0, ‖prodF z n (root n j)‖^4

theorem offZero_bound (z : ℂ) (hz : ‖z‖ ≤ 1/100) (n : ℕ) :
    offZero z n ≤ Real.exp (5*n*‖z‖^4) - 1 := by
  have ha := grid_bound z hz n
  have hm : 0 ∈ range (2^n) := mem_range.mpr (by positivity)
  rw [← add_sum_erase _ _ hm, show root n 0 = 1 by simp [root],
    prodF_one,norm_one,one_pow] at ha
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 5*‖z‖^4+1)
    (Real.add_one_le_exp (5*‖z‖^4)) n
  rw [← Real.exp_nat_mul,add_comm (5*‖z‖^4),
    show (n:ℝ)*(5*‖z‖^4)=5*n*‖z‖^4 by ring] at he
  unfold offZero
  linarith

open Filter Topology in
/-- The nonconstant mass vanishes if the depth times the fourth power tends to zero. -/
theorem offZero_limit (z : ℕ → ℂ) (hz : ∀ᶠ n in atTop, ‖z n‖ ≤ 1/100)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)*‖z n‖^4) atTop (𝓝 0)) :
    Tendsto (fun n => offZero (z n) n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (5*n*‖z n‖^4)-1) atTop (𝓝 0) := by
    simpa only [← mul_assoc, mul_zero, Real.exp_zero, sub_self] using
      ((ht.const_mul (5:ℝ)).rexp.sub_const 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by unfold offZero; positivity)
    (hz.mono fun n hn => offZero_bound _ hn n)

def weight (j : ℕ) := (Nat.digits 2 j).sum

private theorem append_bit (a b : ℕ) (hb : b < 2) :
    weight (a*2+b) = b + weight a := by
  by_cases h : b ≠ 0 ∨ a ≠ 0
  · unfold weight
    rw [add_comm, Nat.mul_comm a 2, Nat.digits_add 2 (by decide) b a hb h, List.sum_cons]
  · have hb0 : b = 0 := by omega
    have ha0 : a = 0 := by omega
    simp [hb0,ha0]

private theorem split_bits (f : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ range (N*2), f j = ∑ j ∈ range N, (f (j*2) + f (j*2+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

def polynomial (s t : ℂ) (n : ℕ) :=
  ∑ j ∈ range (2^n), s ^ weight j * t^j

private theorem poly_step (s t : ℂ) (n : ℕ) :
    polynomial s t (n+1) = (1+s*t) * polynomial s (t^2) n := by
  unfold polynomial
  rw [pow_succ,split_bits,mul_sum]
  apply sum_congr rfl
  intro j _
  have h := append_bit j 0 (by decide)
  rw [add_zero,zero_add] at h
  rw [h,append_bit j 1 (by decide),pow_add,pow_one,pow_succ,Nat.mul_comm j 2,pow_mul]
  ring

/-- Factor the normalised digit sum into one factor per bit. -/
theorem digits_identity (s t : ℂ) (hs : 1+s ≠ 0) (n : ℕ) :
    polynomial s t n = (1+s)^n * prodF ((1-s)/(1+s)) n t := by
  induction n generalizing t with
  | zero => simp [polynomial,prodF,show weight 0=0 by rfl]
  | succ n ih =>
    have hf : 1+s*t = (1+s)*factor ((1-s)/(1+s)) t := by
      unfold factor
      field_simp
      ring
    rw [poly_step,ih,prodF,pow_succ,hf]
    ring

/-- A complex digit marker near one incurs a fourth-order loss in the bias.
The denominator is the exact value of the polynomial at the unit root. -/
theorem digits_bound (s : ℂ) (hs : 1+s ≠ 0)
    (hz : ‖(1-s)/(1+s)‖ ≤ 1/100) (n : ℕ) :
    (∑ j ∈ (range (2^n)).erase 0,
      ‖polynomial s (root n j) n / (1+s)^n‖^4) ≤
      Real.exp (5*n*‖(1-s)/(1+s)‖^4) - 1 := by
  have hn := pow_ne_zero n hs
  simp_rw [digits_identity s _ hs,mul_div_cancel_left₀ _ hn]
  exact offZero_bound _ hz _

end
end GoldbachCircleToolkit.DyadicDigitFourthMoment
