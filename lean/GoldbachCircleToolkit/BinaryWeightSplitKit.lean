/-
Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE.
The binary complement argument uses Nat.digits and is adapted from the public work of
@uctpexx-hs (CGandGameEngineLearner/goldbach-proofs, 9ec60d43eecb44be94f01e8fe946545ecfcaaf44).
For the equivalent valuation identity see @EpicLolia in the same repository,
4653baf76d48bbce6a1b901bcc15069a99d61061. Neither source has a separate file notice.

Binary partitions with prescribed digit weights and divisibility of dyadic summands.
The weight of an integer is the sum of its base-two digits. The carry budget is
implicit: it equals the excess of the two input weights over the output weight.
The period lemma is parameterized by any common multiple, not by a chosen bound.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Digits.Lemmas

namespace GoldbachCircleToolkit.BinaryWeightSplit

/-- The number of occupied binary positions. -/
def w (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem wStep (a : ℕ) : w a = a % 2 + w (a / 2) := by
  unfold w
  by_cases ha : a = 0
  · subst a; rfl
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero ha), List.sum_cons]

/-- Appending a zero bit preserves the weight. -/
theorem wDouble (a : ℕ) : w (2*a) = w a := by
  rw [wStep, show 2*a % 2 = 0 by omega, show 2*a / 2 = a by omega, zero_add]

/-- Appending a one bit increments the weight. -/
theorem wOdd (a : ℕ) : w (2*a+1) = 1 + w a := by
  rw [wStep, show (2*a+1) % 2 = 1 by omega, show (2*a+1) / 2 = a by omega]

private theorem wPos (n : ℕ) (hn : 0 < n) : 0 < w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [wStep]
    by_cases h : n = 1
    · subst n; decide
    have := ih (n/2) (by omega) (by omega)
    omega

/-- A decomposition with the two indicated weights, in order. -/
def Split (n i j : ℕ) : Prop := ∃ x y : ℕ, x+y=n ∧ w x=i ∧ w y=j

private theorem twice {n i j : ℕ} (h : Split n i j) : Split (2*n) i j := by
  obtain ⟨x,y,e,hx,hy⟩ := h
  exact ⟨2*x,2*y,by omega,(wDouble x).trans hx,(wDouble y).trans hy⟩

private theorem leftBit {n i j : ℕ} (h : Split n i j) : Split (2*n+1) (i+1) j := by
  obtain ⟨x,y,e,hx,hy⟩ := h
  exact ⟨2*x+1,2*y,by omega,by rw [wOdd, hx, Nat.add_comm],(wDouble y).trans hy⟩

private theorem rightBit {n i j : ℕ} (h : Split n i j) : Split (2*n+1) i (j+1) := by
  obtain ⟨x,y,e,hx,hy⟩ := h
  exact ⟨2*x,2*y+1,by omega,(wDouble x).trans hx,by rw [wOdd, hy, Nat.add_comm]⟩

/-- Partition occupied bit positions, with no carries. -/
theorem splitZero (n i j : ℕ) (e : i+j=w n) : Split n i j := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      have h0 : w 0 = 0 := rfl
      exact ⟨0,0,rfl,by omega,by omega⟩
    let t := n/2
    have lt : t < n := by unfold t; omega
    have cases : n=2*t ∨ n=2*t+1 := by unfold t; omega
    rcases cases with h | h
    · rw [h, wDouble] at e
      rw [h]; exact twice (ih t lt i j e)
    · rw [h, wOdd] at e
      rw [h]
      cases i with
      | succ k => exact leftBit (ih t lt k j (by omega))
      | zero =>
        rw [show j = (j-1)+1 by omega]
        exact rightBit (ih t lt 0 (j-1) (by omega))

/-- One carry at a binary transition from one to zero. -/
theorem splitOne (n i j : ℕ) (hne : ∀ k : ℕ, n+1 ≠ 2^k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (e : i+j=w n+1) : Split n i j := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    have h0 := hne 0
    have h1 := hne 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    let t := n/2
    have lt : t < n := by unfold t; omega
    have pt : 0 < t := by unfold t; omega
    have cases : n=2*t ∨ n=2*t+1 := by unfold t; omega
    by_cases hn : ∀ k : ℕ, t+1 ≠ 2^k
    · rcases cases with h | h
      · rw [h, wDouble] at e
        rw [h]; exact twice (ih t lt i j hn hi hj e)
      · rw [h, wOdd] at e
        rw [h]
        have hw := wPos t pt
        by_cases hi' : 2 ≤ i
        · rw [show i = (i-1)+1 by omega]
          exact leftBit (ih t lt (i-1) j hn (by omega) hj (by omega))
        · rw [show j = (j-1)+1 by omega]
          exact rightBit (ih t lt i (j-1) hn hi (by omega) (by omega))
    · have ht : ∃ k : ℕ, t+1 = 2^k := by
        by_contra h; exact hn (fun k hk => h ⟨k,hk⟩)
      obtain ⟨k,hk⟩ := ht
      have hneq := hne (k+1)
      rw [pow_succ, ← hk] at hneq
      have he : n=2*t := by omega
      cases k with
      | zero => rw [pow_zero] at hk; omega
      | succ k =>
        rw [pow_succ] at hk
        let s := t/2
        have hs : t = 2*s+1 := by unfold s; omega
        rw [he,wDouble,hs,wOdd] at e
        obtain ⟨x,y,hxy,hx,hy⟩ := splitZero (2*s) (i-1) (j-1) (by rw [wDouble]; omega)
        exact ⟨2*x+1,2*y+1,by omega,by rw [wOdd]; omega,by rw [wOdd]; omega⟩

/-- Two complementary `m`-bit words have exactly `m` occupied positions in total. -/
theorem complement {m x y : ℕ} (e : x + y + 1 = 2 ^ m) : w x + w y = m := by
  induction m generalizing x y with
  | zero =>
    rw [pow_zero] at e
    rw [show x=0 by omega,show y=0 by omega]; rfl
  | succ m ih =>
    rw [pow_succ] at e
    have h := ih (x := x/2) (y := y/2) (by omega)
    rw [wStep x, wStep y]; omega

private theorem oddCase {t x y : ℕ} (he : x+y=2^(t+1)) (ho : x ≠ 2*(x/2)) :
    w x+w y=t+2 := by
  rw [pow_succ] at he
  have h := complement (m := t) (x := x/2) (y := y/2) (by omega)
  rw [wStep x, wStep y]; omega

private theorem weightBound {x y t : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : x+y=2^t) : w x+w y ≤ t+1 := by
  induction t generalizing x y with
  | zero => rw [pow_zero] at he; omega
  | succ t ih =>
    by_cases ex : x=2*(x/2)
    · rw [pow_succ] at he
      have ey : y=2*(y/2) := by omega
      have h := ih (x := x/2) (y := y/2) (by omega) (by omega) (by omega)
      rw [ex,ey,wDouble,wDouble]; omega
    · have := oddCase he ex; omega

/-- A sharp threshold: each forced trailing zero lowers the maximum weight by one. -/
theorem trailingIff {B d x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : x+y=2^(B+d)) : w x+w y ≤ B+1 ↔ 2^d ∣ x := by
  induction d generalizing x y with
  | zero => exact iff_of_true (weightBound hx hy he) (one_dvd _)
  | succ d ih =>
    have ht : 2^(B+(d+1))=2^(B+d)*2 := pow_succ 2 (B+d)
    by_cases ex : x=2*(x/2)
    · have ey : y=2*(y/2) := by omega
      have h := ih (x := x/2) (y := y/2) (by omega) (by omega) (by omega)
      rw [ex,ey,wDouble,wDouble,h,pow_succ, Nat.mul_comm (2^d),
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    · have h := oddCase (t := B+d) he ex
      constructor
      · intro hle; omega
      · intro dvd
        have h2 : 2 ∣ x := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero d)) dvd
        omega

/-- A common multiple up to M gives a period for every odd modulus up to M. -/
theorem commonPeriod {m M d : ℕ} (hm : Odd m) (hle : m ≤ M)
    (hd : ∀ r : ℕ, 0 < r → r ≤ M → r ∣ d) :
    2^d ≡ 1 [MOD m] := by
  have pm : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  let f : Fin (m+1) → Fin m := fun i => ⟨(2^i.val) % m, Nat.mod_lt _ pm⟩
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have aux (i j : Fin (m+1)) (lt : i.val < j.val) (eq : f i = f j) :
      2^d ≡ 1 [MOD m] := by
    have heq : 2^j.val ≡ 2^i.val [MOD m] := congrArg Fin.val eq.symm
    have hc := ((Nat.coprime_two_left.mpr hm).pow_left i.val).symm
    have per : 2^(j.val-i.val) ≡ 1 [MOD m] := by
      apply Nat.ModEq.cancel_left_of_coprime hc
      rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ j.val), Nat.mul_one]
      exact heq
    have dvd : j.val-i.val ∣ d := hd _ (by omega) (by omega)
    obtain ⟨k,hk⟩ := dvd
    rw [hk, pow_mul]
    simpa only [one_pow] using per.pow k
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact aux x y h he
  · exact aux y x h he.symm

/-- Low-weight dyadic summands cannot give primes in an even affine progression
when the exponent gap is a common period. Exchange x and y for the second summand. -/
theorem affineComposite {B d x y c : ℕ} (hc : 0 < c) (ec : Even c)
    (hd : 0 < d) (hp : ∀ r : ℕ, 0 < r → r < c*2^B → r ∣ d)
    (hx : 0 < x) (hy : 0 < y) (he : x+y=2^(B+d)) (hw : w x+w y ≤ B+1) :
    ¬ (c*x+1).Prime := by
  obtain ⟨u,hu⟩ := (trailingIff hx hy he).mp hw
  have pu : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hx : 0 < 2^d*u)
  have lu : u < 2^B := by
    have h : 2^d*u < 2^d*2^B := by rw [← hu, ← pow_add, Nat.add_comm d B]; omega
    exact Nat.lt_of_mul_lt_mul_left h
  have odd : Odd (c*u+1) := by
    obtain ⟨v,hv⟩ := ec
    rw [hv, Nat.add_mul]; exact ⟨v*u,by omega⟩
  have bound : c*u+1 < c*2^B := by
    have hh := Nat.mul_le_mul_left c (show u+1 ≤ 2^B by omega)
    rw [Nat.mul_succ] at hh
    obtain ⟨v,hv⟩ := ec
    omega
  have per : 2^d ≡ 1 [MOD c*u+1] :=
    commonPeriod (M := c*u+1) odd (by omega) (fun r hr hl => hp r hr (by omega))
  have md : c*x+1 ≡ c*u+1 [MOD c*u+1] := by
    rw [hu, Nat.mul_left_comm c (2^d) u]
    simpa only [one_mul] using (per.mul_right (c*u)).add_right 1
  have dv : c*u+1 ∣ c*x+1 := (md.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have lt : u < x := by
    have h : 1 < 2^d := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
    have hh := Nat.mul_lt_mul_of_pos_right h pu
    omega
  have l := Nat.mul_lt_mul_of_pos_left lt hc
  have p := Nat.mul_pos hc pu
  exact Nat.not_prime_of_dvd_of_lt dv (by omega) (by omega)

end GoldbachCircleToolkit.BinaryWeightSplit
