import Mathlib

/-!
A finite test case for additive energy estimates.
The allowed base-eight digits are zero and one. We count ordered additive
quadruples and bound intersections with progressions of arbitrary step.
The translation and prime assignment in the accompanying note are separate.
-/

namespace DigitObstruction

open Finset

def digits : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (range 2 ×ˢ digits k).image (fun p => p.1 + 8 * p.2)

lemma digit_step (k x : ℕ) :
    x ∈ digits (k+1) ↔ x % 8 < 2 ∧ x / 8 ∈ digits k := by
  simp only [digits, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨⟨r,t⟩,⟨hr,ht⟩,he⟩
    change r + 8 * t = x at he
    change r < 2 at hr
    exact ⟨by omega, (show t = x / 8 by omega) ▸ ht⟩
  · rintro ⟨hr,ht⟩
    exact ⟨(x % 8, x / 8), ⟨hr,ht⟩, Nat.mod_add_div x 8⟩

lemma digits_card (k : ℕ) : (digits k).card = 2 ^ k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits, card_image_of_injOn, card_product, card_range, ih, pow_succ, mul_comm]
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    simp only [mem_coe, mem_product, mem_range] at ha hc
    change a + 8*b = c + 8*d at he
    exact Prod.ext (by omega : a = c) (by omega : b = d)

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def collisions (A : Finset ℕ) : Finset Quad :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)

lemma collision_iff {A : Finset ℕ} {x : Quad} :
    x ∈ collisions A ↔
      x.1.1 ∈ A ∧ x.1.2 ∈ A ∧ x.2.1 ∈ A ∧ x.2.2 ∈ A ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2 := by
  simp only [collisions, mem_filter, mem_product, and_assoc]

def joinDigits (p : Quad × Quad) : Quad :=
  ((p.1.1.1 + 8*p.2.1.1, p.1.1.2 + 8*p.2.1.2),
   (p.1.2.1 + 8*p.2.2.1, p.1.2.2 + 8*p.2.2.2))

lemma collision_step (k : ℕ) :
    collisions (digits (k+1)) =
      (collisions (range 2) ×ˢ collisions (digits k)).image joinDigits := by
  ext x
  rw [collision_iff, mem_image]
  simp only [digit_step]
  constructor
  · rintro ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,⟨hd,hd'⟩,he⟩
    refine ⟨(((x.1.1 % 8,x.1.2 % 8),(x.2.1 % 8,x.2.2 % 8)),
      ((x.1.1 / 8,x.1.2 / 8),(x.2.1 / 8,x.2.2 / 8))),?_,?_⟩
    · simp only [mem_product,collision_iff,mem_range]
      exact ⟨⟨ha,hb,hc,hd,by omega⟩,⟨ha',hb',hc',hd',by omega⟩⟩
    · simp [joinDigits,Nat.mod_add_div]
  · rintro ⟨⟨r,z⟩,hp,rfl⟩
    simp only [mem_product,collision_iff,mem_range] at hp
    obtain ⟨⟨ha,hb,hc,hd,he⟩,⟨ha',hb',hc',hd',he'⟩⟩ := hp
    simp only [joinDigits, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 8)]
    rw [Nat.div_eq_of_lt (by omega : r.1.1 < 8),Nat.div_eq_of_lt (by omega : r.1.2 < 8),
        Nat.div_eq_of_lt (by omega : r.2.1 < 8),Nat.div_eq_of_lt (by omega : r.2.2 < 8)]
    simp only [zero_add]
    exact ⟨⟨by omega,ha'⟩,⟨by omega,hb'⟩,⟨by omega,hc'⟩,⟨by omega,hd'⟩,by omega⟩

theorem collisions_card (k : ℕ) : (collisions (digits k)).card = 6 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [collision_step,card_image_of_injOn,card_product,ih,
      show (collisions (range 2)).card = 6 by decide,pow_succ,mul_comm]
    rintro ⟨r,x⟩ hx ⟨s,y⟩ hy he
    simp only [mem_coe,mem_product,collision_iff,mem_range] at hx hy
    simp only [joinDigits,Prod.mk.injEq] at he
    simp only [Prod.ext_iff]
    omega

lemma zero_digit (k : ℕ) : 0 ∈ digits k := by
  induction k with
  | zero => simp [digits]
  | succ k ih => rw [digit_step]; exact ⟨by decide,ih⟩

lemma low_digits {k x : ℕ} (hx : x ∈ digits k) (r : ℕ) :
    ∃ y ∈ digits r, x ≡ y [MOD 8^r] := by
  induction r generalizing k x with
  | zero => exact ⟨0,zero_digit _,by rw [pow_zero]; exact Nat.modEq_zero_iff_dvd.mpr (one_dvd _)⟩
  | succ r ih =>
    cases k with
    | zero =>
      have he : x = 0 := by simpa [digits] using hx
      exact ⟨0, zero_digit _, by rw [he]⟩
    | succ k =>
      obtain ⟨hs,ht⟩ := (digit_step k x).mp hx
      obtain ⟨y,hy,he⟩ := ih ht
      refine ⟨x % 8 + 8*y, ?_, ?_⟩
      · rw [digits]
        exact mem_image.mpr ⟨(x % 8,y),mem_product.mpr ⟨mem_range.mpr hs,hy⟩,rfl⟩
      · simpa only [pow_succ',Nat.mod_add_div] using (he.mul_left' 8).add_left (x % 8)

def hits (k a q h : ℕ) : Finset ℕ :=
  (range h).filter (fun i => a + q*i ∈ digits k)

lemma short_gcd {q : ℕ} (hq : ¬ 8 ∣ q) (r : ℕ) :
    Nat.gcd (8^(r+1)) q ≤ 8 := by
  have hd := Nat.gcd_dvd_left (8^(r+1)) q
  have hpow : (8:ℕ)^(r+1) = 2^(3*(r+1)) := by rw [pow_mul]; rfl
  rw [hpow] at hd
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [← hpow] at he
  by_cases h : 3 ≤ e
  · have hh : 8 ∣ Nat.gcd (8^(r+1)) q := by rw [he]; exact Nat.pow_dvd_pow 2 h
    exact (hq (hh.trans (Nat.gcd_dvd_right _ _))).elim
  · rw [he]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e ≤ 3)

lemma hits_primitive (k a : ℕ) {q h r : ℕ} (hq : ¬ 8 ∣ q) (hh : h ≤ 8^r) :
    (hits k a q h).card ≤ 2^(r+1) := by
  have he (i : ℕ) : ∃ y : ℕ, i ∈ hits k a q h →
      y ∈ digits (r+1) ∧ a + q*i ≡ y [MOD 8^(r+1)] := by
    by_cases hi : i ∈ hits k a q h
    · obtain ⟨y,hy⟩ := low_digits (mem_filter.mp hi).2 (r+1)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h' => (hi h').elim⟩
  choose f hf using he
  rw [← digits_card]
  apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
  intro i hi j hj hij
  have heq := (hf i hi).2
  rw [hij] at heq
  have hc := Nat.ModEq.add_left_cancel' a (heq.trans (hf j hj).2.symm)
  have hp : 0 < (8:ℕ)^(r+1) := by positivity
  have hl : h ≤ 8^(r+1) / Nat.gcd (8^(r+1)) q := by
    rw [Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ hp), pow_succ]
    exact Nat.mul_le_mul hh (short_gcd hq r)
  exact (hc.cancel_left_div_gcd hp).eq_of_lt_of_lt
    ((mem_range.mp (mem_filter.mp hi).1).trans_le hl)
    ((mem_range.mp (mem_filter.mp hj).1).trans_le hl)

/-- Any progression with positive step and at most 8^r terms hits at most 2^(r+1)
allowed values. A step divisible by eight costs no branching. -/
theorem hits_bound (k a : ℕ) {q h r : ℕ} (hq : 0 < q) (hh : h ≤ 8^r) :
    (hits k a q h).card ≤ 2^(r+1) := by
  induction k generalizing a q with
  | zero =>
    have hs : hits 0 a q h ⊆ {0} := by
      intro i hi
      have ht : a + q*i = 0 := by simpa [digits] using (mem_filter.mp hi).2
      exact mem_singleton.mpr ((Nat.mul_eq_zero.mp (show q*i = 0 by omega)).resolve_left hq.ne')
    exact (card_le_card hs).trans (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide))
  | succ k ih =>
    by_cases hd : 8 ∣ q
    · obtain ⟨s,hs⟩ := hd
      have hs' : 0 < s := by omega
      have ht : hits (k+1) a q h ⊆ hits k (a/8) s h := by
        intro i hi
        obtain ⟨hi',hv⟩ := mem_filter.mp hi
        rw [hs,mul_assoc,digit_step,Nat.add_mul_div_left _ _ (by decide : 0 < 8)] at hv
        exact mem_filter.mpr ⟨hi',hv.2⟩
      exact (card_le_card ht).trans (ih (a/8) hs')
    · exact hits_primitive _ _ hd hh

/-- A comparison with exponent 3/4, without rounding real logarithms. -/
theorem exceeds_three_quarters {k : ℕ} (hk : 0 < k) :
    ((8 : ℕ)^k)^3 < (collisions (digits k)).card^4 := by
  rw [collisions_card, ← pow_mul, ← pow_mul, mul_comm k 3, mul_comm k 4,
    pow_mul, pow_mul]
  exact Nat.pow_lt_pow_left (by decide) hk.ne'

end DigitObstruction
