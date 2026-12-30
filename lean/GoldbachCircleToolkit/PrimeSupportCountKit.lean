import GoldbachCircleToolkit.BrunPureSieveKit

/-!
# Counting integers with restricted prime factors

Independent finite reformulations of the split in P. Erdős, *On integers of
the form 2ᵏ + p and some related problems* (1950), proof of Theorem 2,
pp. 117–118, (15)–(17). Cumulative exponents give a binomial bound for a
fixed support. Distinct prime divisors give a factorial bound for the tail.
-/

namespace GoldbachCircleToolkit.PrimeSupportCount

open Finset

-- The increasing list of cumulative exponents determines the individual exponents.
private def height (P : Finset ℕ) (n p : ℕ) : ℕ :=
  ∑ q ∈ P with q ≤ p, n.factorization q

private theorem height_eq {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (n : ℕ) :
    height P n p = n.factorization p + ∑ q ∈ P with q < p, n.factorization q := by
  have he : (P.filter (· ≤ p)).erase p = P.filter (· < p) := by
    ext q
    by_cases hq : q ∈ P
    · simp [hq]
      omega
    · simp [hq]
  unfold height
  rw [← add_sum_erase _ _ (show p ∈ P.filter (· ≤ p) from mem_filter.mpr ⟨hp, le_rfl⟩), he]

private theorem height_strict {P : Finset ℕ} {n : ℕ} (h : n.primeFactors = P) :
    StrictMonoOn (height P n) ↑P := by
  intro p _ q hq hpq
  have hpos : 0 < n.factorization q := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization, h]; exact hq))
  have hs : P.filter (· ≤ p) ⊆ P.filter (· < q) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_of_le_of_lt (mem_filter.mp hx).2 hpq⟩
  rw [height_eq hq]
  exact lt_of_le_of_lt (sum_le_sum_of_subset hs) (Nat.lt_add_of_pos_left hpos)

private theorem height_image_inj {P : Finset ℕ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : m.primeFactors = P) (hnp : n.primeFactors = P)
    (he : P.image (height P m) = P.image (height P n)) : m = n := by
  have eq (p : ℕ) (hp : p ∈ P) : height P m p = height P n p := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      rcases lt_trichotomy (height P m p) (height P n p) with hlt | h | hgt
      · obtain ⟨q, hq, heq⟩ := mem_image.mp (he ▸ mem_image_of_mem (height P m) hp :
            height P m p ∈ P.image (height P n))
        have hqp : q < p := (height_strict hnp).lt_iff_lt hq hp |>.mp (heq ▸ hlt)
        exact ((height_strict hmp hq hp hqp).ne ((ih q hqp hq).trans heq)).elim
      · exact h
      · obtain ⟨q, hq, heq⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem (height P n) hp :
            height P n p ∈ P.image (height P m))
        have hqp : q < p := (height_strict hmp).lt_iff_lt hq hp |>.mp (heq ▸ hgt)
        exact ((height_strict hnp hq hp hqp).ne ((ih q hqp hq).symm.trans heq)).elim
  apply Nat.eq_of_factorization_eq hm.ne' hn.ne'
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp : p ∈ P
    · have e := eq p hp
      have el : (∑ q ∈ P with q < p, m.factorization q) =
          ∑ q ∈ P with q < p, n.factorization q :=
        sum_congr rfl fun q hq => ih q (mem_filter.mp hq).2
      rw [height_eq hp, height_eq hp, el] at e
      exact Nat.add_right_cancel e
    · rw [Finsupp.notMem_support_iff.mp (by simpa [hmp] using hp :
          p ∉ m.factorization.support),
        Finsupp.notMem_support_iff.mp (by simpa [hnp] using hp :
          p ∉ n.factorization.support)]

/-- With prescribed prime factors all at least `b`, the sum of the exponents is
at most `Nat.log b X`. The cumulative exponents therefore encode each integer by
a subset of that size bound. Independent sharpening of Erdős (1950), proof of
Theorem 2, p. 118, (16). -/
theorem card_fixed_support_le_choose {b X : ℕ} (hb : 1 < b) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, b ≤ p) (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X ∧ n.primeFactors = P) :
    S.card ≤ (Nat.log b X).choose P.card := by
  let U := Ioc 0 (Nat.log b X)
  have hc : U.card = Nat.log b X := by simp [U]
  rw [← hc, ← card_powersetCard]
  refine card_le_card_of_injOn (fun n => P.image (height P n)) ?_ ?_
  · intro n hn
    obtain ⟨hpos, hle, he⟩ := hs n hn
    have hsum : (∑ p ∈ P, n.factorization p) ≤ Nat.log b X := by
      apply Nat.le_log_of_pow_le hb
      rw [← prod_pow_eq_pow_sum]
      calc
        _ ≤ ∏ p ∈ P, p ^ n.factorization p := by
          exact prod_le_prod fun p h => Nat.pow_le_pow_left (hp p h) _
        _ = n := by rw [← he]; exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
        _ ≤ X := hle
    refine mem_powersetCard.mpr ⟨?_, card_image_of_injOn (height_strict he).injOn⟩
    intro x hx
    obtain ⟨p, hpm, rfl⟩ := mem_image.mp hx
    refine mem_Ioc.mpr ⟨?_, (sum_le_sum_of_subset (filter_subset _ _)).trans hsum⟩
    have h : 0 < n.factorization p := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization, he]; exact hpm))
    rw [height_eq hpm]
    omega
  · intro m hm n hn he
    exact height_image_inj (hs m hm).1 (hs n hn).1 (hs m hm).2.2 (hs n hn).2.2 he

private theorem count_multiples {S : Finset ℕ} {X : ℕ}
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X) (d : ℕ) :
    (S.filter (fun n => d ∣ n)).card ≤ X / d := by
  rw [← Nat.card_multiples]
  refine card_le_card_of_injOn (fun n => n - 1) ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := hs n hn
    exact mem_filter.mpr ⟨mem_range.mpr (by change n - 1 < X; omega),
      by rwa [Nat.sub_add_cancel hn0]⟩
  · intro m hm n hn he
    change m - 1 = n - 1 at he
    have hm0 := (hs m (mem_filter.mp hm).1).1
    have hn0 := (hs n (mem_filter.mp hn).1).1
    omega

/-- If each integer in `S` has at least `r` distinct prime divisors from `P`,
its count is controlled by the reciprocal mass of `P`. Independent form of
Erdős (1950), proof of Theorem 2, p. 118, (17), using just the first powers.
Other prime divisors are allowed. -/
theorem card_many_prime_divisors_le {X r : ℕ} (P S : Finset ℕ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X)
    (hr : ∀ n ∈ S, r ≤ (n.primeFactors ∩ P).card) :
    (S.card : ℝ) ≤ X * ((∑ p ∈ P, 1 / (p : ℝ)) ^ r / r.factorial) := by
  let D (T : Finset ℕ) := S.filter (fun n => (∏ p ∈ T, p) ∣ n)
  have hsub : S ⊆ (powersetCard r P).biUnion D := by
    intro n hn
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (hr n hn)
    have htp : T ⊆ P := ht.trans inter_subset_right
    have htn : T ⊆ n.primeFactors := ht.trans inter_subset_left
    have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) htn).trans
      (Nat.prod_primeFactors_dvd n)
    exact mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨htp, hc⟩, mem_filter.mpr ⟨hn, hd⟩⟩
  calc
    _ ≤ ∑ T ∈ powersetCard r P, ((D T).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ X * ∑ T ∈ powersetCard r P, ∏ p ∈ T, 1 / (p : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun T _ => ?_
      simp only [one_div, prod_inv_distrib, ← div_eq_mul_inv]
      apply le_trans (Nat.cast_le.mpr (count_multiples hs (∏ p ∈ T, p)))
      simpa only [Nat.cast_prod] using
        (Nat.cast_div_le (α := ℝ) (m := X) (n := ∏ p ∈ T, p))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (BrunPureSieve.esymm_le_pow_div_factorial _ P (fun _ _ => by positivity) r)
      (Nat.cast_nonneg _)

/-- A finite bound for arbitrary allowed prime factors. The cutoff `r` separates
supports of size below `r` from integers divisible by at least `r` allowed primes.
Independent form of Erdős (1950), proof of Theorem 2, pp. 117–118, (15)–(17). -/
theorem card_supported_le {b X : ℕ} (hb : 1 < b) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, b ≤ p) (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X ∧ n.primeFactors ⊆ P)
    (r : ℕ) :
    (S.card : ℝ) ≤
      (↑(∑ j ∈ range r, P.card.choose j * (Nat.log b X).choose j) : ℝ) +
        X * ((∑ p ∈ P, 1 / (p : ℝ)) ^ r / r.factorial) := by
  let A := S.filter (fun n => n.primeFactors.card < r)
  let B := S.filter (fun n => ¬n.primeFactors.card < r)
  have ha : A.card ≤ ∑ j ∈ range r, P.card.choose j * (Nat.log b X).choose j := by
    have hm : Set.MapsTo (fun n : ℕ => n.primeFactors.card) ↑A ↑(range r) :=
      fun _ hn => mem_range.mpr (mem_filter.mp hn).2
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_le_sum fun j _ => ?_
    let C := A.filter fun n => n.primeFactors.card = j
    have ht : Set.MapsTo Nat.primeFactors ↑C ↑(powersetCard j P) := by
      intro n hn
      obtain ⟨hA, he⟩ := mem_filter.mp hn
      exact mem_powersetCard.mpr ⟨(hs n (mem_filter.mp hA).1).2.2, he⟩
    calc
      _ = ∑ T ∈ powersetCard j P, (C.filter (fun n => n.primeFactors = T)).card :=
        card_eq_sum_card_fiberwise ht
      _ ≤ ∑ _T ∈ powersetCard j P, (Nat.log b X).choose j := by
        refine sum_le_sum fun T hT => ?_
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
        refine (card_fixed_support_le_choose hb T _ (fun p h => hp p (hsub h)) ?_).trans_eq
          (by rw [hcard])
        intro n hn
        obtain ⟨hC, he⟩ := mem_filter.mp hn
        have hS := (mem_filter.mp (mem_filter.mp hC).1).1
        exact ⟨(hs n hS).1, (hs n hS).2.1, he⟩
      _ = _ := by simp
  have hB {n : ℕ} (hn : n ∈ B) : n ∈ S := (mem_filter.mp hn).1
  have hbig : (B.card : ℝ) ≤ X * ((∑ p ∈ P, 1 / (p : ℝ)) ^ r / r.factorial) := by
    refine card_many_prime_divisors_le P B
      (fun n hn => ⟨(hs n (hB hn)).1, (hs n (hB hn)).2.1⟩) ?_
    intro n hn
    rw [inter_eq_left.mpr (hs n (hB hn)).2.2]
    exact le_of_not_gt (mem_filter.mp hn).2
  have hcard : S.card = A.card + B.card :=
    (card_filter_add_card_filter_not (s := S) (fun n => n.primeFactors.card < r)).symm
  rw [hcard, Nat.cast_add]
  gcongr

end GoldbachCircleToolkit.PrimeSupportCount
