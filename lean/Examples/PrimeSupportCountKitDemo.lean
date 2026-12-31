import GoldbachCircleToolkit.PrimeSupportCountKit

/-! Examples with a support-size bound and all odd moduli of bounded order. -/

namespace GoldbachCircleToolkit.PrimeSupportCount

open Finset Real

private theorem mass_le_log (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ p) :
    ∑ p ∈ P, 1 / (p : ℝ) ≤ log ((P.card : ℝ) + 1) := by
  have h : 1 + ∑ p ∈ P, 1 / (p : ℝ) ≤ (harmonic (P.card + 1) : ℝ) := by
    induction P using Finset.induction_on_max with
    | empty => norm_num [harmonic]
    | insert p T hmax ih =>
      have hT (q) (hq : q ∈ T) := hp q (mem_insert_of_mem hq)
      have hn : p ∉ T := fun h => (hmax p h).false
      have hcount := card_le_card (show T ⊆ Ico 2 p from
        fun q hq => mem_Ico.mpr ⟨hT q hq, hmax q hq⟩)
      rw [Nat.card_Ico] at hcount
      have hp' := hp p (mem_insert_self _ _)
      have hle : T.card + 1 + 1 ≤ p := by omega
      have hterm : 1 / (p : ℝ) ≤ 1 / ((T.card : ℝ) + 1 + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hle)
      rw [sum_insert hn, card_insert_of_notMem hn, harmonic_succ]
      push_cast
      specialize ih hT
      simp only [one_div] at hterm ih ⊢
      linarith
  have h' := h.trans (harmonic_le_one_add_log _)
  push_cast at h'
  linarith

/-- A bound needing only an upper bound for the number of permitted primes. -/
theorem supportSizeDemo {b X K : ℕ} (hb : 1 < b) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, b ≤ p) (hk : P.card ≤ K)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X ∧ n.primeFactors ⊆ P) (r : ℕ) :
    (S.card : ℝ) ≤
      (↑(∑ j ∈ range r, K.choose j * (Nat.log b X).choose j) : ℝ) +
        X * (log ((K : ℝ) + 1) ^ r / r.factorial) := by
  have hm : ∑ p ∈ P, 1 / (p : ℝ) ≤ log ((K : ℝ) + 1) := by
    apply (mass_le_log P (fun p h => le_trans hb (hp p h))).trans
    exact log_le_log (by positivity) (by gcongr)
  apply (card_supported_le hb P S hp hs r).trans
  have he : (∑ j ∈ range r, P.card.choose j * (Nat.log b X).choose j) ≤
      ∑ j ∈ range r, K.choose j * (Nat.log b X).choose j :=
    sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose j hk)
  exact add_le_add (Nat.cast_le.mpr he) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (by positivity))
    (Nat.cast_nonneg _))

/-- For odd moduli of order at most `t`, the prime support lies in a union of
size at most `t * (t - 1) / 2`. The cutoff `r` may be chosen independently. -/
theorem smallOrderCountDemo {X t : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, Odd n ∧ n ≤ X ∧ orderOf (2 : ZMod n) ≤ t) (r : ℕ) :
    let K := t * (t - 1) / 2
    (S.card : ℝ) ≤
      (↑(∑ j ∈ range r, K.choose j * (Nat.log 3 X).choose j) : ℝ) +
        X * (log ((K : ℝ) + 1) ^ r / r.factorial) := by
  let M (k : ℕ) := 2 ^ (k + 1) - 1
  let P := (range t).biUnion (fun k => (M k).primeFactors)
  have hM (k) : 0 < M k := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
  have hp : ∀ p ∈ P, 3 ≤ p := by
    intro p h
    obtain ⟨k, _, hpk⟩ := mem_biUnion.mp h
    have hl := (Nat.prime_of_mem_primeFactors hpk).two_le
    have hd := Nat.dvd_of_mem_primeFactors hpk
    have hn : p ≠ 2 := by
      rintro rfl
      have ht := hM k
      dsimp [M] at hd ht
      rw [pow_succ] at hd ht
      omega
    omega
  have hk : P.card ≤ t * (t - 1) / 2 := by
    rw [← sum_range_id]
    apply le_trans card_biUnion_le
    refine sum_le_sum fun k _ => ?_
    have hpow : 2 ^ (M k).primeFactors.card < 2 ^ (k + 1) := by
      calc
        _ = ∏ _p ∈ (M k).primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ (M k).primeFactors, p :=
          prod_le_prod fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
        _ ≤ M k := Nat.le_of_dvd (hM k) (Nat.prod_primeFactors_dvd _)
        _ < _ := Nat.sub_lt (by positivity) (by decide)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)
  refine supportSizeDemo (by decide : 1 < 3) P S hp hk ?_ r
  intro n hn
  obtain ⟨hodd, hX, ho⟩ := hs n hn
  have hu := Nat.coprime_two_left.mpr hodd
  have hn0 : 0 < n := by obtain ⟨j, hj⟩ := hodd; omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hr : 0 < orderOf (2 : ZMod n) := by
    simpa using ((ZMod.isUnit_iff_coprime 2 n).mpr hu).isOfFinOrder.orderOf_pos
  let k := orderOf (2 : ZMod n) - 1
  have hkt : k < t := by dsimp [k]; omega
  have hpow : 1 ≡ 2 ^ (k + 1) [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    rw [show k + 1 = orderOf (2 : ZMod n) from Nat.sub_add_cancel hr]
    exact (pow_orderOf_eq_one _).symm
  have hd : n ∣ M k := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ 2))).mp hpow
  exact ⟨hn0, hX, fun p h => mem_biUnion.mpr
    ⟨k, mem_range.mpr hkt, Nat.primeFactors_mono hd (hM k).ne' h⟩⟩

end GoldbachCircleToolkit.PrimeSupportCount
