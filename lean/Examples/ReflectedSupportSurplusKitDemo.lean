import GoldbachCircleToolkit.ReflectedSupportSurplusKit
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical Finset GoldbachCircleToolkit.ReflectedSupportSurplus

namespace GoldbachCircleToolkit.Examples.ReflectedSupportSurplus

/-- Odd integers strictly between zero and the target. -/
def oddInterior (N : ℕ) : Finset ℕ := (Ioo 0 N).filter Odd

private theorem mem_oddInterior {N m : ℕ} :
    m ∈ oddInterior N ↔ 0 < m ∧ m < N ∧ Odd m := by
  simp only [oddInterior, mem_filter, mem_Ioo, and_assoc]

private theorem oddInterior_card (N : ℕ) : (oddInterior N).card = N / 2 := by
  rw [← card_range (N / 2)]
  symm
  refine card_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    exact mem_oddInterior.mpr ⟨by omega, by omega, ⟨j, rfl⟩⟩
  · intro j _ k _ h
    omega
  · intro m hm
    obtain ⟨hm0, hmN, ⟨j, hj⟩⟩ := mem_oddInterior.mp hm
    exact ⟨j, mem_range.mpr (by omega), by omega⟩

private theorem oddInterior_reflection {N m : ℕ} (hN : Even N) (hm : m ∈ oddInterior N) :
    N - m ∈ oddInterior N := by
  obtain ⟨hm0, hmN, hOdd⟩ := mem_oddInterior.mp hm
  have hNmod := Nat.even_iff.mp hN
  have hmMod := Nat.odd_iff.mp hOdd
  exact mem_oddInterior.mpr ⟨by omega, by omega, Nat.odd_iff.mpr (by omega)⟩

/-- Finite part of the robust splitting argument. A one-percent surplus in the
odd carrier leaves at least N/400 meetings after deletion of at most N/400 points. -/
theorem linnikRobustSplitDemo (N : ℕ) (hN : Even N) (P Q : ℕ → Prop) (E : Finset ℕ)
    (hSupport : (101 / 100 : ℝ) * ((N : ℝ) / 2) ≤
      (((oddInterior N).filter P).card : ℝ) + ((oddInterior N).filter Q).card)
    (hE : (E.card : ℝ) ≤ (N : ℝ) / 400) :
    (N : ℝ) / 400 ≤ (((meetings (oddInterior N) (fun m => N - m) P Q) \ E).card : ℝ) := by
  have hFinite := card_add_card_le_carrier_add_remaining_add_forbidden
    (oddInterior N) (fun m => N - m) P Q E
    (fun _ hm => oddInterior_reflection hN hm)
    (fun m hm => by
      have hmN := (mem_oddInterior.mp hm).2.1
      omega)
  have hReal :
      (((oddInterior N).filter P).card : ℝ) + ((oddInterior N).filter Q).card ≤
        ((oddInterior N).card : ℝ) +
          (((meetings (oddInterior N) (fun m => N - m) P Q) \ E).card : ℝ) + E.card := by
    exact_mod_cast hFinite
  have hCard : ((oddInterior N).card : ℝ) = (N : ℝ) / 2 := by
    rw [oddInterior_card]
    have hNat : 2 * (N / 2) = N := by
      obtain ⟨k, hk⟩ := hN
      omega
    have hCast : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hNat
    linarith
  rw [hCard] at hReal
  linarith

/-- Exact arithmetic behind the one-percent finite support surplus. -/
theorem linnikSurplusSlackDemo :
    (4499 / 2000 : ℝ) ^ 2 - 5 * (101 / 100 : ℝ) = 41001 / 4000000 := by
  norm_num

end GoldbachCircleToolkit.Examples.ReflectedSupportSurplus
