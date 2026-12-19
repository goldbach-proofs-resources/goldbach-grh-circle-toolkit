import GoldbachCircleToolkit.DyadicPairingKit
import Mathlib.Tactic.NormNum

/-! Selecting a layer in the presence of cancellation. -/

namespace GoldbachCircleToolkit.DyadicPairingDemo

open Finset GoldbachCircleToolkit.DyadicPairing

/-- Two aligned coefficients and one opposite coefficient. -/
noncomputable def signAt (i : ℕ) : ℂ := if i = 2 then -1 else 1

/-- Use the signed total of one, including the loss from the negative term.
Every selected point lies in the same half-open interval and index 2 is absent. -/
theorem signed_sample :
    ∃ j ∈ range 6, ∃ t ⊆ ({0, 1, 2} : Finset ℕ), t.Nonempty ∧ 2 ∉ t ∧
      (1 : ℝ) / 16 < ∑ i ∈ t, pairing 1 (signAt i) ∧
      ∀ i ∈ t, (1 : ℝ) / 16 * 2^j < pairing 1 (signAt i) ∧
        pairing 1 (signAt i) ≤ 2 * (1 / 16 * 2^j) ∧
        (1 : ℝ) / 16 * ‖signAt i‖ < pairing 1 (signAt i) := by
  have hn (i : ℕ) : ‖signAt i‖ = 1 := by
    unfold signAt
    split <;> simp
  obtain ⟨j, hj, t, ht, ne, _, mass, _, _, point⟩ :=
    select_complex ({0, 1, 2} : Finset ℕ) (fun _ => 1) signAt
      (ε := 1/16) (τ := 1/32) (m := 1/16) (A := 3) (B := 3) (U := 1) (V := 3) (J := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [hn]) (fun i _ => (hn i).le) (by norm_num [hn])
      (by norm_num [pairing, signAt])
  refine ⟨j, hj, t, ht, ne, ?_, mass, ?_⟩
  · intro h
    have bad := (point 2 h).2.2.1
    norm_num [pairing, signAt] at bad
  · intro i hi
    refine ⟨(point i hi).1, (point i hi).2.1, ?_⟩
    have good := (point i hi).2.2.1
    norm_num [hn] at good ⊢
    exact good

end GoldbachCircleToolkit.DyadicPairingDemo
