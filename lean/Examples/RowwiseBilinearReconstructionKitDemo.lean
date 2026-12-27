import GoldbachCircleToolkit.RowwiseBilinearReconstructionKit

open Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.RowwiseBilinearReconstructionDemo
open GoldbachCircleToolkit.RowwiseBilinearReconstruction

/-- A complex joint weight that is neither symmetric nor a product. -/
def demoWeight (q s : Fin 2) : ℂ :=
  if q = 0 then (if s = 0 then 1 else Complex.I) else (if s = 0 then 0 else 1)

theorem demoWeight_norm (q s : Fin 2) : ‖demoWeight q s‖ ≤ 1 := by
  fin_cases q <;> fin_cases s <;> norm_num [demoWeight]

theorem asymmetricDemo : demoWeight 0 1 ≠ demoWeight 1 0 := by
  norm_num [demoWeight]

theorem nonseparableDemo :
    ¬∃ a b : Fin 2 → ℂ, ∀ q s, demoWeight q s = a q*b s := by
  rintro ⟨a,b,h⟩
  have h00 : a 0*b 0 = 1 := by simpa only [demoWeight,ite_true] using (h 0 0).symm
  have h10 : a 1*b 0 = 0 := by simpa [demoWeight] using (h 1 0).symm
  have h11 : a 1*b 1 = 1 := by simpa [demoWeight] using (h 1 1).symm
  have hb : b 0 ≠ 0 := by intro he; simp only [he,mul_zero] at h00; norm_num at h00
  have ha : a 1 = 0 := (mul_eq_zero.mp h10).resolve_right hb
  rw [ha,zero_mul] at h11
  norm_num at h11

/-- Both sides change and all entries of the nonseparable weight remain. -/
theorem twoSidedReconstructionDemo :
    ‖correlate ({()} : Finset Unit) (univ : Finset (Fin 2)) (univ : Finset (Fin 2))
        (fun _ q s => demoWeight q s) (fun _ _ => 2) (fun _ _ => 3)-
      correlate ({()} : Finset Unit) (univ : Finset (Fin 2)) (univ : Finset (Fin 2))
        (fun _ q s => demoWeight q s) (fun _ _ => 1) (fun _ _ => 1)‖ ≤ 20 := by
  have hh := reconstruction_error_le ({()} : Finset Unit)
    (univ : Finset (Fin 2)) (univ : Finset (Fin 2)) (fun _ q s => demoWeight q s)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
    (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 4)
    (by intro r _hr q _hq s _hs; exact demoWeight_norm q s)
    (by intro r _hr; norm_num [rowMass,Fin.sum_univ_two])
    (by intro r _hr; norm_num [rowMass,Fin.sum_univ_two])
    (by intro r _hr; norm_num [rowMass,Fin.sum_univ_two])
    (by intro r _hr; norm_num [rowMass,Fin.sum_univ_two])
  norm_num at hh
  exact hh

theorem nonzeroResponseDemo :
    correlate ({()} : Finset Unit) (univ : Finset (Fin 2)) (univ : Finset (Fin 2))
        (fun _ q s => demoWeight q s) (fun _ _ => 2) (fun _ _ => 3)-
      correlate ({()} : Finset Unit) (univ : Finset (Fin 2)) (univ : Finset (Fin 2))
        (fun _ q s => demoWeight q s) (fun _ _ => 1) (fun _ _ => 1) =
          10+5*Complex.I := by
  norm_num [correlate,demoWeight,Fin.sum_univ_two]
  ring

end GoldbachCircleToolkit.RowwiseBilinearReconstructionDemo
