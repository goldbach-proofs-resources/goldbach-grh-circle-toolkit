import GoldbachCircleToolkit.ModularKernelDetKit

namespace GoldbachCircleToolkitExamples

-- Two independent null vectors modulo 3 suffice for divisibility by 9.
theorem modularKernelDetDemo {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (v : Fin 2 → ι → ZMod 3) (hv : LinearIndependent (ZMod 3) v)
    (hz : ∀ i, (M.map (Int.castRingHom (ZMod 3))).mulVec (v i) = 0) :
    (9 : ℤ) ∣ M.det := by
  exact GoldbachCircleToolkit.ModularKernelDetKit.prime_pow_dvd_det_of_modular_kernel M v hv hz

end GoldbachCircleToolkitExamples
