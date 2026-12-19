import GoldbachCircleToolkit.DivisorIncidenceKit

namespace GoldbachCircleToolkitExamples

-- In a concrete trade every d below 15 has the same incidence on both sides.
open GoldbachCircleToolkit.DivisorIncidenceKit

theorem divisorIncidenceDemo (d : ℕ) (hd : d < 15) :
    hit d 105 + 2 * hit d 29 = hit d 51 + hit d 95 + hit d 161 := by
  exact preserve_divisor_mass (a := 3) (b := 5) (c := 7)
    (p := 17) (q := 19) (r := 23) (s := 29)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hd (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

-- At d = 15 the triple itself reveals a pair of its prime factors.
theorem divisorIncidenceBoundaryDemo : hit 15 105 + 2 * hit 15 29 ≠ hit 15 51 + hit 15 95 + hit 15 161 := by
  decide

end GoldbachCircleToolkitExamples
