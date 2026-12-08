# Attribution for `HadicTaperedSlotKit`

- **Contributor and license.** `@yxydw98`, Apache-2.0.
- **Nature.** Original standalone pure-Mathlib Lean 4.36.0 module (zero external axioms, strictly `[propext, Classical.choice, Quot.sound]`), importing `Mathlib` only.
- **Files.**
  - Module: [HadicTaperedSlotKit.lean](../../lean/GoldbachCircleToolkit/HadicTaperedSlotKit.lean)
  - Demo: [HadicTaperedSlotKitDemo.lean](../../lean/Examples/HadicTaperedSlotKitDemo.lean)
  - Accompanying exponent-budget & tapered-allocation note: [2026-12-08-hadic-tapered-slot-threshold.md](../attempts/2026-12-08-hadic-tapered-slot-threshold.md)
- **Mathematical context & references.**
  - Part I (`exp_ge_e_mul_self`, `k1_contraction_sq_lower_bound`, `k1_contraction_impossibility`): sharp global lower bound `exp(u) >= e * u` and unconditional `k = 1` contraction impossibility `exp((J + 1) lam / (2 R)) * sqrt(2 R / (J + 1)) >= sqrt(2 e log 2) > 1` for every `R > 0`, `J : Nat`, and `lam >= log 2`.
  - Part II (`rpow_exp_upper_bound`, `equal_allocation_fixed_k_ceiling`): sharp global upper bound `x^a exp(-b x) <= (a / (b e))^a` and the exact equal-allocation fixed-`k` ceiling `Lam <= K_{k, c_crt, c_D, C} * L^((k - 1 - 4 E_0) / (2 k))`, proving equal dummy allocation can never reach `L^(1/2)` at any finite fixed `k`.
  - Part III (`unequal_band_cofactor_card`, `unequal_band_gcd_eq_dummy`, `weighted_amgm_slot_product_le`): exact cofactor bijection `|{c / b : b in B}| = prod_r (J_r + 1)` and gcd recovery `gcd(d b, d a) = d` for arbitrary unequal multi-band dummy counts (explicitly permitting `J_k = 0`), together with the weighted AM-GM slot-product optimality inequality `(prod_r (J_r + 1)) * (prod_r lam_r) <= (A / k)^k`.
  - Part IV (`supercritical_tapered_sqrt_L_log_L_witness`, `boundary_strip_tapered_boost`): constructive unequal/tapered dummy allocation witnesses reaching full `sqrt(L log L)` prime scale at finite fixed `k > 2 + 4 E_0` (starting at `k = 3` for `E_0 = 0`, `k = 5` for `E_0 = 1/2`, `k = 7` for `E_0 = 1`, with `J_k = 0` in the top band) and achieving a `k`-fold exponent boost `L^((k - 1)/2 - 2 E_0) / (log L)^(k - 1)` across the boundary strip `1 + 4 E_0 < k <= 2 + 4 E_0`.
  - Part V (`tapered_vs_equal_exponent_gap`, `twosided_cross_allocation_raw_coord_dvd_failure`): exact `k`-fold exponent gap identity and explicit arithmetic counterexample showing two-sided cross-allocation breaks the one-sided raw-coordinate divisibility congruence `det(w, w') == -c (mod p)` on opposite-side returning primes.
  - Literature attribution: the `H`-adic fiber determinant / moment-contraction architecture originates in Lichtman (arXiv:2611.28392) and Lu-Wang-Wu (arXiv:2610.20242), distinct from the Karalis-Cleveland `k`-fold bilinear parity-breaking sieve (arXiv:2606.10378).
