import GoldbachCircleToolkit.DICuspKloostermanKit
import GoldbachCircleToolkit.KloostermanDispersionKit
import Mathlib

/-!
# Missing local Weil branches for DI Lemma 2.6 / (2.18) and the (1.25) boundary

Deshouillers–Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219–288.  PDF page = printed page − 218.

## 1. The reduction that has to be fed

`DICuspKloostermanKit` proves, since PR #380 (commit `4b097c6`, merged upstream),

```
norm_cuspKloostermanSum_le_of_primePowerWeilBounds
  (P : CuspParameters)
  (hprime : ∀ {p k : ℕ} [Fact p.Prime] [NeZero (p ^ k)],
     0 < k → p ^ k ∣ P.modulusC → ∀ x y : ZMod (p ^ k),
     ‖localCuspSum P (p ^ k) x y‖ ≤ cuspWeilMajorant x.val y.val (p ^ k))
  (m n : ℕ) :
  ‖cuspKloostermanSum P P.paperSelector m n‖ ≤ cuspWeilMajorant m n P.modulusC
```

with `cuspWeilMajorant m n c = √(gcd(gcd m n) c) · √c · τ(c)`, i.e. exactly the
numeric factor `(m,n,c)^{1/2} c^{1/2} τ(c)` of DI (2.18), printed p. 243
(PDF p. 25).  `hprime` is a **hypothesis**: it is not discharged upstream.

### Why `cuspWeilMajorant` is re-declared here

The `.olean` set this file is compiled against is the one built at `dab3ba9`
(PR #371), which predates PR #380.  This was checked by compiling a probe
against that `.olean` set, not by reading sources:

* **importable** — `localCuspSum_eq_kloostermanSum_of_coprime_w`,
  `localCuspSum_eq_kloostermanSum_of_coprime_modulusOne`,
  `localCuspSum_eq_quadratic_of_dvd_gcdWQ`,
  `norm_localCuspSum_le_two_mul_prime_pow_of_dvd_gcdWQ`;
* **not importable** — `cuspWeilMajorant`,
  `norm_localCuspSum_le_cuspWeilMajorant_of_dvd_gcdWQ`,
  `norm_cuspKloostermanSum_le_of_primePowerWeilBounds`.

`cuspWeilMajorantLocal` below is therefore the *identical* formula, re-declared
under a name that records its relationship to upstream
`DICuspKloosterman.cuspWeilMajorant`.  Once the `.olean` set is rebuilt at or
after PR #380, this local definition should be deleted and every occurrence
replaced by `cuspWeilMajorant`; the theorem statements then drop straight into
`norm_cuspKloostermanSum_le_of_primePowerWeilBounds` unchanged.

## 2. Missing-branch inventory

For a prime power `d = p^k ∣ P.modulusC = lcm(modulusOne, modulusTwo)`, with
`modulusOne = γ·(q/w)`, `modulusTwo = γ'·w`, `gcdWQ = gcd(w, q/w)`:

| # | Branch | Reduction | Weil-type bound | Status |
|---|--------|-----------|-----------------|--------|
| 0 | `p^k ∣ gcdWQ` (fully shared) | `localCuspSum_eq_quadratic_of_dvd_gcdWQ` — **proved**, `DICuspKloostermanKit` | `norm_localCuspSum_le_two_mul_prime_pow_of_dvd_gcdWQ` : `≤ 2 p^{k/2}` for **all** `p` (incl. `p = 2`) and **all** exponents — **proved**, PR #371 | `norm_localCuspSum_le_cuspWeilMajorant_of_dvd_gcdWQ` — **proved** upstream in PR #380 (not importable here) |
| 1 | first determinant dominance `p^k ∣ modulusOne`, `p ∤ w` | `localCuspSum_eq_kloostermanSum_of_coprime_w` — **proved**, `DICuspKloostermanKit` | needs `‖S(m,n;p^k)‖ ≤ (m,n,p^k)^{1/2} p^{k/2} τ(p^k)` | **proved here only for `k = 1`, `p ≤ 7`**; `p ≥ 11` and `k ≥ 2` **open** |
| 2 | second determinant dominance `p^k ∣ modulusTwo`, `p ∤ modulusOne` | `localCuspSum_eq_kloostermanSum_of_coprime_modulusOne` — **proved**, `DICuspKloostermanKit` | same classical Weil bound | **proved here only for `k = 1`, `p ≤ 7`**; `p ≥ 11` and `k ≥ 2` **open** |
| 3 | common frequency factor `p^k ∣ m` and `p^k ∣ n` (maximal `(m,n,p^k)`) | both reductions above | `S(0,0;d) = φ(d) ≤ d·τ(d)` | **proved here for every modulus `d`**, both determinant branches |
| 4 | partially shared / mixed: `p ∣ w`, `p^k ∤ gcdWQ`, `p^k ∣ modulusOne` | **no reduction theorem exists** upstream or in the research draft | p-adic analysis of `δ(δ+g)=1` plus a Weil-type sum when `p^j ∥ γ'` | **open** |
| 5 | odd exponents `k ≥ 2` in branches 1–2 | — | needs the prime-power Weil bound | **open** |
| 6 | `p = 2` in branches 1–2 | covered by the same reduction | `k = 1` **proved here**; `k ≥ 2` **open** | partly proved |
| 7 | plain complete Kloosterman sum at a prime modulus | — | Weil `‖S(m,n;p)‖ ≤ 2√p` | **open**: no Mathlib declaration (loogle name search for `Kloosterman` is empty); the repo only has Kloosterman 1926 `‖S‖ ≤ 2^{1/4} p^{3/4}` (`kloostermanSum_norm_le_prime`), which is weaker than `2√p` for `p > 8` |

Row 4 was re-checked against `origin/main`: the three reductions in
`DICuspKloostermanKit` require respectively `P.w.Coprime d`,
`P.modulusOne.Coprime d` and `d ∣ P.gcdWQ`, and
`CuspParameters.localCuspConditions_iff_unit_inverse` also assumes
`P.w.Coprime d`.  None of them applies when `p ∣ w`, `p^k ∤ gcdWQ` and
`p^k ∣ modulusOne`.

Nothing in the read-only research checkout `goldbach-grh-circle-toolkit-pr`
(branch `codex/di-reduced-cusp-units`, uncommitted `DICuspKloostermanKit.lean`)
goes beyond the merged upstream content: its declaration list is a strict
subset of `origin/main`'s — every declaration it contains also exists upstream,
and it adds none.  In particular it lacks the entire `gcdWQ` branch, the
`cuspWeilMajorant` definition and
`localCuspSum_eq_kloostermanSum_of_coprime_modulusOne`; it does retain
`localCuspSum_eq_kloostermanSum_of_coprime_w`.

## 3. What this file proves

* `norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_w_prime` — branch 1 at
  `k = 1`, `p ≤ 7`, all frequencies.
* `norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_modulusOne_prime` —
  branch 2 at `k = 1`, `p ≤ 7`, all frequencies.
* `norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_w_zero` and
  `norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_modulusOne_zero` —
  branch 3 at every modulus.

This is **not** a proof of DI (2.18) or of the (1.25) boundary: it supplies
only the local prime-power Weil bounds for branches 1 and 2 at `k = 1` and
`p ≤ 7`, plus branch 3 at every modulus.  The remaining rows of the inventory
stay open.

No `sorry`, no `axiom`, no `native_decide`, no `unsafe`.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIWeilBranch

open DICuspKloosterman

/-! ## The numeric factor of DI (2.18) -/

/-- The factor `(m,n,c)^{1/2} c^{1/2} τ(c)` on the right of DI (2.18), printed
p. 243 (PDF p. 25).  This is definitionally the same formula as
`DICuspKloosterman.cuspWeilMajorant` of PR #380, re-declared locally because
that declaration is not importable from the pinned `dab3ba9` `.olean` set. -/
noncomputable def cuspWeilMajorantLocal (m n c : ℕ) : ℝ :=
  Real.sqrt (Nat.gcd (Nat.gcd m n) c : ℝ) * Real.sqrt c * (c.divisors.card : ℝ)

theorem cuspWeilMajorantLocal_comm (m n c : ℕ) :
    cuspWeilMajorantLocal m n c = cuspWeilMajorantLocal n m c := by
  unfold cuspWeilMajorantLocal
  rw [Nat.gcd_comm m n]

theorem cuspWeilMajorantLocal_zero_zero {c : ℕ} (_hc : 0 < c) :
    cuspWeilMajorantLocal 0 0 c = (c : ℝ) * (c.divisors.card : ℝ) := by
  unfold cuspWeilMajorantLocal
  have h1 : Nat.gcd (Nat.gcd 0 0) c = c := by simp
  rw [h1]
  have h2 : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg c)
  rw [h2]

/-! ## Elementary arithmetic at a prime modulus -/

private theorem divisors_card_prime {p : ℕ} [Fact p.Prime] :
    (p.divisors.card : ℝ) = 2 := by
  have hp : Nat.Prime p := Fact.out
  have h : p.divisors.card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  exact_mod_cast h

private theorem gcd_val_prime_of_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) : Nat.gcd a.val p = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hlt : a.val < p := ZMod.val_lt a
  have hne : a.val ≠ 0 := by
    intro h
    apply ha
    rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  omega

private theorem gcd_gcd_val_prime_of_ne_zero {p : ℕ} [Fact p.Prime] {m n : ZMod p}
    (hm : m ≠ 0) : Nat.gcd (Nat.gcd m.val n.val) p = 1 := by
  have hp : Nat.Prime p := Fact.out
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ∣ m.val := hdvd.trans (Nat.gcd_dvd_left _ _)
  have h2 : Nat.gcd m.val p = 1 := gcd_val_prime_of_ne_zero hm
  have h3 : p ∣ 1 := by
    rw [← h2]
    exact Nat.dvd_gcd h1 dvd_rfl
  exact hp.ne_one (Nat.eq_one_of_dvd_one h3)

/-! ## The plain complete Kloosterman sum at a small prime -/

/-- For `m ≠ 0` and `n ≠ 0` modulo a prime `p ≤ 7`, the elementary Kloosterman
1926 fourth-moment bound `‖S(m,n;p)‖⁴ ≤ 2 p³` already implies the Weil bound
`‖S(m,n;p)‖ ≤ 2 √p`, because `2 p³ ≤ (2√p)⁴ = 16 p²` exactly when `p ≤ 8`.
This is the only unconditional route to the prime-modulus base case available
without the classical Weil estimate. -/
theorem norm_kloostermanSum_le_two_mul_sqrt_of_prime_le_seven {p : ℕ} [Fact p.Prime]
    (hp7 : p ≤ 7) {m n : ZMod p} (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖kloostermanSum m n‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have h4 := kloostermanSum_norm_pow_four_le_prime hm hn
  have hp8 : (p : ℝ) ≤ 8 := by exact_mod_cast (by omega : p ≤ 8)
  have hnn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hsqrt4 : (2 * Real.sqrt (p : ℝ)) ^ 4 = 16 * (p : ℝ) ^ 2 := by
    rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hsq : Real.sqrt (p : ℝ) ^ 4 = (p : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hnn]
    rw [hsq]
  have hle : 2 * (p : ℝ) ^ 3 ≤ (2 * Real.sqrt (p : ℝ)) ^ 4 := by
    rw [hsqrt4]
    have h3 : 2 * (p : ℝ) ^ 3 = 2 * (p : ℝ) ^ 2 * (p : ℝ) := by ring
    have h4' : 2 * (p : ℝ) ^ 2 * (p : ℝ) ≤ 2 * (p : ℝ) ^ 2 * 8 :=
      mul_le_mul_of_nonneg_left hp8 (by positivity)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 4 ≠ 0)).mp
    (h4.trans hle)

/-- The plain complete Kloosterman sum at a prime `p ≤ 7` satisfies the DI
(2.18) majorant at every pair of frequencies, including the degenerate pairs
where one or both frequencies vanish. -/
theorem norm_kloostermanSum_le_cuspWeilMajorantLocal_prime {p : ℕ} [Fact p.Prime]
    (hp7 : p ≤ 7) (m n : ZMod p) :
    ‖kloostermanSum m n‖ ≤ cuspWeilMajorantLocal m.val n.val p := by
  have hp : Nat.Prime p := Fact.out
  have hcard : (p.divisors.card : ℝ) = 2 := divisors_card_prime
  have hnn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsqrt1 : 1 ≤ Real.sqrt (p : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by linarith)
    rwa [Real.sqrt_one] at h
  have hsqrt : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
    Real.mul_self_sqrt hnn
  have hboth : cuspWeilMajorantLocal m.val n.val p =
      Real.sqrt (Nat.gcd (Nat.gcd m.val n.val) p : ℝ) * Real.sqrt (p : ℝ) * 2 := by
    unfold cuspWeilMajorantLocal
    rw [hcard]
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne n 0 with rfl | hn
    · -- both frequencies vanish: `S(0,0;p) = φ(p) = p − 1 ≤ 2p`
      rw [hboth]
      have h1 : Nat.gcd (Nat.gcd (0 : ZMod p).val (0 : ZMod p).val) p = p := by simp
      rw [h1, kloostermanSum_zero_zero p, Complex.norm_natCast, hsqrt,
        Nat.totient_prime hp]
      have hle : p - 1 ≤ p * 2 := by omega
      exact_mod_cast hle
    · -- `S(0,n;p) = −1` for `n ≠ 0`
      rw [hboth]
      have h1 : Nat.gcd (Nat.gcd (0 : ZMod p).val n.val) p = 1 := by
        simpa using gcd_val_prime_of_ne_zero hn
      rw [h1, kloostermanSum_zero_left_prime hn, norm_neg, norm_one,
        Nat.cast_one, Real.sqrt_one, one_mul]
      linarith
  · rcases eq_or_ne n 0 with rfl | hn
    · -- `S(m,0;p) = −1` for `m ≠ 0`
      rw [hboth]
      have h1 : Nat.gcd (Nat.gcd m.val (0 : ZMod p).val) p = 1 := by
        simpa using gcd_val_prime_of_ne_zero hm
      rw [h1, kloostermanSum_zero_right_prime hm, norm_neg, norm_one,
        Nat.cast_one, Real.sqrt_one, one_mul]
      linarith
    · -- both nonzero: the Weil bound from Kloosterman 1926
      rw [hboth]
      have h1 : Nat.gcd (Nat.gcd m.val n.val) p = 1 :=
        gcd_gcd_val_prime_of_ne_zero hm
      rw [h1, Nat.cast_one, Real.sqrt_one, one_mul]
      have hb := norm_kloostermanSum_le_two_mul_sqrt_of_prime_le_seven hp7 hm hn
      linarith

/-! ## Branch 1: first determinant dominance -/

/-- **Branch 1 of the inventory, at `k = 1`.**  If the prime `p ≤ 7` divides
`modulusOne = γ·(q/w)` and is coprime to the cusp denominator `w`, the local
cusp sum satisfies the DI (2.18) majorant at every pair of frequencies. -/
theorem norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_w_prime
    (P : CuspParameters) {p : ℕ} [Fact p.Prime] (hp7 : p ≤ 7)
    (hd : p ∣ P.modulusOne) (hw : P.w.Coprime p) (m n : ZMod p) :
    ‖localCuspSum P p m n‖ ≤ cuspWeilMajorantLocal m.val n.val p := by
  rw [localCuspSum_eq_kloostermanSum_of_coprime_w P hd hw, cuspWeilMajorantLocal_comm]
  exact norm_kloostermanSum_le_cuspWeilMajorantLocal_prime hp7 n m

/-! ## Branch 2: second determinant dominance -/

/-- **Branch 2 of the inventory, at `k = 1`.**  If the prime `p ≤ 7` divides
`modulusTwo = γ'·w` and is coprime to `modulusOne`, the local cusp sum satisfies
the DI (2.18) majorant at every pair of frequencies. -/
theorem norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_modulusOne_prime
    (P : CuspParameters) {p : ℕ} [Fact p.Prime] (hp7 : p ≤ 7)
    (hd : p ∣ P.modulusTwo) (hOne : P.modulusOne.Coprime p) (m n : ZMod p) :
    ‖localCuspSum P p m n‖ ≤ cuspWeilMajorantLocal m.val n.val p := by
  rw [localCuspSum_eq_kloostermanSum_of_coprime_modulusOne P hd hOne,
    norm_mul, norm_stdAddChar, one_mul, cuspWeilMajorantLocal_comm]
  exact norm_kloostermanSum_le_cuspWeilMajorantLocal_prime hp7 n m

/-! ## Branch 3: the maximal common frequency factor -/

private theorem totient_le_mul_divisors_card {d : ℕ} (hd : 0 < d) :
    d.totient ≤ d * d.divisors.card := by
  have h1 : d.totient ≤ d := Nat.totient_le d
  have h2 : 1 ≤ d.divisors.card :=
    Finset.card_pos.mpr ⟨d, Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩⟩
  exact h1.trans (Nat.le_mul_of_pos_right d h2)

/-- **Branch 3 of the inventory, first determinant branch.**  When both
frequencies vanish modulo `d` — i.e. `d` is the maximal common frequency factor
— the local cusp sum is `φ(d)`, which is at most `d·τ(d) = cuspWeilMajorantLocal 0 0 d`
for every modulus `d`, with no restriction on `d`. -/
theorem norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_w_zero
    (P : CuspParameters) {d : ℕ} [NeZero d] (hd : d ∣ P.modulusOne)
    (hw : P.w.Coprime d) :
    ‖localCuspSum P d 0 0‖ ≤ cuspWeilMajorantLocal 0 0 d := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [localCuspSum_eq_kloostermanSum_of_coprime_w P hd hw,
    kloostermanSum_zero_zero d, Complex.norm_natCast, cuspWeilMajorantLocal_zero_zero hdpos]
  exact_mod_cast totient_le_mul_divisors_card hdpos

/-- **Branch 3 of the inventory, second determinant branch.** -/
theorem norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_modulusOne_zero
    (P : CuspParameters) {d : ℕ} [NeZero d] (hd : d ∣ P.modulusTwo)
    (hOne : P.modulusOne.Coprime d) :
    ‖localCuspSum P d 0 0‖ ≤ cuspWeilMajorantLocal 0 0 d := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [localCuspSum_eq_kloostermanSum_of_coprime_modulusOne P hd hOne,
    norm_mul, norm_stdAddChar, one_mul, kloostermanSum_zero_zero d,
    Complex.norm_natCast, cuspWeilMajorantLocal_zero_zero hdpos]
  exact_mod_cast totient_le_mul_divisors_card hdpos

end DIWeilBranch
end GoldbachCircleToolkit
