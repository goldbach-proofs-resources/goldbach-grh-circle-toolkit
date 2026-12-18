/-
Quasichain descent for odd perfect numbers (BVZ, arXiv:1908.09420).

A *quasisolution* is a pair of positive integers `p, q` with `p ∣ q²+q+1` and `q ∣ p²+p+1`.
This file characterizes quasisolutions by
`5 * p * q = p² + q² + p + q + 1` (`quasisolution_iff_eq`), and realizes every quasisolution
as a consecutive pair of the sequence `tseq` given by `tseq 1 = tseq 2 = 1` and
`tseq (n+2) = (tseq (n+1)² + tseq (n+1) + 1) / tseq n` (`quasisolutions_from_sequence`).

Main results: `IsQuasisolution`, `descend` / `reverse_descend`, `vieta_ascent`,
`quasisolution_iff_eq`, `tseq` and `sequence_growth_strong` / `sequence_growth`,
`quasisolutions_from_sequence`.

Attribution: adapted (not an independent rewrite) from the workspace-local
goldbach-proofs module `Conjectures.OddPerfect.RedBQuasichain` (Apache-2.0, see the
repository LICENSE), which is an original Lean formalization of the quasichain
classification in BVZ arXiv:1908.09420v3.  No third-party source is copied wholesale;
full attribution lives in `docs/attribution.d/OddPerfectQuasichainKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.OddPerfectQuasichainKit

/-- A quasisolution: `p ∣ q²+q+1` and `q ∣ p²+p+1`. -/
def IsQuasisolution (p q : ℕ) : Prop :=
  p ∣ q ^ 2 + q + 1 ∧ q ∣ p ^ 2 + p + 1

/-- Quasisolution is symmetric. -/
lemma IsQuasisolution.symm {p q : ℕ} (h : IsQuasisolution p q) : IsQuasisolution q p :=
  ⟨h.2, h.1⟩

/-- The descent (ascent) step: from `(p, q)` with `p < q` get `(q, d)` with `q < d`. -/
lemma descend {p q : ℕ} (hq : q.Prime) (hpq : p < q)
    (h : IsQuasisolution p q) :
    let d := (q ^ 2 + q + 1) / p
    q < d ∧ IsQuasisolution q d := by
  intro d
  dsimp [d]
  rcases h with ⟨h1, h2⟩
  have hp_pos : 0 < p := by
    by_contra hp0
    have : p = 0 := by omega
    subst p
    norm_num at h1
  have hpd : p * d = q ^ 2 + q + 1 := Nat.mul_div_cancel' h1
  have hd_dvd : d ∣ q ^ 2 + q + 1 := ⟨p, hpd.symm.trans (Nat.mul_comm p d)⟩
  have hq_lt_d : q < d := by
    have h1' : p * q < p * d := by
      calc p * q = q * p := Nat.mul_comm p q
        _ < q * q := Nat.mul_lt_mul_of_pos_left hpq hq.pos
        _ = q ^ 2 := by ring
        _ < q ^ 2 + q + 1 := by omega
        _ = p * d := hpd.symm
    exact Nat.lt_of_mul_lt_mul_left h1'
  have hq_dvd : q ∣ d ^ 2 + d + 1 := by
    have h_p2 : q ∣ p ^ 2 * (d ^ 2 + d + 1) := by
      rw [show p ^ 2 * (d ^ 2 + d + 1) = (p * d) ^ 2 + p * (p * d) + p ^ 2 by ring]
      rw [hpd]
      have hrew : (q ^ 2 + q + 1) ^ 2 + p * (q ^ 2 + q + 1) + p ^ 2
          = q * (q * (q + 1) ^ 2 + 2 * (q + 1) + p * (q + 1)) + (p ^ 2 + p + 1) := by
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_right q _) h2
    have hq_not_dvd_p : ¬ q ∣ p := by
      intro hqp
      have hle : q ≤ p := Nat.le_of_dvd hp_pos hqp
      omega
    exact (hq.dvd_mul.mp h_p2).resolve_left (by
      intro hqp2
      exact hq_not_dvd_p (hq.dvd_of_dvd_pow hqp2))
  exact ⟨hq_lt_d, ⟨hq_dvd, hd_dvd⟩⟩

/-- The two entries of a quasisolution are coprime. -/
lemma coprime_of_quasisolution {p q : ℕ} (h : IsQuasisolution p q) : p.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd p q ∣ q ^ 2 + q + 1 := dvd_trans (Nat.gcd_dvd_left p q) h.1
  have h2 : Nat.gcd p q ∣ q ^ 2 + q := by
    simpa [pow_two] using dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q) q) (Nat.gcd_dvd_right p q)
  have h3 : Nat.gcd p q ∣ (q ^ 2 + q + 1) - (q ^ 2 + q) := Nat.dvd_sub h1 h2
  simpa using h3

/-- The reverse descent: from `(p, q)` with `p < q`, get `(r, p)` with `r ≤ p`, where
`r = (p²+p+1)/q`. This is prime-free (uses coprimality instead of Euclid's lemma). -/
lemma reverse_descend {p q : ℕ} (h : IsQuasisolution p q) (hpq : p < q) :
    let r := (p ^ 2 + p + 1) / q
    0 < r ∧ r ≤ p ∧ IsQuasisolution r p := by
  intro r
  dsimp [r]
  rcases h with ⟨h1, h2⟩
  have hp_pos : 0 < p := by
    by_contra hp0
    have : p = 0 := by omega
    subst p
    norm_num at h1
  have hq_pos : 0 < q := by omega
  have hqr : q * r = p ^ 2 + p + 1 := Nat.mul_div_cancel' h2
  have hr_pos : 0 < r := by
    have hnum : 0 < p ^ 2 + p + 1 := by nlinarith [sq_nonneg p]
    rw [← hqr] at hnum
    exact Nat.pos_of_mul_pos_left hnum
  have hr_dvd : r ∣ p ^ 2 + p + 1 := ⟨q, by simpa [Nat.mul_comm] using hqr.symm⟩
  have hp_dvd : p ∣ r ^ 2 + r + 1 := by
    have hsum : p ∣ q ^ 2 * (r ^ 2 + r + 1) := by
      have hrew : q ^ 2 * (r ^ 2 + r + 1) = (p ^ 2 + p + 1) ^ 2 + q * (p ^ 2 + p + 1) + q ^ 2 := by
        calc q ^ 2 * (r ^ 2 + r + 1) = (q * r) ^ 2 + q * (q * r) + q ^ 2 := by ring
          _ = (p ^ 2 + p + 1) ^ 2 + q * (p ^ 2 + p + 1) + q ^ 2 := by rw [hqr]
      rw [hrew]
      have hrew2 : (p ^ 2 + p + 1) ^ 2 + q * (p ^ 2 + p + 1) + q ^ 2
          = p * (p * (p + 1) ^ 2 + 2 * (p + 1) + q * (p + 1)) + (q ^ 2 + q + 1) := by
        ring
      rw [hrew2]
      exact dvd_add (dvd_mul_right p _) h1
    have hcop : p.Coprime (q ^ 2) := (coprime_of_quasisolution ⟨h1, h2⟩).pow_right 2
    exact hcop.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hsum)
  have hr_le : r ≤ p := by
    have hqge : p + 1 ≤ q := by omega
    have h1' : (p + 1) * r ≤ p ^ 2 + p + 1 := by
      calc (p + 1) * r ≤ q * r := Nat.mul_le_mul_right r hqge
        _ = p ^ 2 + p + 1 := hqr
    have h2' : p ^ 2 + p + 1 < (p + 1) * (p + 1) := by
      nlinarith [hp_pos]
    have h3 : (p + 1) * r < (p + 1) * (p + 1) := lt_of_le_of_lt h1' h2'
    have h4 : r < p + 1 := Nat.lt_of_mul_lt_mul_left h3
    omega
  exact ⟨hr_pos, hr_le, ⟨hr_dvd, hp_dvd⟩⟩

private lemma vieta_ascent_int {a b c : ℤ} (hab : 5 * a * b = a ^ 2 + b ^ 2 + a + b + 1)
    (hac : a * c = b ^ 2 + b + 1) (ha : a ≠ 0) :
    5 * b * c = b ^ 2 + c ^ 2 + b + c + 1 := by
  have h1 : a * (5 * b - a - 1) = a * c := by
    nlinarith [hab, hac]
  have h2 : 5 * b - a - 1 = c := mul_left_cancel₀ ha h1
  subst c
  nlinarith [hab]

/-- The equation `5 a b = a² + b² + a + b + 1` is preserved under the Vieta step
`(a, b) → (b, c)` with `a * c = b² + b + 1`. -/
lemma vieta_ascent {a b c : ℕ} (hab : 5 * a * b = a ^ 2 + b ^ 2 + a + b + 1)
    (hac : a * c = b ^ 2 + b + 1) (ha : 0 < a) :
    5 * b * c = b ^ 2 + c ^ 2 + b + c + 1 := by
  have hab_z : (5 : ℤ) * (a : ℤ) * (b : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (a : ℤ) + (b : ℤ) + 1 := by
    exact_mod_cast hab
  have hac_z : (a : ℤ) * (c : ℤ) = (b : ℤ) ^ 2 + (b : ℤ) + 1 := by
    exact_mod_cast hac
  have ha_z : (a : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hres : (5 : ℤ) * (b : ℤ) * (c : ℤ) = (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (b : ℤ) + (c : ℤ) + 1 :=
    vieta_ascent_int hab_z hac_z ha_z
  exact_mod_cast hres

/-- The equation characterization in the case `p ≤ q` (proved by descent induction). -/
lemma quasisolution_eq_of_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h : IsQuasisolution p q) : 5 * p * q = p ^ 2 + q ^ 2 + p + q + 1 := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind m ihm =>
      by_cases hpm' : p < m
      · rcases reverse_descend h hpm' with ⟨hr_pos, hr_le, hr_quasi⟩
        have hr_ge1 : 1 ≤ (p ^ 2 + p + 1) / m := by omega
        have hmain' : 5 * ((p ^ 2 + p + 1) / m) * p =
            ((p ^ 2 + p + 1) / m) ^ 2 + p ^ 2 + ((p ^ 2 + p + 1) / m) + p + 1 :=
          ihm p hpm' hr_ge1 hr_le hr_quasi
        have hmr : m * ((p ^ 2 + p + 1) / m) = p ^ 2 + p + 1 := Nat.mul_div_cancel' h.2
        exact vieta_ascent hmain' (by simpa [Nat.mul_comm] using hmr) hr_pos
      · have hpm_eq : p = m := by omega
        subst m
        have hp1 : p = 1 := by
          have h1 : p ∣ p ^ 2 + p + 1 := h.2
          have h2 : p ∣ p ^ 2 + p := by
            simp [pow_two]
          have h3 : p ∣ 1 := by simpa using (Nat.dvd_sub h1 h2)
          exact Nat.dvd_one.mp h3
        subst p
        norm_num

/-- The main characterization: `(p, q)` is a quasisolution iff `5 p q = p² + q² + p + q + 1`. -/
lemma quasisolution_iff_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsQuasisolution p q ↔ 5 * p * q = p ^ 2 + q ^ 2 + p + q + 1 := by
  constructor
  · intro h
    by_cases hpq : p ≤ q
    · exact quasisolution_eq_of_le hp hpq h
    · have hqp : q ≤ p := by omega
      have heq_symm := quasisolution_eq_of_le hq hqp (IsQuasisolution.symm h)
      nlinarith [heq_symm]
  · intro heq
    constructor
    · have heqz : (5 * p * q : ℤ) = (p ^ 2 + q ^ 2 + p + q + 1 : ℤ) := by exact_mod_cast heq
      have hz : (q ^ 2 + q + 1 : ℤ) = (p : ℤ) * (5 * (q : ℤ) - (p : ℤ) - 1) := by
        nlinarith [heqz]
      have hzdvd : (p : ℤ) ∣ (q ^ 2 + q + 1 : ℤ) := ⟨5 * (q : ℤ) - (p : ℤ) - 1, hz⟩
      exact Int.natCast_dvd_natCast.mp hzdvd
    · have heqz : (5 * p * q : ℤ) = (p ^ 2 + q ^ 2 + p + q + 1 : ℤ) := by exact_mod_cast heq
      have hz : (p ^ 2 + p + 1 : ℤ) = (q : ℤ) * (5 * (p : ℤ) - (q : ℤ) - 1) := by
        nlinarith [heqz]
      have hzdvd : (q : ℤ) ∣ (p ^ 2 + p + 1 : ℤ) := ⟨5 * (p : ℤ) - (q : ℤ) - 1, hz⟩
      exact Int.natCast_dvd_natCast.mp hzdvd

/-- The quasichain sequence: `tseq 1 = tseq 2 = 1` and
`tseq (n+2) = (tseq (n+1)² + tseq (n+1) + 1) / tseq n`.
The auxiliary value `tseq 0 = 3` makes the recurrence uniform for all `n`. -/
def tseq : ℕ → ℕ
| 0 => 3
| 1 => 1
| n + 2 => (tseq (n + 1) ^ 2 + tseq (n + 1) + 1) / tseq n
termination_by n => n
decreasing_by all_goals omega

lemma tseq_recurrence (n : ℕ) :
    tseq (n + 2) = (tseq (n + 1) ^ 2 + tseq (n + 1) + 1) / tseq n := by
  rw [tseq]

lemma tseq_one : tseq 1 = 1 := by norm_num [tseq]

lemma tseq_two : tseq 2 = 1 := by norm_num [tseq]

/-- Strong growth bounds (subtraction-free form), with positivity, for `n = 4 + k`. -/
lemma sequence_growth_strong_aux (k : ℕ) :
    0 < tseq (4 + k) ∧ 4 * tseq (4 + k) + 2 ≤ tseq (4 + k + 1) ∧
      tseq (4 + k + 1) + 2 ≤ 5 * tseq (4 + k) := by
  induction k with
  | zero =>
      norm_num [tseq]
  | succ k ih =>
      change 0 < tseq (4 + k + 1) ∧ 4 * tseq (4 + k + 1) + 2 ≤ tseq (4 + k + 2) ∧
        tseq (4 + k + 2) + 2 ≤ 5 * tseq (4 + k + 1)
      have ha_pos : 0 < tseq (4 + k) := ih.1
      have hab_low : 4 * tseq (4 + k) + 2 ≤ tseq (4 + k + 1) := ih.2.1
      have hab_up : tseq (4 + k + 1) + 2 ≤ 5 * tseq (4 + k) := ih.2.2
      have hrec : tseq (4 + k + 2) = (tseq (4 + k + 1) ^ 2 + tseq (4 + k + 1) + 1) / tseq (4 + k) := by
        exact tseq_recurrence (4 + k)
      constructor
      · omega
      · constructor
        · rw [hrec]
          apply (Nat.le_div_iff_mul_le ha_pos).mpr
          nlinarith [hab_low]
        · rw [hrec]
          have hlt : (tseq (4 + k + 1) ^ 2 + tseq (4 + k + 1) + 1) / tseq (4 + k) < 5 * tseq (4 + k + 1) - 1 := by
            apply (Nat.div_lt_iff_lt_mul ha_pos).mpr
            have h1 : tseq (4 + k + 1) ^ 2 + tseq (4 + k + 1) + 1 + tseq (4 + k) <
                5 * tseq (4 + k) * tseq (4 + k + 1) := by
              nlinarith [hab_low, hab_up]
            have h2 : tseq (4 + k + 1) ^ 2 + tseq (4 + k + 1) + 1 <
                5 * tseq (4 + k) * tseq (4 + k + 1) - tseq (4 + k) :=
              (Nat.lt_sub_iff_add_lt).mpr h1
            rw [show (5 * tseq (4 + k + 1) - 1) * tseq (4 + k) =
                5 * tseq (4 + k) * tseq (4 + k + 1) - tseq (4 + k) by
              rw [Nat.mul_sub_right_distrib]; ring_nf]
            exact h2
          omega

/-- Strong growth bounds (subtraction-free form): for `n > 3`,
`4 · tseq n + 2 ≤ tseq (n+1)` and `tseq (n+1) + 2 ≤ 5 · tseq n`. -/
lemma sequence_growth_strong {n : ℕ} (hn : 3 < n) :
    4 * tseq n + 2 ≤ tseq (n + 1) ∧ tseq (n + 1) + 2 ≤ 5 * tseq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ n)
  exact (sequence_growth_strong_aux k).2

/-- Growth: for `n > 3`, `4 · tseq n < tseq (n+1) < 5 · tseq n`. -/
lemma sequence_growth {n : ℕ} (hn : 3 < n) :
    4 * tseq n < tseq (n + 1) ∧ tseq (n + 1) < 5 * tseq n := by
  have h := sequence_growth_strong hn
  constructor <;> omega

/-- Every quasisolution `(p, q)` with `p < q` is a consecutive pair of the sequence `tseq`. -/
theorem quasisolutions_from_sequence {p q : ℕ} (hpq : p < q) (h : IsQuasisolution p q) :
    ∃ n, p = tseq n ∧ q = tseq (n + 1) := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind m ihm =>
      rcases reverse_descend h hpq with ⟨hr_pos, hr_le, hr_quasi⟩
      rcases Nat.lt_or_eq_of_le hr_le with hr_lt | hr_eq
      · rcases ihm p hpq hr_lt hr_quasi with ⟨n, hn1, hn2⟩
        refine ⟨n + 1, hn2, ?_⟩
        have hmr : m * ((p ^ 2 + p + 1) / m) = p ^ 2 + p + 1 := Nat.mul_div_cancel' h.2
        have hqeq : m = (p ^ 2 + p + 1) / ((p ^ 2 + p + 1) / m) := by
          calc m = m * ((p ^ 2 + p + 1) / m) / ((p ^ 2 + p + 1) / m) := (Nat.mul_div_cancel m hr_pos).symm
            _ = (p ^ 2 + p + 1) / ((p ^ 2 + p + 1) / m) := by rw [hmr]
        have hqeq2 : m = (tseq (n + 1) ^ 2 + tseq (n + 1) + 1) / tseq n := by
          rw [hn1] at hqeq
          rw [hn2] at hqeq
          exact hqeq
        exact hqeq2.trans (tseq_recurrence n).symm
      · rw [hr_eq] at hr_quasi
        have hp1 : p = 1 := by
          have h1 : p ∣ p ^ 2 + p + 1 := hr_quasi.2
          have h2 : p ∣ p ^ 2 + p := by
            simp [pow_two]
          have h3 : p ∣ 1 := by simpa using (Nat.dvd_sub h1 h2)
          exact Nat.dvd_one.mp h3
        subst p
        have hm_dvd : m ∣ 3 := by simpa using h.2
        have hm3 : m = 3 := by
          have hmle : m ≤ 3 := Nat.le_of_dvd (by norm_num : 0 < 3) hm_dvd
          have hmge : 2 ≤ m := by omega
          have hm_ne_two : m ≠ 2 := by
            intro hm2
            rw [hm2] at hm_dvd
            norm_num at hm_dvd
          omega
        refine ⟨2, ?_, ?_⟩
        · norm_num [tseq]
        · rw [hm3]
          norm_num [tseq]

end GoldbachCircleToolkit.OddPerfectQuasichainKit
