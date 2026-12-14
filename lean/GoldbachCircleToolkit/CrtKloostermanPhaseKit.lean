/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.NormalisedExpKit
import Mathlib

/-!
# CRT Phase Factorization into Kloosterman-Fraction Phases

Exact Chinese Remainder Theorem phase-splitting identities and short-interval uniqueness,
reusing `GoldbachCircleToolkit.NormalisedExp.e`:

1. `crt_phase_split_int` and `crt_phase_split_rat`: for coprime moduli `p, q`, modular inverses
   `u_p * q ≡ 1 [MOD p]` and `u_q * p ≡ 1 [MOD q]`, and a CRT representative `b₀` satisfying
   `b₀ ≡ r_p [MOD p]` and `b₀ ≡ r_q [MOD q]`,
   `(h * b₀) / (p * q) - (h * r_p * u_p) / p - (h * r_q * u_q) / q ∈ ℤ`.
2. `crt_kloosterman_phase_split_rat`: when additionally `s * b₀ ≡ N [MOD p]` and
   `s' * b₀ ≡ N [MOD q]` with inverses `v_p * (s * q) ≡ 1 [MOD p]` and
   `v_q * (s' * p) ≡ 1 [MOD q]`,
   `(h * b₀) / (p * q) - (h * N * v_p) / p - (h * N * v_q) / q ∈ ℤ`.
3. `e_crt_phase_split` and `e_crt_kloosterman_phase_split`: the corresponding exact
   factorizations of `e (h * b₀ / (p * q))` into two Kloosterman-fraction phases.
4. `crt_unique_hit_in_short_interval`: at most one integer `b ∈ [1, B]` with `B < p * q`
   satisfies simultaneous invertible linear congruences modulo coprime `p` and `q`.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open GoldbachCircleToolkit.NormalisedExp (e e_add e_int)

noncomputable section

namespace GoldbachCircleToolkit.CrtKloostermanPhase

/-- **Integer divisibility behind CRT phase splitting.**
If `p, q` are coprime, `u_p * q ≡ 1 [MOD p]`, `u_q * p ≡ 1 [MOD q]`, `b₀ ≡ r_p [MOD p]`, and
`b₀ ≡ r_q [MOD q]`, then `p * q` divides `b₀ - (r_p * u_p * q + r_q * u_q * p)` in `ℤ`. -/
theorem crt_phase_split_int
    (p q b₀ r_p r_q u_p u_q : ℕ)
    (hpq : p.Coprime q)
    (hup : u_p * q ≡ 1 [MOD p])
    (huq : u_q * p ≡ 1 [MOD q])
    (hbp : b₀ ≡ r_p [MOD p])
    (hbq : b₀ ≡ r_q [MOD q]) :
    ((p : ℤ) * (q : ℤ)) ∣
      ((b₀ : ℤ) - ((r_p : ℤ) * (u_p : ℤ) * (q : ℤ) + (r_q : ℤ) * (u_q : ℤ) * (p : ℤ))) := by
  have hp_dvd : (p : ℤ) ∣
      ((b₀ : ℤ) - ((r_p : ℤ) * (u_p : ℤ) * (q : ℤ) + (r_q : ℤ) * (u_q : ℤ) * (p : ℤ))) := by
    have h1 : (p : ℤ) ∣ (b₀ : ℤ) - (r_p : ℤ) := by
      have hz := Int.natCast_modEq_iff.mpr hbp.symm
      exact Int.modEq_iff_dvd.mp hz
    have h2 : (p : ℤ) ∣ (u_p : ℤ) * (q : ℤ) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr hup.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have h3 : (p : ℤ) ∣ (r_p : ℤ) * ((u_p : ℤ) * (q : ℤ) - 1) := dvd_mul_of_dvd_right h2 _
    have h4 : (p : ℤ) ∣ (r_q : ℤ) * (u_q : ℤ) * (p : ℤ) :=
      ⟨(r_q : ℤ) * (u_q : ℤ), by ring⟩
    have hid :
        (b₀ : ℤ) - ((r_p : ℤ) * (u_p : ℤ) * (q : ℤ) + (r_q : ℤ) * (u_q : ℤ) * (p : ℤ)) =
          ((b₀ : ℤ) - (r_p : ℤ)) - (r_p : ℤ) * ((u_p : ℤ) * (q : ℤ) - 1) -
            (r_q : ℤ) * (u_q : ℤ) * (p : ℤ) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub h1 h3) h4
  have hq_dvd : (q : ℤ) ∣
      ((b₀ : ℤ) - ((r_p : ℤ) * (u_p : ℤ) * (q : ℤ) + (r_q : ℤ) * (u_q : ℤ) * (p : ℤ))) := by
    have h1 : (q : ℤ) ∣ (b₀ : ℤ) - (r_q : ℤ) := by
      have hz := Int.natCast_modEq_iff.mpr hbq.symm
      exact Int.modEq_iff_dvd.mp hz
    have h2 : (q : ℤ) ∣ (u_q : ℤ) * (p : ℤ) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr huq.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have h3 : (q : ℤ) ∣ (r_q : ℤ) * ((u_q : ℤ) * (p : ℤ) - 1) := dvd_mul_of_dvd_right h2 _
    have h4 : (q : ℤ) ∣ (r_p : ℤ) * (u_p : ℤ) * (q : ℤ) :=
      ⟨(r_p : ℤ) * (u_p : ℤ), by ring⟩
    have hid :
        (b₀ : ℤ) - ((r_p : ℤ) * (u_p : ℤ) * (q : ℤ) + (r_q : ℤ) * (u_q : ℤ) * (p : ℤ)) =
          ((b₀ : ℤ) - (r_q : ℤ)) - (r_q : ℤ) * ((u_q : ℤ) * (p : ℤ) - 1) -
            (r_p : ℤ) * (u_p : ℤ) * (q : ℤ) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub h1 h3) h4
  exact (hpq.isCoprime).mul_dvd hp_dvd hq_dvd

/-- **Rational `mod 1` CRT phase split.**
For positive coprime `p, q` and any frequency `h : ℤ`,
`h * b₀ / (p * q) - (h * r_p * u_p / p + h * r_q * u_q / q) ∈ ℤ`. -/
theorem crt_phase_split_rat
    (p q b₀ r_p r_q u_p u_q : ℕ) (h : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (hup : u_p * q ≡ 1 [MOD p])
    (huq : u_q * p ≡ 1 [MOD q])
    (hbp : b₀ ≡ r_p [MOD p])
    (hbq : b₀ ≡ r_q [MOD q]) :
    ∃ k : ℤ,
      (h : ℚ) * (b₀ : ℚ) / ((p : ℚ) * (q : ℚ)) -
        ((h : ℚ) * (r_p : ℚ) * (u_p : ℚ) / (p : ℚ) +
          (h : ℚ) * (r_q : ℚ) * (u_q : ℚ) / (q : ℚ)) = (k : ℚ) := by
  obtain ⟨k₀, hk₀⟩ := crt_phase_split_int p q b₀ r_p r_q u_p u_q hpq hup huq hbp hbq
  refine ⟨h * k₀, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hkQ :
      (b₀ : ℚ) - ((r_p : ℚ) * (u_p : ℚ) * (q : ℚ) + (r_q : ℚ) * (u_q : ℚ) * (p : ℚ)) =
        (p : ℚ) * (q : ℚ) * (k₀ : ℚ) := by
    exact_mod_cast hk₀
  push_cast
  field_simp [hp0, hq0]
  linear_combination (h : ℚ) * hkQ

/-- **Exact Kloosterman-fraction CRT phase split (rational `mod 1` form).**
When `s * b₀ ≡ N [MOD p]` and `s' * b₀ ≡ N [MOD q]` with modular inverses
`v_p * (s * q) ≡ 1 [MOD p]` and `v_q * (s' * p) ≡ 1 [MOD q]`,
`h * b₀ / (p * q) - (h * N * v_p / p + h * N * v_q / q) ∈ ℤ`. -/
theorem crt_kloosterman_phase_split_rat
    (p q s s' N b₀ v_p v_q : ℕ) (h : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (hsb : s * b₀ ≡ N [MOD p])
    (hs'b : s' * b₀ ≡ N [MOD q])
    (hvp : v_p * (s * q) ≡ 1 [MOD p])
    (hvq : v_q * (s' * p) ≡ 1 [MOD q]) :
    ∃ k : ℤ,
      (h : ℚ) * (b₀ : ℚ) / ((p : ℚ) * (q : ℚ)) -
        ((h : ℚ) * (N : ℚ) * (v_p : ℚ) / (p : ℚ) +
          (h : ℚ) * (N : ℚ) * (v_q : ℚ) / (q : ℚ)) = (k : ℚ) := by
  have hp_dvd : (p : ℤ) ∣
      ((b₀ : ℤ) - ((N : ℤ) * (v_p : ℤ) * (q : ℤ) + (N : ℤ) * (v_q : ℤ) * (p : ℤ))) := by
    have h1 : (p : ℤ) ∣ (s : ℤ) * (b₀ : ℤ) - (N : ℤ) := by
      have hz := Int.natCast_modEq_iff.mpr hsb.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul] using hz
    have h2 : (p : ℤ) ∣ (v_p : ℤ) * ((s : ℤ) * (q : ℤ)) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr hvp.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have h3 : (p : ℤ) ∣ (v_p : ℤ) * (q : ℤ) * ((s : ℤ) * (b₀ : ℤ) - (N : ℤ)) :=
      dvd_mul_of_dvd_right h1 _
    have h4 : (p : ℤ) ∣ (b₀ : ℤ) * ((v_p : ℤ) * ((s : ℤ) * (q : ℤ)) - 1) :=
      dvd_mul_of_dvd_right h2 _
    have h5 : (p : ℤ) ∣ (N : ℤ) * (v_q : ℤ) * (p : ℤ) :=
      ⟨(N : ℤ) * (v_q : ℤ), by ring⟩
    have hid :
        (b₀ : ℤ) - ((N : ℤ) * (v_p : ℤ) * (q : ℤ) + (N : ℤ) * (v_q : ℤ) * (p : ℤ)) =
          (v_p : ℤ) * (q : ℤ) * ((s : ℤ) * (b₀ : ℤ) - (N : ℤ)) -
            (b₀ : ℤ) * ((v_p : ℤ) * ((s : ℤ) * (q : ℤ)) - 1) -
            (N : ℤ) * (v_q : ℤ) * (p : ℤ) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub h3 h4) h5
  have hq_dvd : (q : ℤ) ∣
      ((b₀ : ℤ) - ((N : ℤ) * (v_p : ℤ) * (q : ℤ) + (N : ℤ) * (v_q : ℤ) * (p : ℤ))) := by
    have h1 : (q : ℤ) ∣ (s' : ℤ) * (b₀ : ℤ) - (N : ℤ) := by
      have hz := Int.natCast_modEq_iff.mpr hs'b.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul] using hz
    have h2 : (q : ℤ) ∣ (v_q : ℤ) * ((s' : ℤ) * (p : ℤ)) - 1 := by
      have hz := Int.natCast_modEq_iff.mpr hvq.symm
      rw [Int.modEq_iff_dvd] at hz
      simpa [Nat.cast_mul, Nat.cast_one] using hz
    have h3 : (q : ℤ) ∣ (v_q : ℤ) * (p : ℤ) * ((s' : ℤ) * (b₀ : ℤ) - (N : ℤ)) :=
      dvd_mul_of_dvd_right h1 _
    have h4 : (q : ℤ) ∣ (b₀ : ℤ) * ((v_q : ℤ) * ((s' : ℤ) * (p : ℤ)) - 1) :=
      dvd_mul_of_dvd_right h2 _
    have h5 : (q : ℤ) ∣ (N : ℤ) * (v_p : ℤ) * (q : ℤ) :=
      ⟨(N : ℤ) * (v_p : ℤ), by ring⟩
    have hid :
        (b₀ : ℤ) - ((N : ℤ) * (v_p : ℤ) * (q : ℤ) + (N : ℤ) * (v_q : ℤ) * (p : ℤ)) =
          (v_q : ℤ) * (p : ℤ) * ((s' : ℤ) * (b₀ : ℤ) - (N : ℤ)) -
            (b₀ : ℤ) * ((v_q : ℤ) * ((s' : ℤ) * (p : ℤ)) - 1) -
            (N : ℤ) * (v_p : ℤ) * (q : ℤ) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub h3 h4) h5
  obtain ⟨k₀, hk₀⟩ := (hpq.isCoprime).mul_dvd hp_dvd hq_dvd
  refine ⟨h * k₀, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hkQ :
      (b₀ : ℚ) - ((N : ℚ) * (v_p : ℚ) * (q : ℚ) + (N : ℚ) * (v_q : ℚ) * (p : ℚ)) =
        (p : ℚ) * (q : ℚ) * (k₀ : ℚ) := by
    exact_mod_cast hk₀
  push_cast
  field_simp [hp0, hq0]
  linear_combination (h : ℚ) * hkQ

/-- **Normalised exponential factorization for general CRT phases.** -/
theorem e_crt_phase_split
    (p q b₀ r_p r_q u_p u_q : ℕ) (h : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (hup : u_p * q ≡ 1 [MOD p])
    (huq : u_q * p ≡ 1 [MOD q])
    (hbp : b₀ ≡ r_p [MOD p])
    (hbq : b₀ ≡ r_q [MOD q]) :
    e ((h : ℝ) * (b₀ : ℝ) / ((p : ℝ) * (q : ℝ))) =
      e ((h : ℝ) * (r_p : ℝ) * (u_p : ℝ) / (p : ℝ)) *
        e ((h : ℝ) * (r_q : ℝ) * (u_q : ℝ) / (q : ℝ)) := by
  obtain ⟨k, hk⟩ := crt_phase_split_rat p q b₀ r_p r_q u_p u_q h hp hq hpq hup huq hbp hbq
  have hkR :
      (h : ℝ) * (b₀ : ℝ) / ((p : ℝ) * (q : ℝ)) =
        ((h : ℝ) * (r_p : ℝ) * (u_p : ℝ) / (p : ℝ) +
          (h : ℝ) * (r_q : ℝ) * (u_q : ℝ) / (q : ℝ)) + (k : ℝ) := by
    have hqR :
        (h : ℝ) * (b₀ : ℝ) / ((p : ℝ) * (q : ℝ)) -
          ((h : ℝ) * (r_p : ℝ) * (u_p : ℝ) / (p : ℝ) +
            (h : ℝ) * (r_q : ℝ) * (u_q : ℝ) / (q : ℝ)) = (k : ℝ) := by
      exact_mod_cast hk
    linarith
  rw [hkR, e_add, e_add, e_int, mul_one]

/-- **Normalised exponential factorization into two Kloosterman-fraction phases.**
Under `s * b₀ ≡ N [MOD p]` and `s' * b₀ ≡ N [MOD q]` with `v_p * (s * q) ≡ 1 [MOD p]` and
`v_q * (s' * p) ≡ 1 [MOD q]`,
`e (h * b₀ / (p * q)) = e (h * N * v_p / p) * e (h * N * v_q / q)`. -/
theorem e_crt_kloosterman_phase_split
    (p q s s' N b₀ v_p v_q : ℕ) (h : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (hsb : s * b₀ ≡ N [MOD p])
    (hs'b : s' * b₀ ≡ N [MOD q])
    (hvp : v_p * (s * q) ≡ 1 [MOD p])
    (hvq : v_q * (s' * p) ≡ 1 [MOD q]) :
    e ((h : ℝ) * (b₀ : ℝ) / ((p : ℝ) * (q : ℝ))) =
      e ((h : ℝ) * (N : ℝ) * (v_p : ℝ) / (p : ℝ)) *
        e ((h : ℝ) * (N : ℝ) * (v_q : ℝ) / (q : ℝ)) := by
  obtain ⟨k, hk⟩ :=
    crt_kloosterman_phase_split_rat p q s s' N b₀ v_p v_q h hp hq hpq hsb hs'b hvp hvq
  have hkR :
      (h : ℝ) * (b₀ : ℝ) / ((p : ℝ) * (q : ℝ)) =
        ((h : ℝ) * (N : ℝ) * (v_p : ℝ) / (p : ℝ) +
          (h : ℝ) * (N : ℝ) * (v_q : ℝ) / (q : ℝ)) + (k : ℝ) := by
    have hqR :
        (h : ℝ) * (b₀ : ℝ) / ((p : ℝ) * (q : ℝ)) -
          ((h : ℝ) * (N : ℝ) * (v_p : ℝ) / (p : ℝ) +
            (h : ℝ) * (N : ℝ) * (v_q : ℝ) / (q : ℝ)) = (k : ℝ) := by
      exact_mod_cast hk
    linarith
  rw [hkR, e_add, e_add, e_int, mul_one]

/-- **Short-interval uniqueness of simultaneous invertible linear congruences.**
If `p, q` are coprime, `s.Coprime p`, `s'.Coprime q`, and `B < p * q`, then at most one
integer `b ∈ [1, B]` satisfies `s * b ≡ N [MOD p]` and `s' * b ≡ N [MOD q]`. -/
theorem crt_unique_hit_in_short_interval
    (p q s s' N B : ℕ)
    (hpq : p.Coprime q) (hsp : s.Coprime p) (hs'q : s'.Coprime q)
    (hB : B < p * q) :
    ((Finset.Icc 1 B).filter fun b => s * b ≡ N [MOD p] ∧ s' * b ≡ N [MOD q]).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro b₁ hb₁ b₂ hb₂
  obtain ⟨hb₁I, hsb₁, hs'b₁⟩ := Finset.mem_filter.mp hb₁
  obtain ⟨hb₂I, hsb₂, hs'b₂⟩ := Finset.mem_filter.mp hb₂
  have hbp : b₁ ≡ b₂ [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hsp.symm (hsb₁.trans hsb₂.symm)
  have hbq : b₁ ≡ b₂ [MOD q] :=
    Nat.ModEq.cancel_left_of_coprime hs'q.symm (hs'b₁.trans hs'b₂.symm)
  have hbpq : b₁ ≡ b₂ [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨hbp, hbq⟩
  have hlt₁ : b₁ < p * q := lt_of_le_of_lt (Finset.mem_Icc.mp hb₁I).2 hB
  have hlt₂ : b₂ < p * q := lt_of_le_of_lt (Finset.mem_Icc.mp hb₂I).2 hB
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hbpq
  exact hbpq

end GoldbachCircleToolkit.CrtKloostermanPhase
