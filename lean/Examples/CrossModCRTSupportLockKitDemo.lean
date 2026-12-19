/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.CrossModCRTSupportLockKit

open GoldbachCircleToolkit.CrossModCRTSupportLock

namespace GoldbachCircleToolkitExamples

/-- Two-modulus CRT support-collapse bound on `[a, a + L)`. -/
theorem crossModCRTDemo_coprimePair (a : ℤ) (L q₁ q₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (S₁ : Finset (ZMod q₁)) (S₂ : Finset (ZMod q₂)) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ =>
      (n : ZMod q₁) ∈ S₁ ∧ (n : ZMod q₂) ∈ S₂)).card ≤
        (L / (q₁ * q₂) + 1) * S₁.card * S₂.card :=
  crt_coprime_pair_card_le a L q₁ q₂ hq₁ hq₂ hcop S₁ S₂

/-- Multi-modulus CRT support-collapse bound over `Fin k` pairwise coprime moduli. -/
theorem crossModCRTDemo_multiMod {k : ℕ} (a : ℤ) (L : ℕ) (q : Fin k → ℕ)
    (hq : ∀ i : Fin k, 0 < q i) (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (S : ∀ i : Fin k, Finset (ZMod (q i))) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ =>
      ∀ i : Fin k, (n : ZMod (q i)) ∈ S i)).card ≤
        (L / (∏ i : Fin k, q i) + 1) * ∏ i : Fin k, (S i).card :=
  crt_multiMod_filter_Ico_le a L q hq hpair S

end GoldbachCircleToolkitExamples
