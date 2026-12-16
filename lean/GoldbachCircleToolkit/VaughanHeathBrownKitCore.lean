import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open scoped BigOperators
open ArithmeticFunction
open scoped ArithmeticFunction
open scoped zeta
open scoped Moebius

namespace GoldbachCircleToolkit.VaughanHeathBrownKitCore

noncomputable def trunc (X : Nat) (f : ArithmeticFunction Real) : ArithmeticFunction Real :=
  ⟨fun n => if n ≤ X then f n else 0, by simp⟩

theorem trunc_apply_of_le {X : Nat} {f : ArithmeticFunction Real} {n : Nat} (h : n ≤ X) :
    trunc X f n = f n := by
  simp [trunc, h]

theorem trunc_apply_of_gt {X : Nat} {f : ArithmeticFunction Real} {n : Nat} (h : X < n) :
    trunc X f n = 0 := by
  have hnot : ¬ n ≤ X := Nat.not_le.mpr h
  simp [trunc, hnot]

theorem vaughan_identity (U V : Nat) :
    (Λ : ArithmeticFunction Real) =
      trunc V (Λ : ArithmeticFunction Real)
        + trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log
        - (trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
            * (ζ : ArithmeticFunction Real)
        + (((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
            * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
            * (ζ : ArithmeticFunction Real) := by
  let M : ArithmeticFunction Real := (μ : ArithmeticFunction Real)
  let L : ArithmeticFunction Real := (Λ : ArithmeticFunction Real)
  let Z : ArithmeticFunction Real := (ζ : ArithmeticFunction Real)
  let a : ArithmeticFunction Real := trunc U (μ : ArithmeticFunction Real)
  let b : ArithmeticFunction Real := trunc V (Λ : ArithmeticFunction Real)
  have hμζ : M * Z = 1 := by
    simp [M, Z]
  have hLζ : L * Z = ArithmeticFunction.log := by
    simp [L, Z]
  have hMlog : M * ArithmeticFunction.log = L := by
    simp [M, L]
  have hMLZ : M * L * Z = L := by rw [mul_assoc, hLζ, hMlog]
  have hMbZ : M * b * Z = b := by
    rw [mul_assoc, mul_comm b Z, ← mul_assoc, hμζ, one_mul]
  have haLog : a * ArithmeticFunction.log = a * L * Z := by
    rw [mul_assoc, hLζ]
  have h_expand : (M - a) * (L - b) * Z = M * L * Z - M * b * Z - a * L * Z + a * b * Z := by
    ring
  have hsum : b + a * ArithmeticFunction.log - a * b * Z + (M - a) * (L - b) * Z = L := by
    rw [h_expand, hMLZ, hMbZ, haLog]
    ring
  calc
    L = b + a * ArithmeticFunction.log - a * b * Z + (M - a) * (L - b) * Z := by rw [hsum]
    _ = trunc V (Λ : ArithmeticFunction Real)
          + trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log
          - (trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
              * (ζ : ArithmeticFunction Real)
          + (((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
              * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
              * (ζ : ArithmeticFunction Real) := by
        simp only [a, b, M, L, Z]

noncomputable def vaughanShortTerm (V N : Nat) (F : Nat → Real) : Real :=
  ∑ n ∈ Finset.Icc 1 N, (if n ≤ V then (Λ : ArithmeticFunction Real) n else 0) * F n

noncomputable def vaughanTypeISum (U N : Nat) (F : Nat → Real) : Real :=
  ∑ n ∈ Finset.Icc 1 N,
    ∑ x ∈ Nat.divisorsAntidiagonal n,
      (if x.1 ≤ U then (μ x.1 : Real) else 0) * ArithmeticFunction.log x.2 * F n

noncomputable def vaughanTypeI2Sum (U V N : Nat) (F : Nat → Real) : Real :=
  ∑ n ∈ Finset.Icc 1 N,
    ∑ x ∈ Nat.divisorsAntidiagonal n,
      (∑ y ∈ Nat.divisorsAntidiagonal x.1,
        (if y.1 ≤ U then (μ y.1 : Real) else 0)
          * (if y.2 ≤ V then (Λ : ArithmeticFunction Real) y.2 else 0))
        * (if x.2 = 0 then (0 : Real) else 1) * F n

noncomputable def vaughanTypeIISum (U V N : Nat) (F : Nat → Real) : Real :=
  ∑ n ∈ Finset.Icc 1 N,
    ∑ x ∈ Nat.divisorsAntidiagonal n,
      (∑ y ∈ Nat.divisorsAntidiagonal x.1,
        (if y.1 ≤ U then 0 else (μ y.1 : Real))
          * (if y.2 ≤ V then 0 else (Λ : ArithmeticFunction Real) y.2))
        * (if x.2 = 0 then (0 : Real) else 1) * F n

private lemma sum_divisorsAntidiagonal_eq_prod
    (U N : Nat) (G : Nat → Nat → Real) :
    (∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (if x.1 ≤ U then G x.1 x.2 else (0 : Real)))
      = ∑ p ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 N).filter
          (fun p : Nat × Nat => p.1 * p.2 ≤ N),
          G p.1 p.2 := by
  classical
  let S : Finset (Sigma (fun _ : Nat => Nat × Nat)) :=
    (Finset.Icc 1 N).sigma (fun n => Nat.divisorsAntidiagonal n)
  let S' : Finset (Sigma (fun _ : Nat => Nat × Nat)) :=
    S.filter (fun p => p.2.1 ≤ U)
  let P : Finset (Nat × Nat) :=
    (Finset.Icc 1 U ×ˢ Finset.Icc 1 N).filter
      (fun p : Nat × Nat => p.1 * p.2 ≤ N)
  have hSigma :
      (∑ n ∈ Finset.Icc 1 N,
          ∑ x ∈ Nat.divisorsAntidiagonal n,
            (if x.1 ≤ U then G x.1 x.2 else (0 : Real)))
        = ∑ p ∈ S, (if p.2.1 ≤ U then G p.2.1 p.2.2 else (0 : Real)) := by
    simpa [S] using
      (Finset.sum_sigma' (Finset.Icc 1 N)
        (fun n => Nat.divisorsAntidiagonal n)
        (fun _ x => if x.1 ≤ U then G x.1 x.2 else (0 : Real)))
  have hFilter :
      (∑ p ∈ S, (if p.2.1 ≤ U then G p.2.1 p.2.2 else (0 : Real)))
        = ∑ p ∈ S', (if p.2.1 ≤ U then G p.2.1 p.2.2 else (0 : Real)) := by
    symm
    apply Finset.sum_subset
      (Finset.filter_subset (fun p : Sigma (fun _ : Nat => Nat × Nat) => p.2.1 ≤ U) S)
    intro p hpS hpNot
    have hnot : ¬ p.2.1 ≤ U := by
      intro hle
      exact hpNot (Finset.mem_filter.mpr ⟨hpS, hle⟩)
    simp [hnot]
  have hBij :
      (∑ p ∈ S', (if p.2.1 ≤ U then G p.2.1 p.2.2 else (0 : Real)))
        = ∑ q ∈ P, G q.1 q.2 := by
    refine Finset.sum_bij'
      (fun p _ => (p.2.1, p.2.2))
      (fun q _ => (⟨q.1 * q.2, q⟩ : Sigma (fun _ : Nat => Nat × Nat)))
      ?hi ?hj ?hleft ?hright ?hterm
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hsig := Finset.mem_sigma.mp hp'.1
      have hIcc := Finset.mem_Icc.mp hsig.1
      have hant := Nat.mem_divisorsAntidiagonal.mp hsig.2
      have hprod : p.2.1 * p.2.2 = p.1 := hant.1
      have hdpos : 0 < p.2.1 := Nat.pos_of_ne_zero (by
        intro hzero
        rw [hzero, zero_mul] at hprod
        omega)
      have hmpos : 0 < p.2.2 := Nat.pos_of_ne_zero (by
        intro hzero
        rw [hzero, mul_zero] at hprod
        omega)
      have hmemU : p.2.1 ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨hdpos, hp'.2⟩
      have hmleN : p.2.2 ≤ N := by
        have hmle : p.2.2 ≤ p.2.1 * p.2.2 := Nat.le_mul_of_pos_left _ hdpos
        omega
      have hmIcc : p.2.2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hmpos, hmleN⟩
      have hprodLe : p.2.1 * p.2.2 ≤ N := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmemU, hmIcc⟩, hprodLe⟩
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqProd := Finset.mem_product.mp hq'.1
      have hdIcc := Finset.mem_Icc.mp hqProd.1
      have hmIcc := Finset.mem_Icc.mp hqProd.2
      have hdpos : 0 < q.1 := by omega
      have hmpos : 0 < q.2 := by omega
      have hnpos : 0 < q.1 * q.2 := Nat.mul_pos hdpos hmpos
      have hnIcc : q.1 * q.2 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨hnpos, hq'.2⟩
      have hxAnti : q ∈ Nat.divisorsAntidiagonal (q.1 * q.2) :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hnpos⟩
      have hsig : (⟨q.1 * q.2, q⟩ : Sigma (fun _ : Nat => Nat × Nat)) ∈ S :=
        Finset.mem_sigma.mpr ⟨hnIcc, hxAnti⟩
      exact Finset.mem_filter.mpr ⟨hsig, hdIcc.2⟩
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hsig := Finset.mem_sigma.mp hp'.1
      have hant := Nat.mem_divisorsAntidiagonal.mp hsig.2
      apply Sigma.ext hant.1
      exact heq_of_eq rfl
    · intro q _hq
      rfl
    · intro p hp
      have hd : p.2.1 ≤ U := (Finset.mem_filter.mp hp).2
      simp [hd]
  calc
    (∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (if x.1 ≤ U then G x.1 x.2 else (0 : Real)))
        = ∑ p ∈ S, (if p.2.1 ≤ U then G p.2.1 p.2.2 else (0 : Real)) := hSigma
    _ = ∑ p ∈ S', (if p.2.1 ≤ U then G p.2.1 p.2.2 else (0 : Real)) := hFilter
    _ = ∑ q ∈ P, G q.1 q.2 := hBij

private lemma sum_prod_filtered_mul_eq
    (U N : Nat) (G : Nat → Nat → Real) :
    (∑ p ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 N).filter
        (fun p : Nat × Nat => p.1 * p.2 ≤ N), G p.1 p.2)
      = ∑ d ∈ Finset.Icc 1 (min U N),
          ∑ m ∈ Finset.Icc 1 (N / d), G d m := by
  classical
  rw [Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ d ∈ Finset.Icc 1 U,
      (∑ m ∈ Finset.Icc 1 N, (if d * m ≤ N then G d m else (0 : Real)))
        = ∑ m ∈ Finset.Icc 1 (N / d), G d m := by
    intro d hd
    have hdpos : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hset :
        (Finset.Icc 1 N).filter (fun m => d * m ≤ N) = Finset.Icc 1 (N / d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, _hmN⟩, hle⟩
        exact ⟨hm1, (Nat.le_div_iff_mul_le hdpos).mpr (by simpa [Nat.mul_comm] using hle)⟩
      · rintro ⟨hm1, hmdiv⟩
        have hdm : d * m ≤ N := by
          have := (Nat.le_div_iff_mul_le hdpos).mp hmdiv
          simpa [Nat.mul_comm] using this
        have hmN : m ≤ N := by
          have hmle : m ≤ d * m := Nat.le_mul_of_pos_left m hdpos
          omega
        exact ⟨⟨hm1, hmN⟩, hdm⟩
    calc
      (∑ m ∈ Finset.Icc 1 N, (if d * m ≤ N then G d m else (0 : Real)))
          = ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d * m ≤ N), G d m := by
            rw [Finset.sum_filter]
      _ = ∑ m ∈ Finset.Icc 1 (N / d), G d m := by rw [hset]
  rw [Finset.sum_congr rfl hinner]
  symm
  apply Finset.sum_subset
  · intro d hd
    have hd' := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨hd'.1, le_trans hd'.2 (min_le_left U N)⟩
  · intro d hdU hdNot
    have hdU' := Finset.mem_Icc.mp hdU
    have hdgtN : N < d := by
      by_contra hle
      have hle' : d ≤ N := le_of_not_gt hle
      exact hdNot (Finset.mem_Icc.mpr ⟨hdU'.1, le_min hdU'.2 hle'⟩)
    have hzero : N / d = 0 := Nat.div_eq_of_lt hdgtN
    simp [hzero]

theorem vaughan_typeI_double_sum (U N : Nat) (F : Nat → Real) :
    vaughanTypeISum U N F
      = ∑ d ∈ Finset.Icc 1 (min U N),
          ∑ m ∈ Finset.Icc 1 (N / d),
            (μ d : Real) * ArithmeticFunction.log m * F (d * m) := by
  classical
  let G : Nat → Nat → Real :=
    fun d m => (μ d : Real) * ArithmeticFunction.log m * F (d * m)
  have hL : vaughanTypeISum U N F
      = ∑ n ∈ Finset.Icc 1 N,
          ∑ x ∈ Nat.divisorsAntidiagonal n,
            (if x.1 ≤ U then G x.1 x.2 else (0 : Real)) := by
    unfold vaughanTypeISum
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro x hx
    have hxprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases hU : x.1 ≤ U
    · simp [G, hU, hxprod]
    · simp [hU]
  rw [hL, sum_divisorsAntidiagonal_eq_prod U N G, sum_prod_filtered_mul_eq U N G]

private lemma sum_triple_divisorsAntidiagonal_eq_prod
    (U V N : Nat) (G : Nat → Nat → Nat → Real) :
    (∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (∑ y ∈ Nat.divisorsAntidiagonal x.1,
              (if y.1 ≤ U then (0 : Real)
                else if y.2 ≤ V then (0 : Real)
                else G y.1 y.2 x.2))
            * (if x.2 = 0 then (0 : Real) else 1))
      = ∑ t ∈
          ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
              (fun t : (Nat × Nat) × Nat => t.1.1 * t.1.2 * t.2 ≤ N)).filter
              (fun t : (Nat × Nat) × Nat => U < t.1.1 ∧ V < t.1.2)),
          G t.1.1 t.1.2 t.2 := by
  classical
  let R : Finset (Sigma (fun _ : Nat => Sigma (fun _ : Nat × Nat => Nat × Nat))) :=
    (Finset.Icc 1 N).sigma
      (fun n => (Nat.divisorsAntidiagonal n).sigma
        (fun x => Nat.divisorsAntidiagonal x.1))
  let innerTerm : Sigma (fun _ : Nat × Nat => Nat × Nat) → Real :=
    fun p =>
      (if p.2.1 ≤ U then (0 : Real)
        else if p.2.2 ≤ V then (0 : Real)
        else G p.2.1 p.2.2 p.1.2)
        * (if p.1.2 = 0 then (0 : Real) else 1)
  let R' := R.filter (fun p => U < p.2.2.1 ∧ V < p.2.2.2)
  let T : Finset ((Nat × Nat) × Nat) :=
    ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
        (fun t : (Nat × Nat) × Nat => t.1.1 * t.1.2 * t.2 ≤ N)).filter
        (fun t : (Nat × Nat) × Nat => U < t.1.1 ∧ V < t.1.2))
  have hInner : ∀ n : Nat,
      (∑ x ∈ Nat.divisorsAntidiagonal n,
          (∑ y ∈ Nat.divisorsAntidiagonal x.1,
              (if y.1 ≤ U then (0 : Real)
                else if y.2 ≤ V then (0 : Real)
                else G y.1 y.2 x.2))
            * (if x.2 = 0 then (0 : Real) else 1))
        = ∑ p ∈ (Nat.divisorsAntidiagonal n).sigma
            (fun x => Nat.divisorsAntidiagonal x.1), innerTerm p := by
    intro n
    calc
      (∑ x ∈ Nat.divisorsAntidiagonal n,
          (∑ y ∈ Nat.divisorsAntidiagonal x.1,
              (if y.1 ≤ U then (0 : Real)
                else if y.2 ≤ V then (0 : Real)
                else G y.1 y.2 x.2))
            * (if x.2 = 0 then (0 : Real) else 1))
          = ∑ x ∈ Nat.divisorsAntidiagonal n,
              ∑ y ∈ Nat.divisorsAntidiagonal x.1,
                (if y.1 ≤ U then (0 : Real)
                  else if y.2 ≤ V then (0 : Real)
                  else G y.1 y.2 x.2)
                  * (if x.2 = 0 then (0 : Real) else 1) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [Finset.sum_mul]
      _ = ∑ p ∈ (Nat.divisorsAntidiagonal n).sigma
            (fun x => Nat.divisorsAntidiagonal x.1), innerTerm p := by
            rw [Finset.sum_sigma']
  have hSigma :
      (∑ n ∈ Finset.Icc 1 N,
          ∑ x ∈ Nat.divisorsAntidiagonal n,
            (∑ y ∈ Nat.divisorsAntidiagonal x.1,
                (if y.1 ≤ U then (0 : Real)
                  else if y.2 ≤ V then (0 : Real)
                  else G y.1 y.2 x.2))
              * (if x.2 = 0 then (0 : Real) else 1))
        = ∑ q ∈ R, innerTerm q.2 := by
    calc
      (∑ n ∈ Finset.Icc 1 N,
          ∑ x ∈ Nat.divisorsAntidiagonal n,
            (∑ y ∈ Nat.divisorsAntidiagonal x.1,
                (if y.1 ≤ U then (0 : Real)
                  else if y.2 ≤ V then (0 : Real)
                  else G y.1 y.2 x.2))
              * (if x.2 = 0 then (0 : Real) else 1))
          = ∑ n ∈ Finset.Icc 1 N,
              ∑ p ∈ (Nat.divisorsAntidiagonal n).sigma
                  (fun x => Nat.divisorsAntidiagonal x.1), innerTerm p := by
            apply Finset.sum_congr rfl
            intro n _hn
            exact hInner n
      _ = ∑ q ∈ R, innerTerm q.2 := by
            rw [Finset.sum_sigma']
  have hFilter : (∑ q ∈ R, innerTerm q.2) = ∑ q ∈ R', innerTerm q.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset
      (fun p : Sigma (fun _ : Nat => Sigma (fun _ : Nat × Nat => Nat × Nat)) =>
        U < p.2.2.1 ∧ V < p.2.2.2) R)
    intro q hqR hqNot
    have hnot : ¬ (U < q.2.2.1 ∧ V < q.2.2.2) := by
      intro h
      exact hqNot (Finset.mem_filter.mpr ⟨hqR, h⟩)
    by_cases hU : q.2.2.1 ≤ U
    · simp [innerTerm, hU]
    · have hV : q.2.2.2 ≤ V := by
        by_contra hVnot
        have hVle : V < q.2.2.2 := Nat.lt_of_not_ge hVnot
        have hUle : U < q.2.2.1 := Nat.lt_of_not_ge hU
        exact hnot ⟨hUle, hVle⟩
      simp [innerTerm, hU, hV]
  have hBij : (∑ q ∈ R', innerTerm q.2) = ∑ t ∈ T, G t.1.1 t.1.2 t.2 := by
    refine Finset.sum_bij'
      (fun q _ => ((q.2.2.1, q.2.2.2), q.2.1.2))
      (fun t _ => (⟨t.1.1 * t.1.2 * t.2,
        ⟨(t.1.1 * t.1.2, t.2), (t.1.1, t.1.2)⟩⟩ :
          Sigma (fun _ : Nat => Sigma (fun _ : Nat × Nat => Nat × Nat))))
      ?hi ?hj ?hleft ?hright ?hterm
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hsig := Finset.mem_sigma.mp hq'.1
      have hqInner := Finset.mem_sigma.mp hsig.2
      have hx := hqInner.1
      have hy := hqInner.2
      have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hyprod := (Nat.mem_divisorsAntidiagonal.mp hy).1
      have hIcc := Finset.mem_Icc.mp hsig.1
      have hnpos : 0 < q.1 := by omega
      have hapos : 0 < q.2.1.1 := by
        have hne : q.2.1.1 ≠ 0 := by
          intro hzero
          rw [hzero, zero_mul] at hxprod
          omega
        exact Nat.pos_of_ne_zero hne
      have hbpos : 0 < q.2.1.2 := by
        have hne : q.2.1.2 ≠ 0 := by
          intro hzero
          rw [hzero, mul_zero] at hxprod
          omega
        exact Nat.pos_of_ne_zero hne
      have hmpos : 0 < q.2.2.1 := by
        have hne : q.2.2.1 ≠ 0 := by
          intro hzero
          rw [hzero, zero_mul] at hyprod
          omega
        exact Nat.pos_of_ne_zero hne
      have hkpos : 0 < q.2.2.2 := by
        have hne : q.2.2.2 ≠ 0 := by
          intro hzero
          rw [hzero, mul_zero] at hyprod
          omega
        exact Nat.pos_of_ne_zero hne
      have hbLeN : q.2.1.2 ≤ N := by
        have hbLe : q.2.1.2 ≤ q.2.1.1 * q.2.1.2 :=
          Nat.le_mul_of_pos_left q.2.1.2 hapos
        have hxLe : q.2.1.1 * q.2.1.2 ≤ N := by omega
        omega
      have hmLeN : q.2.2.1 ≤ N := by
        have hmLeK : q.2.2.1 ≤ q.2.2.1 * q.2.2.2 :=
          Nat.le_mul_of_pos_right q.2.2.1 hkpos
        have hmLeA : q.2.2.1 ≤ q.2.1.1 := by omega
        have hAleN : q.2.1.1 ≤ N := by
          have hAle : q.2.1.1 ≤ q.2.1.1 * q.2.1.2 :=
            Nat.le_mul_of_pos_right q.2.1.1 hbpos
          omega
        omega
      have hkLeN : q.2.2.2 ≤ N := by
        have hkLeK : q.2.2.2 ≤ q.2.2.1 * q.2.2.2 :=
          Nat.le_mul_of_pos_left q.2.2.2 hmpos
        have hkLeA : q.2.2.2 ≤ q.2.1.1 := by omega
        have hAleN : q.2.1.1 ≤ N := by
          have hAle : q.2.1.1 ≤ q.2.1.1 * q.2.1.2 :=
            Nat.le_mul_of_pos_right q.2.1.1 hbpos
          omega
        omega
      have hprodLe : q.2.2.1 * q.2.2.2 * q.2.1.2 ≤ N := by
        calc q.2.2.1 * q.2.2.2 * q.2.1.2 = q.2.1.1 * q.2.1.2 := by rw [hyprod]
          _ = q.1 := hxprod
          _ ≤ N := hIcc.2
      have hmemBase :
          ((q.2.2.1, q.2.2.2), q.2.1.2) ∈
            (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
              (fun t : (Nat × Nat) × Nat => t.1.1 * t.1.2 * t.2 ≤ N)) := by
        refine Finset.mem_filter.mpr ⟨?_, hprodLe⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hmpos, hmLeN⟩,
              Finset.mem_Icc.mpr ⟨hkpos, hkLeN⟩⟩
        · exact Finset.mem_Icc.mpr ⟨hbpos, hbLeN⟩
      exact Finset.mem_filter.mpr ⟨hmemBase, hq'.2⟩
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have htBase := Finset.mem_filter.mp ht'.1
      have htProd := Finset.mem_product.mp htBase.1
      have hmkProd := Finset.mem_product.mp htProd.1
      have hmIcc := Finset.mem_Icc.mp hmkProd.1
      have hkIcc := Finset.mem_Icc.mp hmkProd.2
      have hcIcc := Finset.mem_Icc.mp htProd.2
      have hmpos : 0 < t.1.1 := by omega
      have hkpos : 0 < t.1.2 := by omega
      have hbpos : 0 < t.2 := by omega
      have hmkpos : 0 < t.1.1 * t.1.2 := Nat.mul_pos hmpos hkpos
      have hnpos : 0 < t.1.1 * t.1.2 * t.2 := Nat.mul_pos hmkpos hbpos
      have hnIcc : t.1.1 * t.1.2 * t.2 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨hnpos, htBase.2⟩
      have hx : (t.1.1 * t.1.2, t.2) ∈
          Nat.divisorsAntidiagonal (t.1.1 * t.1.2 * t.2) :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hnpos⟩
      have hy : (t.1.1, t.1.2) ∈
          Nat.divisorsAntidiagonal (t.1.1 * t.1.2) :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hmkpos⟩
      have hR : (⟨t.1.1 * t.1.2 * t.2,
          ⟨(t.1.1 * t.1.2, t.2), (t.1.1, t.1.2)⟩⟩ :
            Sigma (fun _ : Nat => Sigma (fun _ : Nat × Nat => Nat × Nat))) ∈ R := by
        refine Finset.mem_sigma.mpr ⟨hnIcc, ?_⟩
        refine Finset.mem_sigma.mpr ⟨hx, hy⟩
      exact Finset.mem_filter.mpr ⟨hR, ht'.2⟩
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hsig := Finset.mem_sigma.mp hq'.1
      have hqInner := Finset.mem_sigma.mp hsig.2
      have hx := hqInner.1
      have hy := hqInner.2
      have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hyprod := (Nat.mem_divisorsAntidiagonal.mp hy).1
      have hfirst : q.2.2.1 * q.2.2.2 * q.2.1.2 = q.1 := by
        calc q.2.2.1 * q.2.2.2 * q.2.1.2 = q.2.1.1 * q.2.1.2 := by rw [hyprod]
          _ = q.1 := hxprod
      apply Sigma.ext hfirst
      apply heq_of_eq
      apply Sigma.ext
      · apply Prod.ext
        · exact hyprod
        · rfl
      · exact heq_of_eq rfl
    · intro t _ht
      rfl
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hsig := Finset.mem_sigma.mp hq'.1
      have hqInner := Finset.mem_sigma.mp hsig.2
      have hx := hqInner.1
      have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hU : ¬ q.2.2.1 ≤ U := Nat.not_le.mpr hq'.2.1
      have hV : ¬ q.2.2.2 ≤ V := Nat.not_le.mpr hq'.2.2
      have hnpos : 0 < q.1 := by
        have := (Finset.mem_Icc.mp hsig.1).1
        omega
      have hx2 : q.2.1.2 ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hxprod
        omega
      simp [innerTerm, hU, hV, hx2]

  calc
    (∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (∑ y ∈ Nat.divisorsAntidiagonal x.1,
              (if y.1 ≤ U then (0 : Real)
                else if y.2 ≤ V then (0 : Real)
                else G y.1 y.2 x.2))
            * (if x.2 = 0 then (0 : Real) else 1))
        = ∑ q ∈ R, innerTerm q.2 := hSigma
    _ = ∑ q ∈ R', innerTerm q.2 := hFilter
    _ = ∑ t ∈ T, G t.1.1 t.1.2 t.2 := hBij

private lemma sum_triple_prod_filtered_eq
    (U V N : Nat) (G : Nat → Nat → Nat → Real) :
    (∑ t ∈
        ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N).filter
            (fun t : (Nat × Nat) × Nat => t.1.1 * t.1.2 * t.2 ≤ N)).filter
            (fun t : (Nat × Nat) × Nat => U < t.1.1 ∧ V < t.1.2)),
        G t.1.1 t.1.2 t.2)
      = ∑ m ∈ Finset.Ioc U N,
          ∑ k ∈ Finset.Ioc V (N / m),
            ∑ c ∈ Finset.Icc 1 (N / (m * k)), G m k c := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  let A := Finset.Icc 1 N
  let S : Nat → Nat → Real :=
    fun m k => ∑ c ∈ Finset.Icc 1 (N / (m * k)), G m k c
  have hstep1 :
      (∑ m ∈ A, ∑ k ∈ A, ∑ c ∈ A,
          (if m * k * c ≤ N then (if U < m ∧ V < k then G m k c else (0 : Real)) else 0))
        = ∑ m ∈ A, ∑ k ∈ A,
            (if U < m ∧ V < k then S m k else (0 : Real)) := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro k hk
    have hmpos : 0 < m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    have hkpos : 0 < k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hmkpos : 0 < m * k := Nat.mul_pos hmpos hkpos
    by_cases hcond : U < m ∧ V < k
    · simp only [hcond]
      rw [← Finset.sum_filter]
      dsimp [S, A]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hc1, _hcN⟩, hle⟩
        exact ⟨hc1, (Nat.le_div_iff_mul_le hmkpos).mpr (by
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hle)⟩
      · rintro ⟨hc1, hdiv⟩
        have hle : m * k * c ≤ N := by
          have := (Nat.le_div_iff_mul_le hmkpos).mp hdiv
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
        have hcLe : c ≤ m * k * c := Nat.le_mul_of_pos_left c hmkpos
        have hcN : c ≤ N := by omega
        exact ⟨⟨hc1, hcN⟩, hle⟩
    · have hnot : ¬ (U < m ∧ V < k) := hcond
      simp [hnot]
  rw [hstep1]
  have hK : ∀ m ∈ A,
      (∑ k ∈ A, (if U < m ∧ V < k then S m k else (0 : Real)))
        = if U < m then ∑ k ∈ Finset.Ioc V (N / m), S m k else 0 := by
    intro m hm
    have hmpos : 0 < m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    by_cases hU : U < m
    · simp only [hU, true_and, ite_true]
      rw [← Finset.sum_filter]
      have hset : A.filter (fun k => V < k) = Finset.Ioc V N := by
        ext k
        simp only [A, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨_hk1, hkN⟩, hVk⟩
          exact ⟨hVk, hkN⟩
        · rintro ⟨hVk, hkN⟩
          exact ⟨⟨by omega, hkN⟩, hVk⟩
      rw [hset]
      symm
      apply Finset.sum_subset (s₁ := Finset.Ioc V (N / m))
        (s₂ := Finset.Ioc V N)
      · intro k hk
        have hk' := Finset.mem_Ioc.mp hk
        have hle : N / m ≤ N := Nat.div_le_self N m
        exact Finset.mem_Ioc.mpr ⟨hk'.1, le_trans hk'.2 hle⟩
      · intro k hkLarge hkNotSmall
        have hkL := Finset.mem_Ioc.mp hkLarge
        have hkNot : ¬ k ≤ N / m := by
          intro hle
          exact hkNotSmall (Finset.mem_Ioc.mpr ⟨hkL.1, hle⟩)
        have hgt : N / m < k := Nat.lt_of_not_ge hkNot
        have hlt : N < k * m := Nat.lt_mul_of_div_lt hgt hmpos
        have hNlt : N < m * k := by simpa [Nat.mul_comm] using hlt
        have hzero : N / (m * k) = 0 := Nat.div_eq_of_lt hNlt
        simp [S, hzero]
    · have hUnot : ¬ U < m := hU
      simp [hUnot]
  trans ∑ m ∈ A, (if U < m then ∑ k ∈ Finset.Ioc V (N / m), S m k else 0)
  · apply Finset.sum_congr rfl
    intro m hm
    exact hK m hm
  · rw [← Finset.sum_filter]
    have hsetM : A.filter (fun m => U < m) = Finset.Ioc U N := by
      ext m
      simp only [A, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_hm1, hmN⟩, hUm⟩
        exact ⟨hUm, hmN⟩
      · rintro ⟨hUm, hmN⟩
        exact ⟨⟨by omega, hmN⟩, hUm⟩
    rw [hsetM]

theorem vaughan_typeII_double_sum (U V N : Nat) (F : Nat → Real) :
    vaughanTypeIISum U V N F
      = ∑ m ∈ Finset.Ioc U N,
          ∑ k ∈ Finset.Ioc V (N / m),
            ∑ c ∈ Finset.Icc 1 (N / (m * k)),
              (μ m : Real) * (Λ : ArithmeticFunction Real) k * F (m * k * c) := by
  classical
  let G : Nat → Nat → Nat → Real :=
    fun m k c => (μ m : Real) * (Λ : ArithmeticFunction Real) k * F (m * k * c)
  have hL : vaughanTypeIISum U V N F =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (∑ y ∈ Nat.divisorsAntidiagonal x.1,
              (if y.1 ≤ U then (0 : Real)
                else if y.2 ≤ V then (0 : Real)
                else G y.1 y.2 x.2))
            * (if x.2 = 0 then (0 : Real) else 1) := by
    unfold vaughanTypeIISum
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro x hx
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hx2 : x.2 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hxprod
      omega
    have hw : (if x.2 = 0 then (0 : Real) else 1) = 1 := by simp [hx2]
    rw [hw]
    simp only [mul_one]
    calc
      (∑ y ∈ Nat.divisorsAntidiagonal x.1,
          (if y.1 ≤ U then (0 : Real) else (μ y.1 : Real))
            * (if y.2 ≤ V then (0 : Real)
                else (Λ : ArithmeticFunction Real) y.2)) * F n
          = ∑ y ∈ Nat.divisorsAntidiagonal x.1,
              ((if y.1 ≤ U then (0 : Real) else (μ y.1 : Real))
                * (if y.2 ≤ V then (0 : Real)
                    else (Λ : ArithmeticFunction Real) y.2)) * F n := by
            rw [Finset.sum_mul]
      _ = ∑ y ∈ Nat.divisorsAntidiagonal x.1,
              (if y.1 ≤ U then (0 : Real)
                else if y.2 ≤ V then (0 : Real)
                else G y.1 y.2 x.2) := by
            apply Finset.sum_congr rfl
            intro y hy
            have hyprod := (Nat.mem_divisorsAntidiagonal.mp hy).1
            have harg' : y.1 * (y.2 * x.2) = n := by
              rw [← Nat.mul_assoc, hyprod, hxprod]
            by_cases h1 : y.1 ≤ U
            · simp [h1]
            · by_cases h2 : y.2 ≤ V
              · simp [h1, h2]
              · simp [G, h1, h2, harg', mul_assoc]
  rw [hL, sum_triple_divisorsAntidiagonal_eq_prod U V N G,
    sum_triple_prod_filtered_eq U V N G]

lemma vaughanShortTerm_eq (V N : Nat) (F : Nat → Real) :
    (∑ n ∈ Finset.Icc 1 N, (trunc V (Λ : ArithmeticFunction Real)) n * F n)
      = vaughanShortTerm V N F := by
  unfold vaughanShortTerm
  apply Finset.sum_congr rfl
  intro n hn
  simp [trunc]

lemma vaughanTypeI_eq (U N : Nat) (F : Nat → Real) :
    (∑ n ∈ Finset.Icc 1 N,
        (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log) n * F n)
      = vaughanTypeISum U N F := by
  unfold vaughanTypeISum
  apply Finset.sum_congr rfl
  intro n hn
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  simp [trunc, ArithmeticFunction.intCoe_apply, mul_assoc]

lemma vaughanTypeI2_eq (U V N : Nat) (F : Nat → Real) :
    (∑ n ∈ Finset.Icc 1 N,
        ((trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
          * (ζ : ArithmeticFunction Real)) n * F n)
      = vaughanTypeI2Sum U V N F := by
  unfold vaughanTypeI2Sum
  apply Finset.sum_congr rfl
  intro n hn
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ArithmeticFunction.mul_apply]
  have hinner :
      (∑ y ∈ Nat.divisorsAntidiagonal x.1,
          (trunc U (μ : ArithmeticFunction Real)) y.1
            * (trunc V (Λ : ArithmeticFunction Real)) y.2)
        = ∑ y ∈ Nat.divisorsAntidiagonal x.1,
            (if y.1 ≤ U then (μ y.1 : Real) else 0)
              * (if y.2 ≤ V then (Λ : ArithmeticFunction Real) y.2 else 0) := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [trunc, ArithmeticFunction.intCoe_apply]
  rw [hinner]
  simp [ArithmeticFunction.zeta_apply, ArithmeticFunction.natCoe_apply]

lemma vaughanTypeII_eq (U V N : Nat) (F : Nat → Real) :
    (∑ n ∈ Finset.Icc 1 N,
        ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
            * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
          * (ζ : ArithmeticFunction Real)) n * F n)
      = vaughanTypeIISum U V N F := by
  unfold vaughanTypeIISum
  apply Finset.sum_congr rfl
  intro n hn
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ArithmeticFunction.mul_apply]
  have hinner :
      (∑ y ∈ Nat.divisorsAntidiagonal x.1,
          ((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) y.1
            * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)) y.2)
        = ∑ y ∈ Nat.divisorsAntidiagonal x.1,
            (if y.1 ≤ U then 0 else (μ y.1 : Real))
              * (if y.2 ≤ V then 0 else (Λ : ArithmeticFunction Real) y.2) := by
    apply Finset.sum_congr rfl
    intro y hy
    have h1 :
        ((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real)) y.1
          = if y.1 ≤ U then 0 else (μ y.1 : Real) := by
      rw [sub_apply]
      by_cases h : y.1 ≤ U
      · simp [h, trunc, ArithmeticFunction.intCoe_apply]
      · simp [h, trunc, ArithmeticFunction.intCoe_apply]
    have h2 :
        ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)) y.2
          = if y.2 ≤ V then 0 else (Λ : ArithmeticFunction Real) y.2 := by
      rw [sub_apply]
      by_cases h : y.2 ≤ V
      · simp [h, trunc]
      · simp [h, trunc]
    rw [h1, h2]
  rw [hinner]
  simp [ArithmeticFunction.zeta_apply, ArithmeticFunction.natCoe_apply]

theorem vaughan_finite_sum (F : Nat → Real) (N U V : Nat) :
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
      = vaughanShortTerm V N F
        + vaughanTypeISum U N F
        - vaughanTypeI2Sum U V N F
        + vaughanTypeIISum U V N F := by
  have hpoint : ∀ n : Nat,
      (Λ : ArithmeticFunction Real) n * F n
        = (trunc V (Λ : ArithmeticFunction Real)) n * F n
          + (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log) n * F n
          - ((trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
              * (ζ : ArithmeticFunction Real)) n * F n
          + ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
              * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
              * (ζ : ArithmeticFunction Real)) n * F n := by
    intro n
    have h := congrArg (fun g : ArithmeticFunction Real => g n) (vaughan_identity U V)
    calc
      (Λ : ArithmeticFunction Real) n * F n
          = (trunc V (Λ : ArithmeticFunction Real)
              + trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log
              - (trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
                  * (ζ : ArithmeticFunction Real)
              + (((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
                  * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
                  * (ζ : ArithmeticFunction Real)) n * F n := by rw [h]
      _ = ((trunc V (Λ : ArithmeticFunction Real)) n
              + (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log) n
              - ((trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
                  * (ζ : ArithmeticFunction Real)) n
              + ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
                  * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
                  * (ζ : ArithmeticFunction Real)) n) * F n := by
        simp [add_mul, sub_mul]
      _ = _ := by ring
  calc
    (∑ n ∈ Finset.Icc 1 N, (Λ : ArithmeticFunction Real) n * F n)
        = ∑ n ∈ Finset.Icc 1 N,
            ((trunc V (Λ : ArithmeticFunction Real)) n * F n
              + (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log) n * F n
              - ((trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
                  * (ζ : ArithmeticFunction Real)) n * F n
              + ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
                  * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
                  * (ζ : ArithmeticFunction Real)) n * F n) := Finset.sum_congr rfl (fun n _ => hpoint n)
    _ = (∑ n ∈ Finset.Icc 1 N, (trunc V (Λ : ArithmeticFunction Real)) n * F n)
          + (∑ n ∈ Finset.Icc 1 N,
              (trunc U (μ : ArithmeticFunction Real) * ArithmeticFunction.log) n * F n)
          - (∑ n ∈ Finset.Icc 1 N,
              ((trunc U (μ : ArithmeticFunction Real) * trunc V (Λ : ArithmeticFunction Real))
                * (ζ : ArithmeticFunction Real)) n * F n)
          + (∑ n ∈ Finset.Icc 1 N,
              ((((μ : ArithmeticFunction Real) - trunc U (μ : ArithmeticFunction Real))
                  * ((Λ : ArithmeticFunction Real) - trunc V (Λ : ArithmeticFunction Real)))
                * (ζ : ArithmeticFunction Real)) n * F n) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = vaughanShortTerm V N F
          + vaughanTypeISum U N F
          - vaughanTypeI2Sum U V N F
          + vaughanTypeIISum U V N F := by
        rw [vaughanShortTerm_eq, vaughanTypeI_eq, vaughanTypeI2_eq, vaughanTypeII_eq]

end GoldbachCircleToolkit.VaughanHeathBrownKitCore
