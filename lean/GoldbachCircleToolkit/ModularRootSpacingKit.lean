import GoldbachCircleToolkit.PolynomialProgressionPreimageKit
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Spacing of polynomial roots modulo a positive integer

For a polynomial of degree d, cover the roots of a congruence by at most
the d-th power of the divisor count of the modulus. On each piece the
leading coefficient times every d-th power of a difference vanishes
modulo the original modulus. The input may repeat indexed values.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.ModularRootSpacing

open Finset

open Polynomial
variable {ι : Type} {P : ℤ[X]} {m d N n : ℕ} {A : Finset ι} {x : ι → ℤ}

theorem divisor_choice {a b : ℤ} (pos : m ≠ 0) (van : (m:ℤ) ∣ a*b) :
    ∃ q ∈ m.divisors,(q:ℤ) ∣ a ∧ ((m/q:ℕ):ℤ) ∣ b := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at van
  obtain ⟨q,r,qa,rb,eq⟩ := Nat.dvd_mul.mp van
  have div : q ∣ m := ⟨r,eq.symm⟩
  refine ⟨q,Nat.mem_divisors.mpr ⟨div,pos⟩,Int.natCast_dvd.mpr qa,Int.natCast_dvd.mpr ?_⟩
  have live : 0 < q := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at eq;exact pos eq.symm)
  rwa [(Nat.div_eq_iff_eq_mul_left live div).mpr (eq.symm.trans (mul_comm _ _))]

theorem inherit_class (div : n ∣ m) (A B : ℤ) (a : (n:ℤ) ∣ A)
    (b : ((m/n:ℕ):ℤ) ∣ B) : (m:ℤ) ∣ B*A := by
  simpa only [←Nat.cast_mul,Nat.div_mul_cancel div] using mul_dvd_mul b a


/-- A cover by classes with a uniform bound on every pairwise difference.
No factorisation of the modulus or separability condition is needed. -/
theorem cover (pos : m ≠ 0) (deg : P.natDegree=d) (van : ∀ i ∈ A,(m:ℤ) ∣ P.eval (x i)) :
    ∃ U : Finset (Finset ι),U.card ≤ m.divisors.card^d ∧ (∀ i ∈ A,∃ B ∈ U,i ∈ B) ∧
      ∀ B ∈ U,B ⊆ A ∧ ∀ i ∈ B,∀ j ∈ B,(m:ℤ) ∣ P.leadingCoeff*(x i-x j)^d := by
  classical
  induction d generalizing A m P with
  | zero =>
    refine ⟨{A},by simp,fun i hi => ⟨_,mem_singleton_self _,hi⟩,?_⟩
    intro B h
    rw [mem_singleton.mp h]
    refine ⟨Subset.rfl,fun i hi j _ => ?_⟩
    have h := van i hi
    rw [eq_C_of_natDegree_eq_zero deg,eval_C] at h
    simpa only [pow_zero,mul_one,leadingCoeff,deg] using h
  | succ d ih =>
    rcases A.eq_empty_or_nonempty with ha|⟨z,hz⟩
    · exact ⟨∅,by simp,by simp [ha],by simp⟩
    obtain ⟨R,rd,lc,e⟩ := PolynomialProgressionPreimage.reduce_degree deg (x z)
    have num (i) (hi : i ∈ A) : (m:ℤ) ∣ (x i-x z)*R.eval (x i) := by
      rw [←e]
      exact dvd_sub (van i hi) (van z hz)
    choose! q good using fun i hi => divisor_choice pos (num i hi)
    have step (r : ℕ) (hr : r ∈ m.divisors) :
        ∃ U : Finset (Finset ι),U.card ≤ m.divisors.card^d ∧
          (∀ i ∈ A.filter (fun i => q i=r),∃ B ∈ U,i ∈ B) ∧
          ∀ B ∈ U,B ⊆ A ∧ ∀ i ∈ B,∀ j ∈ B,(m:ℤ) ∣ P.leadingCoeff*(x i-x j)^(d+1) := by
      have div := (Nat.mem_divisors.mp hr).1
      have rem := Nat.div_dvd_of_dvd div
      have non : m/r ≠ 0 := by
        intro h
        have u := Nat.mul_div_cancel' div
        rw [h,mul_zero] at u
        exact pos u.symm
      have size := card_le_card (Nat.divisors_subset_of_dvd pos rem)
      have one {i} (hi : i ∈ A.filter fun i => q i=r) :
          (r:ℤ) ∣ x i-x z ∧ ((m/r:ℕ):ℤ) ∣ R.eval (x i) := by
        obtain ⟨mem,eq⟩ := mem_filter.mp hi
        rw [←eq]
        exact (good i mem).2
      obtain ⟨U,sz,hit,price⟩ := ih (A:=A.filter fun i => q i=r) non rd
        (fun _ hi => (one hi).2)
      refine ⟨U,sz.trans (Nat.pow_le_pow_left size d),hit,?_⟩
      intro B hb
      obtain ⟨sub,all⟩ := price B hb
      refine ⟨sub.trans (filter_subset ..),fun i hi j hj => ?_⟩
      rw [pow_succ,←mul_assoc,←lc]
      exact inherit_class div _ _ (by
        simpa only [sub_sub_sub_cancel_right] using dvd_sub (one (sub hi)).1 (one (sub hj)).1)
        (all i hi j hj)

    choose! U size hit price using step
    refine ⟨m.divisors.biUnion U,?_,?_,?_⟩
    · apply card_biUnion_le.trans
      rw [pow_succ']
      simpa only [sum_const,smul_eq_mul] using sum_le_sum size
    · intro i hi
      have h := (good i hi).1
      obtain ⟨B,hb,mem⟩ := hit _ h i (mem_filter.mpr ⟨hi,rfl⟩)
      exact ⟨B,mem_biUnion.mpr ⟨_,h,hb⟩,mem⟩
    intro B hb
    obtain ⟨r,hr,h⟩ := mem_biUnion.mp hb
    exact price r hr B h

/-- Many roots modulo m have a common spacing law. The loss is at most
the d-th power of the divisor count, with multiplicities allowed. -/
theorem extract (pos : m ≠ 0) (deg : P.natDegree=d) (van : ∀ i ∈ A,(m:ℤ) ∣ P.eval (x i))
    (rich : m.divisors.card^d*N < A.card) :
    ∃ B ⊆ A,N < B.card ∧ ∀ i ∈ B,∀ j ∈ B,(m:ℤ) ∣ P.leadingCoeff*(x i-x j)^d := by
  classical
  obtain ⟨U,size,hit,part⟩ := cover pos deg van
  by_contra! bad
  have sub : A ⊆ U.biUnion id := fun i hi => by
    obtain ⟨B,hb,mem⟩ := hit i hi
    exact mem_biUnion.mpr ⟨B,hb,mem⟩
  refine (not_le_of_gt rich) ((card_le_card sub).trans (card_biUnion_le.trans ?_))
  calc
    _ ≤ ∑ _ ∈ U,N := by
      apply sum_le_sum
      intro B hb
      exact le_of_not_gt fun h => by
        obtain ⟨i,hi,j,hj,ne⟩ := bad B (part B hb).1 h
        exact ne ((part B hb).2 i hi j hj)
    _ = U.card*N := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ size

/-- When the diameter is too small to admit a nonzero multiple, every
piece has at most one member. No monicity or squarefreeness is required. -/
theorem short_interval (nz : P ≠ 0) (deg : P.natDegree=d)
    (van : ∀ i ∈ A,(m:ℤ) ∣ P.eval (x i)) (inj : Set.InjOn x A)
    (diam : ∀ i ∈ A,∀ j ∈ A,(x i-x j).natAbs ≤ N)
    (gap : P.leadingCoeff.natAbs*N^d < m) :
    A.card ≤ m.divisors.card^d := by
  by_contra! rich
  have pos := (Nat.zero_le _).trans_lt gap
  obtain ⟨B,sub,more,spaced⟩ := extract (N:=1) pos.ne' deg van (by simpa using rich)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp more
  have neq : x i-x j ≠ 0 := sub_ne_zero.mpr (fun h => ne (inj (sub hi) (sub hj) h))
  have low := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero
    (leadingCoeff_ne_zero.mpr nz) (pow_ne_zero d neq))) (Int.natCast_dvd.mp (spaced i hi j hj))
  rw [Int.natAbs_mul,Int.natAbs_pow] at low
  exact (not_le_of_gt gap) (low.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (diam i (sub hi) j (sub hj)) _)))

end GoldbachCircleToolkit.ModularRootSpacing
