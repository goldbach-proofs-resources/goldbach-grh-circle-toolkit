/-
Unit-sum toolkit: existence of unit-sum decompositions, in the ring `ZMod n` for odd `n` and
in `Matrix (Fin n) (Fin n) F` for a field `F` with `2 ≤ n`.

Both statements say that an arbitrary element is a sum of two units, where "unit" means a unit
of `ZMod n` (a residue coprime to `n`) respectively a matrix whose determinant is a unit
(equivalently, an invertible matrix).

* The modulus statement is reduced to the prime-power case (a unit `c` is `u + u` with
  `u = c * 2⁻¹`, halving being available because `2` is a unit modulo an odd prime power; a
  non-unit `c` is `(c + 1) + (-1)`) and then extended to all odd `n` by strong induction over
  the Chinese-remainder splitting of `n` into a prime power and its complementary factor.
  Oddness enters exactly once, in the availability of `2⁻¹`; it is propagated to `n.minFac`
  and to the complementary factor so that the induction stays among odd moduli.
* The matrix statement splits `A` as `A = P * diagonal d * Q` with `d i ∈ {0, 1}` and `P`, `Q`
  of unit determinant (a rank normal form obtained by row/column swaps, unitriangular shears
  and a block induction), decomposes `diagonal d` into a sum of two unit-determinant matrices
  (explicit `2 × 2` and `3 × 3` cases plus a `2 ⊕ (n - 2)` block recursion), and reassembles
  `A = P * (X₀ + Y₀) * Q = (P * X₀ * Q) + (P * Y₀ * Q)` by distributivity.

Main results:
* `zmod_unit_sum_odd`: for odd `n` and every `c : ZMod n` there are units `a`, `b` with
  `a + b = c`;
* `matrix_unit_sum_field`: for `2 ≤ n` and every `n × n` matrix `A` over a field there are
  matrices `X`, `Y` with `X.det` and `Y.det` units and `A = X + Y`.

These two theorems are the whole exported surface; the seven helpers used to prove them are
`private`, so no auxiliary statement enters the public API.

Mathematical source: classical elementary algebra (unit sums modulo odd moduli via CRT and
halving; rank normal forms and two-term decompositions of diagonal matrices over a field).
The Lean proofs here are **adapted** — not an independent rewrite, and with no source file
copied wholesale — from an upstream Apache-2.0 formalization of the same two statements; the
upstream copyright and license notice, and the exact source files and line ranges, are
recorded in `docs/attribution.d/UnitSumKit.md`.  No external axiom is used.
-/
import Mathlib

namespace GoldbachCircleToolkit.UnitSumKit

open Matrix

/-! ## Sums of two units modulo an odd modulus -/

/-- **Prime-power base case.** Every element of `ZMod (p ^ k)` for an odd prime `p` is a sum of
two units: a unit `c` equals `u + u` for `u = c * 2⁻¹` (halving is available since `2` is a
unit modulo an odd prime power), while a non-unit `c` satisfies `p ∣ c.val`, hence
`p ∤ c.val + 1`, so `c + 1` is a unit and `c = (c + 1) + (-1)`. -/
private lemma unit_sum_prime_pow_odd {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (c : ZMod (p ^ k)) :
    ∃ a b : ZMod (p ^ k), IsUnit a ∧ IsUnit b ∧ a + b = c := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hc : IsUnit c
  · have hcop2 : Nat.Coprime 2 (p ^ k) := by
      refine Nat.Coprime.pow_right k ?_
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
      intro h2p
      rcases (Nat.dvd_prime hp).mp h2p with h21 | rfl
      · norm_num at h21
      · exact absurd hodd (by decide)
    have hu2 : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hcop2
    let u2 := hu2.unit
    refine ⟨c * (u2⁻¹ : (ZMod (p ^ k))ˣ), c * (u2⁻¹ : (ZMod (p ^ k))ˣ),
      hc.mul u2⁻¹.isUnit, hc.mul u2⁻¹.isUnit, ?_⟩
    calc
      c * (u2⁻¹ : (ZMod (p ^ k))ˣ) + c * (u2⁻¹ : (ZMod (p ^ k))ˣ)
          = c * ((2 : ZMod (p ^ k)) * (u2⁻¹ : (ZMod (p ^ k))ˣ)) := by ring
      _ = c * ((u2 : ZMod (p ^ k)) * (u2⁻¹ : (ZMod (p ^ k))ˣ)) := by
          rw [IsUnit.unit_spec hu2]
      _ = c := by simp
  · have hndvd : ¬ p ∣ c.val + 1 := by
      have hncop : ¬ Nat.Coprime c.val (p ^ k) := by
        intro hcop
        apply hc
        simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime c.val (p ^ k)).mpr hcop
      have hncop1 : ¬ Nat.Coprime p c.val := fun h => hncop (h.symm.pow_right k)
      have hdvd : p ∣ c.val := by
        rw [Nat.Prime.coprime_iff_not_dvd hp] at hncop1
        simpa using hncop1
      intro h1
      have h2 := Nat.dvd_sub h1 hdvd
      rw [Nat.add_sub_cancel_left] at h2
      exact hp.ne_one (Nat.dvd_one.mp h2)
    have hcop1 : Nat.Coprime (c.val + 1) (p ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm.pow_right k
    have hu1 : IsUnit (c + 1) := by
      have h := (ZMod.isUnit_iff_coprime (c.val + 1) (p ^ k)).mpr hcop1
      simpa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using h
    refine ⟨c + 1, -1, hu1, isUnit_one.neg, by ring⟩

/-- **Odd moduli.** Every element of `ZMod n` with `n` odd and nonzero is a sum of two units:
the case `n = 1` is trivial, and otherwise `n` splits as `q * m` with `q` a prime power and
`m < n` odd and coprime to `q`, so `ZMod.chineseRemainder` reduces the claim to the prime-power
base case and the induction hypothesis on `m`. -/
private lemma unit_sum_odd_aux :
    ∀ n : ℕ, n ≠ 0 → Odd n → ∀ c : ZMod n,
      ∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hodd c
    rcases eq_or_ne n 1 with rfl | hn1
    · refine ⟨1, 1, isUnit_one, isUnit_one, Subsingleton.elim _ c⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := Odd.of_dvd_nat hodd hpdvd
      let q := ordProj[p] n
      let m := ordCompl[p] n
      have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hq_pos : 0 < q := Nat.ordProj_pos n p
      have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
      have hpdvd_q : p ∣ q := Nat.dvd_ordProj_of_dvd hn0 hp hpdvd
      have h1lt_q : 1 < q := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hq_pos hpdvd_q)
      have hm_lt : m < n := by
        calc
          m = 1 * m := (one_mul m).symm
          _ < q * m := Nat.mul_lt_mul_of_pos_right h1lt_q hm_pos
          _ = n := hqm
      have hm_odd : Odd m := Odd.of_dvd_nat hodd (Nat.ordCompl_dvd n p)
      have hcop_qm : Nat.Coprime q m :=
        (Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)
      have hqm_fn : ∀ n' : ℕ, n' = q * m → ∀ c' : ZMod n',
          ∃ a b : ZMod n', IsUnit a ∧ IsUnit b ∧ a + b = c' := by
        rintro _ rfl c'
        have : NeZero q := ⟨hq_pos.ne'⟩
        have : NeZero m := ⟨hm_pos.ne'⟩
        let e := ZMod.chineseRemainder hcop_qm
        obtain ⟨aq, bq, haq, hbq, habq⟩ := unit_sum_prime_pow_odd hp hp_odd (e c').1
        obtain ⟨am, bm, ham, hbm, habm⟩ := ih m hm_lt hm_pos.ne' hm_odd (e c').2
        refine ⟨e.symm (aq, am), e.symm (bq, bm), ?_, ?_, ?_⟩
        · exact (Prod.isUnit_iff.mpr ⟨haq, ham⟩).map e.symm.toMonoidHom
        · exact (Prod.isUnit_iff.mpr ⟨hbq, hbm⟩).map e.symm.toMonoidHom
        · rw [← map_add]
          have hpair : (aq, am) + (bq, bm) = e c' := by
            ext <;> simp [habq, habm]
          rw [hpair, e.symm_apply_apply]
      exact hqm_fn n hqm.symm c

/-- **Main modulus result.** For odd `n`, every `c : ZMod n` is the sum of two units. -/
theorem zmod_unit_sum_odd (n : ℕ) [NeZero n] (hodd : Odd n) (c : ZMod n) :
    ∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c := by
  classical
  exact unit_sum_odd_aux n (NeZero.ne n) hodd c

/-! ## Sums of two matrices with unit determinant over a field -/

/-- Embedding a matrix in the top-left block of one more row and column, with `1` in the new
top-left corner and zeros elsewhere on the new row and column, does not change the
determinant. -/
private lemma det_liftBlock {F : Type} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    (Matrix.of fun i j : Fin (n + 1) =>
      Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : F) (fun j' => M i' j') j) i).det = M.det := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (1 + n) := finSumFinEquiv
  let e' : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := e.trans (finCongr (Nat.add_comm 1 n))
  have h0 : e'.symm 0 = Sum.inl 0 :=
    e'.symm_apply_eq.mpr (by ext; simp [e', e])
  have hs : ∀ k : Fin n, e'.symm k.succ = Sum.inr k := fun k =>
    e'.symm_apply_eq.mpr (by ext; simp [e', e])
  have hEq :
      (Matrix.of fun i j : Fin (n + 1) =>
        Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
          (fun i' => Fin.cases (0 : F) (fun j' => M i' j') j) i) =
      Matrix.reindex e' e' (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 M) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp [h0]
      · intro j'
        simp [h0, hs]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · simp [h0, hs]
      · intro j'
        simp [hs]
  rw [hEq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- **Rank normal form.** Every square matrix over a field is `P * diagonal d * Q` with
`d i ∈ {0, 1}` and `P`, `Q` of unit determinant.  The proof is an induction on `n`: a nonzero
entry is moved to the top-left corner by permutation matrices, one shear `L` clears the first
column and one shear `U` clears the first column of `B = L * Clift`, leaving a Schur complement
`C` that the induction hypothesis normalises; the block lift keeps the new corner entry `1`. -/
private lemma exists_rank_normal_form {F : Type} [Field F] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
      ∃ (P Q : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
        IsUnit P.det ∧ IsUnit Q.det ∧ (∀ i, d i = 0 ∨ d i = 1) ∧
        A = P * Matrix.diagonal d * Q := by
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨1, 1, fun _ => 0, by simp, by simp, fun i => Fin.elim0 i, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro A
    by_cases hA : A = 0
    · refine ⟨1, 1, fun _ => 0, by simp, by simp, fun _ => Or.inl rfl, ?_⟩
      subst hA
      simp
    · have hex : ∃ i₀ j₀ : Fin (n + 1), A i₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hA
        ext i j
        exact h i j
      rcases hex with ⟨i₀, j₀, hij⟩
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
      let Pswap : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) σ id
      let Qswap : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) id τ
      have hPswap_det : IsUnit Pswap.det := by
        have hdet : Pswap.det = (Equiv.Perm.sign σ : F) := by
          simpa [Pswap] using Matrix.det_permute σ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        rw [hdet]
        exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom F)
      have hQswap_det : IsUnit Qswap.det := by
        have hdet : Qswap.det = (Equiv.Perm.sign τ : F) := by
          have hT : Qswap = (Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) τ id)ᵀ := by
            ext i j
            simp [Qswap, Matrix.one_apply, eq_comm]
          rw [hT, Matrix.det_transpose]
          simpa using Matrix.det_permute τ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        rw [hdet]
        exact (Equiv.Perm.sign τ).isUnit.map (Int.castRingHom F)
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) F := A.submatrix σ τ
      have hAB : A = Pswap * B * Qswap := by
        ext i j
        simp only [Matrix.mul_apply, Pswap, Qswap, B, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply]
        have h1 : ∀ k, (∑ x : Fin (n + 1), (if σ i = x then (1 : F) else 0) * A (σ x) (τ k)) =
            A i (τ k) := by
          intro k
          rw [Finset.sum_eq_single (σ i)]
          · simp [σ]
          · intro b _ hb
            simp [hb.symm]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        simp_rw [h1]
        rw [Finset.sum_eq_single (τ j)]
        · simp [τ]
        · intro b _ hb
          simp [hb]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      set a : F := B 0 0
      have ha : a ≠ 0 := by
        simpa [a, B, σ, τ] using hij
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else B i 0 * a⁻¹)
          else (if i = j then 1 else 0)
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then a else B 0 j)
          else (if i = j then 1 else 0)
      have hL_tri : L.IsLowerTriangular := by
        intro i j hij'
        have hj0 : j ≠ 0 := by
          intro h
          subst h
          exact Fin.not_lt_zero i hij'
        have hij_ne : i ≠ j := ne_of_lt hij'
        simp [L, hj0, hij_ne]
      have hL_det : IsUnit L.det := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]
        have hprod : (∏ i : Fin (n + 1), L i i) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          by_cases hi : i = 0 <;> simp [L, hi]
        rw [hprod]
        exact isUnit_one
      have hU_tri : U.IsUpperTriangular := by
        intro i j hij'
        have hi0 : i ≠ 0 := by
          intro h
          subst h
          exact Fin.not_lt_zero j hij'
        have hij_ne : i ≠ j := ne_of_gt hij'
        simp [U, hi0, hij_ne]
      have hU_det : IsUnit U.det := by
        rw [Matrix.det_of_isUpperTriangular hU_tri]
        rw [Fin.prod_univ_succ]
        have h0 : U 0 0 = a := by simp [U]
        have hrest : (∏ i : Fin n, U i.succ i.succ) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          simp [U, Fin.succ_ne_zero]
        rw [h0, hrest, mul_one]
        exact ha.isUnit
      let C : Matrix (Fin n) (Fin n) F :=
        Matrix.of fun i j => B i.succ j.succ - B i.succ 0 * a⁻¹ * B 0 j.succ
      rcases ih C with ⟨P', Q', d', hP', hQ', hd', hC⟩
      let Plift : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : F) (fun j' => P' i' j') j) i
      let Qlift : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : F) (fun j' => Q' i' j') j) i
      let Clift : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : F) (fun j' => C i' j') j) i
      let d : Fin (n + 1) → F := Fin.cases 1 d'
      have hPlift_det : IsUnit Plift.det := by
        simpa [Plift, det_liftBlock] using hP'
      have hQlift_det : IsUnit Qlift.det := by
        simpa [Qlift, det_liftBlock] using hQ'
      have hClift_eq : Clift = Plift * Matrix.diagonal d * Qlift := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · rw [Fin.sum_univ_succ]
            simp [Clift, Plift, Qlift, d]
          · intro j'
            rw [Fin.sum_univ_succ]
            simp [Clift, Plift, Qlift, d]
        · intro i'
          refine Fin.cases ?_ ?_ j
          · rw [Fin.sum_univ_succ]
            simp [Clift, Plift, Qlift, d]
          · intro j'
            rw [Fin.sum_univ_succ]
            have hCij := congr_fun (congr_fun hC i') j'
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero] at hCij
            simpa [Clift, Plift, Qlift, d] using hCij
      have hB_eq : B = L * Clift * U := by
        ext i j
        have hLM : ∀ k, (L * Clift) i k =
            Fin.cases (if i = 0 then (1 : F) else B i 0 * a⁻¹)
              (fun k' => Fin.cases (0 : F) (fun i' => C i' k') i) k := by
          intro k
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ k
          · simp [L, Clift]
          · intro k'
            simp only [Clift]
            refine Fin.cases ?_ ?_ i
            · simp [L, Fin.succ_ne_zero, eq_comm]
            · intro i'
              simp only [Fin.cases_succ, L, Fin.succ_ne_zero, ↓reduceIte]
              rw [Finset.sum_eq_single i']
              · simp
              · intro b _ hb
                simp [hb.symm]
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp_rw [hLM]
        refine Fin.cases ?_ ?_ j
        · simp only [U, Fin.cases_zero]
          by_cases hi : i = 0
          · subst hi
            simp [a]
          · simp [hi, ha]
        · intro j'
          simp only [U, Fin.cases_zero, Fin.cases_succ]
          refine Fin.cases ?_ ?_ i
          · simp
          · intro i'
            rw [Finset.sum_eq_single j']
            · simp [C, Fin.succ_ne_zero]
            · intro b _ hb
              simp [hb]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
      refine ⟨Pswap * L * Plift, Qlift * U * Qswap, d, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact (hPswap_det.mul hL_det).mul hPlift_det
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact (hQlift_det.mul hU_det).mul hQswap_det
      · intro i
        refine Fin.cases (Or.inr rfl) hd' i
      · rw [hAB, hB_eq, hClift_eq]
        simp only [Matrix.mul_assoc]

/-- **The `2 × 2` basis of the diagonal decomposition.** Each of the four `{0, 1}`-valued
diagonal `2 × 2` matrices is a sum of two matrices of nonzero determinant (checked with
`Matrix.det_fin_two` and `fin_cases`). -/
private lemma diag_decomp_two {F : Type} [Field F] (d : Fin 2 → F)
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) F,
      IsUnit X.det ∧ IsUnit Y.det ∧ Matrix.diagonal d = X + Y := by
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1
  · refine ⟨!![1, 0; 0, 1], !![-1, 0; 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · refine ⟨!![0, 1; 1, 1], !![0, -1; -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · refine ⟨!![1, 1; 1, 0], !![0, -1; -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · refine ⟨!![1, 1; 1, 0], !![0, -1; -1, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1]

/-- **The `3 × 3` basis of the diagonal decomposition.** Each of the eight `{0, 1}`-valued
diagonal `3 × 3` matrices is a sum of two matrices of nonzero determinant (checked with
`Matrix.det_fin_three` and `fin_cases`). -/
private lemma diag_decomp_three {F : Type} [Field F] (d : Fin 3 → F)
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) F,
      IsUnit X.det ∧ IsUnit Y.det ∧ Matrix.diagonal d = X + Y := by
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1 <;> rcases hd 2 with h2 | h2
  · refine ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![-1, 0, 0; 0, -1, 0; 0, 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 1], !![-1, 0, 0; 0, 0, -1; 0, -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 0; 0, 1, 1; 0, 1, 0], !![-1, 0, 0; 0, 0, -1; 0, -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 0; 0, 1, 1; 0, 1, 0], !![-1, 0, 0; 0, 0, -1; 0, -1, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 1, 0; 1, 0, 0; 0, 0, 1], !![0, -1, 0; -1, 0, 0; 0, 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, -1; 0, -1, 0; -1, 0, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 1, 0; 1, 0, 0; 0, 0, 1], !![0, -1, 0; -1, 1, 0; 0, 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 1, 0; 0, 1, 1; 1, 0, 0], !![0, -1, 0; 0, 0, -1; -1, 0, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

/-- **Diagonal decomposition.** For `2 ≤ n`, a diagonal matrix with entries in `{0, 1}` is a
sum of two matrices of unit determinant: the cases `n = 2` and `n = 3` are the explicit bases,
and for `n ≥ 4` the matrix is split into the blocks `Fin 2 ⊕ Fin (n - 2)` and the determinants
multiply by `det_fromBlocks_zero₁₂`. -/
private lemma diag_decomp {F : Type} [Field F] :
    ∀ (n : ℕ), 2 ≤ n → ∀ d : Fin n → F, (∀ i, d i = 0 ∨ d i = 1) →
      ∃ X Y : Matrix (Fin n) (Fin n) F,
        IsUnit X.det ∧ IsUnit Y.det ∧ Matrix.diagonal d = X + Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn d hd
    by_cases h2 : n = 2
    · subst h2
      exact diag_decomp_two d hd
    · by_cases h3 : n = 3
      · subst h3
        exact diag_decomp_three d hd
      · have hm : 2 ≤ n - 2 := by omega
        have hlt : n - 2 < n := by omega
        have hsum : 2 + (n - 2) = n := by omega
        let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
        let d₁ : Fin 2 → F := fun i => d (e (Sum.inl i))
        let d₂ : Fin (n - 2) → F := fun i => d (e (Sum.inr i))
        rcases diag_decomp_two d₁ (fun i => hd _) with ⟨X₁, Y₁, hX₁, hY₁, hXY₁⟩
        rcases ih (n - 2) hlt hm d₂ (fun i => hd _) with ⟨X₂, Y₂, hX₂, hY₂, hXY₂⟩
        let X : Matrix (Fin n) (Fin n) F := Matrix.reindex e e (Matrix.fromBlocks X₁ 0 0 X₂)
        let Y : Matrix (Fin n) (Fin n) F := Matrix.reindex e e (Matrix.fromBlocks Y₁ 0 0 Y₂)
        refine ⟨X, Y, ?_, ?_, ?_⟩
        · simp only [X, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
          exact hX₁.mul hX₂
        · simp only [Y, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
          exact hY₁.mul hY₂
        · ext i j
          have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
          have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
          rw [hi, hj]
          cases hsi : e.symm i with
          | inl i₁ =>
            cases hsj : e.symm j with
            | inl j₁ =>
              have h1 := congr_fun (congr_fun hXY₁ i₁) j₁
              simp only [Matrix.add_apply, Matrix.diagonal_apply] at h1
              simp only [X, Y, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.diagonal_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
                EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
              simpa [d₁] using h1
            | inr j₂ =>
              simp [X, Y, Matrix.reindex_apply]
          | inr i₂ =>
            cases hsj : e.symm j with
            | inl j₁ =>
              simp [X, Y, Matrix.reindex_apply]
            | inr j₂ =>
              have h2' := congr_fun (congr_fun hXY₂ i₂) j₂
              simp only [Matrix.add_apply, Matrix.diagonal_apply] at h2'
              simp only [X, Y, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.diagonal_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂,
                EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
              simpa [d₂] using h2'

/-- **Main matrix result.** For a field `F` and `2 ≤ n`, every `n × n` matrix over `F` is a
sum of two matrices with unit determinant: pull back the rank normal form, decompose the
diagonal factor, and distribute. -/
theorem matrix_unit_sum_field (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ X Y : Matrix (Fin n) (Fin n) F, IsUnit X.det ∧ IsUnit Y.det ∧ A = X + Y := by
  classical
  rcases exists_rank_normal_form n A with ⟨P, Q, d, hP, hQ, hd, hA⟩
  rcases diag_decomp n hn d hd with ⟨X₀, Y₀, hX₀, hY₀, hD⟩
  refine ⟨P * X₀ * Q, P * Y₀ * Q, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hP.mul hX₀).mul hQ
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hP.mul hY₀).mul hQ
  · rw [hA, hD, Matrix.mul_add, Matrix.add_mul]

end GoldbachCircleToolkit.UnitSumKit
