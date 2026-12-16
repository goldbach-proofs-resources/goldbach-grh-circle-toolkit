import GoldbachCircleToolkit.PeriodicIntervalDiscrepancyKit

/-!
# Exact counts for periodic predicates and for sets of residue classes

Everything here counts the solutions of a periodic predicate, or the members of a set of residue
classes, on an initial interval or on a shifted one.

* For a predicate `p` with period `d`, `Nat.count p` adds over blocks of length `d`
  (`count_mul_of_periodic`, `count_div_add_mod_of_periodic`), does not change when the predicate
  is shifted by one period (`count_shift_period_of_periodic`), and stays within one period's
  mass of its mean (`count_shift_discrepancy_of_periodic`).
* The counting function of `PeriodicIntervalDiscrepancyKit` and `Nat.count` are the same
  function up to a shift (`countOn_eq_count_shift`), so that kit's sharp bound also bounds
  `Nat.count` (`sharp_count_shift_discrepancy_of_periodic`).
* For a set `S` of residue classes modulo `d`, the integers of a shifted interval that fall in
  `S` number `(N / d) * |S|` plus the classes of `S` met by the incomplete block.  This is exact
  at every starting point (`card_Ico_zmod_eq`, `card_Ico_zmod_mem`), and it bounds the
  discrepancy by `|S|` (`abs_card_Ico_zmod_mem_sub`) and, through the sharp bound, by
  `|S| (d - |S|) / d` (`sharp_abs_card_Ico_zmod_mem_sub`).

The first two items and the class counts on initial intervals are adapted from OpenAI,
openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6, modules
`OAI.NumberTheory.EgyptianFractions.PeriodicResidueCount` and
`OAI.NumberTheory.EgyptianFractions.ResidueIntervalCount`, as merged in the file
`lean/Conjectures/Goldbach/CentralPositiveDensity.lean` of CGandGameEngineLearner/goldbach-proofs.
The shifted versions, the sharp bound for a set of classes and the bridging lemmas are new.
See `docs/attribution.d/ResidueClassCountKit.md`.
-/

namespace GoldbachCircleToolkit.ResidueClassCount

open Finset

/-- Two decidability instances for one predicate give the same filtered set. -/
theorem filter_inst {α : Type*} (s : Finset α) (p : α → Prop) {h₁ h₂ : DecidablePred p} :
    @Finset.filter α p h₁ s = @Finset.filter α p h₂ s := by
  have h : h₁ = h₂ := funext fun _ => Subsingleton.elim _ _
  rw [h]

/-- Two decidability instances for one predicate give the same counting function. -/
theorem count_inst {p : ℕ → Prop} {h₁ h₂ : DecidablePred p} (n : ℕ) :
    @Nat.count p h₁ n = @Nat.count p h₂ n := by
  have h : h₁ = h₂ := funext fun _ => Subsingleton.elim _ _
  rw [h]

/-! ### A periodic predicate -/

section Periodic

variable {p : ℕ → Prop} [DecidablePred p] {d : ℕ}

/-- A periodic predicate has one full period of solutions in every block of whole periods. -/
theorem count_mul_of_periodic (hp : Function.Periodic p d) (q : ℕ) :
    Nat.count p (q * d) = q * Nat.count p d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have hshift : (fun k => p (k + d)) = p := funext hp
    simp only [hshift, ih]
    ring

/-- Exact quotient-and-remainder formula for the counting function of a periodic predicate. -/
theorem count_div_add_mod_of_periodic (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = (N / d) * Nat.count p d + Nat.count p (N % d) := by
  conv_lhs => rw [← Nat.mod_add_div N d]
  rw [Nat.count_add']
  have hshift : (fun k => p (k + d * (N / d))) = p := by
    funext k
    simpa [Nat.mul_comm] using hp.nsmul (N / d) k
  simp only [hshift]
  rw [Nat.mul_comm d, count_mul_of_periodic hp]
  omega

/-- Shifting a periodic predicate leaves its mass over one period unchanged. -/
theorem count_shift_period_of_periodic (hp : Function.Periodic p d) (a : ℕ) :
    Nat.count (fun n => p (a + n)) d = Nat.count p d := by
  have h₁ := Nat.count_add p a d
  have h₂ := Nat.count_add' p a d
  have hshift : (fun n => p (n + d)) = p := funext hp
  simp only [hshift] at h₂
  omega

/-- Counting a predicate on a shifted interval is counting its translate on an initial one.
This is the bridge between `PeriodicInterval.countOn`, the counting function of
`PeriodicIntervalDiscrepancyKit`, and `Nat.count`. -/
theorem countOn_eq_count_shift (P : ℕ → Prop) [DecidablePred P] (a X : ℕ) :
    PeriodicInterval.countOn P a X = Nat.count (fun n => P (a + n)) X := by
  rw [PeriodicInterval.countOn, Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hmap := Finset.map_add_left_Ico 0 X a
  rw [Nat.add_zero] at hmap
  rw [← hmap, Finset.filter_map, Finset.card_map]
  rfl

/-- The sharp bound of `PeriodicIntervalDiscrepancyKit`, read for `Nat.count`: this is
`PeriodicInterval.sharp_interval_discrepancy` after `countOn_eq_count_shift`. -/
theorem sharp_count_shift_discrepancy_of_periodic (hd : 0 < d)
    (hp : Function.Periodic p d) (a N : ℕ) :
    |(Nat.count (fun n => p (a + n)) N : ℝ) - (N : ℝ) * (Nat.count p d : ℝ) / d|
      ≤ (Nat.count p d : ℝ) * ((d : ℝ) - (Nat.count p d : ℝ)) / d := by
  have h := PeriodicInterval.sharp_interval_discrepancy p hd hp a N
  rwa [countOn_eq_count_shift] at h

/-- A periodic predicate stays within one period's mass of its mean, at every starting point.
Weaker than `sharp_count_shift_discrepancy_of_periodic`, and kept because a period's mass is the
bound that is quoted most often. -/
theorem count_shift_discrepancy_of_periodic (hd : 0 < d) (hp : Function.Periodic p d)
    (a N : ℕ) :
    |(Nat.count (fun n => p (a + n)) N : ℝ) - (N : ℝ) * (Nat.count p d : ℝ) / d|
      ≤ (Nat.count p d : ℝ) := by
  refine sharp_count_shift_discrepancy_of_periodic hd hp a N |>.trans ?_
  have hr : (0 : ℝ) ≤ (Nat.count p d : ℝ) := by positivity
  have hle : (Nat.count p d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.count_le p
  have hD : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hD]
  nlinarith

end Periodic

/-! ### Sets of residue classes -/

section ZMod

variable {d : ℕ} [NeZero d]

/-- The exact number of naturals below `N` in one residue class.  `SelbergSieve.card_modEq_range`
counts one class below `n + 1` in the form `(n - c) / m + 1`; this is the quotient-remainder
form. -/
theorem card_range_zmod_eq (N : ℕ) (r : ZMod d) :
    ((range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

/-- The same count on any shifted interval: whole periods, plus the class of `r` when the
incomplete block reaches it.  This is the exact form of the upper bound
`CrossModCRTSupportLock.card_Ico_filter_zmod_eq_le`, over the naturals. -/
theorem card_Ico_zmod_eq (a N : ℕ) (r : ZMod d) :
    ((Ico a (a + N)).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if (r - (a : ZMod d)).val < N % d then 1 else 0 := by
  classical
  have hmap : Ico a (a + N) = map (addLeftEmbedding a) (range N) := by
    rw [← Nat.Ico_zero_eq_range, Finset.map_add_left_Ico, Nat.add_zero]
  rw [hmap, Finset.filter_map, Finset.card_map]
  have he : ((range N).filter ((fun n : ℕ => (n : ZMod d) = r) ∘ ⇑(addLeftEmbedding a))).card =
      ((range N).filter (fun n : ℕ => (n : ZMod d) = r - (a : ZMod d))).card := by
    congr 1
    apply Finset.filter_congr
    intro n _
    show ((a + n : ℕ) : ZMod d) = r ↔ _
    push_cast
    rw [eq_sub_iff_add_eq, add_comm]
  rw [he, card_range_zmod_eq]

/-- Exact quotient-and-remainder decomposition for any collection of residue classes, at any
starting point.  This is the exact form of the upper bound
`CrossModCRTSupportLock.card_Ico_filter_zmod_le`, over the naturals. -/
theorem card_Ico_zmod_mem (a N : ℕ) (S : Finset (ZMod d)) :
    ((Ico a (a + N)).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => (r - (a : ZMod d)).val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Ico a (a + N)) S (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_Ico_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

/-- Exact quotient-and-remainder decomposition for any collection of residues, on the initial
interval. -/
theorem card_range_zmod_mem (N : ℕ) (S : Finset (ZMod d)) :
    ((range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  have h := card_Ico_zmod_mem 0 N S
  simp only [Nat.cast_zero, sub_zero, Nat.zero_add, Nat.Ico_zero_eq_range] at h
  exact h

/-- The progression-counting error is at most the number of classes, uniformly in the
starting point and in the length of the interval. -/
theorem abs_card_Ico_zmod_mem_sub (a N : ℕ) (S : Finset (ZMod d)) :
    |(((Ico a (a + N)).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
        (N : ℝ) * (S.card : ℝ) / d| ≤ (S.card : ℝ) := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N (NeZero.pos d)
  have hq : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
    exact_mod_cast (show N = (N / d) * d + N % d by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod N d).symm)
  have hs : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (S.filter (fun r => (r - (a : ZMod d)).val < N % d)).card :=
    Nat.cast_nonneg _
  have hts : ((S.filter (fun r => (r - (a : ZMod d)).val < N % d)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le S (fun r => (r - (a : ZMod d)).val < N % d)
  have hfrac0 : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) / d := by positivity
  have hfrac1 : ((N % d : ℕ) : ℝ) / d ≤ 1 := (div_le_one hd).2 hr.le
  have hmain : (N : ℝ) * (S.card : ℝ) / d =
      (N / d : ℕ) * (S.card : ℝ) + ((N % d : ℕ) : ℝ) / d * (S.card : ℝ) := by
    rw [hq]
    field_simp
  rw [card_Ico_zmod_mem, Nat.cast_add, Nat.cast_mul, hmain, abs_le]
  constructor <;> nlinarith

/-- The progression-counting error on the initial interval. -/
theorem abs_card_range_zmod_mem_sub (N : ℕ) (S : Finset (ZMod d)) :
    |(((range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
        (N : ℝ) * (S.card : ℝ) / d| ≤ (S.card : ℝ) := by
  have h := abs_card_Ico_zmod_mem_sub 0 N S
  rwa [Nat.zero_add, Nat.Ico_zero_eq_range] at h

/-- The periodic mass of a predicate on residue classes is its finite cardinality. -/
theorem count_zmod_predicate (P : ZMod d → Prop) [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod d)) d = (univ.filter P).card := by
  classical
  have h := card_range_zmod_mem d (univ.filter P)
  rw [Nat.div_self (NeZero.pos d), Nat.mod_self, one_mul] at h
  have he : ((range d).filter (fun n : ℕ => (n : ZMod d) ∈ univ.filter P)) =
      (range d).filter (fun n : ℕ => P (n : ZMod d)) := by
    apply Finset.filter_congr
    intro n _
    simp
  rw [he] at h
  have h0 : ((univ.filter P).filter (fun r => r.val < 0)) = ∅ := by simp
  rw [h0] at h
  simp only [card_empty, add_zero] at h
  rw [Nat.count_eq_card_filter_range]
  exact h

/-- The sharp discrepancy bound of `PeriodicIntervalDiscrepancyKit`, read for a set of residue
classes: the error is at most `|S| (d - |S|) / d`. -/
theorem sharp_abs_card_Ico_zmod_mem_sub (a N : ℕ) (S : Finset (ZMod d)) :
    |(((Ico a (a + N)).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card : ℝ) -
        (N : ℝ) * (S.card : ℝ) / d| ≤ (S.card : ℝ) * ((d : ℝ) - (S.card : ℝ)) / d := by
  classical
  have hper : Function.Periodic (fun n : ℕ => (n : ZMod d) ∈ S) d := by
    intro n
    push_cast
    simp
  have hc : (univ.filter (fun r : ZMod d => r ∈ S)) = S := by
    ext r
    simp
  have hcount : (Nat.count (fun n : ℕ => (n : ZMod d) ∈ S) d : ℝ) = (S.card : ℝ) := by
    have h' := count_zmod_predicate (d := d) (fun r : ZMod d => r ∈ S)
    rw [hc] at h'
    exact_mod_cast h'
  have h := PeriodicInterval.sharp_interval_discrepancy (fun n : ℕ => (n : ZMod d) ∈ S)
    (NeZero.pos d) hper a N
  rw [PeriodicInterval.countOn, hcount] at h
  exact h

end ZMod

end GoldbachCircleToolkit.ResidueClassCount
