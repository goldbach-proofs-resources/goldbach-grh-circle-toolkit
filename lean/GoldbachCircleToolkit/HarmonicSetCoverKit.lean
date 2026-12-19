import GoldbachCircleToolkit.HarmonicDeletionKit

/-!
# A harmonic certificate for weighted set cover

For a finite cover with nonnegative real prices, choose a subcover and
assign charges to the points. The total charge pays for that subcover
exactly. On each candidate set the charge is at most its price times the
harmonic number of the number of required points in that set.

The same integral cover can therefore be compared with every fractional
cover, retaining separate harmonic factors for the candidate sets.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

namespace GoldbachCircleToolkit.HarmonicSetCover

open GoldbachCircleToolkit.HarmonicDeletion

variable {ι α : Type*} [DecidableEq α] {U W : Finset α} {I : Finset ι} {S : ι → Finset α} {p : ι → ℝ}

/-- Pick a set with minimal price per newly covered point, ignoring empty intersections. -/
theorem cheapest (hne : U.Nonempty) (cover : U ⊆ I.biUnion S) (p : ι → ℝ)
    (hp : ∀ i ∈ I,0 ≤ p i) :
    ∃ j ∈ I,(U ∩ S j).Nonempty ∧ ∃ t : ℝ,0 ≤ t ∧
    t*(U ∩ S j).card=p j ∧ ∀ i ∈ I,t*(U ∩ S i).card ≤ p i := by
  let J := I.filter fun i => (U ∩ S i).Nonempty
  have nonempty : J.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi,on⟩ := mem_biUnion.mp (cover hx)
    exact ⟨i,mem_filter.mpr ⟨hi,x,mem_inter.mpr ⟨hx,on⟩⟩⟩
  obtain ⟨j,hj,low⟩ := J.exists_min_image (fun i => p i/(U ∩ S i).card) nonempty
  obtain ⟨inJ,ne⟩ := mem_filter.mp hj
  have jp : 0 < ((U ∩ S j).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  refine ⟨j,inJ,ne,_,div_nonneg (hp j inJ) jp.le,div_mul_cancel₀ _ jp.ne',?_⟩
  intro i hi
  rcases (U ∩ S i).eq_empty_or_nonempty with e|hit
  · simpa [e] using hp i hi
  exact (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hit) : 0 < ((U ∩ S i).card:ℝ))).mp
    (low _ (mem_filter.mpr ⟨hi,hit⟩))

theorem covered_drop (U W E : Finset α) (t a : ℝ) (ap : 0 ≤ a)
    (low : t*(U ∩ E).card ≤ a) :
    t*((U ∩ E) ∩ W).card ≤
      a*((harmonic (U ∩ E).card:ℝ)-harmonic ((U \ W) ∩ E).card) := by
  let L := U ∩ E
  have u : (U \ W) ∩ E = L \ W := by ext;simp [L];tauto
  rw [u]
  change t*(L ∩ W).card ≤ a*((harmonic L.card:ℝ)-harmonic (L \ W).card)
  rcases L.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  have size : L.card-(L \ W).card=(L ∩ W).card := by
    have h := card_inter_add_card_sdiff L W
    omega
  have bound := fraction_le_harmonic_sub (card_le_card (sdiff_subset (s:=L) (t:=W)))
  rw [size] at bound
  have pos : 0 < (L.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  apply le_trans _ (mul_le_mul_of_nonneg_left bound ap)
  rw [←mul_div_assoc,le_div_iff₀ pos,mul_right_comm]
  exact mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)

def extend (W : Finset α) (t : ℝ) (z : α → ℝ) (x : α) := if x ∈ W then t else z x

theorem extend_sum (U W : Finset α) (t : ℝ) (z : α → ℝ) :
    ∑ x ∈ U,extend W t z x = t*(U ∩ W).card + ∑ x ∈ U \ W,z x := by
  rw [←sum_inter_add_sum_sdiff U W]
  congr 1
  · rw [show t*((U ∩ W).card:ℝ) = ∑ _x ∈ U ∩ W,t by rw [sum_const,nsmul_eq_mul,mul_comm]]
    exact sum_congr rfl fun _ hx => ite_eq_left (mem_inter.mp hx).2
  exact sum_congr rfl fun _ hx => ite_eq_right (mem_sdiff.mp hx).2

theorem extend_bound {t a : ℝ} {z : α → ℝ} {E : Finset α} (ap : 0 ≤ a)
    (low : t*(U ∩ E).card ≤ a)
    (ind : ∑ x ∈ (U \ W) ∩ E,z x ≤ a*harmonic ((U \ W) ∩ E).card) :
    ∑ x ∈ U ∩ E,extend W t z x ≤ a*harmonic (U ∩ E).card := by
  rw [extend_sum,show (U ∩ E) \ W=(U \ W) ∩ E by ext;simp;tauto]
  linarith only [ind,covered_drop U W E t a ap low]

/-- One integral cover and nonnegative point charges that pay for it exactly.
Each candidate pays only the harmonic number of its own intersection with the universe. -/
theorem certificate (cover : U ⊆ I.biUnion S) (p : ι → ℝ)
    (hp : ∀ i ∈ I,0 ≤ p i) :
    ∃ J ⊆ I,U ⊆ J.biUnion S ∧ (∀ i ∈ J,(U ∩ S i).Nonempty) ∧
    ∃ z : α → ℝ,(∀ x,0 ≤ z x) ∧ (∑ i ∈ J,p i)=(∑ x ∈ U,z x) ∧
    ∀ i ∈ I,∑ x ∈ U ∩ S i,z x ≤ p i*harmonic (U ∩ S i).card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with e|ne
    · subst U
      exact ⟨∅,empty_subset _,empty_subset _,by simp,fun _ => 0,
        by simp,by simp,by simp [harmonic]⟩
    obtain ⟨j,hj,⟨x,hx⟩,t,tp,cost,low⟩ := cheapest ne cover p hp
    have less : U \ S j ⊂ U :=
      ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2⟩
    obtain ⟨J,sub,on,hit,z,zp,eq,prices⟩ := ih _ less (less.subset.trans cover)
    have fresh : j ∉ J := by
      intro h
      obtain ⟨a,ha⟩ := hit j h
      exact (mem_sdiff.mp (mem_inter.mp ha).1).2 (mem_inter.mp ha).2
    refine ⟨insert j J,insert_subset hj sub,?_,?_,extend (S j) t z,?_,?_,?_⟩
    · intro a ha
      by_cases hs : a ∈ S j
      · exact mem_biUnion.mpr ⟨j,mem_insert_self ..,hs⟩
      obtain ⟨i,hi,inc⟩ := mem_biUnion.mp (on (mem_sdiff.mpr ⟨ha,hs⟩))
      exact mem_biUnion.mpr ⟨i,mem_insert_of_mem hi,inc⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨x,hx⟩
      exact (hit i h).mono (fun _ hy => mem_inter.mpr
        ⟨less.subset (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩)
    · intro a
      unfold extend
      split
      exacts [tp,zp a]
    · rw [sum_insert fresh,eq,extend_sum,cost]
    exact fun i hi => extend_bound (hp i hi) (low i hi) (prices i hi)

theorem dual {w z : α → ℝ} {c : ι → ℝ} (q : ι → ℝ)
    (qp : ∀ i ∈ I,0 ≤ q i)
    (cov : ∀ x ∈ U,w x ≤ ∑ i ∈ I,if x ∈ S i then q i else 0)
    (zp : ∀ x ∈ U,0 ≤ z x)
    (load : ∀ i ∈ I,∑ x ∈ U ∩ S i,z x ≤ c i) :
    ∑ x ∈ U,w x*z x ≤ ∑ i ∈ I,q i*c i := by
  apply (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (cov x hx) (zp x hx)).trans
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,←mul_sum]
  exact mul_le_mul_of_nonneg_left (load i hi) (qp i hi)

/-- A single subfamily works for every choice of fractional cover weights. -/
theorem common_cover (cover : U ⊆ I.biUnion S) (p : ι → ℝ) (hp : ∀ i ∈ I,0 ≤ p i) :
    ∃ J ⊆ I,U ⊆ J.biUnion S ∧ ∀ q : ι → ℝ,(∀ i ∈ I,0 ≤ q i) →
    (∀ x ∈ U,1 ≤ ∑ i ∈ I,if x ∈ S i then q i else 0) →
    ∑ i ∈ J,p i ≤ ∑ i ∈ I,q i*(p i*harmonic (U ∩ S i).card) := by
  obtain ⟨J,sub,on,_,z,zp,eq,pr⟩ := certificate cover p hp
  refine ⟨J,sub,on,?_⟩
  intro q qp cov
  rw [eq]
  simpa only [one_mul] using dual (w:=fun _ => 1) q qp cov (fun x _ => zp x) pr

theorem fractional_cover (p q : ι → ℝ) (hp : ∀ i ∈ I,0 ≤ p i) (qp : ∀ i ∈ I,0 ≤ q i)
    (cov : ∀ x ∈ U,1 ≤ ∑ i ∈ I,if x ∈ S i then q i else 0) :
    ∃ J ⊆ I,U ⊆ J.biUnion S ∧
    ∑ i ∈ J,p i ≤ ∑ i ∈ I,q i*(p i*harmonic (U ∩ S i).card) := by
  have cover : U ⊆ I.biUnion S := by
    intro x hx
    by_contra miss
    have none (i) (hi : i ∈ I) : x ∉ S i :=
      fun h => miss (mem_biUnion.mpr ⟨i,hi,h⟩)
    have h := cov x hx
    rw [sum_eq_zero (fun i hi => ite_eq_right (none i hi))] at h
    exact one_pos.not_ge h
  obtain ⟨J,sub,on,bill⟩ := common_cover cover p hp
  exact ⟨J,sub,on,bill q qp cov⟩

theorem harmonic_mono {a b : ℕ} (h : a ≤ b) :
    (harmonic a:ℝ) ≤ harmonic b := by
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

theorem bounded_rank (p q : ι → ℝ) (hp : ∀ i ∈ I,0 ≤ p i) (qp : ∀ i ∈ I,0 ≤ q i)
    (cov : ∀ x ∈ U,1 ≤ ∑ i ∈ I,if x ∈ S i then q i else 0)
    {r : ℕ} (rank : ∀ i ∈ I,(U ∩ S i).card ≤ r) :
    ∃ J ⊆ I,U ⊆ J.biUnion S ∧
    ∑ i ∈ J,p i ≤ (harmonic r:ℝ)*∑ i ∈ I,q i*p i := by
  obtain ⟨J,a,b,h⟩ := fractional_cover p q hp qp cov
  refine ⟨J,a,b,h.trans ?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←mul_assoc,mul_comm (harmonic r:ℝ)]
  exact mul_le_mul_of_nonneg_left (harmonic_mono (rank i hi)) (mul_nonneg (qp i hi) (hp i hi))

theorem fractional_card {r k : ℕ} (kp : 0 < k)
    (cov : ∀ x ∈ U,k ≤ (I.filter fun i => x ∈ S i).card)
    (rank : ∀ i ∈ I,(U ∩ S i).card ≤ r) :
    ∃ J ⊆ I,U ⊆ J.biUnion S ∧ (J.card:ℝ)*k ≤ (harmonic r:ℝ)*I.card := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have h (x) (hx : x ∈ U) :
      1 ≤ ∑ i ∈ I,if x ∈ S i then (k:ℝ)⁻¹ else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,←div_eq_mul_inv]
    exact (one_le_div pos).mpr (Nat.cast_le.mpr (cov x hx))
  obtain ⟨J,a,b,step⟩ := bounded_rank (fun _ => 1) (fun _ => (k:ℝ)⁻¹)
    (fun _ _ => zero_le_one) (fun _ _ => by positivity) h rank
  simp only [sum_const,nsmul_eq_mul,mul_one,←div_eq_mul_inv,←mul_div_assoc] at step
  exact ⟨J,a,b,(le_div_iff₀ pos).mp step⟩

end GoldbachCircleToolkit.HarmonicSetCover
