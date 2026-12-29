/-
Ranks and exchange in the partition lattice on a finite ordinal.
The main results are merge_exchange, rk_merge, merge_of_lt and rk_conn.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic

namespace GoldbachCircleToolkit.PartitionMerge

open scoped Classical
noncomputable section
variable {n r : ℕ}
abbrev I (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := I n × I n
abbrev Word (n r : ℕ) := Fin r → Edge n
abbrev Rel (n : ℕ) := Setoid (I n)

abbrev atom (i j : I n) : Rel n := Relation.EqvGen.setoid (fun x y => x = i ∧ y = j)

theorem atom_here (i j : I n) : atom i j i j := Relation.EqvGen.rel _ _ ⟨rfl,rfl⟩

theorem atom_le {i j : I n} {R : Rel n} : atom i j ≤ R ↔ R i j := by
  refine ⟨fun h => h (atom_here i j), fun h => Setoid.eqvGen_le ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact h

theorem atom_symm (i j : I n) : atom i j = atom j i := by
  apply le_antisymm <;> rw [atom_le] <;> exact Setoid.symm' _ (atom_here _ _)

theorem bot_rel {i j : I n} : (⊥ : Rel n) i j ↔ i = j := Iff.rfl
theorem top_rel (i j : I n) : (⊤ : Rel n) i j := trivial

variable {R S : Rel n} {i j x y : I n}

theorem merge_iff : (R ⊔ atom i j) x y ↔
    R x y ∨ R x i ∧ R j y ∨ R x j ∧ R i y := by
  let T : Rel n := {
    r := fun x y => R x y ∨ R x i ∧ R j y ∨ R x j ∧ R i y
    iseqv := {
      refl := fun x => .inl (R.refl' x)
      symm := by
        rintro x y (h | ⟨h,g⟩ | ⟨h,g⟩)
        · exact .inl (R.symm' h)
        · exact .inr (.inr ⟨R.symm' g, R.symm' h⟩)
        · exact .inr (.inl ⟨R.symm' g, R.symm' h⟩)
      trans := by
        rintro x y z (h | ⟨h,g⟩ | ⟨h,g⟩) (k | ⟨k,l⟩ | ⟨k,l⟩)
        · exact .inl (R.trans' h k)
        · exact .inr (.inl ⟨R.trans' h k,l⟩)
        · exact .inr (.inr ⟨R.trans' h k,l⟩)
        · exact .inr (.inl ⟨h,R.trans' g k⟩)
        · exact .inr (.inl ⟨h,l⟩)
        · exact .inl (R.trans' h l)
        · exact .inr (.inr ⟨h,R.trans' g k⟩)
        · exact .inl (R.trans' h l)
        · exact .inr (.inr ⟨h,l⟩) } }
  have hle : R ⊔ atom i j ≤ T :=
    sup_le (fun _ _ h => .inl h) (atom_le.mpr (.inr (.inl ⟨R.refl' _, R.refl' _⟩)))
  refine ⟨fun h => hle h, ?_⟩
  let U := R ⊔ atom i j
  have hr : R ≤ U := le_sup_left
  have ha : U i j := atom_le.mp le_sup_right
  rintro (h | ⟨h,k⟩ | ⟨h,k⟩)
  · exact hr h
  · exact U.trans' (hr h) (U.trans' ha (hr k))
  · exact U.trans' (hr h) (U.trans' (U.symm' ha) (hr k))

/-- Any newly identified pair generates the same merge. -/
theorem merge_exchange (h : (R ⊔ atom i j) x y) (hne : ¬ R x y) :
    R ⊔ atom x y = R ⊔ atom i j := by
  refine le_antisymm (sup_le le_sup_left (atom_le.mpr h)) (sup_le le_sup_left (atom_le.mpr ?_))
  rcases (merge_iff.mp h).resolve_left hne with ⟨a,b⟩ | ⟨a,b⟩
  · exact merge_iff.mpr (.inr (.inl ⟨R.symm' a, R.symm' b⟩))
  · exact merge_iff.mpr (.inr (.inr ⟨b,a⟩))

abbrev conn (f : Word n r) (s : ℕ) : Rel n :=
  Relation.EqvGen.setoid (fun i j => ∃ t : Fin r, t.val < s ∧ f t = (i,j))

theorem conn_le {f : Word n r} {s : ℕ} :
    conn f s ≤ R ↔ ∀ i : Fin r, i.val < s → R (f i).1 (f i).2 := by
  refine ⟨fun h i hi => h (Relation.EqvGen.rel _ _ ⟨i,hi,rfl⟩), fun h => Setoid.eqvGen_le ?_⟩
  rintro x y ⟨i,hi,he⟩
  simpa only [he] using h i hi

theorem conn_mono (f : Word n r) : Monotone (conn f) := by
  intro s t hst
  exact conn_le.mpr fun i hi => conn_le.mp (le_refl _) i (lt_of_lt_of_le hi hst)

theorem conn_zero (f : Word n r) : conn f 0 = ⊥ :=
  bot_unique (conn_le.mpr (fun _ h => False.elim (Nat.not_lt_zero _ h)))

theorem conn_step (f : Word n r) (i : Fin r) :
    conn f (i.val+1) = conn f i.val ⊔ atom (f i).1 (f i).2 := by
  apply le_antisymm
  · apply conn_le.mpr
    intro j hj
    have h : j = i ∨ j.val < i.val := by omega
    rcases h with rfl | h
    · exact atom_le.mp le_sup_right
    · exact (show conn f i.val ≤ conn f i.val ⊔ atom (f i).1 (f i).2 from le_sup_left)
        (conn_le.mp le_rfl j h)
  · exact sup_le (conn_mono f (by omega))
      (atom_le.mpr (conn_le.mp le_rfl i (by omega)))

def cl (R : Rel n) (x : I n) : Finset (I n) := Finset.univ.filter (R x)
theorem mem_cl : y ∈ cl R x ↔ R x y := by simp [cl]
theorem cl_self : x ∈ cl R x := mem_cl.mpr (R.refl' _)

def root (R : Rel n) (i : I n) := (cl R i).min' ⟨i,cl_self⟩

theorem root_rel (R : Rel n) (i : I n) : R i (root R i) := mem_cl.mp (Finset.min'_mem _ _)
theorem root_le (h : R i j) : root R i ≤ j := Finset.min'_le _ _ (mem_cl.mpr h)
theorem root_le_self (R : Rel n) (i : I n) : root R i ≤ i := root_le (R.refl' _)
theorem root_eq (h : R i j) : root R i = root R j :=
  le_antisymm (root_le (R.trans' h (root_rel _ _))) (root_le (R.trans' (R.symm' h) (root_rel _ _)))

/-- Elements other than the least member of their own block. -/
def actives (R : Rel n) : Finset (I n) := Finset.univ.filter (fun i => ∃ j, j < i ∧ R j i)
theorem mem_actives : i ∈ actives R ↔ ∃ j, j < i ∧ R j i := by simp [actives]

theorem inactive : i ∉ actives R ↔ root R i = i := by
  constructor
  · intro hi
    exact le_antisymm (root_le_self _ _) (not_lt.mp fun hl =>
      hi (mem_actives.mpr ⟨_,hl,R.symm' (root_rel R i)⟩))
  · intro h hi
    obtain ⟨j,hj,hji⟩ := mem_actives.mp hi
    exact hj.not_ge (h ▸ root_le (R.symm' hji))

theorem root_inactive (R : Rel n) (i : I n) : root R i ∉ actives R :=
  inactive.mpr (root_eq (R.symm' (root_rel _ _)))

theorem active_mono (h : R ≤ S) : actives R ⊆ actives S := by
  intro i hi
  obtain ⟨j,l,t⟩ := mem_actives.mp hi
  exact mem_actives.mpr ⟨j,l,h t⟩

theorem actives_merge (h : root R i < root R j) :
    actives (R ⊔ atom i j) = insert (root R j) (actives R) := by
  let T := R ⊔ atom i j
  have hr : R ≤ T := le_sup_left
  ext z
  rw [Finset.mem_insert]
  constructor
  · intro hz
    by_cases hh : z ∈ actives R
    · exact .inr hh
    have hroot := inactive.mp hh
    obtain ⟨t,ht,he⟩ := mem_actives.mp hz
    rcases merge_iff.mp he with g | ⟨a,b⟩ | ⟨a,b⟩
    · exact (hh (mem_actives.mpr ⟨t,ht,g⟩)).elim
    · exact .inl (hroot.symm.trans (root_eq (R.symm' b)))
    · have eq : root R i = z := (root_eq b).trans hroot
      exact (ht.not_ge (eq ▸ h.le.trans (root_le (R.symm' a)))).elim
  · rintro (rfl | g)
    · exact mem_actives.mpr ⟨_,h,merge_iff.mpr
        (.inr (.inl ⟨R.symm' (root_rel _ _),root_rel _ _⟩))⟩
    · exact active_mono hr g

/-- Partition rank counts the elements other than the block representatives. -/
def rk (R : Rel n) := (actives R).card

theorem rk_mono (h : R ≤ S) : rk R ≤ rk S := Finset.card_le_card (active_mono h)
theorem rk_bot : rk (⊥ : Rel n) = 0 := by
  simp [rk,actives]

theorem rk_lt_n (hn : 1 ≤ n) (R : Rel n) : rk R < n := by
  let i : I n := ⟨0, by omega⟩
  have hh : actives R ⊂ Finset.univ :=
    ⟨Finset.subset_univ _,fun h => root_inactive R i (h (Finset.mem_univ _))⟩
  simpa [I,rk] using Finset.card_lt_card hh

/-- A merge of distinct blocks increases rank by exactly one. -/
theorem rk_merge (h : ¬ R i j) : rk (R ⊔ atom i j) = rk R + 1 := by
  have hn : root R i ≠ root R j := by
    intro he
    exact h (R.trans' (root_rel _ _) (R.symm' (he.symm ▸ root_rel R j)))
  rcases lt_or_gt_of_ne hn with lt | gt
  · unfold rk
    rw [actives_merge lt, Finset.card_insert_of_notMem (root_inactive _ _)]
  · unfold rk
    rw [atom_symm, actives_merge gt, Finset.card_insert_of_notMem (root_inactive _ _)]

theorem lt_witness (h : R < S) : ∃ i j, S i j ∧ ¬ R i j := by
  by_contra! hno
  exact h.not_ge (fun i j hij => hno i j hij)

theorem rk_strict (h : R < S) : rk R < rk S := by
  obtain ⟨i,j,hij,hn⟩ := lt_witness h
  have g := rk_mono (sup_le h.le (atom_le.mpr hij))
  rw [rk_merge hn] at g
  exact g

theorem eq_of_rk (h : R ≤ S) (k : rk S ≤ rk R) : R = S :=
  h.eq_or_lt.resolve_right (fun hh => k.not_gt (rk_strict hh))

theorem merge_of_lt (h : R < S) (k : rk S = rk R + 1)
    (hs : S i j) (hn : ¬ R i j) : R ⊔ atom i j = S :=
  eq_of_rk (sup_le h.le (atom_le.mpr hs)) (by rw [rk_merge hn,k])

/-- Prefixes are allowed to contain loops and redundant edges. -/
theorem rk_conn (f : Word n r) (s : ℕ) (hs : s ≤ r) : rk (conn f s) ≤ s := by
  induction s with
  | zero => simp [conn_zero,rk_bot]
  | succ s ih =>
    let i : Fin r := ⟨s,hs⟩
    have k := ih (by omega)
    rw [conn_step f i]
    by_cases h : conn f s (f i).1 (f i).2
    · rw [sup_eq_left.mpr (atom_le.mpr h)]
      exact k.trans (by omega)
    · rw [rk_merge h]
      exact Nat.succ_le_succ k

end
end GoldbachCircleToolkit.PartitionMerge
