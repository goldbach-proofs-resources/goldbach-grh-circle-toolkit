import GoldbachCircleToolkit.TapeLocalityKit

/-!
# Displacement on a blank half-line

Consider a deterministic head with jumps of at most one cell, including
stationary steps. Suppose the tape is initially constant strictly to the
left of the head. If an initial segment of an eventually halting computation ends
`D` cells to the left, its length is at least `3 * D - 2 * card Q`.

Record the state on first entering a fresh cell. Keep this record until
the head crosses back to the right of that cell. Two live records cannot
have the same state. Otherwise the segment between them can be replayed
indefinitely on translated copies of the blank half-line. Each step to
the right retires at most one record.

The theorem `frontier_cost` allows a nonconstant margin before the blank
half-line. Neither the final tape nor the time of termination is prescribed.
-/

namespace GoldbachCircleToolkit.TapeLocality.Frontier

variable {Q Γ : Type*} {M : Machine Q Γ} {p q r : Q} {z b : Γ}
  {x y j d : ℤ} {f g : ℤ → Γ} {t : ℕ}

/-- Executing two consecutive segments agrees with a single run. -/
theorem append (h : run M t q x f = some (r,y,g)) (n : ℕ) :
    run M (t+n) q x f = run M n r y g := by
  induction t generalizing q x f with
  | zero =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    simp [h.1,h.2.1,h.2.2]
  | succ t ih =>
    rw [Nat.succ_add,run]
    rw [run] at h
    cases hm : M q (f x) with
    | none => rw [hm] at h; cases h
    | some a =>
      obtain ⟨u,c,v⟩ := a
      rw [hm] at h
      exact ih (q:=u) (x:=x+v) (f:=Function.update f x c) h

theorem stopped_append (h : run M t q x f = none) (n : ℕ) :
    run M (t+n) q x f = none := by
  induction t generalizing q x f with
  | zero => cases h
  | succ t ih =>
    rw [Nat.succ_add,run]
    rw [run] at h
    cases hm : M q (f x) with
    | none => rfl
    | some a =>
      obtain ⟨u,c,v⟩ := a
      rw [hm] at h
      exact ih (q:=u) (x:=x+v) (f:=Function.update f x c) h

/-- Some requested run length exceeds the number of defined transitions. -/
def Stops (M : Machine Q Γ) (q : Q) (x : ℤ) (f : ℤ → Γ) : Prop :=
  ∃ n, run M n q x f = none

/-- The state at cell j started a segment that can be replayed with
arbitrary translation and arbitrary contents strictly to the right of j. -/
def Record (M : Machine Q Γ) (z : Γ) (p : Q) (j : ℤ) (q : Q) (x : ℤ) (f : ℤ → Γ) : Prop :=
  x ≤ j ∧ ∃ t : ℕ, j-x ≤ t ∧ ∀ (a : ℤ) (h : ℤ → Γ), (∀ i ≤ j, h (i+a) = z) →
    ∃ g, run M t p (j+a) h = some (q,x+a,g) ∧ ∀ i ≤ j, g (i+a) = f i

theorem start (hf : ∀ i ≤ x, f i = z) : Record M z q x q x f := by
  refine ⟨le_rfl,0,by omega,fun a h hh => ⟨h,rfl,?_⟩⟩
  exact fun i hi => (hh i hi).trans (hf i hi).symm

theorem extend (h : Record M z p j q x f) (hm : M q (f x) = some (r,b,d))
    (le : x+d ≤ j) (speed : -1 ≤ d) :
    Record M z p j r (x+d) (Function.update f x b) := by
  obtain ⟨hx,t,ht,copyRun⟩ := h
  refine ⟨le,t+1,by omega,?_⟩
  intro a h hh
  obtain ⟨g,hr,agree⟩ := copyRun a h hh
  refine ⟨Function.update g (x+a) b,?_,?_⟩
  · rw [append hr 1,run,agree x hx,hm,show x+d+a=x+a+d by omega]
    rfl
  · intro i hi
    by_cases he : i=x
    · simp [he]
    rw [Function.update_of_ne (show i+a ≠ x+a by omega),Function.update_of_ne he]
    exact agree i hi

/-- A return to the same state further left on a blank half-line
precludes termination if the intervening segment is replayable. -/
theorem drift (h : Record M z q j q x f) (lt : x < j)
    (hf : ∀ i ≤ x, f i = z) : ¬ Stops M q x f := by
  obtain ⟨_,t,ht,copyRun⟩ := h
  rintro ⟨n,hn⟩
  suffices ∀ (m : ℕ) (y : ℤ) (u : ℤ → Γ), (∀ i ≤ y, u i = z) → run M m q y u ≠ none from
    this n x f hf hn
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro y u hu bad
    obtain ⟨g,hr,agree⟩ := copyRun (y-j) u (fun i hi => hu _ (by omega))
    rw [show j+(y-j)=y by omega] at hr
    by_cases hmt : t ≤ m
    · rw [← Nat.add_sub_of_le hmt,append hr] at bad
      refine ih (m-t) (by omega) _ g ?_ bad
      intro i hi
      have a := agree (i-(y-j)) (by omega)
      rw [sub_add_cancel] at a
      exact a.trans (hf _ (by omega))
    · have a := stopped_append bad (t-m)
      rw [Nat.add_sub_of_le (by omega : m ≤ t),hr] at a
      contradiction

/-- Each retained position has a replayable segment, and their initial
states are pairwise distinct. -/
def Live (M : Machine Q Γ) (z : Γ) (q : Q) (x : ℤ) (f : ℤ → Γ) (S : Finset ℤ) : Prop :=
  ∃ σ : ℤ → Q, Set.InjOn σ (S : Set ℤ) ∧ ∀ j ∈ S, Record M z (σ j) j q x f

theorem fresh {S : Finset ℤ} {σ : ℤ → Q} (hs : Set.InjOn σ (S : Set ℤ))
    (h : ∀ j ∈ S, x < j ∧ Record M z (σ j) j q x f)
    (hf : ∀ i ≤ x, f i = z) (halt : Stops M q x f) :
    Live M z q x f (insert x S) := by
  have ne (j) (hj : j ∈ S) : q ≠ σ j := by
    intro he
    obtain ⟨lt,recJ⟩ := h j hj
    rw [← he] at recJ
    exact drift recJ lt hf halt
  let τ := Function.update σ x q
  have old (j) (hj : j ∈ S) : τ j = σ j := Function.update_of_ne (h j hj).1.ne' _ _
  have head : τ x = q := Function.update_self _ _ _
  refine ⟨τ,?_,?_⟩
  · intro i hi j hj eq
    change i ∈ insert x S at hi
    change j ∈ insert x S at hj
    rcases Finset.mem_insert.mp hi with a|b <;> rcases Finset.mem_insert.mp hj with c|d
    · exact a.trans c.symm
    · rw [a,head,old j d] at eq
      exact (ne j d eq).elim
    · rw [c,head,old i b] at eq
      exact (ne i b eq.symm).elim
    · rw [old i b,old j d] at eq
      exact hs b d eq
  · intro j hj
    rcases Finset.mem_insert.mp hj with he|hj
    · rw [he,head]
      exact start hf
    · rw [old _ hj]
      exact (h j hj).2

variable [Fintype Q]

/-- Account for the retained positions at the start of a run.
A left step past the blank margin adds a record and a right step
can remove only the record at the cell the head is leaving. -/
theorem count {S : Finset ℤ} {L : ℤ} (speed : Bounded M 1)
    (h : run M t q x f = some (r,y,g)) (halt : Stops M r y g)
    (le : L ≤ x) (blank : ∀ i < L, f i = z) (live : Live M z q x f S) :
    3*(x-y) + 2*(S.card:ℤ) ≤ t + 2*(x-L) + 2*Fintype.card Q := by
  classical
  induction t generalizing q x f L S with
  | zero =>
    obtain ⟨σ,inj,_⟩ := live
    have card := (S.image σ).card_le_univ
    rw [Finset.card_image_of_injOn inj] at card
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    omega
  | succ t ih =>
    rw [run] at h
    cases hm : M q (f x) with
    | none => rw [hm] at h; cases h
    | some a =>
      obtain ⟨u,c,v⟩ := a
      rw [hm] at h
      change run M t u (x+v) (Function.update f x c) = some (r,y,g) at h
      obtain ⟨σ,inj,old⟩ := live
      have hv := abs_le.mp (speed _ _ _ _ _ hm)
      have keep (i : ℤ) (hi : i < L) : Function.update f x c i = z := by
        rw [Function.update_of_ne (by omega : i ≠ x)]
        exact blank i hi
      by_cases right : 0 < v
      · have remain : Live M z u (x+v) (Function.update f x c) (S.erase x) := by
          refine ⟨σ,inj.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)),?_⟩
          intro j hj
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
          have := (old j mem).1
          exact extend (old j mem) hm (by omega) (by omega)
        have := ih h (by omega) keep remain
        have card : S.card ≤ (S.erase x).card + 1 := by
          rw [Finset.card_erase_eq_ite]
          split <;> omega
        omega
      · have moved (j : ℤ) (hj : j ∈ S) :
            Record M z (σ j) j u (x+v) (Function.update f x c) := by
          have := (old j hj).1
          exact extend (old j hj) hm (by omega) (by omega)
        by_cases stayed : L ≤ x+v
        · have := ih h stayed keep (S:=S) ⟨σ,inj,moved⟩
          omega
        · have stop : Stops M u (x+v) (Function.update f x c) := by
            obtain ⟨n,hn⟩ := halt
            exact ⟨t+n,(append h n).trans hn⟩
          have ahead (j) (hj : j ∈ S) : x+v < j := lt_of_lt_of_le (by omega) (old j hj).1
          have added := fresh inj (fun j hj => ⟨ahead j hj,moved j hj⟩)
            (fun i hi => keep i (by omega)) stop
          have bound := ih h le_rfl (fun i hi => keep i (by omega)) added
          have missing : x+v ∉ S := fun hj => lt_irrefl _ (ahead _ hj)
          rw [Finset.card_insert_of_notMem missing] at bound
          omega

/-- Cost of leftward displacement for a run that still admits a halting
continuation. The tape is constant below L. Cells at and to the right of
L may initially carry arbitrary data. -/
theorem frontier_cost {L : ℤ} (speed : Bounded M 1)
    (h : run M t q x f = some (r,y,g)) (halt : Stops M r y g)
    (le : L ≤ x) (blank : ∀ i < L, f i = z) :
    3*(x-y) ≤ t + 2*(x-L) + 2*Fintype.card Q := by
  have empty : Live M z q x f ∅ := ⟨fun _ => q,by simp,by simp⟩
  simpa using count speed h halt le blank empty

/-- A halting run that starts with a blank left half-line. -/
theorem halt_cost (speed : Bounded M 1)
    (h : run M t q x f = some (r,y,g)) (last : M r (g y) = none)
    (blank : ∀ i < x, f i = z) :
    3*(x-y) ≤ t + 2*Fintype.card Q := by
  have halt : Stops M r y g := ⟨1,by rw [run,last]; rfl⟩
  simpa using frontier_cost speed h halt le_rfl blank

end GoldbachCircleToolkit.TapeLocality.Frontier
