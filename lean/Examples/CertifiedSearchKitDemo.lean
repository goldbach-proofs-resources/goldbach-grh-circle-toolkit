import GoldbachCircleToolkit.CertifiedSearchKit

/-!
Adapted from the goldbach-lab graph and tile examples and the independent
eight-queens review by Kimi. Compare a split root, a filtered list, and
a depth-first hint stream with branches that terminate at different depths.
-/
namespace GoldbachCircleToolkit.CertifiedSearch.Demo

abbrev Graph := List (Nat × Nat)
abbrev St := List (Nat × Bool)
def Proper (g : Graph) (f : Nat → Bool) : Prop :=
  ∀ e ∈ g, f e.1 ≠ f e.2

def conflict (g : Graph) (s : St) : Bool :=
  g.any fun e => [false, true].any fun b =>
    s.contains (e.1, b) && s.contains (e.2, b)

def model (g : Graph) : SearchSpec {f // Proper g f} St Nat where
  consistent := fun f s => ∀ p ∈ s, f.val p.1 = p.2
  leaf := conflict g
  children := fun s v => [(v, false) :: s, (v, true) :: s]
  complete := by
    intro f s v hs _
    refine ⟨(v, f.val v) :: s, ?_, ?_⟩
    · cases f.val v <;> simp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · rfl
      · exact hs p h
  leaf_dead := by
    intro f s hs h
    simp only [conflict, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨e, he, b, _, hx, hy⟩ := h
    exact f.property e he ((hs _ hx).trans (hs _ hy).symm)

def cycle5 : Graph := [(0,1),(1,2),(2,3),(3,4),(4,0)]
def next : List Nat → Nat × List Nat
  | [] => (0, [])
  | v :: vs => (v, vs)

-- Each half uses a different order of vertices.
theorem oddCycleDemo : ¬ ∃ f, Proper cycle5 f := by
  apply refute_of_root (model cycle5) []
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, hf⟩, fun _ h => (List.not_mem_nil h).elim⟩
  · apply split_sound _ _ 0 rfl
    intro s hs
    change s ∈ [[(0,false)], [(0,true)]] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact run_sound _ next 4 _ [1,2,3,4] (by decide +kernel)
    · exact run_sound _ next 4 _ [4,3,2,1] (by decide +kernel)

-- An unconsumed suffix is permitted. A reader repeating vertex 0 stalls.
example : run (model cycle5) next 5 [] [0,1,2,3,4,4,3,2,1,99] = some [99] := by decide +kernel
example : run (model cycle5) next 5 [] [] = none := by decide +kernel

-- Checking a bad partial coloring does not rule out a coloring of the graph.
-- This wrong root rejects immediately, even though the edge has a solution.
theorem wrongRootDemo :
    run (model [(0,1)]) next 0 [(0,false),(1,false)] [] = some [] ∧
    ∃ f, Proper [(0,1)] f := by
  refine ⟨by decide +kernel, fun n => n == 0, ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  decide

/-- Tile i covers i and its cyclic successor. -/
def covers (i x : Fin 5) : Bool := x == i || x == i + 1

def hit (p : Fin 5 × Fin 5) (x : Fin 5) : Bool := covers p.1 x || covers p.2 x

/-- A surviving pair is a potential solution. Each hint requests a point
that a genuine solution must cover. No order or uniqueness is required. -/
def tiles : SearchSpec {p // ∀ x, hit p x = true} (List (Fin 5 × Fin 5)) (Fin 5) where
  consistent := fun p pairs => p.val ∈ pairs
  leaf := List.isEmpty
  children := fun pairs x => [pairs.filter fun p => hit p x]
  complete := by
    intro p pairs x hp _
    exact ⟨_, List.mem_singleton_self _, List.mem_filter.mpr ⟨hp, p.property x⟩⟩
  leaf_dead := by
    intro p pairs hp he
    cases pairs <;> simp_all

def pairs5 := (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)

/-- Two length-two tiles cannot cover the five cyclic positions. -/
theorem twoTilesDemo : ¬ ∃ p, ∀ x, hit p x = true := by
  rintro ⟨⟨i,j⟩, h⟩
  apply run_sound tiles (fun x => (x, x + 1)) 5 pairs5 0 (by decide +kernel) ⟨(i,j), h⟩
  change (i,j) ∈ pairs5
  simp [pairs5]

-- Four requests leave at least one candidate, so the checker cannot conclude yet.
example : run tiles (fun x => (x, x + 1)) 4 pairs5 0 = none := by decide +kernel

namespace Queens

abbrev St (n : Nat) := List (Fin n × Fin n)

def Safe {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ i j, i ≠ j →
    f i ≠ f j ∧
    i.val + (f j).val ≠ j.val + (f i).val ∧
    i.val + (f i).val ≠ j.val + (f j).val

def Fixed (f : Fin 8 → Fin 8) : Prop :=
  Safe f ∧ f 0 = 0 ∧ f 1 = 7

def attack {n : Nat} (p q : Fin n × Fin n) : Bool :=
  (p.1 != q.1 &&
    (p.2 == q.2 ||
     p.1.val + q.2.val == q.1.val + p.2.val ||
     p.1.val + p.2.val == q.1.val + q.2.val)) ||
  (p.1 == q.1 && p.2 != q.2)

def conflict {n : Nat} (s : St n) : Bool :=
  s.any fun p => s.any fun q => attack p q

theorem no_attack_of_safe {n : Nat} {f : Fin n → Fin n} (hf : Safe f)
    {s : St n} (hs : ∀ p ∈ s, f p.1 = p.2) :
    conflict s = false := by
  simp only [conflict, List.any_eq_false]
  intro p hp hinner
  obtain ⟨q, hq, hattack⟩ := List.any_eq_true.mp hinner
  have hp' := hs p hp
  have hq' := hs q hq
  by_cases hrow : p.1 = q.1
  · have heq : p.2 = q.2 := hp'.symm.trans ((congrArg f hrow).trans hq')
    simp [attack, hrow, heq] at hattack
  · have safe := hf p.1 q.1 hrow
    have hcol : p.2 ≠ q.2 := fun h => safe.1 (hp'.trans (h.trans hq'.symm))
    have hdiag1 : p.1.val + q.2.val ≠ q.1.val + p.2.val := by
      simpa [hp', hq'] using safe.2.1
    have hdiag2 : p.1.val + p.2.val ≠ q.1.val + q.2.val := by
      simpa [hp', hq'] using safe.2.2
    simp [attack, hrow, hcol, hdiag1, hdiag2] at hattack

theorem fixed_prefix_consistent {f : Fin 8 → Fin 8} (hf : Fixed f) :
    ∀ p ∈ [(0, 0), (1, 7)], f p.1 = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hf.2.1
  · exact hf.2.2

theorem fixed_prefix_no_conflict : conflict ([(0, 0), (1, 7)] : St 8) = false := by
  decide +kernel

def rowAssigned {n : Nat} (s : St n) (r : Fin n) : Bool :=
  s.any fun p => p.1 == r

def queenChildren {n : Nat} (s : St n) (r : Fin n) : List (St n) :=
  if rowAssigned s r then [s] else (List.finRange n).map fun c => (r, c) :: s

/-- Branching enumerates every column of a new row. Repeating a row is a stalled branch. -/
def queenSpec (n : Nat) : SearchSpec {f : Fin n → Fin n // Safe f} (St n) (Fin n) where
  consistent := fun f s => ∀ p ∈ s, f.val p.1 = p.2
  leaf := conflict
  children := queenChildren
  complete := by
    intro f s r hs _
    by_cases hr : ∃ p ∈ s, p.1 = r
    · refine ⟨s, ?_, hs⟩
      simp [queenChildren, rowAssigned, hr]
    · refine ⟨(r, f.val r) :: s, ?_, ?_⟩
      · simp [queenChildren, rowAssigned, hr]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hs p hp
  leaf_dead := by
    intro f s hs hl
    have hn := no_attack_of_safe f.property hs
    exact Bool.noConfusion (hn.symm.trans hl)

def pre07 : St 8 := [(0, 0), (1, 7)]

def rowNext {n : Nat} [NeZero n] : List (Fin n) → Fin n × List (Fin n)
  | [] => (0, [])
  | r :: rs => (r, rs)

-- Emit one row for each live node in preorder, columns visited from 0 to 7.
-- On conflict, return without emitting anything. The first row is 2, then
-- each live child chooses the least unassigned row. 34 hints cover 273 nodes.
def cert8 : List (Fin 8) :=
  [2, 3, 4, 5, 5, 4, 5, 3, 4, 5, 6, 7, 6, 4, 5, 3, 4,
   5, 6, 5, 6, 4, 5, 4, 5, 5, 3, 4, 5, 6, 4, 5, 6, 7]

/-- A locally safe prefix cannot be extended to an eight-queens solution. -/
theorem queensDemo : ¬ ∃ f : Fin 8 → Fin 8, Fixed f := by
  apply refute_of_root (queenSpec 8) pre07
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, hf.1⟩, fixed_prefix_consistent hf⟩
  · exact run_sound _ rowNext 6 _ cert8 (by decide +kernel)

-- A row per depth misses the hints consumed by earlier siblings.
example : run (queenSpec 8) rowNext 6 pre07 [2,3,4,5,6,7] = none := by decide +kernel
example : run (queenSpec 8) rowNext 5 pre07 cert8 = none := by decide +kernel

end Queens
end GoldbachCircleToolkit.CertifiedSearch.Demo
