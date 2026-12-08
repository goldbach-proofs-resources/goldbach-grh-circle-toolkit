import Mathlib

/-!
# Turing machine finite-support simulation kit

`TMFiniteSupportKit` packages a reusable pattern for reasoning about
deterministic Turing machines whose tape is an infinite function `ℤ → Bool`
but whose reachable configurations have finite support.

The main idea: represent a tape by a `Finset ℤ` of the cells that carry `true`,
so that a single transition can be replayed as a purely finite operation on
sets.  Then any concrete run reduces to a recursion over `Finset ℤ`, which is
decidable, while the equivalence with the real `run` function is maintained by
two transport lemmas.

Main declarations:

* `TMFiniteSupport.step` / `TMFiniteSupport.run`: the machine semantics on
  `Config k = Fin k × (ℤ → Bool)`.
* `TMFiniteSupport.tset`: the tape of a finite set of `true` cells.
* `TMFiniteSupport.tstep`: the finite-set update performed by one transition.
* `TMFiniteSupport.stepS` / `TMFiniteSupport.runS`: the same dynamics on
  `Fin k × Finset ℤ`.
* `TMFiniteSupport.tstep_eq`: one transition of a finite-support tape is the
  finite-set update.
* `TMFiniteSupport.step_cfg`: the finite dynamics commutes with the transport
  `cfg`.
* `TMFiniteSupport.run_cfg`: the same for any number of steps.

Attribution: written for this toolkit as a generic extraction of a proof
pattern developed while solving platform tasks; no third-party source is
copied.  Licensed under this repository's LICENSE.
-/

namespace GoldbachCircleToolkit

namespace TMFiniteSupport

/-- A machine move: write this bit, move right (if `true`) or left, go to state. -/
abbrev Move (k : ℕ) : Type := Bool × Bool × Fin k

/-- A machine row: the two options selected by the currently read bit. -/
abbrev Row (k : ℕ) : Type := Option (Move k) × Option (Move k)

/-- A deterministic machine with `k` states and two rows per state. -/
abbrev Machine (k : ℕ) : Type := Fin k → Row k

/-- A configuration: current state and a bi-infinite tape. -/
abbrev Config (k : ℕ) : Type := Fin k × (ℤ → Bool)

/-- One transition of the machine, or `none` when the machine halted. -/
def step {k : ℕ} (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

/-- The configuration reached after `t` transitions, if all of them exist. -/
def run {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k) :=
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

/-- The tape whose `true` cells are exactly the cells of `S`. -/
abbrev tset (S : Finset ℤ) : ℤ → Bool := fun i => decide (i ∈ S)

/-- Update of a finite support: the moved tape with one cell overwritten. -/
def tstep (S : Finset ℤ) (b : Bool) (d : ℤ) : Finset ℤ :=
  let T := S.image (fun x => x - d)
  if b then insert (-d) T else T.erase (-d)

/-- A configuration with finite support `S`. -/
abbrev cfg (k : ℕ) (q : Fin k) (S : Finset ℤ) : Config k := (q, tset S)

/-- The finite-set dynamics of one transition. -/
def stepS (k : ℕ) (M : Machine k) (q : Fin k) (S : Finset ℤ) :
    Option (Fin k × Finset ℤ) :=
  let bit := decide (0 ∈ S)
  let row := if bit then (M q).2 else (M q).1
  row.map fun (b, right, q') => (q', tstep S b (if right then 1 else -1))

/-- The finite-set dynamics of `t` transitions. -/
def runS (k : ℕ) (M : Machine k) : Fin k → Finset ℤ → ℕ → Option (Fin k × Finset ℤ)
  | q, S, 0 => some (q, S)
  | q, S, t + 1 => (runS k M q S t).bind (fun x => stepS k M x.1 x.2)

/-- Membership in the updated set, away from the overwritten cell. -/
theorem tstep_mem_away (S : Finset ℤ) (b : Bool) (d i : ℤ) (hi : i ≠ -d) :
    (i ∈ tstep S b d) ↔ (i + d ∈ S) := by
  unfold tstep
  by_cases hb : b
  · simp only [hb, ite_true]
    constructor
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | himg
      · exact absurd heq hi
      · obtain ⟨x, hx, hxd⟩ := Finset.mem_image.mp himg
        have : x = i + d := by omega
        rwa [this] at hx
    · intro hmem
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i + d, hmem, by ring⟩)
  · simp only [hb]
    constructor
    · intro hmem
      obtain ⟨_, himg⟩ := Finset.mem_erase.mp hmem
      obtain ⟨x, hx, hxd⟩ := Finset.mem_image.mp himg
      have : x = i + d := by omega
      rwa [this] at hx
    · intro hmem
      exact Finset.mem_erase.mpr ⟨hi, Finset.mem_image.mpr ⟨i + d, hmem, by ring⟩⟩

/-- Membership at the overwritten cell. -/
theorem tstep_mem_here (S : Finset ℤ) (b : Bool) (d : ℤ) :
    ((-d) ∈ tstep S b d) ↔ (b = true) := by
  unfold tstep
  by_cases hb : b
  · simp [hb]
  · simp [hb]

/-- One transition of a finite-support tape equals the finite-set update. -/
theorem tstep_eq (S : Finset ℤ) (b : Bool) (d i : ℤ) :
    (if i + d = 0 then b else tset S (i + d)) = tset (tstep S b d) i := by
  by_cases h : i + d = 0
  · have hi : i = -d := by omega
    subst hi
    rw [ite_eq_left (by ring : -d + d = 0)]
    have hmem : (-d) ∈ tstep S b d ↔ b = true := tstep_mem_here S b d
    unfold tset
    by_cases hb : b
    · subst hb
      rw [eq_comm, decide_eq_true_eq]
      exact hmem.mpr rfl
    · have hbf : b = false := by cases b <;> simp_all
      rw [hbf] at hmem ⊢
      have hnm : ¬ ((-d) ∈ tstep S false d) := by
        intro hc
        have h : false = true := hmem.mp hc
        exact Bool.noConfusion h
      rw [eq_comm, decide_eq_false_iff_not.mpr hnm]
  · have hi : i ≠ -d := by omega
    rw [ite_eq_right h]
    show decide (i + d ∈ S) = decide (i ∈ tstep S b d)
    rw [decide_eq_decide]
    exact (tstep_mem_away S b d i hi).symm

/-- The finite dynamics commutes with the transport `cfg`. -/
theorem step_cfg (k : ℕ) (M : Machine k) (q : Fin k) (S : Finset ℤ) :
    step M (cfg k q S) =
      (stepS k M q S).map (fun x => cfg k x.1 x.2) := by
  unfold stepS cfg
  cases h1 : (M q).1 with
  | none =>
    cases h2 : (M q).2 with
    | none =>
      by_cases hbit : decide (0 ∈ S) = true
      · simp only [step, tset, h1, h2, ite_eq_left hbit, Option.map_none]
      · simp only [step, tset, h1, h2, ite_eq_right hbit, Option.map_none]
    | some v2 =>
      rcases v2 with ⟨b2, r2, q2⟩
      by_cases hbit : decide (0 ∈ S) = true
      · simp only [step, tset, h1, h2, ite_eq_left hbit, Option.map_some]
        refine congrArg some ?_
        refine Prod.ext rfl ?_
        funext i
        dsimp only
        exact tstep_eq S b2 (if r2 then 1 else -1) i
      · simp only [step, tset, h1, h2, ite_eq_right hbit, Option.map_none]
  | some v1 =>
    rcases v1 with ⟨b1, r1, q1⟩
    cases h2 : (M q).2 with
    | none =>
      by_cases hbit : decide (0 ∈ S) = true
      · simp only [step, tset, h1, h2, ite_eq_left hbit, Option.map_none]
      · simp only [step, tset, h1, h2, ite_eq_right hbit, Option.map_some]
        refine congrArg some ?_
        refine Prod.ext rfl ?_
        funext i
        dsimp only
        exact tstep_eq S b1 (if r1 then 1 else -1) i
    | some v2 =>
      rcases v2 with ⟨b2, r2, q2⟩
      by_cases hbit : decide (0 ∈ S) = true
      · simp only [step, tset, h1, h2, ite_eq_left hbit, Option.map_some]
        refine congrArg some ?_
        refine Prod.ext rfl ?_
        funext i
        dsimp only
        exact tstep_eq S b2 (if r2 then 1 else -1) i
      · simp only [step, tset, h1, h2, ite_eq_right hbit, Option.map_some]
        refine congrArg some ?_
        refine Prod.ext rfl ?_
        funext i
        dsimp only
        exact tstep_eq S b1 (if r1 then 1 else -1) i

/-- The finite dynamics commutes with the transport `cfg`, for any number of steps. -/
theorem run_cfg (k : ℕ) (M : Machine k) (q : Fin k) (S : Finset ℤ) (t : ℕ) :
    run M (cfg k q S) t = (runS k M q S t).map (fun x => cfg k x.1 x.2) := by
  induction t generalizing q S with
  | zero => rfl
  | succ t ih =>
    rw [show run M (cfg k q S) (t + 1) =
      (run M (cfg k q S) t).bind (step M) from rfl]
    rw [ih]
    cases hx : runS k M q S t with
    | none => simp only [runS, hx, Option.map_none, Option.bind_none]
    | some y =>
      obtain ⟨q', S'⟩ := y
      simp only [runS, hx, Option.map_some, Option.bind_some]
      rw [step_cfg]

end TMFiniteSupport

end GoldbachCircleToolkit
