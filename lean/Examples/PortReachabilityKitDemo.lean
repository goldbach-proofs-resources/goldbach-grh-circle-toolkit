/-
Copyright (c) 2026 ftxj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.PortReachabilityKit

namespace GoldbachCircleToolkitExamples.PortReachability

open Relation GoldbachCircleToolkit.PortReachability

/-- The named ports are vertices 0 and 2. Vertex 1 is private to the component. -/
private def chain : Component Bool where
  Vertex := Nat
  port := fun p => if p then 2 else 0
  edge := fun x y => y = x + 1

private def leave (a b : Bool ⊕ Unit) : Prop :=
  a = .inl true ∧ b = .inr ()

/-- Reach a fresh vertex through a private intermediate vertex. -/
theorem throughPrivateVertex :
    ReflTransGen (Attached chain leave) (expose chain (.inl false)) (expose chain (.inr ())) := by
  apply (attached_iff_summarized chain leave _ _).mpr
  have inside : portReach chain false true :=
    (ReflTransGen.single (show chain.edge (0 : Nat) (1 : Nat) from rfl)).tail (show chain.edge (1 : Nat) (2 : Nat) from rfl)
  have shortPath : ReflTransGen (Summarized (portReach chain) leave) (.inl false) (.inl true) :=
    .single (.inside inside)
  exact shortPath.tail (.outside ⟨rfl, rfl⟩)

end GoldbachCircleToolkitExamples.PortReachability
