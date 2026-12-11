/-
Copyright (c) 2026 ftxj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Logic.Relation

/-!
# Reachability through a graph with named ports

An adjoining graph may connect fresh vertices to any of a component's named ports.
Replace each internal path between ports by one edge. Reachability between exposed
vertices is preserved, including paths that enter the component several times.
Two names may denote the same vertex, and both edge relations may be directed.
-/

namespace GoldbachCircleToolkit.PortReachability

open Relation

/-- A directed graph together with the vertices that an adjoining graph can name. -/
structure Component (Port : Type u) where
  Vertex : Type v
  port : Port → Vertex
  edge : Vertex → Vertex → Prop

/-- Interpret a port name as its internal vertex and keep fresh vertices distinct. -/
def expose (G : Component P) (p : P ⊕ E) : G.Vertex ⊕ E :=
  Sum.map G.port id p

/-- Edges of the composite before summarizing the component. -/
inductive Attached (G : Component P) (ext : P ⊕ E → P ⊕ E → Prop) :
    G.Vertex ⊕ E → G.Vertex ⊕ E → Prop where
  | inside {x y} : G.edge x y → Attached G ext (.inl x) (.inl y)
  | outside {a b} : ext a b → Attached G ext (expose G a) (expose G b)

/-- Edges after replacing the component by a relation on port names. -/
inductive Summarized (ports : P → P → Prop) (ext : P ⊕ E → P ⊕ E → Prop) :
    P ⊕ E → P ⊕ E → Prop where
  | inside {p q} : ports p q → Summarized ports ext (.inl p) (.inl q)
  | outside {a b} : ext a b → Summarized ports ext a b

/-- Internal reachability, including a path of length zero between aliased ports. -/
def portReach (G : Component P) (p q : P) : Prop :=
  ReflTransGen G.edge (G.port p) (G.port q)

/-- At an internal vertex, remember the last exposed port and the path since that port. -/
private def Prefix (G : Component P) (ext : P ⊕ E → P ⊕ E → Prop) (a : P ⊕ E) :
    G.Vertex ⊕ E → Prop
  | .inl x => ∃ p, ReflTransGen (Summarized (portReach G) ext) a (.inl p) ∧
      ReflTransGen G.edge (G.port p) x
  | .inr y => ReflTransGen (Summarized (portReach G) ext) a (.inr y)

private theorem beginSegment {G : Component P} {ext : P ⊕ E → P ⊕ E → Prop} {a : P ⊕ E}
    (b : P ⊕ E) (h : ReflTransGen (Summarized (portReach G) ext) a b) :
    Prefix G ext a (expose G b) := by
  cases b with
  | inl p => exact ⟨p, h, .refl⟩
  | inr _ => exact h

private theorem endSegment {G : Component P} {ext : P ⊕ E → P ⊕ E → Prop} {a : P ⊕ E}
    (b : P ⊕ E) (h : Prefix G ext a (expose G b)) :
    ReflTransGen (Summarized (portReach G) ext) a b := by
  cases b with
  | inl p =>
    obtain ⟨_, prior, segment⟩ := h
    exact prior.tail (.inside segment)
  | inr _ => exact h

/-- Contracting all internal path segments preserves and reflects reachability at exposed vertices. -/
theorem attached_iff_summarized (G : Component P) (ext : P ⊕ E → P ⊕ E → Prop) (a b : P ⊕ E) :
    ReflTransGen (Attached G ext) (expose G a) (expose G b) ↔
      ReflTransGen (Summarized (portReach G) ext) a b := by
  constructor
  · intro path
    have partialPath {z} (h : ReflTransGen (Attached G ext) (expose G a) z) : Prefix G ext a z := by
      induction h with
      | refl => exact beginSegment a .refl
      | tail _ edge ih =>
        cases edge with
        | inside step =>
          obtain ⟨p, prior, segment⟩ := ih
          exact ⟨p, prior, segment.tail step⟩
        | outside step => exact beginSegment _ ((endSegment _ ih).tail (.outside step))
    exact endSegment b (partialPath path)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ edge ih =>
      cases edge with
      | inside segment =>
        exact ih.trans (ReflTransGen.lift Sum.inl (fun _ _ step => Attached.inside (ext := ext) step)
          _ _ segment)
      | outside step => exact ih.tail (.outside step)

/-- Components with the same reachability on ports can replace each other in any adjoining graph. -/
theorem replace_component_iff (G H : Component P) (same : ∀ p q, portReach G p q ↔ portReach H p q)
    (ext : P ⊕ E → P ⊕ E → Prop) (a b : P ⊕ E) :
    ReflTransGen (Attached G ext) (expose G a) (expose G b) ↔
      ReflTransGen (Attached H ext) (expose H a) (expose H b) := by
  have eq : portReach G = portReach H := funext (fun p => funext (fun q => propext (same p q)))
  rw [attached_iff_summarized G, attached_iff_summarized H, eq]

end GoldbachCircleToolkit.PortReachability
