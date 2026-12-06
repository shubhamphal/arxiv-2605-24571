module
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Resolution of Al Bazzal's Cubic Two-Tone Edge-Coloring Conjecture

Unconditional computer-free proof of Conjecture 2.1 of Hadeel Al Bazzal, "$t$-tone edge coloring of
graphs" (arXiv:2605.24571, 2026), together with the extension to finite loopless subcubic
multigraphs and arbitrary subcubic simple graphs, the proof of Conjecture 2.2 for all claw-free
`K_4`-free subcubic graphs, the sharp claw-free subcubic dichotomy, and the connected cubic
`2`-tone chromatic index spectrum `{6, 7, 8, 9}`.
-/
@[expose] public section

namespace Arxiv260524571

/-- A `t`-tone vertex `k`-coloring of a simple graph `G` assigns to every vertex `v` a `t`-element
subset `f v` of `Fin k` such that any two vertices at graph distance `d` (`1 <= d <= t`) share
strictly fewer than `d` colors. -/
def IsTToneVertexColoring {V : Type*} (G : SimpleGraph V) (t k : ℕ)
    (f : V → Finset (Fin k)) : Prop :=
  (∀ v : V, (f v).card = t) ∧
  ∀ ⦃u v : V⦄, ∀ d : ℕ, 1 ≤ d → d ≤ t → G.edist u v = (d : ℕ∞) → (f u ∩ f v).card < d

/-- The `t`-tone chromatic number `tToneChromaticNumber(G)` of a simple graph `G`, defined as the
least `k` for which `G` admits a `t`-tone vertex `k`-coloring. -/
noncomputable def tToneChromaticNumber {V : Type*} (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : V → Finset (Fin k), IsTToneVertexColoring G t k f}

/-- A `t`-tone edge `k`-coloring of a simple graph `G` in the sense of Al Bazzal (Definition 1.1):
an assignment of a `t`-element subset `f e` of `Fin k` to every edge `e in G.edgeSet` such that any
two edges at line-graph distance `d` (`1 <= d <= t`) share strictly fewer than `d` colors. -/
def IsTToneEdgeColoring {V : Type*} (G : SimpleGraph V) (t k : ℕ)
    (f : Sym2 V → Finset (Fin k)) : Prop :=
  (∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → (f e).card = t) ∧
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, ∀ d : ℕ, 1 ≤ d → d ≤ t →
    G.lineGraph.edist e₁ e₂ = (d : ℕ∞) → (f e₁.1 ∩ f e₂.1).card < d

/-- The `t`-tone chromatic index `tToneChromaticIndex(G)` of a simple graph `G`, defined as the
least `k` for which `G` admits a `t`-tone edge `k`-coloring. -/
noncomputable def tToneChromaticIndex {V : Type*} (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → Finset (Fin k), IsTToneEdgeColoring G t k f}

/-- A `2`-tone edge `k`-coloring of a simple graph `G` assigns to every edge `e` of `G` a
`2`-element subset `f e` of `Fin k` such that distinct edges sharing an endpoint receive disjoint
color sets and distinct edges joined by a common adjacent edge receive distinct color sets. -/
def IsTwoToneEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : Sym2 V → Finset (Fin k)) : Prop :=
  (∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → (f e).card = 2) ∧
  (∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → Disjoint (f e₁) (f e₂)) ∧
  (∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ e : Sym2 V, e ∈ G.edgeSet ∧ (∃ u : V, u ∈ e₁ ∧ u ∈ e) ∧ (∃ w : V, w ∈ e ∧ w ∈ e₂)) →
    f e₁ ≠ f e₂)

/-- The `2`-tone chromatic index `twoToneChromaticIndex(G)` of a simple graph `G`, defined as the
least `k` for which `G` admits a `2`-tone edge `k`-coloring. -/
noncomputable def twoToneChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → Finset (Fin k), IsTwoToneEdgeColoring G k f}

/-- A proper edge `p`-coloring of `G`: distinct edges sharing a vertex receive distinct colors. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (p : ℕ) (c : Sym2 V → Fin p) : Prop :=
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

/-- A strong (distance-`2`) edge `q`-coloring of `G`: distinct edges that either share an endpoint
or are joined by a common adjacent edge receive distinct colors. -/
def IsStrongEdgeColoring {V : Type*} (G : SimpleGraph V) (q : ℕ) (c : Sym2 V → Fin q) : Prop :=
  (∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂) ∧
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ e : Sym2 V, e ∈ G.edgeSet ∧ (∃ u : V, u ∈ e₁ ∧ u ∈ e) ∧ (∃ w : V, w ∈ e ∧ w ∈ e₂)) →
    c e₁ ≠ c e₂

/-- A simple graph `G` is subcubic if every vertex has a finite neighborhood of size at most `3`. -/
def IsSubcubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3

/-- A simple graph `G` is cubic (`3`-regular) if every vertex has exactly `3` neighbors. -/
def IsCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard = 3

/-- A simple graph `G` is claw-free if no vertex has three pairwise nonadjacent neighbors. -/
def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v u₁ u₂ u₃ : V), u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
    G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v u₃ ∧
    ¬ G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃

/-- A simple graph `G` is `K_4`-free if no four vertices are pairwise adjacent. -/
def IsK4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v₀ v₁ v₂ v₃ : V), G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧
    G.Adj v₁ v₂ ∧ G.Adj v₁ v₃ ∧ G.Adj v₂ v₃

/-- A simple graph `G` is `(K_4 - e)`-free (diamond-free) if no two adjacent vertices share two
distinct common neighbors. -/
def IsDiamondFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v₀ v₁ v₂ v₃ : V), v₂ ≠ v₃ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₁ v₂ ∧ G.Adj v₀ v₃ ∧ G.Adj v₁ v₃

/-- A loopless multigraph on vertex type `V` and edge index type `E`, given by its endpoint map `inc
: E -> Sym2 V` with no diagonal (loop) edges. Parallel edges are distinct `e_1 != e_2` with `inc e_1
= inc e_2`. -/
structure LooplessMultigraph (V E : Type*) where
  /-- Unordered pair of endpoints of an edge. -/
  inc : E → Sym2 V
  /-- Every edge joins two distinct vertices. -/
  loopless : ∀ e : E, ¬ (inc e).IsDiag

/-- The degree of vertex `v` in a finite-edge loopless multigraph `M`. -/
def multigraphDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (M : LooplessMultigraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E => v ∈ M.inc e).card

/-- A `2`-tone edge `k`-coloring of a loopless multigraph `M`: each edge `e : E` receives a
`2`-element subset `f e` of `Fin k`, distinct edges sharing a vertex receive disjoint color sets,
and distinct edges linked by an edge `e` (distinct from both or sharing endpoints with both) receive
distinct color sets. -/
def IsMultigraphTwoToneColoring {V E : Type*} (M : LooplessMultigraph V E) (k : ℕ)
    (f : E → Finset (Fin k)) : Prop :=
  (∀ e : E, (f e).card = 2) ∧
  (∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → (∃ v : V, v ∈ M.inc e₁ ∧ v ∈ M.inc e₂) → Disjoint (f e₁) (f e₂)) ∧
  (∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
    (∃ e : E, (∃ u : V, u ∈ M.inc e₁ ∧ u ∈ M.inc e) ∧ (∃ w : V, w ∈ M.inc e ∧ w ∈ M.inc e₂)) →
    f e₁ ≠ f e₂)

/-- The `2`-tone chromatic index `twoToneChromaticIndex(M)` of a loopless multigraph `M`. -/
noncomputable def multigraphTwoToneIndex {V E : Type*} (M : LooplessMultigraph V E) : ℕ :=
  sInf {k : ℕ | ∃ f : E → Finset (Fin k), IsMultigraphTwoToneColoring M k f}

/-- Canonical view of a simple graph `G` as a loopless multigraph indexed by `G.edgeSet`. -/
def toLooplessMultigraph {V : Type*} (G : SimpleGraph V) : LooplessMultigraph V G.edgeSet where
  inc e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet e.2

/-- The diamond graph `K_4 - e` on `Fin 4`, obtained by deleting the edge `{2, 3}` from `K_4`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u.1 = 2 ∧ v.1 = 3) ∧ ¬ (u.1 = 3 ∧ v.1 = 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨a, b⟩ => h.2.2 ⟨b, a⟩, fun ⟨a, b⟩ => h.2.1 ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cubic diamond necklace `D_m` (`m >= 2`) on `4m` vertices `Fin m x Fin 4`: each unit `i`
induces a diamond lacking `{0, 3}`, and consecutive units are linked by `(i, 3) ~ (i + 1, 0)`. -/
def diamondNecklace (m : ℕ) : SimpleGraph (Fin m × Fin 4) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ ¬ (x.2.1 = 0 ∧ y.2.1 = 3) ∧ ¬ (x.2.1 = 3 ∧ y.2.1 = 0)) ∨
    (x.1 ≠ y.1 ∧
      ((x.2.1 = 3 ∧ y.2.1 = 0 ∧ (x.1.1 + 1) % m = y.1.1) ∨
       (y.2.1 = 3 ∧ x.2.1 = 0 ∧ (y.1.1 + 1) % m = x.1.1)))
  symm := ⟨fun _ _ h => h.elim
    (fun ⟨h1, h2, h3, h4⟩ => Or.inl
      ⟨h1.symm, h2.symm, fun ⟨a, b⟩ => h4 ⟨b, a⟩, fun ⟨a, b⟩ => h3 ⟨b, a⟩⟩)
    (fun ⟨hne, hc⟩ => Or.inr ⟨hne.symm, hc.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => h1.2.1 rfl) (fun h2 => h2.1 rfl)⟩

/-- The `m`-prism graph `Y_m = C_m box K_2` (`m >= 3`) on `2m` vertices `Bool x Fin m`: two
concentric `m`-cycles joined by `m` matching rungs `(false, i) ~ (true, i)`. -/
def prismGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ ((x.2.1 + 1) % m = y.2.1 ∨ (y.2.1 + 1) % m = x.2.1)) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2)
  symm := ⟨fun _ _ h => h.elim
    (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => h1.2.1 rfl) (fun h2 => h2.1 rfl)⟩

/-- The `10`-vertex, `15`-edge `(K_4 - e)`-free cubic graph of Al Bazzal (2026), Figure 2 (vertices
`0, ..., 9` corresponding verbatim to labels `1, ..., 10`): triangles `{0, 1, 2}` and `{7, 8, 9}`,
subdividers `3, 4, 5` with edges `3-0, 3-7, 4-1, 4-8, 5-2, 5-9`, and hub `6` joined to `3, 4, 5`. -/
def alBazzalFig2Graph : SimpleGraph (Fin 10) where
  Adj u v :=
    ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) ∨ ((u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)) ∨
    ((u.1 = 2 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 2)) ∨ ((u.1 = 7 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 7)) ∨
    ((u.1 = 8 ∧ v.1 = 9) ∨ (u.1 = 9 ∧ v.1 = 8)) ∨ ((u.1 = 9 ∧ v.1 = 7) ∨ (u.1 = 7 ∧ v.1 = 9)) ∨
    ((u.1 = 6 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 6)) ∨ ((u.1 = 6 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 6)) ∨
    ((u.1 = 6 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 6)) ∨ ((u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 3)) ∨
    ((u.1 = 3 ∧ v.1 = 7) ∨ (u.1 = 7 ∧ v.1 = 3)) ∨ ((u.1 = 4 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 4)) ∨
    ((u.1 = 4 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 4)) ∨ ((u.1 = 5 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 5)) ∨
    ((u.1 = 5 ∧ v.1 = 9) ∨ (u.1 = 9 ∧ v.1 = 5))
  symm := ⟨fun _ _ h =>
    have fl {a b c d : Prop} (hp : (a ∧ b) ∨ (c ∧ d)) : (d ∧ c) ∨ (b ∧ a) :=
      hp.elim (fun q => Or.inr q.symm) (fun q => Or.inl q.symm)
    h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun h =>
    Or.inr (Or.inr (h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun h =>
    Or.inr (Or.inr (h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun h =>
    Or.inr (Or.inr (h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun h =>
    Or.inr (Or.inr (h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun h =>
    Or.inr (Or.inr (h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun h =>
    Or.inr (Or.inr (h.elim (fun p => Or.inl (fl p)) fun h =>
    h.elim (fun p => Or.inr (Or.inl (fl p))) fun p =>
    Or.inr (Or.inr (fl p))))))))))))))⟩
  loopless := ⟨fun u h =>
    have ne {a b : ℕ} (hp : (u.1 = a ∧ u.1 = b) ∨ (u.1 = b ∧ u.1 = a)) (hlt : a < b) : False :=
      hp.elim (fun ⟨h1, h2⟩ => Nat.ne_of_lt hlt (h1.symm.trans h2))
        (fun ⟨h1, h2⟩ => Nat.ne_of_lt hlt (h2.symm.trans h1))
    have ng {a b : ℕ} (hp : (u.1 = a ∧ u.1 = b) ∨ (u.1 = b ∧ u.1 = a)) (hlt : b < a) : False :=
      ne hp.symm hlt
    h.elim (fun p => ne p (Nat.zero_lt_succ 0)) fun h =>
    h.elim (fun p => ne p (Nat.lt_succ_self 1)) fun h =>
    h.elim (fun p => ng p (Nat.zero_lt_succ 1)) fun h =>
    h.elim (fun p => ne p (Nat.lt_succ_self 7)) fun h =>
    h.elim (fun p => ne p (Nat.lt_succ_self 8)) fun h =>
    h.elim (fun p => ng p (Nat.lt_succ_of_lt (Nat.lt_succ_self 7))) fun h =>
    h.elim (fun p => ng p (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3)))) fun h =>
    h.elim (fun p => ng p (Nat.lt_succ_of_lt (Nat.lt_succ_self 4))) fun h =>
    h.elim (fun p => ng p (Nat.lt_succ_self 5)) fun h =>
    h.elim (fun p => ng p (Nat.zero_lt_succ 2)) fun h =>
    h.elim (fun p =>
     ne p (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 3))))) fun h =>
    h.elim (fun p => ng p (Nat.succ_lt_succ (Nat.zero_lt_succ 2))) fun h =>
    h.elim (fun p =>
     ne p (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 4))))) fun h =>
    h.elim (fun p => ng p (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
      (fun p =>
       ne p (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 5)))))⟩

/-- The complete bipartite graph `K_{3, 3}` on `Bool x Fin 3`. -/
def completeBipartite33 : SimpleGraph (Bool × Fin 3) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The `3`-dimensional hypercube graph `Q_3` on `Bool x Bool x Bool` (Hamming distance `1`). -/
def hypercube3Graph : SimpleGraph (Bool × Bool × Bool) where
  Adj x y :=
    (x.1 ≠ y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2) ∨
    (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
    (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)
  symm := ⟨fun _ _ h => h.imp
    (fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩)
    (fun h => h.imp (fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩)
      (fun ⟨a, b, c⟩ => ⟨a.symm, b.symm, c.symm⟩))⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.1 rfl)
    (fun h => h.elim (fun a => a.2.1 rfl) (fun a => a.2.2 rfl))⟩

/-- The Petersen graph on `Bool x Fin 5`: outer `5`-cycle `(false, i) ~ (false, i + 1)`, inner
pentagram `(true, i) ~ (true, i + 2)`, and five matching spokes `(false, i) ~ (true, i)`. -/
def petersenGraph : SimpleGraph (Bool × Fin 5) where
  Adj x y :=
    (x.1 = false ∧ y.1 = false ∧ x.2 ≠ y.2 ∧ ((x.2.1 + 1) % 5 = y.2.1 ∨ (y.2.1 + 1) % 5 = x.2.1)) ∨
    (x.1 = true ∧ y.1 = true ∧ x.2 ≠ y.2 ∧ ((x.2.1 + 2) % 5 = y.2.1 ∨ (y.2.1 + 2) % 5 = x.2.1)) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2)
  symm := ⟨fun _ _ h => h.imp
    (fun ⟨a, b, c, d⟩ => ⟨b, a, c.symm, d.symm⟩)
    (fun h => h.imp (fun ⟨a, b, c, d⟩ => ⟨b, a, c.symm, d.symm⟩) (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩))⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.2.2.1 rfl)
    (fun h => h.elim (fun a => a.2.2.1 rfl) (fun a => a.1 rfl))⟩

private abbrev zFS:=Finset
private abbrev zS2:=Sym2
private abbrev zSG:=SimpleGraph
private abbrev zFT:=Fintype
private abbrev zDQ:=DecidableEq
private abbrev zRL {α}:=@DecidableRel α
private abbrev zNY:=Nonempty
private abbrev zLM:=LooplessMultigraph
private abbrev F9:=zFS (Fin 9)
private abbrev F8:=zFS (Fin 8)
private abbrev zAR2 {V} {G : zSG V} {u v : V} (h : G.Adj u v):=h.reachable
private abbrev zCC3 {α} [zFT α] (s : zFS α) [zFT s]:=Fintype.card_coe s
private noncomputable abbrev zMO2 {α} [zDQ α] {a : α} {z : zS2 α} (h : a ∈ z):=Sym2.Mem.other h
private abbrev zDA {V} {G : zSG V} {s : Set (zS2 V)} {v w : V}:=G.deleteEdges_adj (s:=s) (v :=
 v) (w := w)
private abbrev zEI {α} [zDQ α] {a : α} {s : zFS α} (h : a ∉ s):=Finset.erase_insert h
private abbrev zCN2 {V} (G : zSG V):=G.Connected
private abbrev zID3 {V} (G : zSG V) (s : Set V):=G.induce s
private abbrev zRC2 {V} (G : zSG V):=G.Reachable
private abbrev zNB {V} (G : zSG V) (v : V) [zFT (G.neighborSet v)]:=G.neighborFinset v
private lemma zNF {V} (G : zSG V) (v w : V) [zFT (G.neighborSet v)] : w ∈ zNB G v ↔ G.Adj v w :=
 G.mem_neighborFinset (v := v) (w := w)
private abbrev zDE {V} (G : zSG V) (s : Set (zS2 V)):=G.deleteEdges s
private abbrev zMC {α} {a : α} {s : zFS α}:=Finset.mem_coe (a:=a) (s:=s)
private abbrev zIL2 {α} [zDQ α] {s t : zFS α}:=@Finset.inter_subset_left α _ s t
private abbrev zIR2 {α} [zDQ α] {s t : zFS α}:=@Finset.inter_subset_right α _ s t
private abbrev zUL {α} [zDQ α] {s t : zFS α}:=@Finset.subset_union_left α _ s t
private abbrev zUR {α} [zDQ α] {s t : zFS α}:=@Finset.subset_union_right α _ s t
private abbrev zCSI {α} [zDQ α]:=@Finset.card_sdiff_add_card_inter α _
private abbrev zNA {V} {G : zSG V} {u v : V} (h : G.Adj u v):=G.ne_of_adj h
private abbrev zMP2 {α} {n : ℕ} {t s : zFS α}:=Finset.mem_powersetCard (n:=n) (t:=t) (s:=s)
private abbrev zCM {α} [zDQ α]:=@Finset.pair_comm α _
private abbrev zCS2 {α}:=@Finset.coe_singleton α
private abbrev zCI2 {α} [zDQ α]:=@Finset.coe_insert α _
private abbrev zNE2 {α} [zDQ α]:=@Finset.notMem_erase α _
private lemma zMG {α β} [zDQ β] {f : α → β} {s : zFS α} {b : β} : b∈s.image f↔∃ a∈s,f a = b:=
 Finset.mem_image
private lemma zMB {α β} [zDQ β] {s : zFS α} {t : α → zFS β} {b : β} : b∈s.biUnion t↔∃ a∈s,b∈t a:=
 Finset.mem_biUnion
private lemma zMN {α} [zDQ α] {a : α} {s t : zFS α} : a∈s∩t↔a∈s ∧ a∈t:=Finset.mem_inter
private lemma zDL {α} {s t : zFS α} : Disjoint s t↔∀⦃a⦄,a∈s→a∉t:=Finset.disjoint_left
private lemma zMU2 {α} [zDQ α] {a : α} {s t : zFS α} : a∈s∪t↔a∈s ∨ a∈t:=Finset.mem_union
private abbrev z2T {V}:=@IsTwoToneEdgeColoring V
private abbrev zM2 {V E}:=@IsMultigraphTwoToneColoring V E
private abbrev zDG {V E}:=@multigraphDegree V E
private noncomputable abbrev zTI {V}:=@twoToneChromaticIndex V
private abbrev zSB {V}:=@IsSubcubic V
private abbrev zCU3 {V}:=@IsCubic V
private abbrev zCW {V}:=@IsClawFree V
private abbrev zKF {V}:=@IsK4Free V
private abbrev zIN {α β}:=@Function.Injective α β
private abbrev zCA {α β} {a b : α}:=@congrArg α β a b
private abbrev zIL {a b}:=@Or.inl a b
private abbrev zIR {a b}:=@Or.inr a b
private abbrev zFU {α} [zFT α]:=@Finset.univ α _
private abbrev zSX {α} {p : α → Prop} {a b : Subtype p}:=@Subtype.ext α p a b
private abbrev zSV {α} {p : α → Prop}:=@Subtype.val_injective α p
private abbrev zFE {n} {a b : Fin n}:=@Fin.ext n a b
private abbrev zFN {n} {a b : Fin n}:=@Fin.val_ne_of_ne n a b
private abbrev zPE {α β} {a b : α × β}:=@Prod.ext α β a b
private abbrev zI0 {α} [zDQ α]:=@Finset.mem_insert_self α _
private abbrev zI1 {α} [zDQ α] {s : zFS α} {a b : α}:=Finset.mem_insert_of_mem (s:=s) (a :=
 a) (b := b)
private abbrev zS0 {α}:=@Finset.mem_singleton_self α
private abbrev zCI {α} [zDQ α] {a : α} {s : zFS α} (h : a ∉ s):=Finset.card_insert_of_notMem h
private abbrev zCE {α} [zDQ α] {s : zFS α} {a : α}:=Finset.card_erase_of_mem (s:=s) (a:=a)
private abbrev zCG {α β} [zDQ β] (s : zFS α) {f : α → β}:=Finset.card_image_of_injective s (f:=f)
private abbrev zCR {α} [zDQ α] {a b : α} (h : a ≠ b):=Finset.card_pair h
private abbrev zCS1 {α}:=@Finset.card_singleton α
private abbrev zCC {α} {s t : zFS α}:=@Finset.card_le_card α s t
private abbrev zSU {α} [zFT α]:=@Finset.subset_univ α _
private abbrev zNE {α}:=@Finset.notMem_empty α
private abbrev zCU2 {α} [zDQ α] {s t : zFS α}:=Finset.card_union_of_disjoint (s:=s) (t:=t)
private abbrev zCD2 {α} [zDQ α] {s t : zFS α}:=Finset.card_sdiff_of_subset (s:=s) (t:=t)
private abbrev zCP {α} {s : zFS α}:=@Finset.card_pos α s
private abbrev zCU {α} [zFT α]:=@Finset.card_univ α _
private abbrev zDR {α} {s : zFS α} {a : α}:=@Finset.disjoint_singleton_right α s a
private abbrev zEQ {α} {s t : zFS α}:=@Finset.eq_of_subset_of_card_le α s t
private abbrev zND {α} [zDQ α] {s t : zFS α}:=@Finset.not_disjoint_iff_nonempty_inter α _ s t
private lemma zMF {α} {p : α → Prop} [DecidablePred p] {s : zFS α} {a : α} : a∈s.filter p↔a∈s ∧ p
 a:=
 Finset.mem_filter
private lemma zMI {α} [zDQ α] {a b : α} {s : zFS α} : a∈insert b s↔a = b ∨ a∈s:=Finset.mem_insert
private abbrev zMS {α} {a b : α}:=@Finset.mem_singleton α a b
private abbrev zMU {α} [zFT α]:=@Finset.mem_univ α _
private lemma zME {α} [zDQ α] {a b : α} {s : zFS α} : a∈s.erase b↔a ≠ b ∧ a∈s:=Finset.mem_erase
private lemma zMD {α} [zDQ α] {a : α} {s t : zFS α} : a∈s\t↔a∈s ∧ a∉t:=Finset.mem_sdiff
private abbrev zSM {α} {a b c : α}:=@Sym2.mem_iff α a b c
private abbrev zSE {α} {x y z w : α}:=@Sym2.eq_iff α x y z w
private abbrev zSW {α} {a b : α}:=@Sym2.eq_swap α a b
private abbrev zSL {α}:=@Sym2.mem_mk_left α
private abbrev zSR {α}:=@Sym2.mem_mk_right α
private abbrev zMP {α β} {f : α → β} {b : β} {z : zS2 α}:=Sym2.mem_map (f:=f) (b:=b) (z:=z)
private abbrev zMM {α β}:=@Sym2.map_mk α β
private lemma zOS {α} [zDQ α] {a : α} {z : zS2 α} (h : a ∈ z) : s(a, zMO2 h) = z :=
 Sym2.other_spec h
private abbrev zNN {a}:=@Classical.not_not a
private noncomputable abbrev zCH {α} {p : α → Prop}:=@Classical.choose α p
private lemma zCS {α} {p : α → Prop} (h : ∃ x, p x) : p (zCH h):=Classical.choose_spec h
private abbrev zML {a b}:=@Nat.mod_eq_of_lt a b
private abbrev zMT (x) {y}:=@Nat.mod_lt x y
private abbrev zAR {a b}:=@Nat.add_le_add_right a b
private abbrev zFX {n} {a b : Fin n}:=@Fin.ext_iff n a b
private abbrev zFF:=@Fintype.card_fin
private abbrev zPX {α β} {a₁ : α} {b₁ : β} {a₂ : α} {b₂ : β}:=@Prod.mk.injEq α β a₁ b₁ a₂ b₂
private abbrev zSC {α}:=@Set.ncard_coe_finset α
private abbrev zMI2 {α} {x a : α} {s : Set α}:=@Set.mem_insert_iff α x a s
private abbrev zMS2 {α} {x y : α}:=@Set.mem_singleton_iff α x y
private lemma zCD {V} {G : zSG V} {v : V} [zFT (G.neighborSet v)] : (zNB G v).card = G.degree v :=
 G.card_neighborFinset_eq_degree (v := v)
private abbrev zEC {α} {s : zFS α}:=@Finset.card_eq_zero α s
private abbrev zSN2 {α} {s t : Set α}:=@Set.ncard_le_ncard α s t
private abbrev zSG2 {α β} (s : Set α) {f : α → β} (H : zIN f):=Set.ncard_image_of_injective s H
private abbrev zNU:=@not_false_eq_true
private abbrev zNT:=@not_true_eq_false
private abbrev zTA:=@true_and
private abbrev zFA:=@false_and
private abbrev zAT:=@and_true
private abbrev zFO:=@false_or
private abbrev zOF:=@or_false
private abbrev zOE {α} [zDQ α] {a b : α} {s : zFS α}:=Finset.mem_of_mem_erase (a:=a) (b:=b) (s :=
 s)
private abbrev zIG {α β} [zDQ β] (f : α → β) {a : α} {s : zFS α}:=Finset.mem_image_of_mem f (a :=
 a) (s := s)
private abbrev zEN {α} [zDQ α] {s : zFS α} {a : α}:=Finset.erase_eq_of_notMem (s:=s) (a:=a)
private abbrev zEB {α} [zDQ α]:=@Finset.erase_subset α _
private abbrev zEX {α} {s : zFS α} {n : ℕ}:=@Finset.exists_subset_card_eq α s n
private abbrev zCT {α} {s t : zFS α}:=@Finset.card_lt_card α s t
private abbrev zMK {α}:=@Sym2.mk_surjective α
private abbrev zNY2 {α} {a b : α}:=@Ne.symm α a b
private abbrev zSR2:=@Nat.sub_le_sub_right
private abbrev zMA:=@Nat.mod_add_mod
private abbrev zMS3:=@Nat.mod_self
private abbrev zRR {V} {G : zSG V}:=@SimpleGraph.Reachable.refl V G
private abbrev zUE {α} [zFT α] [zDQ α]:=@Finset.erase α _ zFU
private abbrev zF2:=alBazzalFig2Graph
private abbrev zK3:=completeBipartite33
private abbrev zQ3:=hypercube3Graph
private abbrev zPG:=petersenGraph
private abbrev zDN:=diamondNecklace
private abbrev zPR:=prismGraph
private abbrev zDM:=diamondGraph
private abbrev zLA {α} [PartialOrder α] {a b : α}:=@le_antisymm α _ a b
private abbrev zLT {α} [Preorder α] {a b c : α}:=@le_trans α _ a b c
private abbrev zSB2 {α} [zDQ α] {s t : zFS α}:=Finset.sdiff_subset (s:=s) (t:=t)
private abbrev zSI2 {α} [zDQ α] (a : α) (s : zFS α):=Finset.subset_insert a s
private abbrev zAB {a b : Prop}:=@absurd a b
private abbrev zC2 {α} {s : zFS α}:=@Finset.card_eq_two α s
private abbrev zC3 {α} {s : zFS α}:=@Finset.card_eq_three α s
private abbrev zCL {α} [zDQ α]:=@Finset.card_insert_le α _
private abbrev zKL {α} [zDQ α]:=@Finset.card_union_le α _
private abbrev zGL {α β} [zDQ β] {f : α → β} {s : zFS α}:=Finset.card_image_le (f:=f) (s:=s)
private abbrev zBL {α β} [zDQ β] {s : zFS α} {t : α → zFS β}:=@Finset.card_biUnion_le α β _ s t
private abbrev zDU {α} [zDQ α] {s t u : zFS α}:=Finset.disjoint_union_left (s:=s) (t:=t) (u:=u)
private abbrev zDV {α} [zDQ α] {s t u : zFS α}:=Finset.disjoint_union_right (s:=s) (t:=t) (u:=u)
private abbrev zKD {α} {x y : α}:=@Sym2.mk_isDiag_iff α x y
private abbrev zAA {a b c d}:=@Nat.add_le_add a b c d
private abbrev zNL {a b}:=@Nat.not_lt a b
private abbrev zUL2 {α} [zDQ α] {s : zFS α} (t : zFS α) {a : α}:=Finset.mem_union_left t (s :=
 s) (a := a)
private abbrev zUR2 {α} [zDQ α] (s : zFS α) {t : zFS α} {a : α}:=Finset.mem_union_right s (t :=
 t) (a := a)
private abbrev zCB {α β} [zDQ β] {s : zFS α} {t : α → zFS β}:=Finset.card_biUnion (s:=s) (t:=t)
private abbrev zSD2 {α} [zDQ α] {s t : zFS α}:=@Finset.sdiff_disjoint α _ s t
private abbrev zM1 {α} {s : zFS α}:=@Finset.card_eq_one α s
private abbrev zNL2 {a b}:=@Nat.lt_or_gt_of_ne a b
private abbrev zCM2 {V} (G : zSG V):=G.connectedComponentMk
private abbrev zAY {V} {G : zSG V} {u v : V} (h : G.Adj u v):=h.symm
private abbrev zSM2 {a b : ℕ}:=@smul_eq_mul ℕ _ a b
private abbrev zSC3 {α} {s : zFS α} {b : ℕ}:=@Finset.sum_const α ℕ s _ b
private abbrev zCE2 {α}:=@Finset.card_empty α
private abbrev zIE2 {α} [zDQ α] {s : zFS α} {a : α} (h : a ∈ s):=Finset.insert_erase h
private abbrev zCL1 {α} {s : zFS α}:=@Finset.card_le_one α s
private abbrev zDO {α} [PartialOrder α] [OrderBot α] {s t u : α}:=@Disjoint.mono_left α _ _ s t u
private abbrev zDP {α} [PartialOrder α] [OrderBot α] {s t u : α}:=@Disjoint.mono_right α _ _ s t u
private abbrev zD1 {c : Prop} [h : Decidable c] (hc : c) {α : Sort*} {t : c → α} {e : ¬c → α} :=
 @dif_pos c h hc α t e
private abbrev zD0 {c : Prop} [h : Decidable c] (hnc : ¬c) {α : Sort*} {t : c → α} {e : ¬c → α} :=
 @dif_neg c h hnc α t e

/-- For every `t >= 0` and simple graph `G`, the `t`-tone chromatic index of `G` equals the `t`-tone
chromatic number of its line graph `L(G)`. -/
theorem tToneChromaticIndex_eq_lineGraph {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    tToneChromaticIndex G t = tToneChromaticNumber G.lineGraph t := by
 unfold tToneChromaticIndex tToneChromaticNumber
 congr 1;ext k;constructor
 · rintro⟨f,c,b⟩;exact⟨fun e=>f e.1,fun e=>c e.2,fun p q d j l m=>b d j l m⟩
 · rintro⟨g,c,b⟩
   classical
   refine⟨fun e=>if h:e∈G.edgeSet then g ⟨e,h⟩ else ∅,fun e n=>?_,fun p q d j l m=>?_⟩
   · simp only[zD1 n];exact c ⟨e,n⟩
   · simp only[zD1 p.2,zD1 q.2];exact b d j l m

/-- Equivalence of the combinatorial `IsTwoToneEdgeColoring` predicate and Al Bazzal's line-graph
distance Definition 1.1 (`IsTToneEdgeColoring G 2 k f`), for all simple graphs `G` and all `k :
Nat`. -/
theorem isTwoToneEdgeColoring_iff_lineGraph {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : Sym2 V → Finset (Fin k)) :
    IsTwoToneEdgeColoring G k f ↔ IsTToneEdgeColoring G 2 k f := by
 classical
 have b (l m:G.edgeSet) : G.lineGraph.Adj l m↔l.1≠m.1∧∃ v:V,v∈l.1∧v∈m.1:= by
  exact⟨fun ⟨q,v,h1,h2⟩=>⟨fun z=>q (zSX z),v,h1,h2⟩,fun ⟨q,v,h1,h2⟩=>⟨fun z=>q (zCA Subtype.val
   z),v,h1,h2⟩⟩
 constructor
 next=>
  rintro⟨c,gg,gb⟩;refine⟨c,fun l m d h1 h2 t=>?_⟩;obtain rfl|rfl:=(by omega:d=1∨d=2)
  · have hadj:G.lineGraph.Adj l m:=
     (SimpleGraph.edist_eq_one_iff_adj).1 (by simpa only [Nat.cast_one] using t);obtain⟨q,hv⟩:=(b l
     m).1 hadj;have g2:=gg l.2 m.2 q hv;rw[Finset.disjoint_iff_inter_eq_empty.1 g2,zCE2];omega
  next=>
   have q:l≠m:=(by intro h;subst h;simp only[SimpleGraph.edist_self] at t;norm_cast at t);obtain⟨p,
    hp⟩:=SimpleGraph.exists_walk_of_edist_eq_coe t
   match p with
   | .cons h1' (.cons h2' .nil)=>
     rename_i em
     obtain⟨_,hu⟩:=(b l em).1 h1';obtain⟨_,hw⟩:=(b em m).1 h2';have g4:f l.1≠f m.1:=gb l.2 m.2
      (Subtype.coe_ne_coe.mpr q) ⟨em.1,em.2,hu,hw⟩;have y:(f l.1∩f m.1).card≤2:=(zCC zIL2).trans (c
      l.2).le;by_contra gh;have x:(f l.1∩f m.1).card=(f l.1).card:=(by rw[c l.2];omega);have g1:f
      l.1⊆f m.1:=(by have:=zEQ zIL2 x.ge;rw[←this];exact zIR2)
     exact g4 (zEQ g1 (by rw[c l.2,c m.2]))
 next=>
  rintro⟨c,r⟩;refine⟨c,fun l m j g q hv=>?_,fun l m j g q ⟨e,z,hu,hw⟩=>?_⟩
  · have hadj:G.lineGraph.Adj ⟨l,j⟩ ⟨m,g⟩:=(b _ _).2 ⟨q,hv⟩
    have t:G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩=((1:ℕ):ℕ∞):= by
     simpa only [Nat.cast_one] using SimpleGraph.edist_eq_one_iff_adj.2 hadj
    have w:=r 1 le_rfl (by omega) t;exact Finset.disjoint_iff_inter_eq_empty.2 (zEC.1
     (Nat.lt_one_iff.1 w))
  next=>
   by_cases g3:l=e
   · subst g3;have hadj:G.lineGraph.Adj ⟨l,j⟩ ⟨m,g⟩:=(b _ _).2 ⟨q,hw⟩
     have t:G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩=((1:ℕ):ℕ∞):= by
      simpa only [Nat.cast_one] using SimpleGraph.edist_eq_one_iff_adj.2 hadj
     have w:=r 1 le_rfl (by omega) t;intro u;rw[u,Finset.inter_self,c g] at w;omega
   next=>
    by_cases g6:e=m
    · subst g6;have hadj:G.lineGraph.Adj ⟨l,j⟩ ⟨e,z⟩:=(b _ _).2 ⟨g3,hu⟩
      have t:G.lineGraph.edist ⟨l,j⟩ ⟨e,z⟩=((1:ℕ):ℕ∞):= by
       simpa only [Nat.cast_one] using SimpleGraph.edist_eq_one_iff_adj.2 hadj
      have w:=r 1 le_rfl (by omega) t;intro u;rw[u,Finset.inter_self,c z] at w;omega
    next=>
     have gc:G.lineGraph.Adj ⟨l,j⟩ ⟨e,z⟩:=(b _ _).2 ⟨g3,hu⟩;have gf:G.lineGraph.Adj ⟨e,z⟩ ⟨m,g⟩:=(b
      _ _).2 ⟨g6,hw⟩;let w2:G.lineGraph.Walk ⟨l,j⟩ ⟨m,g⟩:=.cons gc (.cons gf .nil);have
      y:G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩≤2:=w2.edist_le
     have g0:G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩≠0:= by
      rw[ne_eq,SimpleGraph.edist_eq_zero_iff,Subtype.ext_iff];exact q
     have g5:G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩=((1:ℕ):ℕ∞)∨G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩=((2:ℕ):ℕ∞):= by
      cases hd:G.lineGraph.edist ⟨l,j⟩ ⟨m,g⟩ with
      | top=>rw[hd] at y;exact zAB y (by simp)
      | coe n=>
        rw[hd] at y g0;have gi:n≤2:=(by exact_mod_cast y)
        have gk:n≠0:=(by intro h;apply g0;simp[h]);obtain rfl|rfl:=(by omega:n=1∨n=2)<;>[
         exact zIL rfl;exact zIR rfl]
     intro u;obtain hd|hd:=g5
     · have w:=r 1 le_rfl (by omega) hd;rw[u,Finset.inter_self,c g] at w;omega
     · have w:=r 2 (by omega) le_rfl hd;rw[u,Finset.inter_self,c g] at w;omega

/-- The `2`-tone chromatic index `twoToneChromaticIndex G` agrees identically with Al Bazzal's
`tToneChromaticIndex G 2` and with the `2`-tone chromatic number `tToneChromaticNumber L(G) 2`. -/
theorem twoToneChromaticIndex_eq_lineGraph {V : Type*} (G : SimpleGraph V) :
    twoToneChromaticIndex G = tToneChromaticIndex G 2 ∧
    twoToneChromaticIndex G = tToneChromaticNumber G.lineGraph 2 := by
 have b:zTI G=tToneChromaticIndex G 2:=(by
  unfold zTI twoToneChromaticIndex tToneChromaticIndex;simp_rw[isTwoToneEdgeColoring_iff_lineGraph])
 exact⟨b,b.trans (tToneChromaticIndex_eq_lineGraph G 2)⟩

private lemma qa {V : Type*} [zFT V] (G : zSG V) : (0 ≤ Fintype.card V) ∧ ∃ (k : ℕ) (f : zS2 V →
 zFS (Fin k)), z2T G k f := by
 refine⟨Nat.zero_le _,?_⟩
 classical
 let m:=G.edgeFinset.card;let j:G.edgeFinset ≃ Fin m:=G.edgeFinset.equivFin;let b:(e:zS2 V)→
  e∈G.edgeSet→Fin m:=fun e r=>j ⟨e,G.mem_edgeFinset.2 r⟩;refine⟨2*m,fun e=>if h:e∈G.edgeSet then
  {⟨2*(b e h).1,by have:=(b e h).2;omega⟩,⟨2*(b e h).1+1,by have:=(b e h).2;omega⟩} else ∅,fun e
  r=>?_,fun p n g d l _=>?_,fun p n g d l _=>?_⟩
 · simp only[zD1 r];exact zCR (by intro h;have:=zCA Fin.val h;dsimp at this;omega)
 · simp only[zD1 g,zD1 d];have t:(b p g).1≠(b n d).1:=
    (by intro h;apply l;have:=j.injective (zFE h);exact zCA Subtype.val this)
   rw[zDL];intro c u q;simp only[zMI,zMS,zFX] at u q;omega
 next=>
  simp only[zD1 g,zD1 d];have t:(b p g).1≠(b n d).1:=
   (by intro h;apply l;exact zCA Subtype.val (j.injective (zFE h)))
  intro v
  have w:(⟨2*(b p g).1,by omega⟩:Fin (2*m))∈({⟨2*(b n d).1,by omega⟩,⟨2*(b n d).1+1,by omega⟩} :
   zFS (Fin (2*m))):= by
   rw[←v];exact zI0 _ _
  simp only[zMI,zMS,zFX] at w;omega
private lemma qn {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : Sym2 V → Finset (Fin k)} (hf : IsTwoToneEdgeColoring G k f) :
    twoToneChromaticIndex G ≤ k :=
  Nat.sInf_le ⟨f, hf⟩
private lemma qu {V : Type*} {G : zSG V} {b : ℕ} (c : ∃ (k : ℕ) (f : zS2 V → zFS (Fin k)),
 z2T G k f) (h : ∀ (k : ℕ) (f : zS2 V → zFS (Fin k)), z2T G k f → b ≤ k) : b ≤ zTI G := by
 obtain⟨f,d⟩:=Nat.sInf_mem (s:={k:ℕ|∃ f,z2T G k f}) c;exact h _ f d
private lemma qH {V W : Type*} {H : zSG V} {G : zSG W} (φ : SimpleGraph.Copy H G) {k : ℕ} {f : zS2
 W → zFS (Fin k)} (n : z2T G k f) : z2T H k (fun e=> f (e.map φ)) := by
 have b:∀⦃e:zS2 V⦄,e∈H.edgeSet→e.map φ∈G.edgeSet:= by
  intro e d;rcases e with⟨u,v⟩;exact φ.toHom.map_rel d
 have c:∀⦃e1 e2:zS2 V⦄,e1.map φ = e2.map φ→e1=e2:=fun _ _ h=>Sym2.map.injective φ.injective h
 refine⟨fun e d=>n.1 (b d),fun e1 e2 he1 he2 hne ⟨v,l,m⟩=>n.2.1 (b he1) (b he2) (fun h=>hne (c h))
  ⟨φ v,zMP.2 ⟨_,l,rfl⟩,zMP.2 ⟨_,m,rfl⟩⟩,
  fun e1 e2 he1 he2 hne ⟨e,d,⟨u,j,q⟩,⟨w,p,g⟩⟩=>n.2.2 (b he1) (b he2) (fun h=>hne (c h)) ⟨e.map φ,b
   d,⟨φ u,zMP.2 ⟨_,j,rfl⟩,zMP.2 ⟨_,q,rfl⟩⟩,⟨φ w,zMP.2 ⟨_,p,rfl⟩,zMP.2 ⟨_,g,rfl⟩⟩⟩⟩

/-- Subgraph-containment monotonicity of `twoToneChromaticIndex`: if `H` embeds as a (not
necessarily induced) subgraph of a finite simple graph `G` (`H is contained in G`), then
`twoToneChromaticIndex(H) <= twoToneChromaticIndex(G)`. -/
theorem twoToneChromaticIndex_mono {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} (h : SimpleGraph.IsContained H G)
    (hG : ∃ (k : ℕ) (f : Sym2 W → Finset (Fin k)), IsTwoToneEdgeColoring G k f) :
    twoToneChromaticIndex H ≤ twoToneChromaticIndex G := by
 obtain⟨φ⟩:=h;obtain⟨f,b⟩:=Nat.sInf_mem (s:={k:ℕ|∃ f,z2T G k f}) hG;exact qn (qH φ b)

private lemma q07 {V : Type*} {G : zSG V} {k k' : ℕ} (g : k ≤ k') {f : zS2 V →
 zFS (Fin k)} (h : z2T G k f) : z2T G k' (fun e=> (f e).map (Fin.castLEEmb g)) := by
 refine⟨fun e l=> by rw[Finset.card_map];exact h.1 l,
  fun m p d b c q=>(Finset.disjoint_map _).2 (h.2.1 d b c q),fun m p d b c n j=>h.2.2 d b c n
  (Finset.map_injective _ j)⟩

/-- Disjoint-union formula for the `2`-tone chromatic index: for any two finite simple graphs `G`
and `H`, the disjoint union on `V Sum W` has `twoToneChromaticIndex = max (twoToneChromaticIndex(G))
(twoToneChromaticIndex(H))`. -/
theorem twoToneChromaticIndex_disjointUnion {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ∃ (k : ℕ) (f : Sym2 V → Finset (Fin k)), IsTwoToneEdgeColoring G k f)
    (hH : ∃ (k : ℕ) (f : Sym2 W → Finset (Fin k)), IsTwoToneEdgeColoring H k f) :
    twoToneChromaticIndex (SimpleGraph.fromRel fun x y : V ⊕ W =>
      match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr u, Sum.inr v => H.Adj u v
      | _, _ => False) = max (twoToneChromaticIndex G) (twoToneChromaticIndex H) := by
 let U:zSG (V ⊕ W):=SimpleGraph.fromRel fun x y=>match x,y with
  | Sum.inl u,Sum.inl v=>G.Adj u v
  | Sum.inr u,Sum.inr v=>H.Adj u v
  | _,_=>False
 have gi:SimpleGraph.IsContained G U:=⟨⟨⟨Sum.inl,fun h=>⟨Sum.inl_injective.ne h.ne,zIL
  h⟩⟩,Sum.inl_injective⟩⟩;have gk:SimpleGraph.IsContained H U:=⟨⟨⟨Sum.inr,fun h=>
  ⟨Sum.inr_injective.ne h.ne,zIL h⟩⟩,Sum.inr_injective⟩⟩;obtain⟨fG,gm⟩:=Nat.sInf_mem (s:={k:ℕ|∃ f,
  z2T G k f}) hG;obtain⟨fH,gh⟩:=Nat.sInf_mem (s:={k:ℕ|∃ f,z2T H k f}) hH
 suffices hU:∃ g:zS2 (V ⊕ W)→zFS (Fin (max (zTI G) (zTI H))),z2T U _ g by
  obtain⟨g,hg⟩:=hU;exact zLA (qn hg) (max_le (twoToneChromaticIndex_mono gi ⟨_,g,hg⟩)
   (twoToneChromaticIndex_mono gk ⟨_,g,hg⟩))
 let m:=max (zTI G) (zTI H);have l:z2T G m _:=q07 (le_max_left _ _) gm;have n:z2T H m _:=q07
  (le_max_right _ _) gh;let gG:=fun e=>(fG e).map (Fin.castLEEmb (le_max_left _ (zTI H)));let gH:=
  fun e=>(fH e).map (Fin.castLEEmb (le_max_right (zTI G) _))
 let g:zS2 (V ⊕ W)→zFS (Fin m):=Sym2.lift ⟨fun x y=>match x,y with
  | Sum.inl u,Sum.inl v=>gG s(u,v)
  | Sum.inr u,Sum.inr v=>gH s(u,v)
  | _,_=>∅,
  fun x y=> by cases x<;>cases y<;>dsimp only<;>first | rfl | rw[zSW]⟩
 have c:∀{x y:V ⊕ W},U.Adj x y→(∃ u v,x=Sum.inl u∧y=Sum.inl v∧G.Adj u v)∨
  (∃ u v,x=Sum.inr u∧y=Sum.inr v∧H.Adj u v):= by
  intro x y ⟨_,h⟩
  cases x<;>cases y
  · exact zIL ⟨_,_,rfl,rfl,h.elim id fun h'=>h'.symm⟩
  · exact h.elim False.elim False.elim
  · exact h.elim False.elim False.elim
  · exact zIR ⟨_,_,rfl,rfl,h.elim id fun h'=>h'.symm⟩
 refine⟨g,fun e he=>?_,fun e1 e2 he1 he2 hne ⟨z,w,q⟩=>?_,fun e1 e2 he1 he2 hne
  ⟨e,he,⟨z1,g1,r⟩,⟨z2,t,g0⟩⟩=>?_⟩
 · obtain⟨x,y⟩:=e;obtain⟨u,v,rfl,rfl,g4⟩|⟨u,v,rfl,rfl,g4⟩:=c he<;>[exact l.1 g4;exact n.1 g4]
 next=>
  rcases e1 with⟨x1,y1⟩;rcases e2 with⟨x2,y2⟩
  rcases c he1 with⟨u1,v1,rfl,rfl,d⟩|⟨u1,v1,rfl,rfl,d⟩ <;>
   obtain⟨u2,v2,rfl,rfl,j⟩|⟨u2,v2,rfl,rfl,j⟩:=c he2
  next=>
   obtain rfl|rfl:=zSM.1 w
   · refine l.2.1 d j (fun h=>hne (zCA (Sym2.map (@Sum.inl V W)) h)) ⟨u1,zSL _ _,?_⟩
     rcases zSM.1 q with h|h<;>cases h
     · exact zSL _ _
     · exact zSR _ _
   · refine l.2.1 d j (fun h=>hne (zCA (Sym2.map (@Sum.inl V W)) h)) ⟨v1,zSR _ _,?_⟩
     rcases zSM.1 q with h|h<;>cases h
     · exact zSL _ _
     · exact zSR _ _
  · rcases zSM.1 w with rfl|rfl <;>rcases zSM.1 q with h|h<;>cases h
  · rcases zSM.1 w with rfl|rfl <;>rcases zSM.1 q with h|h<;>cases h
  next=>
   obtain rfl|rfl:=zSM.1 w
   · refine n.2.1 d j (fun h=>hne (zCA (Sym2.map (@Sum.inr V W)) h)) ⟨u1,zSL _ _,?_⟩
     rcases zSM.1 q with h|h<;>cases h
     · exact zSL _ _
     · exact zSR _ _
   · refine n.2.1 d j (fun h=>hne (zCA (Sym2.map (@Sum.inr V W)) h)) ⟨v1,zSR _ _,?_⟩
     rcases zSM.1 q with h|h<;>cases h
     · exact zSL _ _
     · exact zSR _ _
 next=>
  rcases e1 with⟨x1,y1⟩;rcases e2 with⟨x2,y2⟩;rcases e with⟨x,y⟩;obtain⟨u,v,rfl,rfl,ha⟩|⟨u,v,rfl,
   rfl,ha⟩:=c he
  next=>
   obtain⟨u1,v1,rfl,rfl,d⟩|⟨u1,v1,rfl,rfl,_⟩:=c he1
   next=>
    obtain⟨u2,v2,rfl,rfl,j⟩|⟨u2,v2,rfl,rfl,_⟩:=c he2
    next=>
     obtain⟨w1,rfl⟩:∃ w1,z1=Sum.inl w1:=(by rcases zSM.1 r with rfl|rfl<;>exact⟨_,rfl⟩);obtain⟨w2,
      rfl⟩:∃ w2,z2=Sum.inl w2:=(by rcases zSM.1 t with rfl|rfl<;>exact⟨_,rfl⟩)
     have mL {p a b:V} (hm:(Sum.inl p:V ⊕ W)∈s(Sum.inl a,Sum.inl b)) : p∈s(a,b):= by
      rcases zSM.1 hm with h|h<;>cases h
      · exact zSL _ _
      · exact zSR _ _
     exact l.2.2 d j (fun h=>hne (zCA (Sym2.map (@Sum.inl V W)) h)) ⟨s(u,v),ha,⟨w1,mL g1,mL
      r⟩,⟨w2,mL t,mL g0⟩⟩
    · rcases zSM.1 t with rfl|rfl <;>rcases zSM.1 g0 with h|h<;>cases h
   · rcases zSM.1 r with rfl|rfl <;>rcases zSM.1 g1 with h|h<;>cases h
  next=>
   obtain⟨u1,v1,rfl,rfl,_⟩|⟨u1,v1,rfl,rfl,d⟩:=c he1
   · rcases zSM.1 r with rfl|rfl <;>rcases zSM.1 g1 with h|h<;>cases h
   next=>
    obtain⟨u2,v2,rfl,rfl,_⟩|⟨u2,v2,rfl,rfl,j⟩:=c he2
    · rcases zSM.1 t with rfl|rfl <;>rcases zSM.1 g0 with h|h<;>cases h
    next=>
     obtain⟨w1,rfl⟩:∃ w1,z1=Sum.inr w1:=(by rcases zSM.1 r with rfl|rfl<;>exact⟨_,rfl⟩);obtain⟨w2,
      rfl⟩:∃ w2,z2=Sum.inr w2:=(by rcases zSM.1 t with rfl|rfl<;>exact⟨_,rfl⟩)
     have mR {p a b:W} (hm:(Sum.inr p:V ⊕ W)∈s(Sum.inr a,Sum.inr b)) : p∈s(a,b):= by
      rcases zSM.1 hm with h|h<;>cases h
      · exact zSL _ _
      · exact zSR _ _
     exact n.2.2 d j (fun h=>hne (zCA (Sym2.map (@Sum.inr V W)) h)) ⟨s(u,v),ha,⟨w1,mR g1,mR
      r⟩,⟨w2,mR t,mR g0⟩⟩

private lemma q6 {V : Type*} [zFT V] (G : zSG V) [zRL G.Adj] {k : ℕ} {f : zS2 V →
 zFS (Fin k)} (j : z2T G k f) (v : V) : 2 * G.degree v ≤ k := by
 classical
 have b:Set.PairwiseDisjoint (zNB G v:Set V) (fun u=>f s(v,u)):= by
  intro q c p d g;have l:G.Adj v q:=(zNF G _ _).1 c;have n:G.Adj v p:=(zNF G _ _).1 d;refine j.2.1
   l n (fun m=>g ?_) ⟨v,zSL _ _,zSL _ _⟩;obtain⟨_,h⟩|⟨_,h⟩:=zSE.1 m<;>[exact h; exact(l.ne
   h.symm).elim]
 calc
  2*G.degree v
   = ∑ u ∈ zNB G v, 2 :=(by rw[zSC3,zSM2,mul_comm,zCD])
  _ = ∑ u ∈ zNB G v, (f s(v, u)).card :=
   Finset.sum_congr rfl fun u r=>(j.1 ((zNF G _ _).1 r)).symm
  _=((zNB G v).biUnion fun u=>f s(v,u)).card :=(zCB b).symm
  _≤(zFU:zFS (Fin k)).card :=Finset.card_le_univ _
  _=k :=zFF k

/-- Local star (maximum-degree) lower bound: for every finite simple graph `G`, `2 * Delta(G) <=
twoToneChromaticIndex(G)`. -/
theorem two_mul_maxDegree_le_twoToneChromaticIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.maxDegree ≤ twoToneChromaticIndex G := by
 refine qu (qa _).2 fun k f d=>?_
 by_cases b:zNY V
 · obtain⟨v,c⟩:=G.exists_maximal_degree_vertex;rw[c];exact q6 G d v
 · have:IsEmpty V:=not_nonempty_iff.1 b;have g:G.maxDegree=0:=(by simp[SimpleGraph.maxDegree]);omega

/-- Global matching-multiplicity lower bound: under any `2`-tone edge `k`-coloring of a finite
simple graph `G`, every color class is a matching in `G`, so `2 * |E(G)| <= k * (|V(G)| / 2)`; in
particular, if every matching in `G` has size at most `mu`, then `2 * |E(G)| <= k * mu`. -/
theorem matching_multiplicity_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k μ : ℕ}
    {f : Sym2 V → Finset (Fin k)} (hf : IsTwoToneEdgeColoring G k f)
    (hmatch : ∀ M : Finset (Sym2 V), (M : Set (Sym2 V)) ⊆ G.edgeSet →
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) → M.card ≤ μ) :
    2 * G.edgeFinset.card ≤ k * μ ∧ 2 * G.edgeFinset.card ≤ k * (Fintype.card V / 2) := by
 classical
 have b (c:Fin k) : let r:=G.edgeFinset.filter fun e=>c∈f e
  (r:Set (zS2 V))⊆G.edgeSet∧∀ e₁∈r,∀ e₂∈r,e₁≠e₂→∀ v:V,¬(v∈e₁∧v∈e₂):= by
  refine⟨fun e m=>G.mem_edgeFinset.1 (zMF.1 m).1,fun e₁ q e₂ n d v ⟨j,l⟩=>?_⟩;exact zDL.1 (hf.2.1
   (G.mem_edgeFinset.1 (zMF.1 q).1) (G.mem_edgeFinset.1 (zMF.1 n).1) d ⟨v,j,l⟩) (zMF.1 q).2 (zMF.1
   n).2
 have g:2*G.edgeFinset.card =
  ∑ c:Fin k, (G.edgeFinset.filter fun e=>c ∈ f e).card := by
  calc
   2*G.edgeFinset.card
    = ∑ e ∈ G.edgeFinset, (f e).card := by
     rw[Finset.sum_congr rfl fun e m=>hf.1 (G.mem_edgeFinset.1 m),zSC3,zSM2,mul_comm]
   _ = ∑ e ∈ G.edgeFinset, ∑ c:Fin k, if c ∈ f e then 1 else 0 := by
    refine Finset.sum_congr rfl fun e _=>?_;simp
   _ = ∑ c:Fin k, (G.edgeFinset.filter fun e=>c ∈ f e).card := by
    rw[Finset.sum_comm];refine Finset.sum_congr rfl fun c _=>?_;simp
 have h:∀ M:zFS (zS2 V),(M:Set (zS2 V))⊆G.edgeSet→(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→∀ v:V,¬(v∈e₁∧v∈e₂))→
  M.card≤Fintype.card V/2:= by
  intro M p hpw
  have n:2*M.card≤Fintype.card V:= by
   calc
    2*M.card
     = ∑ e ∈ M, (zFU.filter fun v:V=>v ∈ e).card := by
      rw[Finset.sum_congr rfl fun e m=>?_,zSC3,zSM2,mul_comm];obtain⟨u,w⟩:=e;have d:u≠w:=zNA (p m)
      have:(zFU.filter fun v:V=>v∈s(u,w))={u,w}:=(by ext v;simp only[zMF,zMU,zTA,zSM,zMI,zMS])
      rw[this,zCR d]
    _=(M.biUnion fun e=>zFU.filter fun v:V=>v ∈ e).card := by
     refine(zCB fun e₁ q e₂ n d=>?_).symm
     change Disjoint _ _;rw[zDL];intro v j l;exact hpw e₁ q e₂ n d v ⟨(zMF.1 j).2,(zMF.1 l).2⟩
    _≤Fintype.card V :=Finset.card_le_univ _
  omega
 constructor
 · rw[g]
   calc
    ∑ c:Fin k, (G.edgeFinset.filter fun e=>c ∈ f e).card
    ≤∑ _:Fin k, μ :=Finset.sum_le_sum fun c _=>hmatch _ (b c).1 (b c).2
    _=k*μ :=(by rw[zSC3,zCU,zFF,zSM2])
 next=>
  rw[g]
  calc
   ∑ c:Fin k, (G.edgeFinset.filter fun e=>c ∈ f e).card
   ≤∑ _:Fin k, (Fintype.card V/2) :=
    Finset.sum_le_sum fun c _=>h _ (b c).1 (b c).2
   _=k*(Fintype.card V/2) :=(by rw[zSC3,zCU,zFF,zSM2])

/-- Factored edge-coloring upper bound: if `G` admits a proper edge `p`-coloring and a strong
(distance-`2`) edge `q`-coloring, then `twoToneChromaticIndex(G) <= p + q` via `e |-> {inl (c_1 e),
inr (c_2 e)}`. -/
theorem twoToneChromaticIndex_le_add_of_proper_strong {V : Type*} (G : SimpleGraph V)
    {p q : ℕ} {c₁ : Sym2 V → Fin p} {c₂ : Sym2 V → Fin q}
    (h₁ : IsProperEdgeColoring G p c₁) (h₂ : IsStrongEdgeColoring G q c₂) :
    twoToneChromaticIndex G ≤ p + q := by
 let f:zS2 V→zFS (Fin (p+q)):=fun e=>{⟨(c₁ e).1,by omega⟩,⟨p+(c₂ e).1,by omega⟩};refine qn (f:=f)
  ⟨fun e _=>?_,fun g j d b c r=>?_,fun g j d b c t n=>?_⟩
 · exact zCR (by intro h;have:=zCA Fin.val h;dsimp at this;omega)
 · have u:(c₁ g).1≠(c₁ j).1:=fun h=>h₁ d b c r (zFE h);have m:(c₂ g).1≠(c₂ j).1:=fun h=>h₂.1 d b c
    r (zFE h);rw[zDL];intro x k l;simp only[f,zMI,zMS,zFX] at k l;omega
 · have m:(c₂ g).1≠(c₂ j).1:=fun h=>h₂.2 d b c t (zFE h);have v:(⟨p+(c₂ g).1,by omega⟩:Fin (p+q))∈f
    j:=(by rw[←n];exact zI1 (zS0 _))
   simp only[f,zMI,zMS,zFX] at v;omega

private def q0v (S : Finset (Fin 9)) : Finset (Finset (Fin 9)) :=
  S.powersetCard 2
private lemma q0d {S e : Finset (Fin 9)} :
    e ∈ q0v S ↔ e ⊆ S ∧ e.card = 2 :=
  Finset.mem_powersetCard
private lemma q08 {S : Finset (Fin 9)} :
    (q0v S).card = S.card.choose 2 :=
  Finset.card_powersetCard 2 S
private lemma qO {S : Finset (Fin 9)} {a b : Fin 9}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ({a, b} : Finset (Fin 9)) ∈ q0v S :=
  q0d.2 ⟨Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩,
    Finset.card_pair hab⟩
private def q0e (M : Finset (Finset (Fin 9))) : Prop :=
  (∀ e ∈ M, e.card = 2) ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2
private lemma qz {M : Finset (Finset (Fin 9))} (hM : q0e M) (x : Fin 9) :
    (M.filter fun e=> x ∈ e).card ≤ 1 :=
  Finset.card_le_one.2 fun e1 h1 e2 h2 => by
    by_contra hne
    exact Finset.disjoint_left.1
      (hM.2 e1 (Finset.mem_filter.1 h1).1 e2 (Finset.mem_filter.1 h2).1 hne)
      (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
private lemma q5 {M : zFS (F9)} (f : q0e M) (S : F9) : (M ∩ q0v S).card ≤ S.card / 2 := by
 have k:2*(M∩q0v S).card≤S.card:= by
  calc
   2*(M∩q0v S).card
    = ∑ e ∈ M∩q0v S, e.card := by
     rw[Finset.sum_congr rfl fun e b=>f.1 e (zMN.1 b).1,zSC3,zSM2,mul_comm]
   _=((M∩q0v S).biUnion id).card :=(zCB fun g j h c d=>f.2 g (zMN.1 j).1 h (zMN.1 c).1 d).symm
   _≤S.card :=zCC (Finset.biUnion_subset.2 fun e b=>(q0d.1 (zMN.1 b).2).1)
 omega
private def qV (B : Finset (Finset (Fin 9))) : Prop :=
  (∀ e ∈ B, e.card = 2) ∧ B.card ≤ 4 ∧
  (∀ x : Fin 9, (B.filter fun e => x ∈ e).card ≤ 2) ∧
  ∀ T : Finset (Fin 9), T.card = 3 → ¬ q0v T ⊆ B
private lemma qo {M1 M2 : zFS (F9)} (d : q0e M1) (c : q0e M2) (g : M1.card ≤ 2) (f : M2.card ≤
 2) : qV (M1 ∪ M2) := by
 refine⟨fun e k=>(zMU2.1 k).elim (d.1 e) (c.1 e),(zKL M1 M2).trans (by omega),
  fun x=>?_,fun T hT b=>?_⟩
 · rw[Finset.filter_union];have n:=qz d x;have p:=qz c x;exact(zKL _ _).trans (by omega)
 · have m:(q0v T).card=3:=(by rw[q08,hT];rfl);have l:=q5 d T;have h:=q5 c T
   have j:(q0v T).card≤(M1∩q0v T).card+(M2∩q0v T).card:= by
    calc
     (q0v T).card = ((M1∪M2)∩q0v T).card :=(by rw[Finset.inter_eq_right.2 b])
     _≤(M1∩q0v T).card+(M2∩q0v T).card :=(by rw[Finset.union_inter_distrib_right];exact zKL _ _)
   omega
private lemma qd {T : F9} (c : T.card = 3) {B : zFS (F9)} (f : qV B) : ∃ e ∈ q0v T, e ∉ B := by
 by_contra h;refine f.2.2.2 T c fun e d=>?_;by_contra b;exact h ⟨e,d,b⟩
private lemma qP {U : F9} {c : Fin 9} (q : c ∈ U) {F : zFS (F9)} (j : (F.filter fun e =>
 c ∈ e).card < U.card - 1) : ∃ x ∈ U.erase c, ({c, x} : F9) ∈ q0v U ∧ ({c, x} : F9) ∉ F := by
 let f:=(U.erase c).image fun x=>({c,x}:F9)
 have n:f.card=U.card-1:= by
  rw[Finset.card_image_of_injOn fun x g y _ h=> by
   have p:x∈({c,y}:F9):=(by rw[←h];exact zI1 (zS0 x))
   simp only[zMI,zMS] at p
   exact p.resolve_left (zME.1 g).1,zCE q]
 have k:f∩F⊆F.filter fun e=>c∈e:=fun e m=> by
  obtain⟨d,b⟩:=zMN.1 m;obtain⟨x,_,rfl⟩:=zMG.1 d;exact zMF.2 ⟨b,zI0 c {x}⟩
 have r:(f∩F).card<f.card:=(zCC k).trans_lt (n.symm▸j);have l:0<(f\F).card:=
  (by have:=zCSI f F;omega);obtain⟨e,m⟩:=zCP.1 l;obtain⟨d,b⟩:=zMD.1 m;obtain⟨x,g,rfl⟩:=zMG.1 d
 exact⟨x,g,qO q (zOE g) (fun h=>(zNE2 c U) (h▸g)),b⟩
open Finset in
private lemma qb {V : Type*} (G : zSG V) (k : ℕ) (h0 : ∀ (S : zFS V), ∃ f : zS2 (S : Set V) →
 zFS (Fin k), z2T (G.induce (S : Set V)) k f) : ∃ f : zS2 V → zFS (Fin k), z2T G k f := by
 classical
 let g9:zFS (zS2 V)→(zS2 V→zFS (Fin k))→Prop:=fun F g=>(∀ e∈F,e∈G.edgeSet→(g e).card=2)∧(∀ m∈F,∀
  l∈F,m∈G.edgeSet→ l∈G.edgeSet→m≠l→(∃ v,v∈m∧v∈l)→Disjoint (g m) (g l))∧
  (∀ m∈F,∀ l∈F,m∈G.edgeSet→ l∈G.edgeSet→m≠l→(∃ e∈F,e∈G.edgeSet∧(∃ u,u∈m∧u∈e)∧(∃ w,w∈e∧w∈l))→ g m≠g
   l);have gx:∀{F1 F2:zFS (zS2 V)} {g},F1⊆F2→ g9 F2 g→ g9 F1 g:=fun hs hg=>⟨fun e n=>hg.1 e (hs n),
  fun m n l y=>hg.2.1 m (hs n) l (hs y),fun m n l y a b c ⟨e,he,p,q⟩=>hg.2.2 m (hs n) l (hs y) a b c
  ⟨e,hs he,p,q⟩⟩
 have gw:∀ F:zFS (zS2 V),∃ g,g9 F g:=fun F=> by
  let S:zFS V:=F.biUnion fun e=>{e.out.1,e.out.2};obtain⟨f0,gr⟩:=h0 S;have g8:∀ e:zS2 V,s(e.out.1,
   e.out.2)=e:=fun e=>Quot.out_eq e;have g3:∀{e:zS2 V} {v:V},e∈F→v∈e→v∈S:=fun {e v} he hv=>(by
   refine zMB.2 ⟨e,he,?_⟩;rw[←g8 e] at hv;rcases zSM.1 hv with rfl|rfl<;>simp)
  let g0:∀ e:zS2 V,e∈F→zS2 (S:Set V):=fun e he=>
   s(⟨e.out.1,g3 he (by have h:=zSL e.out.1 e.out.2;rwa[g8 e] at h)⟩,
    ⟨e.out.2,g3 he (by have h:=zSR e.out.1 e.out.2;rwa[g8 e] at h)⟩)
  have ga:∀{e} (he:e∈F),(g0 e he).map Subtype.val=e:=fun {e} _=>(by
   simpa only[g0,zMM] using g8 e);have
   g1:∀{e} (he:e∈F),e∈G.edgeSet→ g0 e he∈(zID3 G (S:Set V)).edgeSet:=fun {e} _ hE=>G.mem_edgeSet.1
   ((g8 e).symm▸hE)
  have j:∀{d} (hd:d∈F) {x:V} (hx:x∈d) (gs:x∈S),(⟨x,gs⟩:(S:Set V))∈g0 d hd:=fun {d} hd {x} hx gs=> by
   obtain⟨z,hz,hc⟩:=zMP.1 ((ga hd).symm▸hx);rwa[show (⟨x,gs⟩:(S:Set V))=z from zSX hc.symm]
  refine⟨fun e=>if he:e∈F then f0 (g0 e he) else ∅,
   fun e he hE=> by simp only[zD1 he];exact gr.1 (g1 he hE),
   fun m n l y hE1 hE2 g4 ⟨v,h5,hh⟩=> by
    simp only[zD1 n,zD1 y]
    exact gr.2.1 (g1 n hE1) (g1 y hE2) (fun h=>g4 (by rw[←ga n,← ga y,h]))
     ⟨⟨v,g3 n h5⟩,j n h5 _,j y hh _⟩,
   fun m n l y hE1 hE2 g4 ⟨e,he,hEe,⟨u,gz,hu⟩,⟨w,hw,hk⟩⟩=> by
    simp only[zD1 n,zD1 y]
    exact gr.2.2 (g1 n hE1) (g1 y hE2) (fun h=>g4 (by rw[←ga n,← ga y,h]))
     ⟨g0 e he,g1 he hEe,⟨⟨u,g3 n gz⟩,j n gz _,j he hu _⟩,⟨⟨w,g3 he hw⟩,j he hw _,j y hk _⟩⟩⟩
 let P:Set (Set (zS2 V × zFS (Fin k))):=fun A=>(∀ e s1 s2,(e,s1)∈A→(e,s2)∈A→s1=s2)∧(∀ F:zFS (zS2
  V),∃ g,g9 F g∧∀ e∈F,∀ s,(e,s)∈A→ g e=s)
 have gj:∀ C⊆P,IsChain (·⊆·) C→∃ ub∈P,∀ A∈C,A⊆ub:=fun C hCP hC=> by
  refine⟨⋃₀ C,⟨fun e s1 s2 ⟨A1,n,m1⟩ ⟨A2,y,m2⟩=>?_,fun F=>?_⟩,fun A hA=>Set.subset_sUnion_of_mem hA⟩
  · obtain h|h:=hC.total n y<;>[exact(hCP y).1 e s1 s2 (h m1) m2;exact(hCP n).1 e s1 s2 m1 (h m2)]
  next=>
   by_cases g4:C.Nonempty
   next=>
    have hf:∀ G':zFS (zS2 V × zFS (Fin k)),(∀ p∈G',p∈⋃₀ C)→∃ A∈C,∀ p∈G',p∈A:=fun G'=> by
     induction G' using Finset.induction_on with
     | empty=>intro _;rcases g4 with⟨A,hA⟩;exact⟨A,hA,fun _ h=>(zNE _ h).elim⟩
     | insert p G' _ ih=>
       intro g7;obtain⟨A1,n,m1⟩:=g7 p (zI0 p G');obtain⟨A2,y,m2⟩:=ih (fun q hq=>g7 q (zI1 hq))
       obtain h|h:=hC.total n y<;>[exact⟨A2,y,fun q hq=>(zMI.1 hq).elim (fun r=>r▸h m1) (m2 q)⟩;
        exact⟨A1,n,fun q hq=>(zMI.1 hq).elim (fun r=>r▸m1) (fun r=>h (m2 q r))⟩]
    let G':zFS (zS2 V × zFS (Fin k)):=(F ×ˢ (univ:zFS (zFS (Fin k)))).filter fun p=>p∈⋃₀ C;obtain⟨A,
     hA,hj⟩:=hf G' (fun _ h=>(zMF.1 h).2);obtain⟨g,hg,ha⟩:=(hCP hA).2 F;exact⟨g,hg,fun e he s hs=>
     ha e he s (hj (e,s) (zMF.2 ⟨mem_product.2 ⟨he,zMU s⟩,hs⟩))⟩
   · rw[Set.not_nonempty_iff_eq_empty.1 g4,Set.sUnion_empty];obtain⟨g,hg⟩:=gw F;exact⟨g,hg,fun _ _
      _ h=>h.elim⟩
 obtain⟨M,gn⟩:=zorn_subset P gj;have gf:M∈P:=gn.prop
 have g5:∀ e0:zS2 V,∃ s0:zFS (Fin k),(e0,s0)∈M:=fun e0=> by
  by_contra gu
  have gg:∀ s:zFS (Fin k),∃ F:zFS (zS2 V),
   ¬∃ g,g9 F g∧∀ e∈F,∀ t,(e,t)∈insert (e0,s) M→ g e=t:=fun s=> by
   by_contra g7;push Not at g7
   have gv:insert (e0,s) M∈P:=⟨fun e s1 s2 m1 m2=> by
    rcases zMI2.1 m1 with n|n<;>rcases zMI2.1 m2 with y|y
    · exact(Prod.mk.inj n).2.trans (Prod.mk.inj y).2.symm
    · exact(gu ⟨s2,(Prod.mk.inj n).1▸y⟩).elim
    · exact(gu ⟨s1,(Prod.mk.inj y).1▸n⟩).elim
    · exact gf.1 e s1 s2 n y,g7⟩
   have h9:insert (e0,s) M=M:=(gn.le_of_ge gv (Set.subset_insert _ _)).antisymm (Set.subset_insert _
    _);exact gu ⟨s,h9▸Set.mem_insert (e0,s) M⟩
  let Fs:zFS (Fin k)→zFS (zS2 V):=fun s=>zCH (gg s);let gh:zFS (zS2 V):=insert e0 ((univ:zFS (zFS
   (Fin k))).biUnion Fs);obtain⟨g,hg,g6⟩:=gf.2 gh;have gk:Fs (g e0)⊆gh:=fun x hx=>zI1 (zMB.2 ⟨g e0,
   zMU _,hx⟩)
  exact zCS (gg (g e0)) ⟨g,gx gk hg,fun e he t ht=> by
   obtain h|h:=zMI2.1 ht
   · rw[(Prod.mk.inj h).1,(Prod.mk.inj h).2]
   · exact g6 e (gk he) t h⟩
 refine⟨fun e=>zCH (g5 e),
  fun e hE=> by
   obtain⟨g,hg,g6⟩:=gf.2 {e};dsimp only;rw[←g6 e (zS0 e) _ (zCS (g5 e))]
   exact hg.1 e (zS0 e) hE,
  fun m l n y g4 hv=> by
   obtain⟨g,hg,g6⟩:=gf.2 {m,l};have m1:m∈({m,l}:zFS (zS2 V)):=zI0 m _;have m2:l∈({m,l}:zFS (zS2
    V)):=zI1 (zS0 l);dsimp only;rw[←g6 m m1 _ (zCS (g5 m)),←g6 l m2 _ (zCS (g5 l))]
   exact hg.2.1 m m1 l m2 n y g4 hv,
  fun m l n y g4 ⟨e,hE,hu,hw⟩=> by
   obtain⟨g,hg,g6⟩:=gf.2 {m,l,e};have m1:m∈({m,l,e}:zFS (zS2 V)):=zI0 m _
   have m2:l∈({m,l,e}:zFS (zS2 V)):=zI1 (zI0 l _);have me:e∈({m,l,e}:zFS (zS2 V)):=zI1 (zI1 (zS0 e))
   dsimp only;rw[←g6 m m1 _ (zCS (g5 m)),←g6 l m2 _ (zCS (g5 l))]
   exact hg.2.2 m m1 l m2 n y g4 ⟨e,me,hE,hu,hw⟩⟩
private lemma qp {V : Type*} {G : zSG V} (c : zSB G) (S : zFS V) [zFT (S : Set V)] [zRL (G.induce
 (S : Set V)).Adj] (x : (S : Set V)) : (G.induce (S : Set V)).degree x ≤ 3 := by
 have f:(((zID3 G (S:Set V)).neighborFinset x:Set (S:Set V))).ncard =
  (zID3 G (S:Set V)).degree x:= by
  rw[zSC,zCD]
 rw[←f,SimpleGraph.coe_neighborFinset];have d:=zSG2 ((zID3 G (S:Set V)).neighborSet x) (fun(a
  b:(S:Set V)) (h:a.1=b.1)=>zSX h);rw[←d];exact(zSN2 (by rintro _ ⟨y,g,rfl⟩;exact g) (c
  x.1).1).trans (c x.1).2
open Finset in
private lemma qi {S : F9} {F : zFS (F9)} (h : F.card < S.card.choose 2) : ∃ e ∈ q0v S, e ∉ F := by
 have f:(q0v S).card=S.card.choose 2:=q08;have b:0<(q0v S\F).card:=
  (by have g:=zCSI (q0v S) F;have d:(q0v S∩F).card≤F.card:=zCC zIR2;omega);obtain⟨e,c⟩:=zCP.1
  b;exact⟨e,(zMD.1 c).1,(zMD.1 c).2⟩
open Finset in
private lemma qA {a b c d : Fin 9} (l : a ≠ c) (j : a ≠ d) (h : b ≠ c) (k : b ≠ d) : Disjoint ({a,
 b} : F9) {c, d} := by
 rw[zDL];intro x f g;simp only[zMI,zMS] at f g
 rcases f with rfl|rfl<;>rcases g with rfl|rfl<;>contradiction
open Finset in
private lemma q09 {U : F9} (n : 4 ≤ U.card) : ∃ b f h j : Fin 9, b ∈ U ∧ f ∈ U ∧ h ∈ U ∧ j ∈ U ∧
 b ≠ f ∧ b ≠ h ∧ b ≠ j ∧ f ≠ h ∧ f ≠ j ∧ h ≠ j := by
 obtain⟨b,k⟩:=zCP.1 (by omega:0<U.card);have p:3≤(U.erase b).card:=(by rw[zCE k];omega);obtain⟨f,
  g⟩:=zCP.1 (by omega:0<(U.erase b).card);have m:2≤((U.erase b).erase f).card:=(by rw[zCE g];omega)
 obtain⟨h,d⟩:=zCP.1 (by omega:0<((U.erase b).erase f).card);have l:1≤(((U.erase b).erase f).erase
  h).card:=(by rw[zCE d];omega);obtain⟨j,c⟩:=zCP.1
  (by omega:0<(((U.erase b).erase f).erase h).card);simp only[zME] at g d c;exact⟨b,f,h,j,k,g.2,
  d.2.2,c.2.2.2,g.1.symm,d.2.1.symm,c.2.2.1.symm,d.1.symm,c.2.1.symm,c.1.symm⟩
open Finset in
private lemma qc {D : zFS (F9)} (t : qV D) {v a b c : Fin 9} (j : a ≠ b) (p : a ≠ c) (n : b ≠
 c) (u : ({v, a} : F9) ∈ D) (z : ({v, b} : F9) ∈ D) (hc : ({v, c} : F9) ∈ D) : False := by
 have f:∀ x:Fin 9,({v,x}:F9)∈D→v≠x:=fun x m k=> by
  subst k;have:=t.1 _ m;rw[pair_eq_singleton,zCS1] at this;omega
 have d:∀ x y:Fin 9,({v,x}:F9)∈D→x≠y→({v,x}:F9)≠{v,y}:=fun x y m l h=> by
  have w:x∈({v,y}:F9):=(by rw[←h];simp);simp only[zMI,zMS] at w;exact w.elim (fun k=>f x m k.symm) l
 have g:({{v,a},{v,b},{v,c}}:zFS (F9))⊆D.filter (fun e=>v∈e):= by
  intro e r;simp only[zMI,zMS] at r
  rcases r with rfl|rfl|rfl<;>exact zMF.2 ⟨by assumption,by simp⟩
 have q:({{v,a},{v,b},{v,c}}:zFS (F9)).card=3:= by
  rw[zCI,zCI,zCS1]
  · simp[d b c z n]
  · simp[d a b u j,d a c u p]
 have:=(zCC g).trans (t.2.2.1 v);omega
open Finset in
private lemma qB {D : zFS (F9)} (p : qV D) {a b c : Fin 9} (g : a ≠ b) (k : a ≠ c) (j : b ≠
 c) (u : ({a, b} : F9) ∈ D) (t : ({a, c} : F9) ∈ D) (r : ({b, c} : F9) ∈ D) : False := by
 have q:({a,b,c}:F9).card=3:=(by rw[zCI (by simp[g,k]),zCR j]);refine p.2.2.2 {a,b,c} q fun e n=>
  ?_;obtain⟨d,f⟩:=q0d.1 n;obtain⟨x,y,h,rfl⟩:=zC2.1 f;have l:=d (zI0 x {y});have m:=d (zI1 (zS0
  y));simp only[zMI,zMS] at l m
 rcases l with rfl|rfl|rfl<;>rcases m with rfl|rfl|rfl
 all_goals first | exact(h rfl).elim | assumption | (rw[zCM];assumption)
open Finset in
private lemma qv {U : F9} (hU : 4 ≤ U.card) {D : zFS (F9)} (p : qV D) : ∃ e1 ∈ q0v U, e1 ∉ D ∧
 ∃ e2 ∈ q0v U, e2 ∉ D ∧ Disjoint e1 e2 := by
 rcases q09 hU with
  ⟨x0,x1,x2,x3,u,w,v,y,f,k,g,l,m,j⟩;by_contra t
 have n:∀ a b c d:Fin 9,a∈U→b∈U→c∈U→d∈U→ a≠b→c≠d→Disjoint ({a,b}:F9) {c,d}→
  ({a,b}:F9)∈D∨({c,d}:F9)∈D:= by
  intro a b c d ha hb hc hd z x r;by_contra q;exact t ⟨{a,b},qO ha hb z,fun h=>q (zIL h),{c,d},qO
   hc hd x,fun h=>q (zIR h),r⟩
 have m1:=n x0 x1 x2 x3 u w v y f j (qA k g l m);have m2:=n x0 x2 x1 x3 u v w y k m (qA f g
  l.symm j);have m3:=n x0 x3 x1 x2 u y w v g l (qA f k m.symm j.symm)
 rcases m1 with d01|d23<;>rcases m2 with d02|d13<;>rcases m3 with d03|d12
 · exact qc p l m j d01 d02 d03
 · exact qB p f k l d01 d02 d12
 · exact qB p f g m d01 d03 d13
 · exact qc p k g j (by rwa[zCM] at d01) d12 d13
 · exact qB p k g j d02 d03 d23
 · exact qc p f g m (by rwa[zCM] at d02) (by rwa[zCM] at d12) d23
 · exact qc p f k l (by rwa[zCM] at d03) (by rwa[zCM] at d13) (by rwa[zCM] at d23)
 · exact qB p l m j d12 d13 d23
open Finset in
private lemma qQ (v : Fin 5 → Fin 9) (c : zIN v) {U : F9} (u : ∀ i,
 v i ∈ U) {F : zFS (F9)} (g : (univ.filter fun i : Fin 5=> ({v i, v (i + 1)} : F9) ∈ F).card ≤
 2) : ∃ e1 ∈ q0v U, e1 ∉ F ∧ ∃ e2 ∈ q0v U, e2 ∉ F ∧ Disjoint e1 e2 := by
 let e:Fin 5→F9:=fun i=>{v i,v (i+1)};have t:∀ i:Fin 5,∀ a b:Fin 5,a≠b→v a≠v b:=fun _ _ _ h=>c.ne h
 have f:∀ i:Fin 5,e i∈q0v U:=fun i=>qO (u i) (u (i+1)) (c.ne (by fin_cases i<;>nofun))
 have j:∀ i:Fin 5,Disjoint (e i) (e (i+2)):=fun i=>qA (c.ne (by fin_cases i<;>nofun))
  (c.ne (by fin_cases i<;>nofun)) (c.ne (by fin_cases i<;>nofun))
  (c.ne (by fin_cases i<;>nofun));by_contra l
 have q:∀ i:Fin 5,e i∈F∨e (i+2)∈F:=fun i=> by
  by_contra h;exact l ⟨e i,f i,fun n=>h (zIL n),e (i+2),f (i+2),fun m=>h (zIR m),j i⟩
 let p:Fin 5→ℕ:=fun i=>if e i∈F then 1 else 0;have d:(univ:zFS (Fin 5))={0,1,2,3,4}:=
  (by ext i;fin_cases i<;>simp)
 have w:p 0+p 1+p 2+p 3+p 4≤2:= by
  have n : ∑ i:Fin 5, p i=(univ.filter fun i:Fin 5=>e i ∈ F).card :=(by simp[p]);have m : ∑ i:Fin 5,
   p i=p 0+(p 1+(p 2+(p 3+p 4))) :=(by rw[d];simp);have r:(univ.filter fun i:Fin 5=>e i∈F).card≤2:=
   g;omega
 have k:∀ i:Fin 5,1≤p i+p (i+2):=fun i=>(by rcases q i with h|h<;>simp[p,h]);have x:=k 0;have n:=k
  1;have m:=k 2;have r:=k 3;have y:=k 4
 change 1≤p 0+p 2 at x;change 1≤p 1+p 3 at n;change 1≤p 2+p 4 at m
 change 1≤p 3+p 0 at r;change 1≤p 4+p 1 at y;omega
open Finset in
private lemma qw {U : F9} (hU : 5 ≤ U.card) {F : zFS (F9)} (hF : F.card ≤ 5) : ∃ e1 ∈ q0v U,
 e1 ∉ F ∧ ∃ e2 ∈ q0v U, e2 ∉ F ∧ Disjoint e1 e2 := by
 obtain⟨x0,u⟩:=zCP.1 (by omega:0<U.card);have h4:4≤(U.erase x0).card:=(by rw[zCE u];omega)
 rcases q09 h4 with
  ⟨x1,x2,x3,x4,h1,h2,h3,h4',gb,gd,g6,g2,g9,g0⟩;simp only[zME] at h1 h2 h3 h4';let v:Fin 5→Fin 9:=
  fun i=>if i.1=0 then x0 else if i.1=1 then x1 else if i.1=2 then x2 else if i.1=3 then x3 else x4
 have k:zIN v:=fun i j g4=>zFE (by
  have:=i.2;have:=j.2
  rcases(by omega:i.1=0∨i.1=1∨i.1=2∨i.1=3∨i.1=4) with p|p|p|p|p<;>
   rcases(by omega:j.1=0∨j.1=1∨j.1=2∨j.1=3∨j.1=4) with q|q|q|q|q<;>(first
    | exact p.trans q.symm
    | (exfalso;dsimp only[v] at g4;rw[p,q] at g4;dsimp at g4;first
       | exact h1.1 g4.symm | exact h1.1 g4 | exact h2.1 g4.symm | exact h2.1 g4
       | exact h3.1 g4.symm | exact h3.1 g4 | exact h4'.1 g4.symm | exact h4'.1 g4
       | exact gb g4 | exact gb g4.symm | exact gd g4 | exact gd g4.symm
       | exact g6 g4 | exact g6 g4.symm | exact g2 g4 | exact g2 g4.symm
       | exact g9 g4 | exact g9 g4.symm | exact g0 g4 | exact g0 g4.symm)))
 have hv:∀ i:Fin 5,v i∈U:=fun i=>(by fin_cases i<;>simp[v,u,h1.2,h2.2,h3.2,h4'.2]);let w:Fin 5→Fin
  9:=fun i=>v (2*i)
 have n:zIN w:=fun i j h=> by
  have:=zCA Fin.val (k h);change (2*i.1)%5=(2*j.1)%5 at this;exact zFE (by omega)
 let S1:=univ.filter fun i:Fin 5=>({v i,v (i+1)}:F9)∈F;let S2:=univ.filter fun i:Fin 5=>({w i,
  w (i+1)}:F9)∈F
 by_cases p:S1.card≤2
 · exact qQ v k hv p
 next=>
  refine qQ w n (fun i=>hv _) ?_;let g:Fin 5 ⊕ Fin 5→F9:=Sum.elim (fun i=>{v i,v (i+1)}) (fun i=>
   {w i,w (i+1)})
  have f:∀ a b c d:Fin 5,({v a,v b}:F9)={v c,v d}→(a=c∧b=d)∨(a=d∧b=c):=fun a b c d h=> by
   have r:v a∈({v c,v d}:F9):=(by rw[←h];simp);have hb:v b∈({v c,v d}:F9):=(by rw[←h];simp);have
    hc:v c∈({v a,v b}:F9):=(by rw[h];simp);have hd:v d∈({v a,v b}:F9):=(by rw[h];simp);simp
    only[zMI,zMS,k.eq_iff] at r hb hc hd
   rcases r with rfl|rfl<;>rcases hb with rfl|rfl<;>[exact zIL ⟨rfl,hd.elim Eq.symm Eq.symm⟩;
    exact zIL ⟨rfl,rfl⟩;exact zIR ⟨rfl,rfl⟩;exact zIL ⟨hc.elim Eq.symm Eq.symm,rfl⟩]
  have m:zIN g:= by
   intro x y l
   rcases x with i|i<;>rcases y with j|j
   · have:=i.2;have:=j.2;rcases f i (i+1) j (j+1) l with⟨e,_⟩|⟨e1,e2⟩
     · exact congrArg Sum.inl e
     · have p:=zCA Fin.val e1;have q:=zCA Fin.val e2
       change i.1=(j.1+1)%5 at p;change (i.1+1)%5=j.1 at q;omega
   · have:=i.2;have:=j.2;rcases f i (i+1) (2*j) (2*(j+1)) l with⟨e1,e2⟩|⟨e1,e2⟩ <;>
      (have p:=zCA Fin.val e1;have q:=zCA Fin.val e2
       simp only[Fin.val_add,Fin.val_mul] at p q;omega)
   · have:=i.2;have:=j.2;rcases f (2*i) (2*(i+1)) j (j+1) l with⟨e1,e2⟩|⟨e1,e2⟩ <;>
      (have p:=zCA Fin.val e1;have q:=zCA Fin.val e2
       simp only[Fin.val_add,Fin.val_mul] at p q;omega)
   · have:=i.2;have:=j.2;rcases f (2*i) (2*(i+1)) (2*j) (2*(j+1)) l with⟨e1,_⟩|⟨e1,e2⟩
     · have p:=zCA Fin.val e1;change (2*i.1)%5=(2*j.1)%5 at p
       exact congrArg Sum.inr (zFE (by omega))
     · have p:=zCA Fin.val e1;have q:=zCA Fin.val e2
       simp only[Fin.val_add,Fin.val_mul] at p q;omega
  have t:S1.card+S2.card≤5:=zLT (by
   have q:(S1.disjSum S2).image g⊆F:=fun e he=> by
    obtain⟨z,hz,rfl⟩:=zMG.1 he;obtain⟨a,r,rfl⟩|⟨a,r,rfl⟩:=mem_disjSum.1 hz<;>[exact(zMF.1 r).2;
     exact(zMF.1 r).2]
   rw[←card_disjSum,← zCG _ m]
   exact zCC q) hF
  exact Nat.le_of_not_lt fun h:2<S2.card=> by
   have h6:6≤5:=zLT (zAA (Nat.lt_of_not_ge p) h) t;omega
open Finset in
private lemma q05 {A B : F9} : A.card - B.card ≤ (A \ B).card := by
 have b:=zCSI A B;have c:(A∩B).card≤B.card:=zCC zIR2;omega
open Finset in
private lemma qs {A e : F9} (d : e.card = 2) (b : ¬ e ⊆ A) : A.card - 1 ≤ (A \ e).card := by
 have g:=zCSI A e;have f:(A∩e).card<e.card:=zCT ⟨zIR2,fun h=>b fun x c=>(zMN.1 (h c)).1⟩;omega
private def q0H (c : Fin 8) : Fin 9:=⟨c.1 + 1, Nat.succ_lt_succ c.2⟩
private lemma q0r : Function.Injective q0H:=fun a b h=>
  Fin.ext (by have := congrArg Fin.val h; dsimp [q0H] at this; omega)
private lemma q0a (c : Fin 8) : q0H c ≠ 0:=fun h=> by
  have := congrArg Fin.val h; dsimp [q0H] at this; omega
open Finset in
private def q0C (c1 c2 : Fin 8) : Finset (Fin 9) :=
  (((univ : Finset (Fin 9)).erase 0).erase (q0H c1)).erase (q0H c2)
open Finset in
private lemma q0o {c1 c2 : Fin 8} {x : Fin 9} : x ∈ q0C c1 c2 ↔ x ≠ 0 ∧ x ≠ q0H c1 ∧ x ≠ q0H c2 :=
 by
 simp only[q0C,zME,zMU,zAT];exact⟨fun ⟨a,b,c⟩=>⟨c,b,a⟩,fun ⟨c,b,a⟩=>⟨a,b,c⟩⟩
open Finset in
private lemma q0j {b c : Fin 8} (h : b ≠ c) : (q0C b c).card = 6 := by
 have g:q0H b∈(univ:F9).erase 0:=zME.2 ⟨q0a b,zMU _⟩;have f:q0H c∈((univ:F9).erase 0).erase (q0H
  b):=zME.2 ⟨fun d=>h (q0r d.symm),zME.2 ⟨q0a c,zMU _⟩⟩;simp[q0C,zCE f,zCE g]
open Finset in
private lemma qY {U S : F9} {c : Fin 9} (k : c ∈ U) (g : S ⊆
 U.erase c) {F : zFS (F9)} (j : (F.filter fun e => c ∈ e).card < S.card) : ∃ x ∈ S, ({c,
 x} : F9) ∈ q0v U ∧ ({c, x} : F9) ∉ F := by
 have b:c∉S:=fun h=>zNE2 c U (g h);rcases qP (U:=insert c S) (zI0 c S) (F:=
  F) (by rw[zCI b];omega) with⟨x,d,_,f⟩;rw[zEI b] at d;exact⟨x,d,qO k (zOE (g d)) (fun h=>b
  (h▸d)),f⟩
open Finset in
private lemma qZ {D : zFS (F9)} (b : qV D) (a : F9) (c : Fin 9) : ((insert a D).filter fun e=>
 c ∈ e).card ≤ 3 := by
 rw[filter_insert];have:=b.2.2.1 c;split_ifs
 · exact(zCL _ _).trans (zAR this 1)
 · exact zLT this (by omega)
open Finset in
private lemma q00 {F : zFS (F9)} {c y : Fin 9} (b : ({c, y} : F9) ∈ F) : ((F.erase {c,
 y}).filter fun e=> c ∈ e).card + 1 = (F.filter fun e=> c ∈ e).card := by
 have f:({c,y}:F9)∈F.filter (fun e=>c∈e):=zMF.2 ⟨b,zI0 c {y}⟩
 have d:(F.erase {c,y}).filter (fun e=>c∈e) =(F.filter fun e=>c∈e).erase {c,y}:= by
  ext e;simp only[zMF,zME,and_left_comm,and_assoc]
 rw[d,zCE f];have:=zCP.2 ⟨{c,y},f⟩;omega
open Finset in
private lemma qq4 (a : Fin 4 → Fin 8)
 (hadj : ∀ i : Fin 4, a i ≠ a ⟨(i.1 + 1) % 4, zMT _ (by omega)⟩)
 (my : ∀ i : Fin 4, a i ≠ a ⟨(i.1 + 2) % 4, zMT _ (by omega)⟩)
 (D : Fin 4 → (Fin 4 → F9) → zFS F9) (u : ∀ i f, qV (D i f))
 (gb : ∀ i f1 f2, (∀ j : Fin 4, j.1 < i.1 → f1 j = f2 j) → D i f1 = D i f2) :
 ∃ f : Fin 4 → F9, (∀ i : Fin 4, f i ∈ q0v (q0C (a i) (a ⟨(i.1 + 1) % 4, zMT _ (by omega)⟩))) ∧
  (∀ i : Fin 4, f i ∉ D i f) ∧ (∀ i : Fin 4, Disjoint (f i) (f ⟨(i.1 + 1) % 4, zMT _ (by omega)⟩)) ∧
  (∀ i : Fin 4, f i ≠ f ⟨(i.1 + 2) % 4, zMT _ (by omega)⟩) := by
 have g1:0<4:=(by omega);let b:ℕ→Fin 4:=fun n=>⟨n%4,zMT _ g1⟩
 let W:Fin 4→F9:=fun i=>q0C (a i) (a (b (i.1+1)))
 have gy:∀ i:Fin 4,(W i).card=6:=fun i=>q0j (hadj i);let r:Fin 4→Fin 9:=fun i=>q0H (a (b (i.1+2)))
 have kt:∀ i:Fin 4,(4=4∨i.1≠4-2)→ r i∈W i:=fun i _=>q0o.2 ⟨q0a _,fun h=>my i (q0r h).symm,fun h=> by
  have gk:(⟨((b (i.1+1)).1+1)%4,zMT _ g1⟩:Fin 4)=b (i.1+2):=
   zFE (by dsimp only[b];rw[zMA,Nat.add_assoc])
  exact hadj (b (i.1+1)) (by rw[gk];exact(q0r h).symm)⟩
 have gj:∀ i:Fin 4,r i∉W (b (i.1+1)):=fun i h=> by
  have gk:b ((b (i.1+1)).1+1)=b (i.1+2):=zFE (by dsimp only[b];rw[zMA,Nat.add_assoc])
  exact(q0o.1 h).2.2 (by dsimp only[r];rw[gk])
 let z0:Fin 4→F9:=fun _=>∅;have kc:q0H (a 2)∈W 0:=kt 0 (zIL rfl);have r4:((W 0).erase
  (q0H (a 2))).erase (q0H (a 3))⊆(W 0).erase (q0H (a 2)):=zEB _ _
 have pc:4≤(((W 0).erase (q0H (a 2))).erase (q0H (a 3))).card:= by
  have h1:((W 0).erase (q0H (a 2))).card=5:=(by rw[zCE kc,gy 0]);have:=card_erase_le (s:=(W
   0).erase (q0H (a 2))) (a:=q0H (a 3))
  by_cases hm:q0H (a 3)∈(W 0).erase (q0H (a 2))<;>[(rw[zCE hm];omega);(rw[zEN hm];omega)]
 rcases qY (S:=((W 0).erase (q0H (a 2))).erase (q0H (a 3))) kc r4
  (lt_of_le_of_lt ((u 0 z0).2.2.1 (q0H (a 2))) (lt_of_lt_of_le (by omega:2<4) pc))
  with⟨x0,jd,j5,ma⟩;let f0:F9:={q0H (a 2),x0};let z1:Fin 4→F9:=fun i=>if i=0 then f0 else ∅;have
  kx:q0H (a 2)∉W 1:=gj 0
 have rm:(W 1\f0).card≥5:= by
  have:=qs (q0d.1 j5).2 (fun h=>kx (h (by simp)));rw[gy 1] at this;omega
 have k4:q0H (a 3)∈W 1\f0:= by
  refine zMD.2 ⟨kt 1 (zIL rfl),?_⟩;simp only[f0,zMI,zMS,not_or];exact⟨fun h=>hadj 2 (q0r h).symm,
   fun h=>(zME.1 jd).1 h.symm⟩
 have pu:3≤(((W 1\f0).erase (q0H (a 3))).erase (q0H (a 0))).card:= by
  have h1:((W 1\f0).erase (q0H (a 3))).card≥4:=(by rw[zCE k4];omega)
  by_cases hm:q0H (a 0)∈(W 1\f0).erase (q0H (a 3))<;>[(rw[zCE hm];omega);(rw[zEN hm];omega)]
 rcases qY (S:=((W 1\f0).erase (q0H (a 3))).erase (q0H (a 0))) k4 (zEB _ _)
  (lt_of_le_of_lt ((u 1 z1).2.2.1 (q0H (a 3))) (lt_of_lt_of_le (by omega:2<3) pu))
  with⟨x1,ra,ju,rr⟩;let f1:F9:={q0H (a 3),x1};let z2:Fin 4→F9:=fun i=>if i=0 then f0 else if
  i=1 then f1 else ∅;have m5:q0H (a 3)∉W 2:=gj 1
 have jm:5≤(W 2\f1).card:= by
  have:=qs (q0d.1 ju).2 (fun h=>m5 (h (by simp)));rw[gy 2] at this;omega
 have p9:q0H (a 0)∈W 2\f1:= by
  refine zMD.2 ⟨kt 2 (zIL rfl),?_⟩;simp only[f1,zMI,zMS,not_or];exact⟨fun h=>hadj 3 (q0r h).symm,
   fun h=>(zME.1 ra).1 h.symm⟩
 rcases qP p9 (F:=insert f0 (D 2 z2)) (by have:=qZ (u 2 z2) f0 (q0H (a 0));omega) with⟨x2,_,jr,jv⟩
 simp only[zMI,not_or] at jv;let f2:F9:={q0H (a 0),x2};let z3:Fin 4→F9:=fun i=>if i=0 then f0 else
  if i=1 then f1 else if i=2 then f2 else ∅;have m4:4≤(W 3\f0).card:=
  (by have:=q05 (A:=W 3) (B:=f0);rw[gy 3,(q0d.1 j5).2] at this;omega);have p8:q0H (a 0)∉W 3\f0:=
  fun h=>gj 2 (zMD.1 h).1;have pk:3≤((W 3\f0)\f2).card:=zLT (zSR2 m4 1) (qs (q0d.1 jr).2 (fun h=>
  p8 (h (zI0 _ _))));obtain⟨T,kw,ms⟩:=zEX pk;obtain⟨f3,m9,ru⟩:=qd ms (u 3 z3);have j8:f3∈q0v ((W
  3\f0)\f2):=q0d.2 ⟨(q0d.1 m9).1.trans kw,(q0d.1 m9).2⟩;let f:Fin 4→F9:=fun i=>if i.1=0 then
  f0 else if i.1=1 then f1 else if i.1=2 then f2 else f3
 have jp:f1≠f3:=fun h=> by
  have hm:q0H (a 3)∈W 3:=(zSB2 ((zSB2 ((q0d.1 j8).1 (h ▸ by simp[f1])))));exact(q0o.1 hm).2.1 rfl
 have q2:Disjoint f0 f1:=disjoint_sdiff_self_right.mono_right (q0d.1 ju).1;have pj:Disjoint f1 f2:=
  disjoint_sdiff_self_right.mono_right (q0d.1 jr).1;have pm:Disjoint f2 f3:=
  disjoint_sdiff_self_right.mono_right (q0d.1 j8).1;have ps:Disjoint f3 f0:=
  disjoint_sdiff_self_left.mono_left ((q0d.1 j8).1.trans zSB2);refine⟨f,fun i=>?_,fun i=>?_,fun i=>
  ?_,fun i=>?_⟩
 · fin_cases i<;>dsimp only
   · exact j5
   · exact q0d.2 ⟨(q0d.1 ju).1.trans zSB2,(q0d.1 ju).2⟩
   · exact q0d.2 ⟨(q0d.1 jr).1.trans zSB2,(q0d.1 jr).2⟩
   · exact q0d.2 ⟨((q0d.1 j8).1.trans zSB2).trans zSB2,(q0d.1 j8).2⟩
 next=>
  fin_cases i
  · change f 0∉D 0 f;rwa[gb 0 f z0 (fun j hj=>(Nat.not_lt_zero j.1 hj).elim)]
  · change f 1∉D 1 f;rwa[gb 1 f z1 (fun j hj=> by obtain rfl:j=0:=zFE (by omega);rfl)]
  · change f 2∉D 2 f;rw[gb 2 f z2 (fun j hj=> by
     rcases(show j=0∨j=1 by simp only[zFX];omega) with rfl|rfl<;>rfl)];exact jv.2
  · change f 3∉D 3 f;rwa[gb 3 f z3 (fun j hj=> by
     rcases(show j=0∨j=1∨j=2 by simp only[zFX];omega) with rfl|rfl|rfl<;>rfl)]
 · fin_cases i<;>dsimp only
   · exact q2
   · exact pj
   · exact pm
   · exact ps
 · fin_cases i<;>dsimp only
   · exact zNY2 jv.1
   · exact jp
   · exact jv.1
   · exact jp.symm
open Finset in
private lemma qq {k : ℕ} (hk : 4 ≤ k) (a : Fin k → Fin 8) (hadj : ∀ i : Fin k, a i ≠ a ⟨(i.1 +
 1) % k, zMT _ (by omega)⟩) (my : ∀ i : Fin k, (k = 4 ∨ i.1 ≠ k - 2) → a i ≠ a ⟨(i.1 + 2) % k,
 zMT _ (by omega)⟩) (D : Fin k → (Fin k → F9) → zFS (F9)) (u : ∀ i f, qV (D i f)) (gb : ∀ i f1 f2,
 (∀ j : Fin k, j.1 < i.1 → f1 j = f2 j) → D i f1 = D i f2) : ∃ f : Fin k → F9, (∀ i : Fin k,
 f i ∈ q0v (q0C (a i) (a ⟨(i.1 + 1) % k, zMT _ (by omega)⟩))) ∧ (∀ i : Fin k, f i ∉ D i f) ∧
 (∀ i : Fin k, Disjoint (f i) (f ⟨(i.1 + 1) % k, zMT _ (by omega)⟩)) ∧ (∀ i : Fin k, f i ≠
 f ⟨(i.1 + 2) % k, zMT _ (by omega)⟩) := by
 have g1:0<k:=(by omega);let b:ℕ→Fin k:=fun n=>⟨n%k,zMT _ g1⟩;let W:Fin k→F9:=fun i=>q0C (a i) (a
  (b (i.1+1)));have gy:∀ i:Fin k,(W i).card=6:=fun i=>q0j (hadj i);let r:Fin k→Fin 9:=fun i=>q0H (a
  (b (i.1+2)))
 have kt:∀ i:Fin k,(k=4∨i.1≠k-2)→ r i∈W i:=fun i hi=> by
  refine q0o.2 ⟨q0a _,fun h=>my i hi (q0r h).symm,fun h=>?_⟩
  have gk:(⟨((b (i.1+1)).1+1)%k,zMT _ g1⟩:Fin k)=b (i.1+2):=
   zFE (by dsimp only[b];rw[zMA,Nat.add_assoc]);exact hadj (b (i.1+1)) (by rw[gk];exact(q0r h).symm)
 have gj:∀ i:Fin k,r i∉W (b (i.1+1)):=fun i h=> by
  have gk:b ((b (i.1+1)).1+1)=b (i.1+2):=zFE (by dsimp only[b];rw[zMA,Nat.add_assoc]);exact(q0o.1
   h).2.2 (by dsimp only[r];rw[gk])
 by_cases rb:k=4
 · subst rb;exact qq4 a hadj (fun i=>my i (zIL rfl)) D u gb
 next=>
  have t0:5≤k:=(by omega);let v:Fin k:=⟨0,by omega⟩;let i1:Fin k:=⟨1,by omega⟩;let l:Fin k:=
   ⟨k-1,by omega⟩;let d:Fin k:=⟨k-2,by omega⟩;let z:Fin k:=⟨k-3,by omega⟩;let q:Fin 9:=q0H (a l)
  have j6:q∈W v:= by
   have kg:b (l.1+1)=v:=zFE (by dsimp[b,l,v];rw[show k-1+1=k from by omega,zMS3])
   have kd:b (l.1+2)=i1:=zFE (by
    dsimp[b,l,i1];rw[show k-1+2=k+1 from by
     omega,Nat.add_mod_left,
    zML (by omega)]);refine q0o.2 ⟨q0a _,fun h=>?_,fun h=>?_⟩
   · have h':a l≠a (b (l.1+1)):=hadj l;rw[kg] at h';exact h' (q0r h)
   · have h':a l≠a (b (l.1+2)):=my l (zIR (by dsimp[l];omega));have pq:b (v.1+1)=i1:=zFE (zML
      (by dsimp[v];omega));rw[kd] at h';rw[pq] at h;exact h' (q0r h)
  have jt:q∉W l:=fun h=>(q0o.1 h).2.1 rfl
  have j0:q∉W d:=fun h=> by
   have gk:b (d.1+1)=l:=zFE (by
    dsimp[b,d,l];rw[show k-2+1=k-1 from by
     omega,
    zML (by omega)]);exact(q0o.1 h).2.2 (by simp[q,gk])
  let g8:F9:=(if a v=a z then {q0H (a d)} else ∅)∪ (if a v=a d then {q0H (a z)} else ∅)
  have jg:g8.card≤1:= by
   by_cases h1:a v=a z<;>by_cases h2:a v=a d
   · exfalso;have h':a z≠a (b (z.1+1)):=hadj z
     have he:b (z.1+1)=d:=zFE (by
      dsimp[b,z,d];rw[show k-3+1=k-2 from by
       omega,
      zML (by omega)]);rw[he] at h';exact h' (h1.symm.trans h2)
   · simp only[g8,if_pos h1,if_neg h2,union_empty,zCS1,le_rfl]
   · simp only[g8,if_neg h1,if_pos h2,empty_union,zCS1,le_rfl]
   · simp only[g8,if_neg h1,if_neg h2,union_empty,zCE2,Nat.zero_le]
  let z0:Fin k→F9:=fun _=>∅;have jc:∀(A B:F9),A.card-B.card≤(A\B).card:=fun _ _=>q05
  have p5:∃ x0:Fin 9,x0∈(W v).erase q∧x0∉g8∧({q,x0}:F9)∈q0v (W v)∧({q,x0}:F9)∉D v z0∧
   ((r v∈({q,x0}:F9)∧r i1∉({q,x0}:F9))∨({q,x0}:F9)={r v,r i1}∨(r i1∉({q,x0}:F9))∨(q=r i1)):= by
   have kh:((W v).erase q).card=5:=(by rw[zCE j6,gy v])
   by_cases me:r v∈g8
   next=>
    have r6:g8={r v}:=eq_singleton_iff_unique_mem.2 ⟨me,fun y hy=> by
     by_contra r3;have:({y,r v}:F9)⊆g8:=insert_subset_iff.2 ⟨hy,singleton_subset_iff.2 me⟩
     have:=(zCC this).trans jg
     rw[zCR r3] at this;omega⟩;let S:=(W v).erase q\{r v,r i1};have k1:3≤S.card:=(by
     have h1:((W v).erase q).card-({r v,r i1}:F9).card≤S.card:=q05;have h2:({r v,
      r i1}:F9).card≤2:=(zCL _ _).trans (by rw[zCS1]);rw[kh] at h1;exact zLT (by omega) h1)
    rcases qY (S:=S) j6 zSB2 (lt_of_le_of_lt ((u v z0).2.2.1 q) (lt_of_lt_of_le (by omega:2<3) k1))
     with⟨x0,jd,hp,gi⟩;obtain⟨gh,gg⟩:=zMD.1 jd;simp only[zMI,zMS,not_or] at gg;refine⟨x0,
     gh,by simp[r6,gg.1],hp,gi,?_⟩
    by_cases gf:q=r i1<;>[exact zIR (zIR (zIR gf));
     exact zIR (zIR (zIL (by simp[zNY2 gf,zNY2 gg.2])))]
   next=>
    by_cases jk:q=r v
    next=>
     let S:=(W v).erase q\(insert (r i1) g8)
     have k1:3≤S.card:= by
      have h1:((W v).erase q).card-(insert (r i1) g8).card≤S.card:=q05;have h2:(insert (r i1)
       g8).card≤2:=(zCL (r i1) g8).trans (zAR jg 1);rw[kh] at h1;exact zLT (by omega) h1
     rcases qY (S:=S) j6 zSB2 (lt_of_le_of_lt ((u v z0).2.2.1 q) (lt_of_lt_of_le (by omega:2<3) k1))
      with⟨x0,jd,hp,gi⟩;obtain⟨gh,gg⟩:=zMD.1 jd;simp only[zMI,not_or] at gg
     have gf:q≠r i1:= by
      rw[jk];intro he;have h':a (b 2)≠a (b ((b 2).1+1)):=hadj (b 2);have h3:b ((b 2).1+1)=b 3:=zFE
       (by dsimp only[b];rw[zMA]);rw[h3] at h';exact h' (q0r he)
     exact⟨x0,gh,gg.2,hp,gi,zIL ⟨by simp[jk],by simp[gf.symm,zNY2 gg.1]⟩⟩
    next=>
     by_cases gx:({q,r v}:F9)∉D v z0
     next=>
      have m7:r v∈(W v).erase q:=zME.2 ⟨zNY2 jk,kt v (zIR (by dsimp[v];omega))⟩;refine⟨r v,m7,me,qO
       j6 (zOE m7) jk,gx,?_⟩
      by_cases gf:q=r i1
      · exact zIR (zIL (by rw[gf,zCM]))
      · have ph:r v≠r i1:=fun he=>(by
         have h':a (b 2)≠a (b ((b 2).1+1)):=hadj (b 2);have h3:b ((b 2).1+1)=b 3:=
          zFE (by dsimp only[b];rw[zMA]);rw[h3] at h';exact h' (q0r he))
        exact zIL ⟨by simp,by simp[zNY2 gf,zNY2 ph]⟩
     next=>
      rw[zNN] at gx;let S:=(W v).erase q\(insert (r v) (insert (r i1) g8))
      have k1:2≤S.card:= by
       have h1:((W v).erase q).card-(insert (r v) (insert (r i1) g8)).card≤S.card:=q05;have
        h2:(insert (r v) (insert (r i1) g8)).card≤3:=(zCL _ _).trans ((zAR ((zCL _ _).trans (zAR jg
        1)) 1));rw[kh] at h1;exact zLT (by omega) h1
      have mh:(((D v z0).erase {q,r v}).filter fun e=>q∈e).card≤1:= by
       have h1:=q00 gx;have h2:((D v z0).filter (q∈·)).card≤2:=by convert(u v z0).2.2.1 q
       omega
      obtain⟨x0,jd,hp,gi⟩:=qY (S:=S) j6 zSB2 (F:=(D v z0).erase {q,r v}) (by omega);obtain⟨gh,gg⟩:=
       zMD.1 jd;simp only[zMI,not_or] at gg
      have k9:({q,x0}:F9)≠{q,r v}:=fun he=> by
       have hm:x0∈({q,r v}:F9):=(by rw[←he];simp);simp only[zMI,zMS] at hm;exact hm.elim (zME.1
        gh).1 gg.1
      have kl:({q,x0}:F9)∉D v z0:=fun h=>gi (zME.2 ⟨k9,h⟩);refine⟨x0,gh,gg.2.2,hp,kl,?_⟩
      by_cases gf:q=r i1<;>[exact zIR (zIR (zIR gf));
       exact zIR (zIR (zIL (by simp[zNY2 gf,zNY2 gg.2.1])))]
  obtain⟨x0,gh,k5,j5,ma,pf⟩:=p5;let f0:F9:={q,x0};let B:F9:=W l\f0
  have m4:B.card=5:= by
   have h1:B=(W l).erase x0:= by
    ext y;simp only[B,f0,zMD,zMI,zMS,zME,not_or];exact⟨fun ⟨hy,_,mm⟩=>⟨mm,hy⟩,fun ⟨mm,hy⟩=>⟨hy,fun
     h=>jt (h▸hy),mm⟩⟩
   have ky:x0∈W l:=(by
    have ks:=q0o.1 (zOE gh);refine q0o.2 ⟨ks.1,(zME.1 gh).1,?_⟩;have gk:b (l.1+1)=v:=
     zFE (by dsimp[b,l,v];rw[show k-1+1=k from by omega,zMS3]);rw[gk];exact ks.2.1)
   rw[h1,zCE ky,gy l]
  have k3:(q0C (a z) (a d)).erase q\B≠∅:= by
   by_contra py;have ka:(q0C (a z) (a d)).erase q⊆B:=sdiff_eq_empty_iff_subset.1 py
   have kn:({q0H (a v),x0}:F9)⊆{q0H (a z),q0H (a d)}:= by
    intro y hy;by_contra ml;simp only[zMI,zMS,not_or] at ml
    have ki:y≠0∧y≠q:= by
     simp only[zMI,zMS] at hy;obtain rfl|rfl:=hy
     · refine⟨q0a _,fun h=>?_⟩;have gk:b (l.1+1)=v:=zFE
        (by dsimp[b,l,v];rw[show k-1+1=k from by omega,zMS3]);have h':a l≠a (b (l.1+1)):=hadj
        l;rw[gk] at h';exact h' (q0r h).symm
     · exact⟨(q0o.1 (zOE gh)).1,(zME.1 gh).1⟩
    have mj:y∈(q0C (a z) (a d)).erase q:=zME.2 ⟨ki.2,q0o.2 ⟨ki.1,ml.1,ml.2⟩⟩;have pz:=zMD.1 (ka mj)
    simp only[zMI,zMS] at hy;obtain rfl|rfl:=hy
    · have gk:b (l.1+1)=v:=zFE (by dsimp[b,l,v];rw[show k-1+1=k from by omega,zMS3]);have:=(q0o.1
       pz.1).2.2;rw[gk] at this;exact this rfl
    · exact pz.2 (by simp[f0])
   have h1:=kn (zI0 _ _);have h2:=kn (zI1 (zS0 x0));have ku:q0H (a v)≠x0:=zNY2 (q0o.1 (zOE gh)).2.1
   simp only[zMI,zMS,q0r.eq_iff] at h1 h2
   rcases h1 with h1|h1<;>rcases h2 with rfl|rfl
   · exact ku (zCA q0H h1)
   · exact k5 (zUL2 _ (by simp[h1]))
   · exact k5 (zUR2 _ (by simp[h1]))
   · exact ku (zCA q0H h1)
  let State (m:ℕ) (hm:m≤k-3) (g:Fin k→F9):Prop:=let im:Fin k:=⟨m,by omega⟩
   let kf:Fin k:=⟨(m+1)%k,zMT _ g1⟩
   (r im∈g im∧(r kf∉g im∨m=k-3))∨(g im={r im,r kf}∧m<k-3)∨(r kf∉g im∧(m=0∨∀ hm1:1≤m,¬(r kf∈g ⟨m-1,by
    omega⟩∧g ⟨m-1,by omega⟩⊆W kf))∧m<k-3)∨
   (m=0∧q=r i1)∨(m=k-3∧¬g im⊆B∧∀ hm1:1≤m,¬g ⟨m-1,by omega⟩⊆W d)
  have kv:∀ m:ℕ,(hm:m≤k-3)→∃ g:Fin k→F9,g v=f0∧(∀ j:Fin k,j.1≤m→ g j∈q0v (W j))∧(∀ j:Fin k,j.1≤m→ g
   j∉D j g)∧(∀(j:ℕ) (hj:j<m),Disjoint (g ⟨j,by omega⟩) (g ⟨j+1,by omega⟩))∧(∀(j:ℕ) (hj:j+1<m),g
   ⟨j,by omega⟩≠g ⟨j+2,by omega⟩)∧State m hm g:= by
   intro m hm
   induction m with
   | zero=>
     let g0:Fin k→F9:=fun j=>if j=v then f0 else ∅;have h8:g0 v=f0:=(by simp[g0])
     refine⟨g0,h8,fun j hj=>?_,fun j hj=>?_,fun j hj=> by omega,
      fun j hj=> by omega,?_⟩
     · have:j=v:=zFE (by dsimp[v];omega);subst this;simpa [h8] using j5
     · have:j=v:=zFE (by dsimp[v];omega);subst this;rw[h8,gb v g0 z0 (fun t
        ht=> by dsimp[v] at ht;omega)];exact ma
     · dsimp only[State];have px:(⟨0,by omega⟩:Fin k)=v:=rfl;have pa:(⟨(0+1)%k,zMT _ g1⟩:Fin k)=i1:=
        zFE (by simp[i1,zML (by omega:1<k)]);rw[px,pa,h8];obtain h|h|h|h:=pf<;>[exact zIL ⟨h.1,zIL
        h.2⟩;exact zIR (zIL ⟨h,by omega⟩); exact zIR (zIR (zIL ⟨h,zIL rfl,by omega⟩));exact zIR (zIR
        (zIR (zIL ⟨rfl,h⟩)))]
   | succ n ih=>
     obtain⟨g,h8,je,p2,hz,kr,ji⟩:=ih (by omega);let jn:Fin k:=⟨n,by omega⟩;let p:Fin k:=
      ⟨n+1,by omega⟩;let j2:Fin k:=⟨(n+2)%k,zMT _ g1⟩;have kb:(⟨(n+1)%k,zMT _ g1⟩:Fin k)=p:=zFE
      (by simp[p,zML (by omega:n+1<k)]);have jl:b (jn.1+1)=p:=kb;have r0:b (p.1+1)=j2:=rfl;let
      U:F9:=W p\g jn;let rt:F9→Prop:=fun _=>True;let F:zFS (F9):=if h:1≤n then insert (g
      ⟨n-1,by omega⟩) (D p g) else D p g;have ke:(g jn).card=2:=(q0d.1 (je jn
      (by dsimp[jn];omega))).2;have rx:4≤U.card:=
      (by have:=q05 (A:=W p) (B:=g jn);rw[gy p,ke] at this;omega);have kk:r p∈W p:=kt p (zIR
      (by dsimp[p];omega))
     have j9:∀ c:Fin 9,(F.filter fun e=>c∈e).card≤3:=fun c=> by
      dsimp only[F];split_ifs with jz
      · exact qZ (u p g) _ c
      · exact((u p g).2.2.1 c).trans (by omega)
     have qm:F.card≤5:= by
      dsimp only[F];split_ifs with jz
      · exact(zCL _ _).trans (by have:=(u p g).2.1;omega)
      · exact(u p g).2.1.trans (by omega)
     have mz:∃ e∈q0v U,e∉F∧((r p∈e∧(r j2∉e∨n+1=k-3))∨(e={r p,r j2}∧n+1<k-3)∨(r j2∉e∧¬(r j2∈g jn∧g
      jn⊆W j2)∧n+1<k-3)∨(n+1=k-3∧¬e⊆B∧¬g jn⊆W d)):= by
      dsimp only[State] at ji;rw[kb] at ji;obtain⟨j4,jj⟩ | ⟨jq,mw⟩ | ⟨jj,mx,mw⟩ | ⟨rc,gf⟩|⟨rp,_,
       _⟩:=ji
      next=>
       have pb:5≤U.card:= by
        have mt:¬g jn⊆W p:=fun hs=>gj jn (by rw[jl];exact hs j4)
        have:=qs ke mt;rw[gy p] at this;omega
       have gp:r p∈U:=zMD.2 ⟨kk,jj.resolve_right (by omega)⟩
       have g5:r p≠r j2:=fun he=> by
        have h1:a (b (p.1+2))≠a (b ((b (p.1+2)).1+1)):=hadj _
        have h2:b ((b (p.1+2)).1+1)=b (j2.1+2):=zFE (by
         dsimp only[b,p,j2]
         rw[zMA,show n+1+2+1=(n+2)+2 from by
          omega,
          zMA]);rw[h2] at h1;exact h1 (q0r he)
       by_cases gl:r j2∈U∧({r p,r j2}:F9)∉F
       · refine⟨{r p,r j2},qO gp gl.1 g5,gl.2,?_⟩
         by_cases hlt':n+1<k-3<;>[exact zIR (zIL ⟨rfl,hlt'⟩);exact zIL ⟨zI0 _ _,zIR (by omega)⟩]
       next=>
        by_cases gq:r j2∉U
        · rcases qP gp (F:=F) (by have:=j9 (r p);omega) with⟨x,hx,hp,gc⟩;have gn:x≠r j2:=fun h=>gq
           (h▸zOE hx);exact⟨{r p,x},hp,gc,zIL ⟨zI0 _ _,zIL (by simp[zNY2 g5,zNY2 gn])⟩⟩
        next=>
         rw[zNN] at gq;have p7:({r p,r j2}:F9)∈F:=(by by_contra hn;exact gl ⟨gq,hn⟩)
         let S:=(U.erase (r p)).erase (r j2);have k1:3≤S.card:=
          (by rw[zCE (zME.2 ⟨g5.symm,gq⟩),zCE gp];omega)
         have r2:((F.erase {r p,r j2}).filter fun e=>r p∈e).card≤2:= by
          have h1:=q00 p7;have h2:=j9 (r p);omega
         obtain⟨x,hx,hp,gc⟩:=qY (S:=S) gp (zEB _ _) (F:=F.erase {r p,r j2}) (by omega);have gn:x≠r
          j2:=(zME.1 hx).1
         have k6:({r p,x}:F9)≠{r p,r j2}:=fun he=> by
          have hm:x∈({r p,r j2}:F9):=(by rw[←he];simp);simp only[zMI,zMS] at hm;exact hm.elim
           (zME.1 (zOE hx)).1 gn
         exact⟨{r p,x},hp,fun h=>gc (zME.2 ⟨k6,h⟩),zIL ⟨zI0 _ _,zIL (by simp[zNY2 g5,zNY2 gn])⟩⟩
      next=>
       have pb:5≤U.card:= by
        have mt:¬g jn⊆W p:=fun hs=>gj jn (by rw[jl];exact hs (by rw[jq];exact zI0 _ _))
        have:=qs ke mt;rw[gy p] at this;omega
       by_cases hlt':n+1<k-3
       next=>
        let V:=U.erase (r j2)
        have mv:4≤V.card:= by
         dsimp only[V];by_cases hm:r j2∈U<;>[(rw[zCE hm];omega);(rw[zEN hm];omega)]
        have r5:6≤V.card.choose 2:=Nat.choose_le_choose 2 mv;obtain⟨e,p4,gc⟩:=qi (S:=V) (F:=F)
         (by omega);have hh:e∈q0v U:=q0d.2 ⟨(q0d.1 p4).1.trans (zEB _ _),(q0d.1 p4).2⟩;have jb:r
         j2∉e:=fun h=>zNE2 (r j2) U ((q0d.1 p4).1 h)
        have p1:r j2∉g jn:= by
         rw[jq];simp only[zMI,zMS,not_or];refine⟨fun he=>?_,fun he=>?_⟩
         · have h1:a (b (n+2))≠a (b ((b (n+2)).1+2)):=my (b (n+2)) (zIR (by
            dsimp only[b];rw[zML (by omega:n+2<k)];omega));have h2:b ((b (n+2)).1+2)=b (j2.1+2):=
            zFE (by simp only[b,j2,zMA]);rw[h2] at h1;exact h1 (q0r he).symm
         · have h1:a (b (p.1+2))≠a (b ((b (p.1+2)).1+1)):=hadj _
           have h2:b ((b (p.1+2)).1+1)=b (j2.1+2):=zFE (by
            dsimp only[b,p,j2]
            rw[zMA,show n+1+2+1=(n+2)+2 from by
             omega,
             zMA]);rw[h2] at h1;exact h1 (q0r he).symm
        exact⟨e,hh,gc,zIR (zIR (zIL ⟨jb,fun ⟨h,_⟩=>p1 h,hlt'⟩))⟩
       · have mo:n+1=k-3:=(by omega);have mi:p=z:=zFE (by dsimp[p,z];omega)
         have pe:r jn=q0H (a d):= by
          dsimp only[r];congr 2;apply zFE;dsimp only[b,jn,d];rw[show
           n+2=k-2 from by omega,zML (by omega)]
         have m8:r p=q:= by
          dsimp only[r,q];congr 2;apply zFE;dsimp only[b,p,l];rw[show
           n+1+2=k-1 from by omega,zML (by omega)]
         have pg:U=(q0C (a z) (a d)).erase q:= by
          have pv:W p=q0C (a z) (a d):= by
           dsimp only[W];rw[mi];congr 2;apply zFE;dsimp only[b,z,d];rw[show
            k-3+1=k-2 from by omega,zML (by omega)]
          dsimp only[U];rw[pv,jq,pe,m8];ext y;simp only[zMD,zMI,zMS,zME,not_or,q0o];exact⟨fun ⟨h1,
           h2,h3⟩=>⟨h3,h1.1,h1.2.1,h2⟩,fun ⟨h3,h0,h1,h2⟩=>⟨⟨h0,h1,h2⟩,h2,h3⟩⟩
         obtain⟨w,hw⟩:=nonempty_iff_ne_empty.2 (pg▸k3);obtain⟨rj,pt⟩:=zMD.1 hw;rcases qP rj (F:=
          F) (by have:=j9 w;omega) with⟨y,_,hp,gc⟩;exact⟨{w,y},hp,gc,zIR (zIR (zIR ⟨mo,fun hs=>pt
          (hs (zI0 w {y})),fun hs=>j0 (hs (by rw[jq,m8];exact zI1 (zS0 q)))⟩))⟩
      · have gp:r p∈U:=zMD.2 ⟨kk,jj⟩
        have g5:r p≠r j2:=fun he=> by
         have h1:a (b (p.1+2))≠a (b ((b (p.1+2)).1+1)):=hadj _
         have h2:b ((b (p.1+2)).1+1)=b (j2.1+2):=zFE (by
          dsimp only[b,p,j2]
          rw[zMA,show n+1+2+1=(n+2)+2 from by
           omega,
           zMA]);rw[h2] at h1;exact h1 (q0r he)
        have hr:∀ e∈q0v U,r p∈e→e∉D p g→e∉F:= by
         intro e hh r9 gi;dsimp only[F];split_ifs with jz
         · simp only[zMI,not_or];refine⟨?_,gi⟩;rintro rfl;exact(mx.resolve_left (by omega)) jz
            ⟨r9,(q0d.1 hh).1.trans zSB2⟩
         · exact gi
        by_cases gl:r j2∈U∧({r p,r j2}:F9)∉D p g
        · have hp:=qO gp gl.1 g5;refine⟨{r p,r j2},hp,hr _ hp (by simp) gl.2,?_⟩
          by_cases hlt':n+1<k-3<;>[exact zIR (zIL ⟨rfl,hlt'⟩);exact zIL ⟨zI0 _ _,zIR (by omega)⟩]
        next=>
         by_cases gq:r j2∉U
         · rcases qP gp (F:=D p g) (by
            have:((D p g).filter (r p∈·)).card≤2:=by convert(u p g).2.2.1 (r p)
            omega) with⟨x,hx,hp,gi⟩;have
            gn:x≠r j2:=fun h=>gq (h▸zOE hx);exact⟨{r p,x},hp,hr _ hp (by simp) gi,
            zIL ⟨zI0 _ _,zIL (by simp[zNY2 g5,zNY2 gn])⟩⟩
         next=>
          rw[zNN] at gq;have gx:({r p,r j2}:F9)∈D p g:=(by by_contra hn;exact gl ⟨gq,hn⟩)
          let S:=(U.erase (r p)).erase (r j2);have k1:2≤S.card:=
           (by rw[zCE (zME.2 ⟨g5.symm,gq⟩),zCE gp];omega)
          have mh:(((D p g).erase {r p,r j2}).filter fun e=>r p∈e).card≤1:= by
           have h1:=q00 gx;have h2:((D p g).filter (r p∈·)).card≤2:=by convert(u p g).2.2.1 (r p)
           omega
          obtain⟨x,hx,hp,gi⟩:=qY (S:=S) gp (zEB _ _) (F:=(D p g).erase {r p,r j2}) (by omega);have
           gn:x≠r j2:=(zME.1 hx).1
          have k6:({r p,x}:F9)≠{r p,r j2}:=fun he=> by
           have hm:x∈({r p,r j2}:F9):=(by rw[←he];simp);simp only[zMI,zMS] at hm;exact hm.elim
            (zME.1 (zOE hx)).1 gn
          have kl:({r p,x}:F9)∉D p g:=fun h=>gi (zME.2 ⟨k6,h⟩)
          exact⟨{r p,x},hp,hr _ hp (by simp) kl,
           zIL ⟨zI0 _ _,zIL (by simp[zNY2 g5,zNY2 gn])⟩⟩
      next=>
       subst rc;have t4:6≤k:=(by
        by_contra h5;have md:k=5:=(by omega);have pr:=q0r gf;have h3:a ⟨3,by omega⟩≠a (b ((⟨3,
         by omega⟩:Fin k).1+1)):=hadj ⟨3,by omega⟩;have kg:b (i1.1+2)=⟨3,by omega⟩:=
         zFE (by simp[b,i1,md]);have kd:b ((⟨3,by omega⟩:Fin k).1+1)=l:=zFE (by simp[b,l,md]);
         rw[kd] at h3;exact h3 (by rw[←kg];exact pr.symm))
       let V:=U.erase (r j2)
       have mv:3≤V.card:= by
        dsimp only[V];by_cases hm:r j2∈U<;>[(rw[zCE hm];omega);(rw[zEN hm];omega)]
       obtain⟨T,kw,ms⟩:=zEX mv;obtain⟨e,mq,gi⟩:=qd ms (u p g);have hh:e∈q0v U:=q0d.2 ⟨(q0d.1
        mq).1.trans (kw.trans (zEB _ _)),(q0d.1 mq).2⟩;have gc:e∉F:=(by simp[F,gi]);have jb:r j2∉e:=
        fun h=>zNE2 (r j2) U (kw ((q0d.1 mq).1 h))
       have ja:¬g jn⊆W j2:= by
        have q1:g jn=f0:=h8;rw[q1];intro hs;have rn:r i1∈W j2:=gf▸hs (by simp[f0])
        exact gj i1 (by
         have:b (i1.1+1)=j2:=zFE (by simp[b,i1,j2])
         rwa[this])
       exact⟨e,hh,gc,zIR (zIR (zIL ⟨jb,fun ⟨_,hs⟩=>ja hs,by omega⟩))⟩
      · omega
     obtain⟨e,hh,gc,pn⟩:=mz;let g':Fin k→F9:=fun j=>if j=p then e else g j;have g4:∀ j:Fin k,j.1≤n→
      g' j=g j:=fun j hj=>if_neg (fun h=> by subst h;dsimp[p] at hj;omega);have gz:g' p=e:=
      if_pos rfl
     have gi:e∉D p g':= by
      rw[gb p g' g (fun j hj=>g4 j (by dsimp[p] at hj;omega))];dsimp
       only[F] at gc;split_ifs at gc with jz
      · exact(not_or.1 (by simpa using gc)).2
      · exact gc
     refine⟨g',by
      rw[g4 v (by dsimp[v];omega),h8],
      fun j hj=>?_,fun j hj=>?_,fun j hj=>?_,fun j hj=>?_,?_⟩
     · by_cases hq:j.1≤n
       · rw[g4 j hq];exact je j hq
       · have:j=p:=zFE (by dsimp[p];omega);subst this;rw[gz];exact q0d.2 ⟨(q0d.1 hh).1.trans zSB2,
          (q0d.1 hh).2⟩
     · by_cases hq:j.1≤n<;>[(rw[g4 j hq,gb j g' g (fun t ht=>g4 t (by omega))];exact p2 j hq);
        (have:j=p:=zFE (by dsimp[p];omega);subst this;rwa[gz])]
     · by_cases hq:j<n
       · rw[g4 ⟨j,by omega⟩ (by dsimp;omega),g4 ⟨j+1,by omega⟩ (by dsimp;omega)];exact hz j hq
       · have:j=n:=(by omega);subst this;change Disjoint (g' jn) (g' p);rw[g4 jn
          (by dsimp[jn];omega),gz];exact disjoint_sdiff_self_right.mono_right (q0d.1 hh).1
     next=>
      by_cases hq:j+1<n
      · rw[g4 ⟨j,by omega⟩ (by dsimp;omega),g4 ⟨j+2,by omega⟩ (by dsimp;omega)];exact kr j hq
      · have:j=n-1:=(by omega);have jz:1≤n:=(by omega);have pd:(⟨j+2,by omega⟩:Fin k)=p:=zFE
         (by dsimp[p];omega);rw[g4 ⟨j,by omega⟩ (by dsimp;omega),pd,gz];dsimp only[F] at gc;rw[zD1
         jz] at gc;intro gk;apply gc;rw[←gk];have:(⟨j,by omega⟩:Fin k)=⟨n-1,by omega⟩:=zFE
         (by dsimp;omega);rw[this];exact zI0 _ _
     next=>
      dsimp only[State];change (r p∈g' p∧(r j2∉g' p∨n+1=k-3))∨_;rw[gz];obtain h|h|⟨h1,h2,h3⟩|⟨h1,h2,
       h3⟩:=pn
      · exact zIL h
      · exact zIR (zIL h)
      · refine zIR (zIR (zIL ⟨h1,zIR fun _=>?_,h3⟩));change ¬(r j2∈g' jn∧g' jn⊆W j2);rw[g4 jn
         (by dsimp[jn];omega)];exact h2
      · refine zIR (zIR (zIR (zIR ⟨h1,h2,fun _=>?_⟩)));change ¬g' jn⊆W d;rw[g4 jn
         (by dsimp[jn];omega)];exact h3
  obtain⟨g,h8,je,p2,hz,kr,ji⟩:=kv (k-3) le_rfl;let h9:Fin k:=⟨k-4,by omega⟩;let U2:F9:=W d\g z
  have m1:¬g z⊆B∧∃ e1∈q0v U2,e1∉insert (g h9) (D d g)∧
   ∃ e2∈q0v U2,e2∉insert (g h9) (D d g)∧Disjoint e1 e2:= by
   dsimp only[State] at ji;have p6:(⟨(k-3+1)%k,zMT _ g1⟩:Fin k)=d:=zFE (by
    dsimp only[d];rw[show k-3+1=k-2 from by omega,zML (by omega)]);rw[p6] at ji;obtain⟨j4,_⟩|⟨_,
    mw⟩|⟨_,_,mw⟩|⟨h0,_⟩|⟨_,hb,hnsW2'⟩:=ji
   next=>
    have r8:r z=q:= by
     dsimp only[r,q];congr 2;apply zFE;dsimp only[b,z,l];rw[show
      k-3+2=k-1 from by omega,zML (by omega)]
    rw[r8] at j4;have hb:¬g z⊆B:=fun hs=>jt (zMD.1 (hs j4)).1;have ja:¬g z⊆W d:=fun hs=>j0 (hs j4)
    have jm:5≤U2.card:= by
     have:=qs (q0d.1 (je z (by dsimp[z];omega))).2 ja;rw[gy d] at this;omega
    have rg:(insert (g h9) (D d g)).card≤5:=(zCL _ _).trans (by have:=(u d g).2.1;omega);exact⟨hb,
     qw jm rg⟩
   · omega
   · omega
   · omega
   next=>
    have jm:4≤U2.card:= by
     have:=q05 (A:=W d) (B:=g z);rw[gy d,(q0d.1 (je z (by dsimp[z];omega))).2] at this;omega
    obtain⟨e1,ho,h6,e2,hg,h7,hd⟩:=qv jm (u d g);have mb:∀ e∈q0v U2,e≠g h9:=fun e he h=>(hnsW2'
     (by omega)) ((h▸(q0d.1 he).1).trans zSB2);exact⟨hb,e1,ho,by
      simp[h6,mb e1 ho],
     e2,hg,by simp[h7,mb e2 hg],hd⟩
  obtain⟨hb,e1,ho,h6,e2,hg,h7,rh⟩:=m1;simp only[zMI,not_or] at h6 h7;let pl:Fin k→F9:=fun j=>if
   j=d then e1 else g j;let t2:Fin k→F9:=fun j=>if j=d then e2 else g j
  have rk:∀ e:F9,D l (fun j=>if j=d then e else g j) =
   if e=e1 then D l pl else D l (fun j=>if j=d then e else g j):= by
   intro e;split_ifs with h<;>simp[pl,h]
  have rq:(g i1).card=2:=(q0d.1 (je i1 (by dsimp[i1];omega))).2
  have m2:∃ e∈q0v U2,e∉D d g∧e≠g h9∧∃ g7∈q0v (B\e),g7∉D l (fun j=>if j=d then e else g j)∧
   g7≠g i1∧g7≠g z:= by
   have k8:∀ e∈q0v U2,e∉D d g→e≠g h9→4≤(B\e).card→∃ g7∈q0v (B\e),g7∉D l (fun j=>if j=d then e else
    g j)∧g7≠g i1∧g7≠g z:= by
    intro e _ _ _ h4;let D':=D l (fun j=>if j=d then e else g j);have r5:6≤(B\e).card.choose 2:=
     Nat.choose_le_choose 2 h4;have rz:(insert (g i1) D').card≤5:=(zCL _ _).trans (zAR (u l (fun j=>
     if j=d then e else g j)).2.1 1);rcases qi (S:=B\e) (F:=insert (g i1) D') (by omega) with
     ⟨g7,gd,gc⟩;simp only[zMI,not_or] at gc;exact⟨g7,gd,gc.2,gc.1,fun h=>hb ((h▸(q0d.1 gd).1).trans
     zSB2)⟩
   by_cases m0:¬e1⊆B
   · rcases k8 e1 ho h6.2 h6.1 (by have:=qs (q0d.1 ho).2 m0;omega) with⟨g7,hf⟩;exact⟨e1,ho,h6.2,
      h6.1,g7,hf⟩
   next=>
    rw[zNN] at m0
    by_cases m3:¬e2⊆B
    · rcases k8 e2 hg h7.2 h7.1 (by have:=qs (q0d.1 hg).2 m3;omega) with⟨g7,hf⟩;exact⟨e2,hg,h7.2,
       h7.1,g7,hf⟩
    next=>
     rw[zNN] at m3
     have jy:¬(g i1⊆B\e1∧g i1⊆B\e2):=fun ⟨k7,p3⟩=> by
      have ka:g i1⊆B\(e1∪e2):=fun x hx=>zMD.2 ⟨(zMD.1 (k7 hx)).1,fun hu=>(zMU2.1 hu).elim (zMD.1
       (k7 hx)).2 (zMD.1 (p3 hx)).2⟩
      have ry:(B\(e1∪e2)).card=1:= by
       rw[zCD2 (union_subset m0 m3),m4,zCU2 rh,(q0d.1 ho).2,(q0d.1 hg).2]
      have:=zCC ka;omega
     have m6:∀ e∈q0v U2,e∉D d g→e≠g h9→e⊆B→¬g i1⊆B\e→∃ g7∈q0v (B\e),
      g7∉D l (fun j=>if j=d then e else g j)∧g7≠g i1∧g7≠g z:= by
      intro e he _ _ rd r7;have rf:(B\e).card=3:=(by rw[zCD2 rd,m4,(q0d.1 he).2]);obtain⟨g7,gd,gi⟩:=
       qd rf (u l _);exact⟨g7,gd,gi,fun h=>r7 (h▸(q0d.1 gd).1),fun h=>hb ((h▸(q0d.1 gd).1).trans
       zSB2)⟩
     by_cases k7:g i1⊆B\e1
     · obtain⟨g7,hf⟩:=m6 e2 hg h7.2 h7.1 m3 (fun p3=>jy ⟨k7,p3⟩);exact⟨e2,hg,h7.2,h7.1,g7,hf⟩
     · obtain⟨g7,hf⟩:=m6 e1 ho h6.2 h6.1 m0 k7;exact⟨e1,ho,h6.2,h6.1,g7,hf⟩
  obtain⟨mp,jw,ri,mn,pp,js,mr,mg,mf⟩:=m2;let f:Fin k→F9:=fun j=>if j=l then pp else if j=d then
   mp else g j
  have ga:∀ j:Fin k,j.1≤k-3→f j=g j:=fun j hj=> by
   simp only[f];rw[if_neg (fun h=> by subst h;dsimp[l] at hj;omega),
    if_neg (fun h=> by subst h;dsimp[d] at hj;omega)]
  have ha:f d=mp:= by
   have p0:d≠l:=fun h=>(by have hv:k-2=k-1:=zCA Fin.val h;omega);simp only[f,if_neg p0,↓reduceIte]
  have gd:f l=pp:=if_pos rfl;refine⟨f,fun i=>?_,fun i=>?_,fun i=>?_,fun i=>?_⟩
  next=>
   by_cases hi:i.1≤k-3
   · rw[ga i hi];exact je i hi
   · by_cases hl:i.1=k-2
     · have:i=d:=zFE hl;subst this;rw[ha];exact q0d.2 ⟨(q0d.1 jw).1.trans zSB2,(q0d.1 jw).2⟩
     · have:i=l:=zFE (by dsimp[l];omega);subst this;rw[gd];exact q0d.2 ⟨((q0d.1 js).1.trans
        zSB2).trans zSB2,(q0d.1 js).2⟩
  next=>
   by_cases hi:i.1≤k-3
   · rw[ga i hi,gb i f g (fun j hj=>ga j (by omega))];exact p2 i hi
   next=>
    by_cases hl:i.1=k-2
    · have:i=d:=zFE hl;subst this;rwa[ha,gb d f g (fun j hj=>ga j (by dsimp[d] at hj;omega))]
    · have:i=l:=zFE (by dsimp[l];omega);subst this
      rw[gd,gb l f (fun j=>if j=d then mp else g j) fun j hj=> by
       dsimp[f];rw[if_neg (fun h=> by subst h;simp at hj)]];exact mr
  next=>
   by_cases hi:i.1<k-3
   · have ko:(⟨(i.1+1)%k,zMT _ g1⟩:Fin k)=⟨i.1+1,by omega⟩:=zFE (zML (by omega));rw[ko,ga i
      (by omega),ga ⟨i.1+1,by omega⟩ (by dsimp;omega)];exact hz i.1 hi
   next=>
    by_cases kp:i.1=k-3
    · have h1:i=z:=zFE kp;have h2:(⟨(i.1+1)%k,zMT _ g1⟩:Fin k)=d:=zFE (by
       change (i.1+1)%k=k-2
       rw[kp,show k-3+1=k-2 from by omega,zML (by omega)]);rw[h2,h1,ga z le_rfl,ha];exact
       disjoint_sdiff_self_right.mono_right (q0d.1 jw).1
    next=>
     by_cases hl:i.1=k-2
     · have h1:i=d:=zFE hl;have h2:(⟨(i.1+1)%k,zMT _ g1⟩:Fin k)=l:=zFE (by
        change (i.1+1)%k=k-1
        rw[hl,show k-2+1=k-1 from by omega,zML (by omega)]);rw[h2,h1,ha,gd];exact
        disjoint_sdiff_self_right.mono_right (q0d.1 js).1
     · have km:i.1=k-1:=(by omega);have h1:i=l:=zFE km
       have h2:(⟨(i.1+1)%k,zMT _ g1⟩:Fin k)=v:=zFE (by
        change (i.1+1)%k=0
        rw[km,show k-1+1=k from by omega,zMS3]);rw[h2,h1,gd,ga v (Nat.zero_le _),h8];exact
        disjoint_sdiff_self_left.mono_left ((q0d.1 js).1.trans zSB2)
  next=>
   by_cases hi:i.1+1<k-3
   · have ko:(⟨(i.1+2)%k,zMT _ g1⟩:Fin k)=⟨i.1+2,by omega⟩:=zFE (zML (by omega));rw[ko,ga i
      (by omega),ga ⟨i.1+2,by omega⟩ (by dsimp;omega)];exact kr i.1 hi
   next=>
    by_cases po:i.1=k-4
    · have h1:i=h9:=zFE po;have h2:(⟨(i.1+2)%k,zMT _ g1⟩:Fin k)=d:=zFE (by
       change (i.1+2)%k=k-2
       rw[po,show k-4+2=k-2 from by omega,zML (by omega)]);rw[h2,h1,ga h9 (by dsimp[h9];omega),
       ha];exact mn.symm
    next=>
     by_cases kp:i.1=k-3
     · have h1:i=z:=zFE kp;have h2:(⟨(i.1+2)%k,zMT _ g1⟩:Fin k)=l:=zFE (by
        change (i.1+2)%k=k-1
        rw[kp,show k-3+2=k-1 from by omega,zML (by omega)]);rw[h2,h1,ga z le_rfl,gd];exact mf.symm
     next=>
      by_cases hl:i.1=k-2
      · have h1:i=d:=zFE hl;have h2:(⟨(i.1+2)%k,zMT _ g1⟩:Fin k)=v:=zFE (by
         change (i.1+2)%k=0
         rw[hl,show k-2+2=k from by omega,zMS3]);rw[h2,h1,ha,ga v (Nat.zero_le _),h8];intro
         gk;apply j0;exact zSB2 ((q0d.1 jw).1 (gk▸zI0 q {x0}))
      · have km:i.1=k-1:=(by omega);have h1:i=l:=zFE km
        have h2:(⟨(i.1+2)%k,zMT _ g1⟩:Fin k)=i1:=zFE (by
         change (i.1+2)%k=1
         rw[km,show k-1+2=k+1 from by
          omega,Nat.add_mod_left,
          zML (by omega)]);rw[h2,h1,gd,ga i1 (by dsimp[i1];omega)];exact mg
open Finset SimpleGraph in
private lemma qe {A : Type*} [zFT A] [zDQ A] (H : zSG A) [zRL H.Adj] {d : ℕ} (_hd : 1 ≤
 d) (S : zFS A) (r : A) (hr : r ∈ S) (gj : ∀ (u : A) (l : u ∈ S),
 (H.induce (S : Set A)).Reachable ⟨u, l⟩ ⟨r, hr⟩) (c0 : A → Fin d) (gr : ∀ ⦃u v : A⦄, u ∉ S →
 v ∉ S → H.Adj u v → c0 u ≠ c0 v) (gx : ∀ u ∈ S, u ≠ r → H.degree u ≤
 d) (gs : ((univ.filter fun v => H.Adj r v ∧ v ∉ S).image c0).card + (S.filter fun v =>
 H.Adj r v).card < d) : ∃ c : A → Fin d, (∀ u ∉ S, c u = c0 u) ∧ ∀ ⦃u v : A⦄, H.Adj u v → c u ≠
 c v := by
 let b:(u:A)→u∈S→ℕ:=fun u l=>(zID3 H (S:Set A)).dist ⟨u,l⟩ ⟨r,hr⟩
 have gq:∀(u:A) (l:u∈S),u≠r→∃(w:A) (hw:w∈S),H.Adj u w∧b w hw<b u l:= by
  intro u l g4;obtain⟨p,hp⟩:=(gj u l).exists_walk_length_eq_dist
  cases p with
  | nil=>exact(g4 rfl).elim
  | @cons _ w _ hadj q=>
    refine⟨w.1,w.2,hadj,?_⟩;have hq:b w.1 w.2≤q.length:=SimpleGraph.dist_le q;have gh:q.length+1=b
     u l:=hp;exact Nat.lt_of_le_of_lt hq (gh▸Nat.lt_succ_self q.length)
 have h3:∀ m:ℕ,∀ T:zFS A,T⊆S→(∀(u:A) (l:u∈S),u∉T→∀(w:A) (hw:w∈S),b w hw<b u l→w∉T)→T.card=m→
  ∃ c:A→Fin d,(∀ u∉T,c u=c0 u)∧∀⦃u v:A⦄,u∉S\T→v∉S\T→H.Adj u v→c u≠c v:= by
  intro m
  induction m with
  | zero=>
    intro T _ _ hTm;rw[card_eq_zero.1 hTm];exact⟨c0,fun _ _=>rfl,fun u v l hv hadj=>gr
     (by simpa using l) (by simpa using hv) hadj⟩
  | succ n ih=>
    intro T hTS gp hTm;obtain⟨u0,gz⟩:=zCP.1 (by omega:0<T.card)
    have g6:∃(u:A) (l:u∈T),∀(w:A) (hw:w∈T),b u (hTS l)≤b w (hTS hw):= by
     let gn:=T.attach.image fun x=>b x.1 (hTS x.2);have h7:gn.Nonempty:=⟨b u0 (hTS gz),zIG _
      (mem_attach _ ⟨u0,gz⟩)⟩;obtain⟨⟨u,l⟩,_,g2⟩:=zMG.1 (min'_mem gn h7);exact⟨u,l,fun w hw=>
      g2▸min'_le gn _ (zIG _ (mem_attach _ ⟨w,hw⟩))⟩
    obtain⟨u,g9,gf⟩:=g6;let T':=T.erase u;have gd:T'⊆S:=(zEB u T).trans hTS
    have ga:∀(x:A) (hx:x∈S),x∉T'→∀(w:A) (hw:w∈S),b w hw<b x hx→w∉T':= by
     intro x hx hc w hw gy h5;have gb:w∈T:=zOE h5
     by_cases t:x=u<;>[(subst t;exact zNL.2 (gf w gb) gy);
      (have h9:x∉T:=fun h=>hc (zME.2 ⟨t,h⟩);exact gp x hx h9 w hw gy gb)]
    rcases ih T' gd ga (by rw[zCE g9];omega) with⟨c,k,g⟩;let j:zFS (Fin d):=(univ.filter fun v=>
     H.Adj u v∧v∉S\T').image c
    have gv:j.card<d:= by
     by_cases g4:u=r
     next=>
      subst g4
      have g3:j⊆(univ.filter fun v=>H.Adj u v∧v∉S).image c0∪
       (S.filter fun v=>H.Adj u v).image c:= by
       intro gk g7;obtain⟨v,hv,rfl⟩:=zMG.1 g7;obtain⟨hadj,gi⟩:=(zMF.1 hv).2
       by_cases gg:v∈S<;>[exact zUR2 _ (zIG c (zMF.2 ⟨gg,hadj⟩));
        (rw[k v (fun h=>gg (gd h))];exact zUL2 _ (zIG c0 (zMF.2 ⟨zMU _,hadj,gg⟩)))]
      calc
       j.card
       ≤((univ.filter fun v=>H.Adj u v∧v∉S).image c0).card +((S.filter fun v=>H.Adj u v).image
        c).card:=(zCC g3).trans (zKL _ _)
       _≤((univ.filter fun v=>H.Adj u v∧v∉S).image c0).card +(S.filter fun v=>H.Adj u v).card:=
        Nat.add_le_add_left zGL _
       _<d:=gs
     next=>
      obtain⟨w,hb,gl,h4⟩:=gq u (hTS g9) g4;have gw:w∉T:=fun gb=>zNL.2 (gf w gb) h4;have gm:w∈S\T':=
       zMD.2 ⟨hb,fun h=>gw (zOE h)⟩
      have g3:univ.filter (fun v=>H.Adj u v∧v∉S\T') ⊂ zNB H u:= by
       refine⟨fun v hv=>(zNF _ _ _).2 (zMF.1 hv).2.1,fun h=>?_⟩;exact(zMF.1 (h ((zNF _ _ _).2
        gl))).2.2 gm
      calc
       j.card
       ≤(univ.filter fun v=>H.Adj u v∧v∉S\T').card:=zGL
       _<(zNB H u).card:=zCT g3
       _=H.degree u :=rfl
       _≤d :=gx u (hTS g9) g4
    have h1:0<((univ:zFS (Fin d))\j).card:=(by rw[zCD2 (zSU _),zCU,zFF];omega);obtain⟨gk,g7⟩:=zCP.1
     h1;have g5:gk∉j:=(zMD.1 g7).2;let c':A→Fin d:=fun v=>if v=u then gk else c v;refine⟨c',fun v
     gi=>?_,fun x y hx hy hadj=>?_⟩
    · dsimp only[c'];rw[if_neg (fun h:v=u=>gi (h▸g9)),k v (fun h=>gi (zOE h))]
    next=>
     have f:∀ z:A,z≠u→z∉S\T→z∉S\T':=fun z h8 hz h=> by
      obtain⟨ha,hznT'⟩:=zMD.1 h;exact hz (zMD.2 ⟨ha,fun h6=>hznT' (zME.2 ⟨h8,h6⟩)⟩)
     by_cases t:x=u
     · subst t;have g0:y≠x:=hadj.ne.symm;simp only[c',if_pos rfl,if_neg g0];intro g2;apply
        g5;rw[g2];exact zIG c (zMF.2 ⟨zMU _,hadj,f y g0 hy⟩)
     · by_cases g0:y=u
       · subst g0;simp only[c',if_neg t,if_pos rfl];intro g2;apply g5;rw[←g2];exact zIG c (zMF.2
          ⟨zMU _,hadj.symm,f x t hx⟩)
       · simp only[c',if_neg t,if_neg g0];exact g (f x t hx) (f y g0 hy) hadj
 obtain⟨c,k,g⟩:=h3 S.card S Subset.rfl (fun _ l hnu=>(hnu l).elim) rfl;rw[sdiff_self] at g;exact⟨c,
  k,fun u v hadj=>g (zNE u) (zNE v) hadj⟩
open Finset SimpleGraph in
private lemma qI {A : Type*} [zDQ A] (H : zSG A) [zRL H.Adj] (S : zFS A) : (H.induce (S : Set
 A)).Connected ↔ S.Nonempty ∧ ∀ (u : A) (g : u ∈ S) (v : A) (f : v ∈ S),
 (H.induce (S : Set A)).Reachable ⟨u, g⟩ ⟨v, f⟩ := by
 classical
 refine⟨fun h=>?_,fun ⟨⟨r,d⟩,c⟩=>{preconnected:=fun a b=>c a.1 a.2 b.1 b.2,nonempty:=⟨⟨r,d⟩⟩}⟩
 obtain⟨⟨r,d⟩⟩:=h.nonempty;exact⟨⟨r,d⟩,fun u g v f=>h.preconnected ⟨u,g⟩ ⟨v,f⟩⟩
open Finset SimpleGraph in
private lemma qC {α : Type*} [zDQ α] (H : zSG α) [zRL H.Adj] {A D : zFS α} {r : α} (j : r ∈ A \ D)
 (c : ∀ x ∈ D, ∀ y ∈ A, H.Adj x y → y ∈ D ∨ y =
 r) {a b : α} (u : a ∈ A \ D) (v : b ∈ A \ D) (hr : (H.induce (A : Set α)).Reachable ⟨a,
 (zMD.1 u).1⟩ ⟨b, (zMD.1 v).1⟩) : (H.induce ((A \ D : zFS α) : Set α)).Reachable ⟨a, u⟩ ⟨b, v⟩ := by
 classical
 have t:∀{x y:(A:Set α)} (p:(zID3 H (A:Set α)).Walk x y),(l:y.1∈A\D)→(x.1∈D→(zID3 H ((A\D:zFS α):Set
  α)).Reachable ⟨r,j⟩ ⟨y.1,l⟩)∧(∀ n:x.1∈A\D,
   (zID3 H ((A\D:zFS α):Set α)).Reachable ⟨x.1,n⟩ ⟨y.1,l⟩):= by
  intro x y p
  induction p with
  | nil=>intro l;exact⟨fun g=>((zMD.1 l).2 g).elim,fun _=>zRR _⟩
  | @cons x z y hadj q ih=>
    intro l;obtain⟨m,d⟩:=ih l;refine⟨fun g=>?_,fun n=>?_⟩
    · obtain f|hzu:=c x.1 g z.1 z.2 hadj<;>[exact m f;(subst hzu;exact d j)]
    next=>
     by_cases f:z.1∈D
     · have w:x.1=r:= by
        obtain g|h:=c z.1 f x.1 x.2 hadj.symm<;>[exact((zMD.1 n).2 g).elim;exact h]
       have:(⟨x.1,n⟩:((A\D:zFS α):Set α))=⟨r,j⟩:=zSX w;rw[this];exact m f
     · have hz:z.1∈A\D:=zMD.2 ⟨z.2,f⟩;have k:(zID3 H ((A\D:zFS α):Set α)).Adj ⟨x.1,n⟩ ⟨z.1,hz⟩:=hadj
       exact k.reachable.trans (d hz)
 exact(t hr.some v).2 u
open Finset SimpleGraph in
private lemma qj {α : Type*} [zFT α] [zDQ α] (H : zSG α) [zRL H.Adj] {d : ℕ} (hd : 3 ≤
 d) (gg : H.Connected) (hw : ∀ v : α, H.degree v = d) (hm : ∃ u v : α, u ≠ v ∧
 ¬ H.Adj u v) (g4 : ∀ v : α, (H.induce ((zUE v : zFS α) : Set α)).Connected) : ∃ x y z : α,
 H.Adj x y ∧ H.Adj y z ∧ x ≠ z ∧ ¬ H.Adj x z ∧
 (H.induce (((zUE x).erase z : zFS α) : Set α)).Connected := by
 classical
 have jw:4≤Fintype.card α:= by
  obtain⟨v⟩:=gg.nonempty;have h1:=H.degree_lt_card_verts v;have h2:=hw v;omega
 let r:α→α→zFS α→Prop:=fun y w C=>y≠w∧C.Nonempty∧C ⊂ (zUE y).erase w∧∀ a∈C,∀ b∈(zUE y).erase w,H.Adj
  a b→b∈C
 have j:∀ y w:α,y≠w→¬(zID3 H (((zUE y).erase w:zFS α):Set α)).Connected→∃ C:zFS α,r y w C:= by
  intro y w g9 j5;let S:=(zUE y).erase w;have ku:2≤S.card:=
   (by rw[zCE (zME.2 ⟨g9.symm,zMU _⟩),zCE (zMU _),zCU];omega);obtain⟨a,k⟩:=zCP.1 (by omega:0<S.card)
  let C:=S.filter fun b=>∃ hb:b∈S,(zID3 H (S:Set α)).Reachable ⟨a,k⟩ ⟨b,hb⟩;have kd:a∈C:=zMF.2 ⟨k,k,
   zRR _⟩;have h0:C ⊂ S:=⟨filter_subset _ _,fun h=>j5 ((qI H S).2
   ⟨⟨a,k⟩,fun u hu v hv=> by
    obtain⟨_,gr⟩:=(zMF.1 (h hu)).2;obtain⟨_,ki⟩:=(zMF.1 (h hv)).2
    exact gr.symm.trans ki⟩)⟩;refine⟨C,g9,⟨a,kd⟩,h0,fun u hu v hv hadj=>?_⟩;obtain⟨kt,gr⟩:=(zMF.1
   hu).2;exact zMF.2 ⟨hv,hv,gr.trans (Adj.reachable (G:=zID3 H (S:Set α)) hadj)⟩
 by_cases h3:∀ a b:α,a≠b→(zID3 H (((zUE a).erase b:zFS α):Set α)).Connected
 · obtain⟨u,v,ke,jh⟩:=hm;obtain⟨p,hp⟩:=(gg.preconnected u v).exists_path_of_dist;have kh:1<H.dist u
    v:=(gg.preconnected u v).one_lt_dist_of_ne_of_not_adj ke jh;obtain⟨x,y,z,k8,hz,hf,hk⟩:=
    Walk.exists_adj_adj_not_adj_ne hp.2 kh;exact⟨x,y,z,k8,hz,hk,hf,h3 x z hk⟩
 next=>
  have j0:∃ n:ℕ,∃ y w:α,∃ C:zFS α,r y w C∧C.card=n:= by
   by_contra jq;refine h3 fun a b k0=>?_;by_contra j5;obtain⟨C,hC⟩:=j a b k0 j5;exact jq ⟨C.card,a,
    b,C,hC,rfl⟩
  let n0:=Nat.find j0;obtain⟨y,w,C1,⟨g9,jb,h8,g7⟩,h6⟩:=Nat.find_spec j0;have jt:∀ a b:α,∀ C:zFS α,r
   a b C→C1.card≤C.card:=fun a b C hC=>h6▸Nat.find_min' j0 ⟨a,b,C,hC,rfl⟩;have c:∀ u∈C1,u≠y∧u≠w:=
   fun u hu=>(by have:=h8.1 hu;simp only[zME] at this;exact⟨this.2.1,this.1⟩)
  have h5:∃ x∈C1,H.Adj y x:= by
   by_contra hy;obtain⟨a,k⟩:=jb;have kl:a∈zUE w:=zME.2 ⟨(c a k).2,zMU _⟩;have jx:y∈zUE w:=zME.2 ⟨g9,
    zMU _⟩;have hr:=(g4 w).preconnected ⟨a,kl⟩ ⟨y,jx⟩
   have gb:∀{p q:((zUE w:zFS α):Set α)} (_:(zID3 H ((zUE w:zFS α):Set α)).Walk p q),
    p.1∈C1→q.1∈C1:= by
    intro p q wk;induction wk with
    | nil=>exact id
    | @cons p s q hadj _ ih=>
      intro je;have h4:s.1≠y:=fun h=>hy ⟨p.1,je,h▸hadj.symm⟩;exact ih (g7 p.1 je s.1 (zME.2 ⟨(zME.1
       s.2).1,zME.2 ⟨h4,zMU _⟩⟩) hadj)
   exact(c y (gb hr.some k)).1 rfl
  obtain⟨x,g2,ji⟩:=h5
  have g6:∀(t:α) (ht:t∈C1.erase x),(zID3 H ((insert w (C1.erase x):zFS α):Set α)).Reachable
   ⟨t,zI1 ht⟩ ⟨w,zI0 _ _⟩:= by
   intro t ht;by_contra j2;let A:=insert w (C1.erase x);let D:=(C1.erase x).filter fun b=>∃ hb:b∈A,
    (zID3 H (A:Set α)).Reachable ⟨t,zI1 ht⟩ ⟨b,hb⟩;have jz:t∈D:=zMF.2 ⟨ht,zI1 ht,zRR _⟩;have
    hj:y≠x:=ji.ne
   have j4:D⊆(zUE y).erase x:=fun b hb=> by
    have gw:=zME.1 (zMF.1 hb).1;exact zME.2 ⟨gw.1,zME.2 ⟨(c b gw.2).1,zMU _⟩⟩
   have gv:w∈(zUE y).erase x∧w∉D:=⟨zME.2 ⟨fun h=>(c x g2).2 h.symm,zME.2 ⟨g9.symm,zMU _⟩⟩,fun h=>(c
    w (zME.1 (zMF.1 h).1).2).2 rfl⟩
   have j1:r y x D:=⟨hj,⟨t,jz⟩,
    ⟨j4,fun h=>gv.2 (h gv.1)⟩,fun u hu v hv hadj=> by
     obtain⟨kk,kw,gr⟩:=(zMF.1 hu);have jd:=(zME.1 kk).2;have gp:v≠y:=(zME.1 (zME.1 hv).2).1;have
      km:v≠x:=(zME.1 hv).1
     by_cases h7:v=w
     · subst h7;exact(j2 (gr.trans (Adj.reachable (G:=zID3 H (A:Set α)) hadj))).elim
     · have gj:v∈C1:=g7 u jd v (zME.2 ⟨h7,zME.2 ⟨gp,zMU _⟩⟩) hadj;have gn:v∈C1.erase x:=zME.2
        ⟨km,gj⟩
       exact zMF.2 ⟨gn,zI1 gn,gr.trans (Adj.reachable (G:=zID3 H (A:Set α)) hadj)⟩⟩
   have h0:D.card<C1.card:=(zCC (filter_subset _ _)).trans_lt (card_erase_lt_of_mem g2);exact zNL.2
    (jt y x D j1) h0
  let R:=((zUE y).erase w)\C1;have jr:R.Nonempty:=nonempty_iff_ne_empty.2 fun h=>h8.2
   (sdiff_eq_empty_iff_subset.1 h)
  have hn:∀ a∈R,∀ b∈(zUE y).erase w,H.Adj a b→b∈R:= by
   intro a k b hb hadj;exact zMD.2 ⟨hb,fun k6=>(zMD.1 k).2 (g7 b k6 a (zMD.1 k).1 hadj.symm)⟩
  let gd:α→zFS α→Prop:=fun u D=>u∈insert w R∧D.Nonempty∧D⊆R∧u∉D∧∀ a∈D,∀ b:α,H.Adj a b→b∈D∨b=y∨b=u
  have ho:∃ m:ℕ,∃ u:α,∃ D:zFS α,gd u D∧D.card=m:=⟨R.card,w,R,⟨zI0 w R,jr,Subset.rfl,
   fun h=>(zME.1 (zMD.1 h).1).1 rfl,fun a k b hadj=> by
    by_cases hg:b=y
    · exact zIR (zIL hg)
    · by_cases jj:b=w
      · exact zIR (zIR jj)
      · exact zIL (hn a k b (zME.2 ⟨jj,zME.2 ⟨hg,zMU _⟩⟩) hadj)⟩,
   rfl⟩
  obtain⟨u0,D0,⟨g5,j6,g3,gf,gc⟩,gz⟩:=Nat.find_spec ho;have hx:∀ u D,gd u D→D0.card≤D.card:=fun u D
   h=>gz▸Nat.find_min' ho ⟨u,D,h,rfl⟩;have jo:u0≠y:=
   (by obtain rfl|h:=zMI.1 g5<;>[exact g9.symm;exact(zME.1 (zME.1 (zMD.1 h).1).2).1])
  have hc:∃ z∈D0,H.Adj y z:= by
   by_contra hy;obtain⟨a,k⟩:=j6;have ka:a∈zUE u0:=zME.2 ⟨fun h=>gf (h▸k),zMU _⟩;have k3:y∈zUE u0:=
    zME.2 ⟨jo.symm,zMU _⟩;have hr:=(g4 u0).preconnected ⟨a,ka⟩ ⟨y,k3⟩
   have gb:∀{p q:((zUE u0:zFS α):Set α)} (_:(zID3 H ((zUE u0:zFS α):Set α)).Walk p q),
    p.1∈D0→q.1∈D0:= by
    intro p q wk;induction wk with
    | nil=>exact id
    | @cons p s q hadj _ ih=>
      intro jc;obtain hsD|h4|hsu:=gc p.1 jc s.1 hadj<;>[exact ih hsD;
       exact(hy ⟨p.1,jc,h4▸hadj.symm⟩).elim;exact((zME.1 s.2).1 hsu).elim]
   have kb:=gb hr.some k;exact(zME.1 (zME.1 (zMD.1 (g3 kb)).1).2).1 rfl
  obtain⟨z,gk,hz⟩:=hc
  have g1:∀(t:α) (ht:t∈D0.erase z),(zID3 H ((insert u0 (D0.erase z):zFS α):Set α)).Reachable
   ⟨t,zI1 ht⟩ ⟨u0,zI0 _ _⟩:= by
   intro t ht;by_contra j2;let A:=insert u0 (D0.erase z);let D:=(D0.erase z).filter fun b=>∃ hb:b∈A,
    (zID3 H (A:Set α)).Reachable ⟨t,zI1 ht⟩ ⟨b,hb⟩
   have hh:gd z D:=⟨zI1 (g3 gk),⟨t,zMF.2 ⟨ht,zI1 ht,zRR _⟩⟩,(filter_subset _ _).trans ((zEB _
    _).trans g3),fun h=>(zME.1 (zMF.1 h).1).1 rfl,fun a k b hadj=> by
     obtain⟨kn,ks,jp⟩:=zMF.1 k;obtain ko|hg|hbu:=gc a (zME.1 kn).2 b hadj
     · by_cases jl:b=z
       · exact zIR (zIR jl)
       · have gw:b∈D0.erase z:=zME.2 ⟨jl,ko⟩;exact zIL (zMF.2 ⟨gw,zI1 gw,jp.trans (Adj.reachable
          (G:=zID3 H (A:Set α)) hadj)⟩)
     · exact zIR (zIL hg)
     · subst hbu
       exact(j2 (jp.trans (Adj.reachable (G:=zID3 H (A:Set α)) hadj))).elim⟩
   have h0:D.card<D0.card:=(zCC (filter_subset _ _)).trans_lt (card_erase_lt_of_mem gk);exact zNL.2
    (hx z D hh) h0
  have j8:x∉R:=fun h=>(zMD.1 h).2 g2;have he:z∈R:=g3 gk;have hk:x≠z:=fun h=>j8 (h▸he);have
   hf:¬H.Adj x z:=fun hadj=>(zMD.1 he).2 (g7 x g2 z (zMD.1 he).1 hadj);let M:=(zUE x).erase z;have
   gy:w∈M:=zME.2 ⟨fun h=>(zME.1 (zMD.1 he).1).1 h.symm,zME.2 ⟨fun h=>(c x g2).2 h.symm,zMU _⟩⟩
  have g0:insert w R\D0⊆M:=fun s hs=> by
   obtain⟨ga,ju⟩:=zMD.1 hs;refine zME.2 ⟨fun h=>ju (h▸gk),zME.2 ⟨fun k9=>?_,zMU _⟩⟩;rw[k9] at ga
   obtain hxw|hxR':=zMI.1 ga<;>[exact(c x g2).2 hxw;exact j8 hxR']
  have l:∀(s:α) (hs:s∈insert w R\D0),(zID3 H (M:Set α)).Reachable ⟨s,g0 hs⟩ ⟨w,gy⟩:= by
   intro s hs;have jg:w∈zUE y:=zME.2 ⟨g9.symm,zMU _⟩
   have h4:s∈zUE y:= by
    obtain rfl|hsR:=zMI.1 (zMD.1 hs).1<;>[exact jg;
     exact zME.2 ⟨(zME.1 (zME.1 (zMD.1 hsR).1).2).1,zMU _⟩]
   have kf:(zID3 H ((insert w R:zFS α):Set α)).Reachable ⟨s,(zMD.1 hs).1⟩ ⟨w,zI0 w R⟩:= by
    have j9:∀{a b:((zUE y:zFS α):Set α)} (_:(zID3 H ((zUE y:zFS α):Set α)).Walk a b),(k:a.1∈insert
     w R)→(zID3 H ((insert w R:zFS α):Set α)).Reachable ⟨a.1,k⟩ ⟨w,zI0 w R⟩∨(∀ hb:b.1∈insert w R,
      (zID3 H ((insert w R:zFS α):Set α)).Reachable ⟨a.1,k⟩ ⟨b.1,hb⟩):= by
     intro a b wk;induction wk with
     | nil=>exact fun _=>zIR fun _=>zRR _
     | @cons a q b hadj _ ih=>
       intro k;obtain haw|haR:=zMI.1 k
       · left;exact(zSX haw:(⟨a.1,k⟩:((insert w R:zFS α):Set α)) =⟨w,zI0 w R⟩)▸zRR _
       next=>
        by_cases ja:q.1=w
        · left;have:(⟨w,zI0 w R⟩:((insert w R:zFS α):Set α)) =⟨q.1,ja▸zI0 w R⟩:=zSX ja.symm
          rw[this];exact Adj.reachable hadj
        · have kp:q.1∈R:=hn a.1 haR q.1 (zME.2 ⟨ja,q.2⟩) hadj;have jk:q.1∈insert w R:=zI1 kp;have
           jm:(zID3 H ((insert w R:zFS α):Set α)).Adj ⟨a.1,k⟩ ⟨q.1,jk⟩:=hadj;obtain hl|hr':=ih
           jk<;>[exact zIL (jm.reachable.trans hl); exact zIR fun hb=>jm.reachable.trans (hr' hb)]
    rcases j9 ((g4 y).preconnected ⟨s,h4⟩ ⟨w,jg⟩).some (zMD.1 hs).1 with
     hl|hr'<;>[exact hl;exact hr' (zI0 w R)]
   have gh:u0∈insert w R\D0:=zMD.2 ⟨g5,gf⟩;have kg:w∈insert w R\D0:=zMD.2 ⟨zI0 w R,fun h=>(zME.1
    (zMD.1 (g3 h)).1).1 rfl⟩
   have k5:=qC H gh (fun a k b kj hadj=>(gc a k b hadj).imp_right fun h=>h.resolve_left (by
    rintro rfl;obtain hyw'|hyR:=zMI.1 kj
    · exact g9 hyw'
    · exact(zME.1 (zME.1 (zMD.1 hyR).1).2).1 rfl))
    hs kg kf
   exact SimpleGraph.Reachable.map (f:=(⟨fun v=>⟨v.1,g0 v.2⟩,fun h=>h⟩:zID3 H _ →g zID3 H _)) k5
  have gl:∀ v:α,(hv:v∈M)→(zID3 H (M:Set α)).Reachable ⟨v,hv⟩ ⟨w,gy⟩:= by
   have gi:∀ v:α,(hv:v∈M)→v≠y→(zID3 H (M:Set α)).Reachable ⟨v,hv⟩ ⟨w,gy⟩:= by
    intro v hv gp
    by_cases h7:v=w
    · subst h7;exact zRR _
    next=>
     by_cases gj:v∈C1
     · have gn:v∈C1.erase x:=zME.2 ⟨(zME.1 (zME.1 hv).2).1,gj⟩
       have j7:insert w (C1.erase x)⊆M:=fun s hs=> by
        obtain rfl|ga:=zMI.1 hs<;>[exact gy;
         exact zME.2 ⟨fun h=>(zMD.1 he).2 (h▸(zME.1 ga).2),zME.2 ⟨(zME.1 ga).1,zMU _⟩⟩]
       exact SimpleGraph.Reachable.map (f:=(⟨fun t=>⟨t.1,j7 t.2⟩,fun h=>
        h⟩:zID3 H _ →g zID3 H _)) (g6 v gn)
     next=>
      have k1:v∈R:=zMD.2 ⟨zME.2 ⟨h7,zME.2 ⟨gp,zMU _⟩⟩,gj⟩
      by_cases jn:v∈D0
      · have gn:v∈D0.erase z:=zME.2 ⟨(zME.1 hv).1,jn⟩;have gh:u0∈insert w R\D0:=zMD.2 ⟨g5,gf⟩
        have j3:insert u0 (D0.erase z)⊆M:=fun s hs=> by
         obtain rfl|ga:=zMI.1 hs<;>[exact g0 gh;
          exact zME.2 ⟨(zME.1 ga).1,zME.2 ⟨fun h=>j8 (h▸g3 (zME.1 ga).2),zMU _⟩⟩]
        exact(SimpleGraph.Reachable.map (f:=(⟨fun t=>⟨t.1,j3 t.2⟩,fun h=>h⟩:zID3 H _ →g zID3 H _))
         (g1 v gn)).trans (l u0 gh)
      · exact l v (zMD.2 ⟨zI1 k1,jn⟩)
   intro v hv
   by_cases gp:v=y
   next=>
    subst gp
    have js:0<((zNB H v)\{x,z}).card:= by
     have jy:(zNB H v).card=d:=(by rw[zCD];exact hw v)
     have kv:(zNB H v).card-({x,z}:zFS α).card≤(zNB H v\{x,z}).card:= by
      have a1:=zCSI (zNB H v) {x,z};have a2:(zNB H v∩{x,z}).card≤({x,z}:zFS α).card:=zCC zIR2;omega
     have h2:({x,z}:zFS α).card≤2:=(zCL x ({z}:zFS α)).trans (by rw[zCS1]);omega
    obtain⟨q,hq⟩:=zCP.1 js;obtain⟨kc,gx⟩:=zMD.1 hq;simp only[zMI,zMS,not_or] at gx;have gu:H.Adj v
     q:=(zNF _ _ _).1 kc;have jv:q∈M:=zME.2 ⟨gx.2,zME.2 ⟨gx.1,zMU _⟩⟩;have k7:(zID3 H (M:Set
     α)).Adj ⟨v,hv⟩ ⟨q,jv⟩:=gu;exact k7.reachable.trans (gi q jv gu.ne.symm)
   · exact gi v hv gp
  exact⟨x,y,z,ji.symm,hz,hk,hf,(qI H M).2 ⟨⟨w,gy⟩,fun u hu v hv=>(gl u hu).trans (gl v hv).symm⟩⟩
open Finset SimpleGraph in
private lemma qW {α : Type*} [zFT α] [zDQ α] (H : zSG α) [zRL H.Adj] {d : ℕ} (hd : 3 ≤
 d) (l : H.Connected) (g1 : ∀ v : α, H.degree v ≤ d) (gc : ∃ u v : α, u ≠ v ∧
 ¬ H.Adj u v) : ∃ c : α → Fin d, ∀ ⦃u v : α⦄, H.Adj u v → c u ≠ c v := by
 classical
 let c0:α→Fin d:=fun _=>⟨0,by omega⟩
 have g9:(∃ r:α,H.degree r<d)→∃ c:α→Fin d,∀⦃u v:α⦄,H.Adj u v→c u≠c v:= by
  rintro⟨r,hr⟩;rcases qe H (by omega) univ r (zMU r)
   (fun u _=>SimpleGraph.Reachable.map (f:=(⟨fun x=>⟨x,zMU x⟩,fun h=>h⟩:H →g zID3 H _))
    (l.preconnected u r))
   c0 (fun _ _ h=>(h (zMU _)).elim) (fun u _ _=>g1 u)
   (by
    have h1:(univ.filter fun v=>H.Adj r v∧v∉(univ:zFS α))=∅:=(by simp)
    have h2:((univ:zFS α).filter fun v=>H.Adj r v).card=H.degree r:=(by rw[←zCD];congr 1;ext;simp)
    simp[h2,hr]) with⟨c,_,hc⟩;exact⟨c,hc⟩
 by_cases h9:∃ r:α,H.degree r<d
 · exact g9 h9
 next=>
  have g5:∀ v:α,H.degree v=d:=fun v=>Nat.le_antisymm (g1 v) (zNL.1 fun h=>h9 ⟨v,h⟩)
  by_cases h2:∀ v:α,(zID3 H ((zUE v:zFS α):Set α)).Connected
  next=>
   rcases qj H hd l g5 gc h2 with
    ⟨x,y,z,h8,h6,j3,gm,gh⟩;let S:=(zUE x).erase z;have hk:y∈S:=zME.2 ⟨h6.ne,zME.2 ⟨h8.ne.symm,
    zMU _⟩⟩
   rcases qe H (by omega) S y hk
    (fun u n=>gh.preconnected ⟨u,n⟩ ⟨y,hk⟩) c0
    (fun u v n hv hadj=> by
     have h7:u=x∨u=z:=by by_cases e:u=z<;>[exact zIR e;exact zIL (zNN.1 fun g=>n (zME.2
      ⟨e,zME.2 ⟨g,zMU u⟩⟩))]
     have h5:v=x∨v=z:=by by_cases e:v=z<;>[exact zIR e;exact zIL (zNN.1 fun g=>hv (zME.2
      ⟨e,zME.2 ⟨g,zMU v⟩⟩))]
     rcases h7 with rfl|rfl<;>rcases h5 with rfl|rfl
     · exact(hadj.ne rfl).elim
     · exact(gm hadj).elim
     · exact(gm hadj.symm).elim
     · exact(hadj.ne rfl).elim)
    (fun u _ _=>g1 u)
    (by
     have hA:((univ.filter fun v=>H.Adj y v∧v∉S).image c0).card≤1:= by
      have:(univ.filter fun v=>H.Adj y v∧v∉S).image c0⊆{⟨0,by omega⟩}:= by
       intro a ha;rcases zMG.1 ha with⟨_,_,rfl⟩;simp[c0]
      exact(zCC this).trans (by simp)
     have hB:(S.filter fun v=>H.Adj y v).card+2≤H.degree y:= by
      have gv:Disjoint (S.filter fun v=>H.Adj y v) {x,z}:= by
       rw[zDL];intro v hv gl;have j6:=(zMF.1 hv).1;simp only[S,zME,zMI,zMS] at j6 gl
       rcases gl with rfl|rfl<;>[exact j6.2.1 rfl;exact j6.1 rfl]
      have j:(S.filter fun v=>H.Adj y v)∪{x,z}⊆zNB H y:= by
       intro v hv;obtain h|h:=zMU2.1 hv
       · exact(zNF _ _ _).2 (zMF.1 h).2
       · simp only[zMI,zMS] at h;obtain rfl|rfl:=h<;>[exact(zNF _ _ _).2 h8.symm;
          exact(zNF _ _ _).2 h6]
      have:=zCC j;rw[zCU2 gv,zCR j3,zCD] at this;exact this
     have:=g5 y;omega) with⟨c,_,hc⟩
   exact⟨c,hc⟩
  next=>
   have hj:∃ v:α,¬(zID3 H ((zUE v:zFS α):Set α)).Connected:= by
    by_contra h;exact h2 fun v=>zNN.1 fun hv=>h ⟨v,hv⟩
   obtain⟨v,j5⟩:=hj
   have ho:2≤(zUE v).card:= by
    rw[zCE (zMU v),zCU];have h1:=H.degree_lt_card_verts v;have h2:=g5 v;omega
   obtain⟨a,ha⟩:=zCP.1 (by omega:0<(zUE v).card);let S:=zUE v;let C1:=S.filter fun b=>∃ hb:b∈S,
    (zID3 H (S:Set α)).Reachable ⟨a,ha⟩ ⟨b,hb⟩;have hf:a∈C1:=zMF.2 ⟨ha,ha,zRR _⟩;let C2:=S\C1
   have gp:C2.Nonempty:=nonempty_iff_ne_empty.2 fun hm=>j5 ((qI H S).2 ⟨⟨a,ha⟩,fun u n w hw=> by
    have j:S⊆C1:=sdiff_eq_empty_iff_subset.1 hm;obtain⟨_,h1⟩:=(zMF.1 (j n)).2
    obtain⟨_,h2⟩:=(zMF.1 (j hw)).2
    exact h1.symm.trans h2⟩)
   have m:∀ u∈C1,∀ w∈C2,¬H.Adj u w:=fun u n w hw hadj=> by
    obtain⟨_,j7⟩:=(zMF.1 n).2;have hn:=(zMD.1 hw).1;exact(zMD.1 hw).2 (zMF.2 ⟨hn,hn,j7.trans
     (Adj.reachable (G:=zID3 H (S:Set α)) hadj)⟩)
   have g7:C1∪C2=S:=union_sdiff_of_subset (filter_subset _ _);have hx:v∉C1:=fun h=>(zME.1 (zMF.1
    h).1).1 rfl;have j9:v∉C2:=fun h=>(zME.1 (zMD.1 h).1).1 rfl
   have g3:∀(A B:zFS α),B.Nonempty→Disjoint A B→A∪B=S→v∉A→(∀ u∈A,∀ w∈B,¬H.Adj u w)→
    ∃ c:α→Fin d,∀⦃u w:α⦄,u∈insert v A→w∈insert v A→H.Adj u w→c u≠c w:= by
    intro A B ⟨uB,j0⟩ hAB hU hvA g8
    have gq:∀(u:α) (n:u∈A),(zID3 H ((insert v A:zFS α):Set α)).Reachable ⟨u,zI1 n⟩ ⟨v,zI0 v A⟩:= by
     intro u n
     have gs:∀{p q:α} (_:H.Walk p q),(hp:p∈A)→(zID3 H ((insert v A:zFS α):Set α)).Reachable
      ⟨p,zI1 hp⟩ ⟨v,zI0 v A⟩∨q∈A:= by
      intro p q wk;induction wk with
      | nil=>exact fun hp=>zIR hp
      | @cons p s q hadj _ ih=>
        intro hp
        by_cases g4:s=v
        · left;have:(⟨v,zI0 v A⟩:((insert v A:zFS α):Set α)) =⟨s,g4▸zI0 v A⟩:=zSX g4.symm
          rw[this];exact Adj.reachable hadj
        · rcases zMU2.1 (by rw[hU];exact zME.2 ⟨g4,zMU _⟩) with gd|hsB
          · have j2:(zID3 H ((insert v A:zFS α):Set α)).Adj ⟨p,zI1 hp⟩ ⟨s,zI1 gd⟩:=hadj;exact(ih
             gd).imp_left fun hl=>j2.reachable.trans hl
          · exact(g8 p hp s hsB hadj).elim
     exact(gs (l.preconnected u v).some n).resolve_right hvA
    have gx:∃ w∈B,H.Adj v w:= by
     have gs:∀{p q:α} (_:H.Walk p q),p∈B→(∃ w∈B,H.Adj v w)∨q∈B:= by
      intro p q wk;induction wk with
      | nil=>exact zIR
      | @cons p s q hadj _ ih=>
        intro hp
        by_cases g4:s=v
        · exact zIL ⟨p,hp,g4▸hadj.symm⟩
        · rcases zMU2.1 (by rw[hU];exact zME.2 ⟨g4,zMU _⟩) with gd|hsB<;>[
           exact(g8 s gd p hp hadj.symm).elim;exact ih hsB]
     exact(gs (l.preconnected uB v).some j0).resolve_right fun j4=>(zME.1 (hU▸zUR2 A j4)).1 rfl
    obtain⟨wB,j8,gi⟩:=gx;let G1:=zID3 H ((insert v A:zFS α):Set α)
    have gf:∀ x:((insert v A:zFS α):Set α),G1.degree x≤d:=fun x=> by
     have j:(zNB G1 x).image Subtype.val⊆zNB H x.1:= by
      intro y hy;rcases zMG.1 hy with⟨z,hz,rfl⟩;exact(zNF H _ _).2 (by rw[zNF] at hz;exact hz)
     rw[←zCD,←zCG _ zSV];exact(zCC j).trans (g1 x.1)
    have h3:G1.degree ⟨v,zI0 v A⟩<d:= by
     have j:(zNB G1 ⟨v,zI0 v A⟩).image Subtype.val ⊂ zNB H v:=⟨fun y hy=> by
      obtain⟨z,hz,rfl⟩:=zMG.1 hy
      exact(zNF H _ _).2 (by rw[zNF] at hz;exact hz),fun h=> by
      obtain⟨z,_,gn⟩:=zMG.1 (h ((zNF _ _ _).2 gi));change z.1=_ at gn;obtain h1|hwA:=zMI.1 (gn▸z.2)
      · exact gi.ne h1.symm
      · exact zDL.1 hAB hwA j8⟩
     rw[←zCD,←zCG _ (zSV:zIN Subtype.val)];exact(zCT j).trans_le (g1 v)
    rcases qe G1 (by omega) univ ⟨v,zI0 v A⟩ (zMU _)
     (fun x _=> by
      have hr:zRC2 G1 x ⟨v,zI0 v A⟩:= by
       obtain hxv|hxA:=zMI.1 x.2<;>[exact(zSX hxv:x=⟨v,zI0 v A⟩)▸zRR _;exact gq x.1 hxA]
      exact SimpleGraph.Reachable.map (f:=(⟨fun z=>⟨z,zMU z⟩,fun h=>h⟩:G1 →g zID3 G1 _)) hr)
     (fun _=>⟨0,by omega⟩) (fun _ _ h=>(h (zMU _)).elim)
     (fun x _ _=>gf x)
     (by
      have h1:(univ.filter fun z=>G1.Adj ⟨v,zI0 v A⟩ z∧
      z∉(univ:zFS ((insert v A:zFS α):Set α)))=∅:=filter_eq_empty_iff.2 fun z _ h=>h.2 (zMU z)
      have h2:((univ:zFS ((insert v A:zFS α):Set α)).filter fun z=>G1.Adj ⟨v,zI0 v A⟩ z).card =
       G1.degree ⟨v,zI0 v A⟩:= by
       rw[←zCD];congr 1;ext z;simp only[zMF,zMU,zTA,zNF]
      rw[h1,image_empty,zCE2,zero_add,h2];exact h3) with⟨cg,_,ja⟩
    exact⟨fun u=>if n:u∈insert v A then cg ⟨u,n⟩ else ⟨0,by omega⟩,
     fun u w n hw hadj=> by simp only[zD1 n,zD1 hw];exact ja hadj⟩
   obtain⟨c1,jb⟩:=g3 C1 C2 gp disjoint_sdiff_self_right g7 hx m;rcases g3 C2 C1 ⟨a,
    hf⟩ disjoint_sdiff_self_left (union_comm C2 C1▸g7) j9 (fun u n w hw hadj=>m
    w hw u n hadj.symm) with⟨c2,gr⟩;let σ : Equiv.Perm (Fin d):=Equiv.swap (c2 v) (c1 v);refine⟨fun
    u=>if u∈insert v C1 then c1 u else σ (c2 u),fun u w hadj=>?_⟩
   have k:∀ z:α,z∉insert v C1→z∈C2:=fun z hz=> by
    have gn:z≠v:=fun h=>hz (h▸zI0 v C1);have hq:z∉C1:=fun h=>hz (zI1 h);exact(zMU2.1 (g7.symm▸zME.2
     ⟨gn,zMU _⟩)).resolve_left hq
   by_cases t:u∈insert v C1<;>by_cases g0:w∈insert v C1
   · simp only[if_pos t,if_pos g0];exact jb t g0 hadj
   · have he:=k w g0;obtain rfl|h4:=zMI.1 t
     · simp only[if_pos t,if_neg g0];have:c1 u = σ (c2 u):=(Equiv.swap_apply_left (c2 u) (c1
        u)).symm;rw[this];exact σ.injective.ne (gr (zI0 u C2) (zI1 he) hadj)
     · exact(m u h4 w he hadj).elim
   · have hi:=k u t;obtain rfl|hh:=zMI.1 g0
     · simp only[if_neg t,if_pos g0];have:c1 w = σ (c2 w):=(Equiv.swap_apply_left (c2 w) (c1
        w)).symm;rw[this];exact σ.injective.ne (gr (zI1 hi) (zI0 w C2) hadj)
     · exact(m w hh u hi hadj.symm).elim
   · simp only[if_neg t,if_neg g0];exact σ.injective.ne (gr (zI1 (k u t)) (zI1 (k w g0)) hadj)
open Finset SimpleGraph in
private lemma q3 {V : Type*} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj] (g9 : ∀ v : V, G.degree v =
 3) (gn : ∀ e1 e2 : zS2 V, G.IsBridge e1 → G.IsBridge e2 → e1 = e2) : ∃ M : G.Subgraph,
 M.IsPerfectMatching := by
 classical
 rw[G.tutte];intro u gb;let S:zFS V:=u.toFinset;have he:(S:Set V)=u:=Set.coe_toFinset u;let H:=((⊤
  : G.Subgraph).deleteVerts u).coe;let g:zFS H.ConnectedComponent:=univ.filter fun
  K:H.ConnectedComponent=>Odd (Nat.card K.supp)
 have hq:S.card<g.card:= by
  have h1:u.ncard=S.card:=(by rw[←he,zSC])
  have h2:H.oddComponents.ncard=g.card:= by
   have r:(g:Set H.ConnectedComponent)=H.oddComponents:= by
    ext K;change K∈g↔Odd K.supp.ncard;rw[zMF,and_iff_right (zMU K),← Nat.card_coe_set_eq]
   rw[←r,zSC]
  have j1:u.ncard<H.oddComponents.ncard:=gb;omega
 let d:H.ConnectedComponent→zFS V:=fun K=>univ.filter fun v:V=>∃ hv:v∉u,zCM2 H ⟨v,by simp[hv]⟩=K
 have g0:∀ K1 K2:H.ConnectedComponent,K1≠K2→Disjoint (d K1) (d K2):= by
  intro K1 K2 q;rw[zDL];intro v h1 h2;obtain⟨_,gs⟩:=(zMF.1 h1).2;obtain⟨_,gp⟩:=(zMF.1 h2).2;exact q
   (gs.symm.trans gp)
 have n:∀ K:H.ConnectedComponent,Disjoint (d K) S:= by
  intro K;rw[zDL];intro v hv hS;obtain⟨h8,_⟩:=(zMF.1 hv).2;exact h8 (Set.mem_toFinset.1 hS)
 have m:∀ K:H.ConnectedComponent,∀ x∈d K,∀ y:V,y∉S→G.Adj x y→y∈d K:= by
  intro K x hx y gr hadj;obtain⟨gw,hj⟩:=(zMF.1 hx).2;have g3:y∉u:=fun h=>gr (Set.mem_toFinset.2 h)
  refine zMF.2 ⟨zMU _,g3,?_⟩;rw[←hj];symm;apply ConnectedComponent.sound;have hg:H.Adj
   ⟨x,by simp[gw]⟩ ⟨y,by simp[g3]⟩:=(by simp[H,hadj,gw,g3]);exact hg.reachable
 have gg:∀ K∈g,Odd (d K).card:= by
  intro K hK;have hs:Odd (Nat.card K.supp):=(zMF.1 hK).2
  have r:Nat.card K.supp=(d K).card:= by
   rw[Nat.card_eq_fintype_card];let f:K.supp→((d K:zFS V):Set V):=fun x=>⟨x.1.1,zMF.2 ⟨zMU
    _,by simpa using x.1.2,x.2⟩⟩;have h5:Function.Bijective f:=⟨fun a b h=> by
    have hv:(a.1:V)=(b.1:V):=zCA (fun z:((d K:zFS V):Set V)=>z.1) h
    exact zSX (zSX hv),fun y=> by
    obtain⟨g3,h9⟩:=(zMF.1 y.2).2
    exact⟨⟨⟨y.1,by simp[g3]⟩,h9⟩,zSX rfl⟩⟩;exact(Fintype.card_of_bijective h5).trans (zCC3 (d K))
  rwa[←r]
 let j:H.ConnectedComponent→zFS (V × V):=fun K=>(d K ×ˢ S).filter fun p=>G.Adj p.1 p.2
 have g2:∀ K∈g,Odd (j K).card:= by
  intro K hK;let t:=(d K ×ˢ d K).filter fun p=>G.Adj p.1 p.2
  have hu : ∑ x ∈ d K, G.degree x=t.card+(j K).card := by
   have gd:∀ x∈d K,G.degree x =((d K).filter (G.Adj x)).card+(S.filter (G.Adj x)).card:= by
    intro x hx;rw[←zCU2 (disjoint_filter_filter (n K))]
    have r:(d K).filter (G.Adj x)∪S.filter (G.Adj x)=zNB G x:=(by
     ext y;simp only[zMU2,zMF,mem_neighborFinset];refine⟨fun h=>h.elim And.right And.right,
      fun hadj=>?_⟩;by_cases h3:y∈S<;>[exact zIR ⟨h3,hadj⟩;exact zIL ⟨m K x hx y h3 hadj,hadj⟩])
    rw[r,zCD]
   have h1:t.card = ∑ x ∈ d K, ((d K).filter (G.Adj x)).card := by
    simp only[t,card_filter,sum_product]
   have h2:(j K).card = ∑ x ∈ d K, (S.filter (G.Adj x)).card := by
    simp only[j,card_filter,sum_product]
   rw[h1,h2,← sum_add_distrib];exact sum_congr rfl gd
  have hl : ∑ x ∈ d K, G.degree x=3*(d K).card := by
   rw[sum_congr rfl fun x _=>g9 x,zSC3,zSM2,mul_comm]
  have w:Even t.card:= by
   let G':=zID3 G ((d K:zFS V):Set V)
   have r:t.card = ∑ x:((d K:zFS V):Set V), G'.degree x := by
    have h1:t.card = ∑ x ∈ d K, ((d K).filter (G.Adj x)).card := by
     simp only[t,card_filter,sum_product]
    rw[h1,← sum_coe_sort (d K)];refine sum_congr rfl fun x _=>?_;rw[←zCD,←zCG _ zSV]
    congr 1;ext y
    simp only[zMF,zMG,mem_neighborFinset,Subtype.exists];exact⟨fun ⟨hy,ha⟩=>⟨y,hy,ha,rfl⟩,fun ⟨_,hy,
     ha,rfl⟩=>⟨hy,ha⟩⟩
   rw[r,sum_degrees_eq_twice_card_edges];exact⟨(G'.edgeFinset).card,two_mul _⟩
  obtain⟨a,ha⟩:=gg K hK;obtain⟨b,hb⟩:=w;exact⟨(3*a+1)-b,by omega⟩
 have k:∀ K∈g,(j K).card=1→∃ p∈j K,G.IsBridge s(p.1,p.2):= by
  intro K _ h1;obtain⟨p,hp⟩:=zM1.1 h1;have gl:p∈j K:=(by simp[hp]);obtain⟨g6,hn⟩:=zMF.1 gl
  obtain⟨hi,hk⟩:=mem_product.1 g6;refine⟨p,gl,?_⟩;rw[isBridge_iff];intro g4
  have ga:∀{a b:V} (_:(zDE G {s(p.1,p.2)}).Walk a b),a∈d K→b∈d K:= by
   intro a b wk;induction wk with
   | nil=>exact id
   | @cons a c b hadj _ ih=>
     intro ha;have gx:G.Adj a c:=(zDA.1 hadj).1;have q:s(a,c)≠s(p.1,p.2):=
      (by simpa using (zDA.1 hadj).2)
     by_cases gm:c∈S
     · have hd:(a,c)∈j K:=zMF.2 ⟨mem_product.2 ⟨ha,gm⟩,gx⟩;have:(a,c)=p:=zMS.1 (hp▸hd);exact(q
        (by rw[←this])).elim
     · exact ih (m K a ha c gm gx)
  exact zDL.1 (n K) (ga g4.some hi) hk
 have gc:(g.filter fun K=>(j K).card=1).card≤1:= by
  refine zCL1.2 fun K1 h1 K2 h2=>?_;by_contra q;obtain⟨p1,hp1',hf⟩:=k K1 (zMF.1 h1).1 (zMF.1 h1).2
  obtain⟨p2,hp2',hm⟩:=k K2 (zMF.1 h2).1 (zMF.1 h2).2;have gv:=gn _ _ hf hm;have g7:p1.1∈d K1:=
   (mem_product.1 (zMF.1 hp1').1).1;have gi:p2.1∈d K2:=(mem_product.1 (zMF.1 hp2').1).1;have
   gz:p2.2∈S:=(mem_product.1 (zMF.1 hp2').1).2;obtain⟨gf,_⟩|⟨gf,_⟩:=zSE.1 gv<;>[exact zDL.1 (g0 K1
   K2 q) g7 (gf▸gi);exact zDL.1 (n K1) g7 (gf▸gz)]
 have gq:∀ K∈g,(j K).card≠1→3≤(j K).card:=fun K hK ht=>(by rcases g2 K hK with⟨a,ha⟩;omega)
 have gy:3*(g.card-1)+1≤∑ K ∈ g, (j K).card := by
  let O1:=g.filter fun K=>(j K).card=1;let O3:=g.filter fun K=>¬(j K).card=1
  rw[←sum_filter_add_sum_filter_not g (fun K=>(j K).card=1)];have hc:O1.card+O3.card=g.card:=
   card_filter_add_card_filter_not _
  have j5 : ∑ K ∈ O1, (j K).card=O1.card := by
   rw[sum_congr rfl fun K hK=>(zMF.1 hK).2,zSC3,zSM2,mul_one]
  have j0:3*O3.card≤∑ K ∈ O3, (j K).card := by
   have: ∑ _K ∈ O3, (3:ℕ)≤∑ K ∈ O3, (j K).card :=
    sum_le_sum fun K hK=>gq K (zMF.1 hK).1 (zMF.1 hK).2;simpa [mul_comm] using this
  have j4:O1.card≤1:=gc;change 3*(g.card-1)+1≤∑ K ∈ O1, (j K).card+∑ K ∈ O3, (j K).card;omega
 have h0 : ∑ K ∈ g, (j K).card≤3*S.card := by
  rw[←zCB fun K1 _ K2 _ q=>zDL.2 fun p h1 h2=>zDL.1 (g0 K1 K2 q) (mem_product.1 (zMF.1 h1).1).1
   (mem_product.1 (zMF.1 h2).1).1];let l:=(univ ×ˢ S).filter fun p:V × V=>G.Adj p.1 p.2
  have gk:g.biUnion j⊆l:=fun p hp=> by
   obtain⟨K,_,gu⟩:=zMB.1 hp;exact zMF.2 ⟨mem_product.2 ⟨zMU _,(mem_product.1 (zMF.1 gu).1).2⟩,
    (zMF.1 gu).2⟩
  have h4:l.card=3*S.card:= by
   have:l.card = ∑ s ∈ S, (univ.filter fun v:V=>G.Adj v s).card := by
    simp only[l,card_filter,sum_product];exact sum_comm
   rw[this,sum_congr rfl fun s _=> by
    have:(univ.filter fun v:V=>G.Adj v s)=zNB G s:=(by ext v;simp[adj_comm])
    rw[this,zCD,g9 s],zSC3,zSM2,mul_comm]
  exact h4▸zCC gk
 omega
private def zFC {V : Type*} (F : zSG V) : Type _ :=
 {p : Σ n : ℕ, Fin n → V // ∃ h : 3 ≤ p.1, zIN p.2 ∧ ∀ i : Fin p.1,
  F.Adj (p.2 i) (p.2 ⟨(i.1 + 1) % p.1, zMT _ (Nat.lt_of_lt_of_le (Nat.succ_pos 2) h)⟩)}
private abbrev zFC.len {V : Type*} {F : zSG V} (C : zFC F) : ℕ:=C.1.1
private abbrev zFC.v {V : Type*} {F : zSG V} (C : zFC F) :
 Fin C.len → V := C.1.2
private lemma zFC.hlen {V : Type*} {F : zSG V} (C : zFC F) :
 3 ≤ C.len := C.2.1
private lemma zFC.inj {V : Type*} {F : zSG V} (C : zFC F) :
 zIN C.v := C.2.2.1
private lemma zFC.adj {V : Type*} {F : zSG V} (C : zFC F) (i : Fin C.len) :
 F.Adj (C.v i) (C.v ⟨(i.1 + 1) % C.len, zMT _ (Nat.lt_of_lt_of_le (Nat.succ_pos 2) C.hlen)⟩) :=
 C.2.2.2 i
open Finset SimpleGraph in
private lemma qr {V : Type*} [zFT V] [zDQ V] (F : zSG V) [zRL F.Adj] (gn : ∀ v : V, F.degree v =
 2) (v0 : V) : ∃ C : zFC F, C.v ⟨0, by have := C.hlen; omega⟩ = v0 := by
 classical
 have ga:∀ x:V,∃ a b:V,a≠b∧zNB F x={a,b}:=fun x=>zC2.1 (by rw[zCD,gn x])
 have g:∀ x h:V,F.Adj x h→∃ y:V,y≠h∧F.Adj x y∧∀ z:V,F.Adj x z→z=h∨z=y:=fun x h gx=> by
  obtain⟨a,b,l,q⟩:=ga x;have hm:h∈({a,b}:zFS V):=q▸(zNF _ _ _).2 gx;simp only[zMI,zMS] at hm;obtain
   rfl|rfl:=hm
  · exact⟨b,l.symm,(zNF _ _ _).1 (q ▸ by simp),
     fun z hz=> by simpa using (q▸(zNF _ _ _).2 hz:z∈({h,b}:zFS V))⟩
  · exact⟨a,l,(zNF _ _ _).1 (q ▸ by simp),
     fun z hz=> by
      have:z∈({a,h}:zFS V):=q▸(zNF _ _ _).2 hz
      simp only[zMI,zMS] at this;exact this.symm⟩
 obtain⟨v1,gp,gy,gl⟩:=ga v0;have g5:F.Adj v0 v1:=(zNF _ _ _).1 (gl ▸ by simp);let g3:{p:V × V //
  F.Adj p.2 p.1}→{p:V × V // F.Adj p.2 p.1}:=fun s=>⟨(s.1.2,zCH (g s.1.2 s.1.1 s.2)),(zCS (g s.1.2
  s.1.1 s.2)).2.1.symm⟩;let c:ℕ→{p:V × V // F.Adj p.2 p.1}:=fun n=>g3^[n] ⟨(v0,v1),g5.symm⟩;let w:ℕ→
  V:=fun n=>(c n).1.1;have f:∀ n:ℕ,c (n+1)=g3 (c n):=fun n=>Function.iterate_succ_apply' g3 n
  _;have h7:w 0=v0:=rfl;have h6:w 1=v1:=rfl;have d:∀ n:ℕ,w (n+1)=(c n).1.2:=fun n=>
  (by dsimp[w];rw[f]);have t:∀ n:ℕ,F.Adj (w n) (w (n+1)):=fun n=>(by rw[d];exact(c n).2.symm)
 have gd:∀ n:ℕ,w (n+2)≠w n:=fun n=> by
  have h1:w (n+2)=(g3 (c n)).1.2:=(by rw[d (n+1),f]);rw[h1];exact(zCS (g (c n).1.2 (c n).1.1 (c
   n).2)).1
 have g0:∀ n:ℕ,∀ z:V,F.Adj (w (n+1)) z→z≠w (n+2)→z=w n:= by
  intro n z hadj g6;have h1:w (n+1)=(c n).1.2:=d n;have h2:w (n+2)=zCH (g (c n).1.2 (c n).1.1 (c
   n).2):=(by rw[d (n+1),f]);rw[h1] at hadj;rw[h2] at g6;exact((zCS (g (c n).1.2 (c n).1.1 (c
   n).2)).2.2 z hadj).resolve_right g6
 have gc:∃ m:ℕ,1≤m∧∃ i:ℕ,i<m∧w i=w m:= by
  by_contra gi
  have gk:zIN (fun i:Fin (Fintype.card V+1)=>w i.1):= by
   intro a b l;by_contra g6;obtain r|r:=zNL2 (zFN g6)<;>[exact gi ⟨b.1,by omega,a.1,r,l⟩;
    exact gi ⟨a.1,by omega,b.1,r,l.symm⟩]
  have:=Fintype.card_le_of_injective _ gk;simp at this
 let k:=Nat.find gc;obtain⟨h5,i0,h0,gb⟩:=Nat.find_spec gc;have g4:∀ a b:ℕ,a<b→b<k→w a≠w b:=fun a b
  l gv q=>Nat.find_min gc gv ⟨by omega,a,l,q⟩
 have g9:i0=0:= by
  by_contra gu;obtain⟨i',rfl⟩:=Nat.exists_eq_succ_of_ne_zero gu;have h3:2≤k:=(by omega);obtain⟨k',
   hk'⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0);have g1:w (i'+1)=w (k'+1):=
   (by rw[show k'+1=k from hk'.symm];exact gb)
  have g2:F.Adj (w (i'+1)) (w k'):=(by rw[g1];exact(t k').symm)
  have g8:w k'≠w (i'+2):= by
   intro q
   by_cases r:i'+2<k'
   · exact g4 (i'+2) k' r (by omega) q.symm
   · by_cases gg:i'+2=k'
     · subst gg;exact gd (i'+1) g1.symm
     · have:k'=i'+1:=(by omega);subst this;exact(t (i'+1)).ne g1
  have g7:w k'=w i':=g0 i' (w k') g2 g8;exact g4 i' k' (by omega) (by omega) g7.symm
 subst g9
 have gw:3≤k:= by
  have u:w 0=w k:=gb
  by_cases hk1':k=1
  · rw[hk1'] at u;exact(g5.ne u).elim
  · by_cases hk2':k=2<;>[(rw[hk2'] at u;exact(gd 0 u.symm).elim);omega]
 refine⟨⟨⟨k,fun j=>w j.1⟩,gw,fun a b l=>zNN.1 fun g6=>(zNL2 (zFN g6)).elim
  (fun r=>g4 a.1 b.1 r b.2 l) (fun r=>g4 b.1 a.1 r a.2 l.symm),fun j=> by
   by_cases hj:j.1+1<k
   · simp only[zML hj];exact t j.1
   · have gm:j.1+1=k:=(by have:j.1<k:=j.2;omega);have gj:(j.1+1)%k=0:=(by rw[gm,zMS3])
     have gf:w ((j.1+1)%k)=w (j.1+1):=(by rw[gj,gb,gm])
     change F.Adj (w j.1) (w ((j.1+1)%k));rw[gf];exact t j.1⟩,rfl⟩
open Finset SimpleGraph in
private lemma qJ {V : Type*} [zFT V] [zDQ V] (F : zSG V) [zRL F.Adj] (g9 : ∀ v : V, F.degree v =
 2) : ∃ (r : ℕ) (C : Fin r → zFC F), (∀ v : V, ∃! p : Σ t : Fin r, Fin (C t).len,
 (C p.1).v p.2 = v) ∧ (∀ ⦃u w : V⦄, F.Adj u w → ∃ (t : Fin r) (i : Fin (C t).len), s((C t).v i,
 (C t).v ⟨(i.1 + 1) % (C t).len, zMT _ (by have := (C t).hlen; omega)⟩) = s(u, w)) := by
 classical
 have d:∀(D:zFC F) (i:Fin D.len) (z:V),F.Adj (D.v i) z→
  z=D.v ⟨(i.1+1)%D.len,zMT _ (by have:=D.hlen;omega)⟩∨
  z=D.v ⟨(i.1+D.len-1)%D.len,zMT _ (by have:=D.hlen;omega)⟩:= by
  intro D i z hadj;have hlen:=D.hlen;let ip:Fin D.len:=⟨(i.1+1)%D.len,zMT _ (by omega)⟩;let im:Fin
   D.len:=⟨(i.1+D.len-1)%D.len,zMT _ (by omega)⟩
  have g:(⟨(im.1+1)%D.len,zMT _ (by omega)⟩:Fin D.len)=i:= by
   apply zFE;dsimp[im]
   by_cases k:i.1=0
   · simp[k,zML (by omega:D.len-1<D.len),
      show D.len-1+1=D.len from by omega]
   · have l:i.1-1<D.len:=(by have:=i.2;omega);rw[show i.1+D.len-1=D.len+(i.1-1) from by
      omega,
      Nat.add_mod_left,zML l,show i.1-1+1=i.1 from by omega,zML i.2]
  have ga:ip≠im:=fun g0=> by
   have h1:=zCA Fin.val g0;dsimp[ip,im] at h1
   by_cases k:i.1=0
   · simp[k,zML (by omega:1<D.len),
      zML (by omega:D.len-1<D.len)] at h1;omega
   next=>
    by_cases gw:i.1+1=D.len
    · rw[gw,zMS3,show i.1+D.len-1=D.len+(i.1-1) from by
       omega,
       Nat.add_mod_left,zML (by omega)] at h1;omega
    · rw[zML (by omega),
       show i.1+D.len-1=D.len+(i.1-1) from by
        omega,
       Nat.add_mod_left,zML (by omega)] at h1;omega
  have gh:({D.v ip,D.v im}:zFS V)⊆zNB F (D.v i):= by
   intro x hx;simp only[zMI,zMS] at hx;obtain rfl|rfl:=hx
   · exact(zNF _ _ _).2 (D.adj i)
   · exact(zNF _ _ _).2 (by have:=D.adj im;rw[g] at this;exact this.symm)
  have g0:({D.v ip,D.v im}:zFS V)=zNB F (D.v i):=zEQ gh (by rw[zCD,g9,zCR (D.inj.ne ga)]);have
   hz:z∈({D.v ip,D.v im}:zFS V):=g0.symm▸(zNF _ _ _).2 hadj;simpa using hz
 have g4:∀ m:ℕ,∀ c:zFS V,c.card=m→(∀ x∈c,∀ y:V,F.Adj x y→y∈c)→∃(L:List (zFC F)),(∀ D∈L,∀
  i,D.v i∈c)∧(∀ v∈c,∃ D∈L,∃ i,D.v i=v)∧L.Pairwise fun D1 D2=>∀ i j,D1.v i≠D2.v j:= by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih=>
    intro c gc gj
    by_cases g7:c=∅
    · subst g7;exact⟨[],by simp,by simp,List.Pairwise.nil⟩
    next=>
     obtain⟨v0,gv⟩:=nonempty_iff_ne_empty.2 g7;obtain⟨D,g8⟩:=qr F g9 v0;let Dv:zFS V:=univ.image D.v
     have gb:Dv⊆c:= by
      intro x hx;obtain⟨i,_,rfl⟩:=zMG.1 hx
      have gg:∀ n:ℕ,(hn:n<D.len)→D.v ⟨n,hn⟩∈c:= by
       intro n;induction n with
       | zero=>intro _;rwa[g8]
       | succ t iht=>
         intro ht;have hadj:=D.adj ⟨t,by omega⟩;simp only[zML ht] at hadj;exact gj _ (iht
          (by omega)) _ hadj
      exact gg i.1 i.2
     let f:=c\Dv
     have g1:f.card<m:=(by
       rw[←gc];refine zCT ⟨zSB2,fun h=>?_⟩;have gl:v0∈Dv:=g8▸zIG D.v (zMU (⟨0,
       by have:=D.hlen;omega⟩:Fin D.len));exact(zMD.1 (h gv)).2 gl)
     have gf:∀ x∈f,∀ y:V,F.Adj x y→y∈f:=fun x hx y hadj=> by
      refine zMD.2 ⟨gj x (zMD.1 hx).1 y hadj,fun gx=>?_⟩;obtain⟨i,_,rfl⟩:=zMG.1 gx
      rcases d D i x hadj.symm with rfl|rfl <;>exact(zMD.1 hx).2 (zIG D.v (zMU _))
     obtain⟨L,q,gd,gk⟩:=ih f.card g1 f rfl gf;refine⟨D :: L,?_,?_,List.pairwise_cons.2 ⟨fun D' hD'
      i j g0=>(zMD.1 (q D' hD' j)).2 (g0▸zIG D.v (zMU i)),gk⟩⟩
     · intro D' hD' i;obtain rfl|gn:=List.mem_cons.1 hD'<;>[exact gb (zIG D'.v (zMU i));
        exact zSB2 (q D' gn i)]
     · intro x hx
       by_cases gm:x∈Dv
       · obtain⟨i,_,rfl⟩:=zMG.1 gm;exact⟨D,List.mem_cons_self,i,rfl⟩
       · rcases gd x (zMD.2 ⟨hx,gm⟩) with⟨D',hD',i,b⟩;subst b;exact⟨D',List.mem_cons_of_mem D hD',i,
          rfl⟩
 rcases g4 (univ:zFS V).card univ rfl (fun _ _ _ _=>zMU _) with
  ⟨L,_,g5,gq⟩;refine⟨L.length,L.get,fun v=>?_,fun u w hadj=>?_⟩
 next=>
  obtain⟨D,hD,i,b⟩:=g5 v (zMU v);rcases List.mem_iff_get.1 hD with⟨t,g2⟩;subst g2;refine⟨⟨t,i⟩,b,
   fun ⟨t',j⟩ h=>?_⟩
  by_cases gp:t'=t
  · subst gp;exact Sigma.ext rfl (heq_of_eq ((L.get t').inj (h.trans b.symm)))
  · exfalso;obtain g1|g1:=zNL2 (zFN gp)
    · exact(List.pairwise_iff_get.1 gq t' t g1) j i (h.trans b.symm)
    · exact(List.pairwise_iff_get.1 gq t t' g1) i j (b.trans h.symm)
 next=>
  rcases g5 u (zMU u) with⟨D,hD,i,b⟩;subst b;rcases List.mem_iff_get.1 hD with⟨t,g2⟩;subst g2
  obtain rfl|rfl:=d (L.get t) i w hadj
  · exact⟨t,i,rfl⟩
  next=>
   have hlen:=(L.get t).hlen;let im:Fin (L.get t).len:=⟨(i.1+(L.get t).len-1)%(L.get t).len,zMT _
    (by omega)⟩;refine⟨t,im,?_⟩
   have g:(⟨(im.1+1)%(L.get t).len,zMT _ (by omega)⟩:Fin (L.get t).len)=i:= by
    apply zFE;change ((i.1+(L.get t).len-1)%(L.get t).len+1)%(L.get t).len=i.1;have g6:0<(L.get
     t).len:=Nat.lt_of_lt_of_le (by omega:0<3) (L.get t).hlen
    by_cases k:i.1=0
    · rw[k,zero_add,zML (Nat.sub_lt g6 Nat.one_pos),Nat.sub_add_cancel g6,zMS3]
    · have l:i.1-1<(L.get t).len:=(by have:=i.2;omega)
      rw[show i.1+(L.get t).len-1=(L.get t).len+(i.1-1) from by
       omega,
       Nat.add_mod_left,zML l,show i.1-1+1=i.1 from by omega,zML i.2]
   rw[g,zSW]
open Finset SimpleGraph in
private lemma q0b {V : Type*} {F : zSG V} (C : zFC F) (s : ℕ) : ∃ C' : zFC F,
 C'.len = C.len ∧ (∀ i : Fin C'.len, C'.v i = C.v ⟨(i.1 + s) % C.len,
 zMT _ (by have := C.hlen; omega)⟩) := by
 have hlen:=C.hlen;have c:0<C.len:=(by omega);let g:Fin C.len→Fin C.len:=fun i=>⟨(i.1+s)%C.len,zMT
  _ c⟩
 have d:zIN g:=fun a b h=> by
  have l:(a.1+s)%C.len=(b.1+s)%C.len:=zCA Fin.val h
  have k:(a.1+s+(C.len-s%C.len))%C.len =(b.1+s+(C.len-s%C.len))%C.len:= by
   rw[Nat.add_mod (a.1+s),l,← Nat.add_mod]
  have f:∀ x:Fin C.len,(x.1+s+(C.len-s%C.len))%C.len=x.1:=fun x=> by
   have n:s%C.len<C.len:=zMT s c
   have j:s+(C.len-s%C.len)=C.len*(s/C.len+1):= by
    have m:=Nat.div_add_mod s C.len;rw[mul_add,mul_one];omega
   rw[Nat.add_assoc,j,Nat.add_mul_mod_self_left,zML x.2]
  rw[f a,f b] at k;exact zFE k
 refine⟨⟨⟨C.len,fun i=>C.v (g i)⟩,C.hlen,C.inj.comp d,fun i=> by
  have:g ⟨(i.1+1)%C.len,zMT _ c⟩=⟨((g i).1+1)%C.len,zMT _ c⟩:=
   zFE (by dsimp[g];rw[zMA,show i.1+1+s=i.1+s+1 from by omega,←zMA])
  change F.Adj (C.v (g i)) (C.v (g ⟨(i.1+1)%C.len,zMT _ c⟩));rw[this];exact C.adj (g i)⟩,
  rfl,fun _=>rfl⟩
open Finset SimpleGraph in
private lemma q0B8 {V : Type*} [zFT V] [zDQ V] (g0 : V → V)
 (mg : ∀ v : V, s(g0 v, g0 (g0 v)) = s(v, g0 v))
 (j5 : ∀ u v : V, s(u, g0 u) = s(v, g0 v) ↔ u = v ∨ u = g0 v)
 (F : zSG V) [zRL F.Adj] (hg : ∀ v : V, F.degree v = 2)
 (r5F : ∀ u v w : V, F.Adj u v → F.Adj v w → ¬ F.Adj u w)
 (j3 : ∀ u w : V, F.Adj u w →
  (⟨s(u, g0 u), zIG (fun v=> s(v, g0 v)) (zMU u)⟩ :
   {e : zS2 V // e ∈ univ.image fun v=> s(v, g0 v)}) ≠
  ⟨s(w, g0 w), zIG (fun v=> s(v, g0 v)) (zMU w)⟩)
 (ji : ∀ u x w : V, u ≠ w → F.Adj u x → F.Adj x w →
  (⟨s(u, g0 u), zIG (fun v=> s(v, g0 v)) (zMU u)⟩ :
   {e : zS2 V // e ∈ univ.image fun v=> s(v, g0 v)}) ≠
  ⟨s(w, g0 w), zIG (fun v=> s(v, g0 v)) (zMU w)⟩) :
 ∃ g8 : {e : zS2 V // e ∈ univ.image fun v=> s(v, g0 v)} → Fin 8,
  (∀ (m : {e : zS2 V // e ∈ univ.image fun v=> s(v, g0 v)}) (w : V), w ∈ m.1 →
   (⟨s(w, g0 w), zIG (fun v=> s(v, g0 v)) (zMU w)⟩ :
    {e : zS2 V // e ∈ univ.image fun v=> s(v, g0 v)}) = m) ∧
  (∀ u w : V, F.Adj u w →
   g8 ⟨s(u, g0 u), zIG (fun v=> s(v, g0 v)) (zMU u)⟩ ≠
   g8 ⟨s(w, g0 w), zIG (fun v=> s(v, g0 v)) (zMU w)⟩) ∧
  ∀ C : zFC F, 4 ≤ C.len ∧
   ((∀ i : Fin C.len, g8 ⟨s(C.v i, g0 (C.v i)), zIG (fun v=> s(v, g0 v)) (zMU (C.v i))⟩ ≠
     g8 ⟨s(C.v ⟨(i.1 + 2) % C.len, zMT _ (by have := C.hlen; omega)⟩,
      g0 (C.v ⟨(i.1 + 2) % C.len, zMT _ (by have := C.hlen; omega)⟩)),
      zIG (fun v => s(v, g0 v)) (zMU _)⟩) ∨
    (5 ≤ C.len ∧ ∃ i0 : Fin C.len, ∀ i : Fin C.len, i ≠ i0 →
     g8 ⟨s(C.v i, g0 (C.v i)), zIG (fun v => s(v, g0 v)) (zMU (C.v i))⟩ ≠
     g8 ⟨s(C.v ⟨(i.1 + 2) % C.len, zMT _ (by have := C.hlen; omega)⟩,
      g0 (C.v ⟨(i.1 + 2) % C.len, zMT _ (by have := C.hlen; omega)⟩)),
      zIG (fun v => s(v, g0 v)) (zMU _)⟩)) := by
 classical
 let k7:V→zS2 V:=fun v=>s(v,g0 v);let j0:zFS (zS2 V):=univ.image k7
 let gv:={e:zS2 V // e∈j0};let p:V → gv:=fun v=>⟨k7 v,zIG k7 (zMU v)⟩
 let rq:V→V→Prop:=fun u w=>F.Adj u w∨∃ x:V,u≠w∧F.Adj u x∧F.Adj x w;let H:zSG gv:={
  Adj:=fun gi tl=>gi≠tl∧∃ u∈gi.1,∃ w∈tl.1,rq u w
  symm:=⟨fun _ _ ⟨gc,u,hu,w,hw,hf⟩=>⟨gc.symm,w,hw,u,hu,hf.elim (fun h=>zIL h.symm) (fun
   ⟨x,ku,h1,h2⟩=>zIR ⟨x,ku.symm,h2.symm,h1.symm⟩)⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩ };let l:V→zFS V:=fun u=>zNB F u∪(zNB F u).biUnion fun x=>(zNB F
  x).erase u
 have gd:∀ u:V,(l u).card≤4:=fun u=> by
  have h1:(zNB F u).card=2:=(by rw[zCD,hg u])
  have h2:∀ x∈zNB F u,((zNB F x).erase u).card=1:=fun x hx=> by
   rw[zCE ((zNF _ _ _).2 ((zNF _ _ _).1 hx).symm),zCD,hg x]
  calc
   (l u).card
   ≤(zNB F u).card +((zNB F u).biUnion fun x=>(zNB F x).erase u).card:=zKL _ _
   _≤2+∑ x ∈ zNB F u, ((zNB F x).erase u).card :=
    zAA (le_of_eq h1) zBL
   _=2+2 :=(by rw[sum_congr rfl h2,zSC3,h1,zSM2])
 have g6:∀ u w:V,rq u w↔w∈l u:=fun u w=> by
  simp only[rq,l,zMU2,mem_neighborFinset,zMB,zME];exact⟨fun h=>h.elim zIL fun ⟨x,k0,h1,h2⟩=>zIR ⟨x,
   h1,k0.symm,h2⟩,fun h=>h.elim zIL fun ⟨x,h1,ux,h2⟩=>zIR ⟨x,ux.symm,h1,h2⟩⟩
 have g3:∀(m:gv) (w:V),w∈m.1→p w=m:=fun m w hw=> by
  obtain⟨u,_,hu⟩:=zMG.1 m.2;apply zSX;dsimp[p];rw[←hu] at hw ⊢;obtain rfl|rfl:=zSM.1 hw<;>[rfl;
   exact mg u]
 have gy:∀ u:V,zNB H (p u)⊆(l u∪l (g0 u)).image p:=fun u m hm=> by
  obtain⟨x,hx,w,hw,tr⟩:=((zNF _ _ _).1 hm).2;rw[←g3 m w hw];refine zIG p ?_;obtain rfl|rfl:=zSM.1 hx
   <;>[exact zUL2 _ ((g6 x w).1 tr);exact zUR2 _ ((g6 (g0 u) w).1 tr)]
 have pg:∀ m:gv,H.degree m≤8:=fun m=> by
  obtain⟨u,_,hu⟩:=zMG.1 m.2;have um:m=p u:=zSX hu.symm;rw[um,← zCD]
  calc
   (zNB H (p u)).card
   ≤((l u∪l (g0 u)).image p).card:=zCC (gy u)
   _≤(l u∪l (g0 u)).card :=zGL
   _≤(l u).card+(l (g0 u)).card :=zKL _ _
   _≤4+4 :=zAA (gd u) (gd (g0 u))
 have jl:∀(u:V) (gi:gv),H.degree (p u)=8→ gi∈zNB H (p u)→∀ w1 w2:V,w1∈l u∪l (g0 u)→w2∈l u∪l (g0 u)→
  p w1=gi→p w2=gi→w1=w2:= by
  intro u gi tq _ w1 w2 jf gl k6 k4;let A:=l u∪l (g0 u)
  have vz:A.card=8:= by
   have vg:A.card≤8:=(zKL _ _).trans (zAA (gd u) (gd (g0 u)));have vj:8≤(A.image p).card:=
    (by rw[←tq,← zCD];exact zCC (gy u))
   have:=zGL (s:=A) (f:=p);omega
  have rn:(A.image p).card=A.card:= by
   have vg:(A.image p).card≤A.card:=zGL;have vj:8≤(A.image p).card:=
    (by rw[←tq,← zCD];exact zCC (gy u))
   omega
  exact injOn_of_card_image_eq rn jf gl (k6.trans k4.symm)
 have gf:∀ K:H.ConnectedComponent,∃(c:K.supp→Fin 8),(∀⦃u w:V⦄,(hu:p u∈K.supp)→(hw:p w∈K.supp)→F.Adj
  u w→c ⟨p u,hu⟩≠c ⟨p w,hw⟩)∧
  ((∀⦃u x w:V⦄,(hu:p u∈K.supp)→(hw:p w∈K.supp)→u≠w→F.Adj u x→F.Adj x w→c ⟨p u,hu⟩≠c ⟨p w,hw⟩)∨(∃ m0
   gi:K.supp,m0≠gi∧H.degree m0.1=8∧H.degree gi.1=8∧(∀⦃a b:K.supp⦄,a≠b→c a=c b→
    (a=m0∧b=gi)∨(a=gi∧b=m0)))):= by
  intro K;let HK:=zID3 H K.supp;have ki:zCN2 HK:=K.connected_toSimpleGraph
  have mr:∀ x:K.supp,HK.degree x≤8:=fun x=> by
   have jg:(zNB HK x).image Subtype.val⊆zNB H x.1:=fun y hy=> by
    rcases zMG.1 hy with⟨z,hz,rfl⟩;exact(zNF H _ _).2 (by rw[zNF] at hz;exact hz)
   rw[←zCD,← zCG _ zSV];exact(zCC jg).trans (pg x.1)
  by_cases mu:∃ a b:K.supp,a≠b∧¬HK.Adj a b
  · rcases @qW K.supp (Fintype.ofFinite _) (Classical.typeDecidableEq _) HK (Classical.decRel _) 8
     (Nat.le_add_left 3 5) ki
     (fun x=> by convert mr x) mu with⟨c,hc⟩
    refine⟨c,fun u w hu hw h6=>hc ⟨j3 u w h6,u,zSL _ _,w,zSL _ _,zIL h6⟩,zIL fun u x w hu hw k0 h1
     h2=>hc ⟨ji u x w k0 h1 h2,u,zSL _ _,w,zSL _ _,zIR ⟨x,k0,h1,h2⟩⟩⟩
  next=>
   have kx:∀ a b:K.supp,a≠b→HK.Adj a b:=fun a b p7=>zNN.1 fun h=>mu ⟨a,b,p7,h⟩
   by_cases vm:Fintype.card K.supp≤8
   next=>
    let m6:=Fintype.equivFin K.supp;refine⟨fun x=>⟨(m6 x).1,by have:=(m6 x).2;omega⟩,
     fun {u w} hu hw h6 h=> by
      have hv:(m6 ⟨p u,hu⟩).1=(m6 ⟨p w,hw⟩).1:=Fin.mk.inj_iff.1 h
      exact j3 u w h6 (zCA Subtype.val (m6.injective (zFE hv))),
     zIL fun {u x w} hu hw k0 h1 h2 h=> by
      have hv:(m6 ⟨p u,hu⟩).1=(m6 ⟨p w,hw⟩).1:=Fin.mk.inj_iff.1 h
      exact ji u x w k0 h1 h2 (zCA Subtype.val (m6.injective (zFE hv)))⟩
   next=>
    have kg:Fintype.card K.supp=9:= by
     obtain⟨x⟩:=ki.nonempty
     have h1:HK.degree x=Fintype.card K.supp-1:= by
      have:zNB HK x=zUE x:= by
       ext y;simp only[mem_neighborFinset,zME,zMU,zAT];exact⟨fun h=>h.ne.symm,fun h=>kx x y h.symm⟩
      rw[←zCD,this,zCE (zMU x),zCU]
     have:=mr x;omega
    have pa:∀ x:K.supp,H.degree x.1=8:=fun x=> by
     have h1:HK.degree x=8:= by
      have:zNB HK x=zUE x:= by
       ext y;simp only[zNF,zME,zMU,zAT];exact⟨fun h=>h.ne.symm,fun h=>kx x y h.symm⟩
      rw[←zCD,this,zCE (zMU x),zCU,kg]
     have jg:(zNB HK x).image Subtype.val⊆zNB H x.1:=fun y hy=> by
      obtain⟨z,hz,rfl⟩:=zMG.1 hy;exact(zNF H _ _).2 (by rw[zNF] at hz;exact hz)
     refine Nat.le_antisymm (pg x.1) ?_;rw[←h1,← zCD,←zCG _ zSV];exact zCC jg
    obtain⟨m0⟩:=ki.nonempty;obtain⟨u0,_,ue⟩:=zMG.1 m0.1.2;let m4:zFS K.supp:=univ.filter fun y=>
     y≠m0∧∃ a∈m0.1.1,∃ b∈y.1.1,F.Adj a b
    have my:m4.card≤4:= by
     let N1:=(zNB F u0∪zNB F (g0 u0)).image p
     have uv:N1.card≤4:=zGL.trans ((zKL _ _).trans (by
      rw[zCD,zCD,
      hg u0,hg (g0 u0)]))
     have jg:m4.image Subtype.val⊆N1:=fun y hy=> by
      obtain⟨z,hz,rfl⟩:=zMG.1 hy;obtain⟨_,a,ha,b,hb,ra⟩:=(zMF.1 hz).2;rw[←g3 z.1 b
       hb];refine zIG p ?_;rw[←ue] at ha;obtain rfl|rfl:=zSM.1 ha<;>[exact zUL2 _ ((zNF _ _ _).2
       ra);exact zUR2 _ ((zNF _ _ _).2 ra)]
     rw[←zCG _ zSV];exact(zCC jg).trans uv
    have tz:0<((zUE m0)\m4).card:= by
     have h1:=zCSI (zUE m0) m4;have h2:(zUE m0∩m4).card≤4:=(zCC zIR2).trans my;have h3:(zUE
      m0).card=8:=(by rw[zCE (zMU m0),zCU,kg]);omega
    obtain⟨gi,hm1'⟩:=zCP.1 tz;obtain⟨rb,p3⟩:=zMD.1 hm1';have p2:gi≠m0:=(zME.1 rb).1;let ml:=(zUE
     m0).erase gi;have qm:Fintype.card {x:K.supp // x∈ml}=7:=
     (by rw[zCC3,zCE rb,zCE (zMU m0),zCU,kg]);let ps:{x:K.supp // x∈ml} ≃ Fin 7:=
     Fintype.equivFinOfCardEq qm;let c:K.supp→Fin 8:=fun x=>if hx:x∈ml then ⟨(ps ⟨x,
     hx⟩).1+1,by omega⟩ else 0
    have rc:∀⦃a b:K.supp⦄,a≠b→c a=c b→(a=m0∧b=gi)∨(a=gi∧b=m0):=fun a b p7 h=> by
     dsimp only[c] at h;split_ifs at h with ha hb hb
     · have hv:(ps ⟨a,ha⟩).1+1=(ps ⟨b,hb⟩).1+1:=zCA Fin.val h;have he:=ps.injective (zFE
        (Nat.succ.inj hv));exact(p7 (zCA (fun z:{x:K.supp // x∈ml}=>z.1) he)).elim
     · exact zAB (zCA Fin.val h) (Nat.succ_ne_zero _)
     · exact zAB (zCA Fin.val h).symm (Nat.succ_ne_zero _)
     next=>
      have un:a=gi∨a=m0:= by
       by_cases h1:a=gi<;>[exact zIL h1;
        exact zIR (zNN.1 fun h0=>ha (zME.2 ⟨h1,zME.2 ⟨h0,zMU a⟩⟩))]
      have ul:b=gi∨b=m0:= by
       by_cases h1:b=gi<;>[exact zIL h1;
        exact zIR (zNN.1 fun h0=>hb (zME.2 ⟨h1,zME.2 ⟨h0,zMU b⟩⟩))]
      rcases un with rfl|rfl<;>rcases ul with rfl|rfl
      · exact(p7 rfl).elim
      · exact zIR ⟨rfl,rfl⟩
      · exact zIL ⟨rfl,rfl⟩
      · exact(p7 rfl).elim
    refine⟨c,fun u w hu hw h6 h=>?_,zIR ⟨m0,gi,p2.symm,pa m0,pa gi,rc⟩⟩;have gc:(⟨p u,
     hu⟩:K.supp)≠⟨p w,hw⟩:=fun he=>j3 u w h6 (zCA Subtype.val he);obtain⟨h0,h1⟩|⟨h0,h1⟩:=rc gc h
    · exact p3 (zMF.2 ⟨zMU _,p2,u,by
       rw[←zCA Subtype.val h0];exact zSL _ _,
       w,by rw[←zCA Subtype.val h1];exact zSL _ _,h6⟩)
    · exact p3 (zMF.2 ⟨zMU _,p2,w,by
       rw[←zCA Subtype.val h1];exact zSL _ _,
       u,by rw[←zCA Subtype.val h0];exact zSL _ _,h6.symm⟩)
 let g8:gv→Fin 8:=fun m=>(zCH (gf (zCM2 H m))) ⟨m,rfl⟩
 have mq:∀ u w:V,F.Adj u w→ g8 (p u)≠g8 (p w):=fun u w h6=> by
  let K:=zCM2 H (p u);have t5:zCM2 H (p w)=K:=(ConnectedComponent.sound (zAR2 (G:=H) ⟨j3 u w h6,u,
   zSL _ _,w,zSL _ _,zIL h6⟩)).symm;have rk:=(zCS (gf K)).1 (u:=u) (w:=w) rfl t5 h6
  have uo:g8 (p w)=(zCH (gf K)) ⟨p w,t5⟩:= by
   have md:∀{m:gv} {K':H.ConnectedComponent} (hm:zCM2 H m=K'),
    g8 m=(zCH (gf K')) ⟨m,hm⟩:=(by rintro m _ rfl;rfl);exact md t5
  intro g7;exact rk (g7.trans uo)
 have kj:∀ C:zFC F,(4≤C.len)∧((∀ i:Fin C.len,g8 (p (C.v i))≠
  g8 (p (C.v ⟨(i.1+2)%C.len,zMT _ (by have:=C.hlen;omega)⟩)))∨
  (5≤C.len∧∃ i0:Fin C.len,∀ i:Fin C.len,i≠i0→ g8 (p (C.v i))≠
   g8 (p (C.v ⟨(i.1+2)%C.len,zMT _ (by have:=C.hlen;omega)⟩)))):= by
  intro C
  have ru:4≤C.len:= by
   have:=C.hlen;by_contra jd;have h3:C.len=3:=(by omega);have u5:=C.adj ⟨0,by omega⟩
   have p4:=C.adj ⟨1,by omega⟩;have ty:=C.adj ⟨2,by omega⟩
   simp only[h3] at u5 p4 ty;exact r5F _ _ _ u5 p4 ty.symm
  refine⟨ru,?_⟩;let g9:Fin C.len→Fin C.len:=fun i=>⟨(i.1+2)%C.len,zMT _ (by omega)⟩;let gm:Fin
   C.len→Fin C.len:=fun i=>⟨(i.1+1)%C.len,zMT _ (by omega)⟩
  have jc:∀ i:Fin C.len,C.v i≠C.v (g9 i):=fun i h=> by
   have h1:=zCA Fin.val (C.inj h);dsimp[g9] at h1;have t0:=i.2
   by_cases jd:i.1+2<C.len
   · rw[zML jd] at h1;omega
   · have t3:(i.1+2)%C.len=i.1+2-C.len:= by
      conv_lhs=>rw[show i.1+2=(i.1+2-C.len)+C.len from by omega]
      rw[Nat.add_mod_right,zML (by omega)]
     rw[t3] at h1;omega
  have ga:∀ i:Fin C.len,F.Adj (C.v (gm i)) (C.v (g9 i)):=fun i=> by
   have:=C.adj (gm i);have g7:(⟨((gm i).1+1)%C.len,zMT _ (by omega)⟩:Fin C.len)=g9 i:=
    zFE (by simp only[gm,g9,zMA,Nat.add_assoc]);rwa[g7] at this
  by_cases mt:∀ i:Fin C.len,g8 (p (C.v i))≠g8 (p (C.v (g9 i)))
  · exact zIL mt
  next=>
   right
   have py:∃ i0:Fin C.len,g8 (p (C.v i0))=g8 (p (C.v (g9 i0))):= by
    by_contra h;exact mt fun i hi=>h ⟨i,hi⟩
   obtain⟨i0,hi0'⟩:=py;let u0:=C.v i0;let K:=zCM2 H (p u0)
   have jj:∀ i:Fin C.len,zCM2 H (p (C.v i))=K:= by
    have pj:∀ i:Fin C.len,zCM2 H (p (C.v (gm i))) =zCM2 H (p (C.v i)):=fun i=>
     (ConnectedComponent.sound (zAR2 (G:=H) ⟨j3 _ _ (C.adj i),_,zSL _ _,_,zSL _ _,zIL (C.adj
      i)⟩)).symm
    have mn:∀ n:ℕ,(hn:n<C.len)→zCM2 H (p (C.v ⟨n,hn⟩)) =zCM2 H (p (C.v ⟨0,by omega⟩)):= by
     intro n;induction n with
     | zero=>exact fun _=>rfl
     | succ t ih=>
       intro ht;have:=pj ⟨t,by omega⟩;have g7:gm ⟨t,by omega⟩=⟨t+1,ht⟩:=zFE (zML ht)
       rw[g7] at this;exact this.trans (ih (by omega))
    exact fun i=>(mn i.1 i.2).trans (mn i0.1 i0.2).symm
   let cK:=zCH (gf K)
   have pt:∀ i:Fin C.len,g8 (p (C.v i))=cK ⟨p (C.v i),jj i⟩:=fun i=> by
    have md:∀{m:gv} {K':H.ConnectedComponent} (hm:zCM2 H m=K'),
     g8 m=(zCH (gf K')) ⟨m,hm⟩:=(by rintro m _ rfl;rfl);exact md (jj i)
   obtain hno|⟨m0,gi,ms,rx,ui,rl⟩:=(zCS (gf K)).2
   · exfalso;apply hno (jj i0) (jj (g9 i0)) (jc i0) (C.adj i0) (ga i0)
     exact(pt i0).symm.trans (hi0'.trans (pt (g9 i0)))
   · have jw:∀ i:Fin C.len,g8 (p (C.v i))=g8 (p (C.v (g9 i)))→(p (C.v i)=m0.1∧p (C.v (g9 i))=gi.1)∨
      (p (C.v i)=gi.1∧p (C.v (g9 i))=m0.1):=fun i hi=> by
      rw[pt i,pt (g9 i)] at hi;have ku:(⟨p (C.v i),jj i⟩:K.supp)≠⟨p (C.v (g9 i)),jj (g9 i)⟩:=fun h=>
       ji _ _ _ (jc i) (C.adj i) (ga i) (zCA Subtype.val h);obtain⟨h1,h2⟩|⟨h1,h2⟩:=rl ku hi<;>
        [exact zIL
       ⟨zCA Subtype.val h1,zCA Subtype.val h2⟩; exact zIR ⟨zCA Subtype.val h1,zCA Subtype.val h2⟩]
     have rv:5≤C.len:= by
      by_contra vo;have h4:C.len=4:=(by omega)
      have r1:(l (C.v i0)).card≤3:= by
       have jg:l (C.v i0)⊆{C.v (gm i0),C.v (g9 i0),C.v ⟨(i0.1+3)%C.len,zMT _ (by omega)⟩}:= by
        intro y hy;obtain pp|⟨x,ku,pp,v8⟩:=(g6 _ _).2 hy
        next=>
         have:∃ j:Fin C.len,C.v j=y:= by
          have mj:({C.v (gm i0),C.v ⟨(i0.1+3)%C.len,zMT _ (by omega)⟩} :
           zFS V)=zNB F (C.v i0):= by
           refine zEQ (fun z hz=>?_) ?_
           next=>
            simp only[zMI,zMS] at hz;obtain rfl|rfl:=hz
            · exact(zNF _ _ _).2 (C.adj i0)
            · have pb:=C.adj ⟨(i0.1+3)%C.len,zMT _ (by omega)⟩
              have:(⟨((i0.1+3)%C.len+1)%C.len,zMT _ (by omega)⟩ :
               Fin C.len)=i0:=zFE (by
               have:=i0.2;simp only[h4] at this ⊢;omega)
              rw[this] at pb;exact(zNF _ _ _).2 pb.symm
           · rw[zCD,hg,zCR (C.inj.ne fun h=> by
              have h1:=zCA Fin.val h;have:=i0.2
              simp only[gm,h4] at h1 this;omega)]
          have hm:y∈({C.v (gm i0),C.v ⟨(i0.1+3)%C.len,zMT _ (by omega)⟩}:zFS V):=
           mj.symm▸(zNF _ _ _).2 pp;simp only[zMI,zMS] at hm
          exact hm.elim (fun h=>⟨_,h.symm⟩) fun h=>⟨_,h.symm⟩
         obtain⟨j,rfl⟩:=this;have t4:j≠i0:=fun h=>pp.ne (zCA C.v h).symm
         have:j=gm i0∨j=g9 i0∨j=⟨(i0.1+3)%C.len,zMT _ (by omega)⟩:= by
          have hj:=j.2;have hi:=i0.2;have rr:=zFN t4;simp only[zFX,gm,g9,h4] at hj hi ⊢;omega
         rcases this with rfl|rfl|rfl<;>simp
        · have kb:∀(a:Fin C.len) (z:V),F.Adj (C.v a) z→z=C.v (gm a)∨
           z=C.v ⟨(a.1+3)%C.len,zMT _ (by omega)⟩:=fun a z hz=> by
           have mj:({C.v (gm a),C.v ⟨(a.1+3)%C.len,zMT _ (by omega)⟩} :
            zFS V)=zNB F (C.v a):=zEQ (fun q hq=> by
             simp only[zMI,zMS] at hq;obtain rfl|rfl:=hq
             · exact(zNF _ _ _).2 (C.adj a)
             · have tf:=C.adj ⟨(a.1+3)%C.len,zMT _ (by omega)⟩
               have:(⟨((a.1+3)%C.len+1)%C.len,zMT _ (by omega)⟩ :
                Fin C.len)=a:=zFE (by have:=a.2;simp only[h4] at this ⊢;omega)
               rw[this] at tf;exact(zNF _ _ _).2 tf.symm)
            (by
             rw[zCD,hg,zCR (C.inj.ne fun h=> by
             have h1:=zCA Fin.val h;have:=a.2;simp only[gm,h4] at h1 this;omega)])
           have v5:z∈({C.v (gm a),C.v ⟨(a.1+3)%C.len,zMT _ (by omega)⟩}:zFS V):=
            mj.symm▸(zNF _ _ _).2 hz;simpa only [zMI,zMS] using v5
          have v4:∃ j:Fin C.len,C.v j=y:= by
           rcases kb i0 x pp with rfl|rfl <;>rcases kb _ y v8 with rfl|rfl<;>exact⟨_,rfl⟩
          obtain⟨j,rfl⟩:=v4;have t4:j≠i0:=fun h=>ku (zCA C.v h.symm)
          have:j=gm i0∨j=g9 i0∨j=⟨(i0.1+3)%C.len,zMT _ (by omega)⟩:= by
           have hj:=j.2;have hi:=i0.2;have rr:=zFN t4;simp only[zFX,gm,g9,h4] at hj hi ⊢;omega
          rcases this with rfl|rfl|rfl<;>simp
       exact(zCC jg).trans ((zCL _ _).trans (zAR (zCL _ _) 1))
      have kh:H.degree (p (C.v i0))≤7:= by
       rw[←zCD]
       calc
        (zNB H (p (C.v i0))).card
        ≤((l (C.v i0)∪l (g0 (C.v i0))).image p).card:=zCC (gy _)
        _≤(l (C.v i0)).card+(l (g0 (C.v i0))).card :=zGL.trans (zKL _ _)
        _≤3+4 :=zAA r1 (gd _)
      obtain⟨h0,_⟩|⟨h1,_⟩:=jw i0 hi0'<;>[(rw[h0] at kh;omega);(rw[h1] at kh;omega)]
     refine⟨rv,i0,fun i gc hi=>?_⟩
     have js:∀(a b:Fin C.len) (ma mb:K.supp),H.degree ma.1=8→ma≠mb→p (C.v a)=ma.1→p (C.v (g9
      a))=mb.1→p (C.v b)=ma.1→p (C.v (g9 b))=mb.1→ a=b:= by
      intro a b ma mb pn ph gz hl kl kk;have pu:C.v b=C.v a∨C.v b=g0 (C.v a):=(j5 _ _).1 (zCA
       Subtype.val
       (kl.trans gz.symm));have jf:C.v (g9 a)∈l (C.v a)∪l (g0 (C.v a)):=zUL2 _ ((g6 _ _).1 (zIR
       ⟨C.v (gm a),jc a,C.adj a,ga a⟩))
      have gl:C.v (g9 b)∈l (C.v a)∪l (g0 (C.v a)):= by
       have hs:C.v (g9 b)∈l (C.v b):=(g6 _ _).1 (zIR ⟨C.v (gm b),jc b,C.adj b,ga b⟩);exact pu.elim
        (fun h=>zUL2 _ (h▸hs)) (fun h=>zUR2 _ (h▸hs))
      have jz:mb.1∈zNB H (p (C.v a)):=(zNF _ _ _).2 ⟨by
       rw[gz];exact zSV.ne ph,
       C.v a,zSL _ _,C.v (g9 a),
       by
        rw[←hl];exact zSL _ _,
       zIR ⟨C.v (gm a),jc a,C.adj a,ga a⟩⟩
      have tj:=C.inj (jl (C.v a) mb.1 (gz▸pn) jz _ _ jf gl hl kk);have h1:=zCA Fin.val
       tj;dsimp[g9] at h1;apply zFE;have rs:=a.2;have rt:=b.2
      have vb:(a.1+2)%C.len=if a.1+2<C.len then a.1+2 else a.1+2-C.len:= by
       split_ifs with g
       · exact zML g
       · conv_lhs=>rw[show a.1+2=(a.1+2-C.len)+C.len from by omega]
         exact(Nat.add_mod_right _ _).trans (zML (by omega))
      have us:(b.1+2)%C.len=if b.1+2<C.len then b.1+2 else b.1+2-C.len:= by
       split_ifs with g
       · exact zML g
       · conv_lhs=>rw[show b.1+2=(b.1+2-C.len)+C.len from by omega]
         exact(Nat.add_mod_right _ _).trans (zML (by omega))
      rw[vb,us] at h1;split_ifs at h1<;>omega
     have jv:∀(a b:Fin C.len) (ma mb:K.supp),H.degree ma.1=8→ma≠mb→p (C.v a)=ma.1→p (C.v (g9
      a))=mb.1→p (C.v b)=mb.1→p (C.v (g9 b))=ma.1→False:= by
      intro a b ma mb pn ph gz hl kl kk;have pu:C.v (g9 b)=C.v a∨C.v (g9 b)=g0 (C.v a):=(j5 _ _).1
       (zCA Subtype.val (kk.trans gz.symm));have jf:C.v (g9 a)∈l (C.v a)∪l (g0 (C.v a)):=zUL2 _
        ((g6 _ _).1
       (zIR ⟨C.v (gm a),jc a,C.adj a,ga a⟩));have gl:C.v b∈l (C.v a)∪l (g0 (C.v a)):=(by
       have hs:C.v b∈l (C.v (g9 b)):=(g6 _ _).1 (zIR ⟨C.v (gm b),(jc b).symm,(ga b).symm,(C.adj
        b).symm⟩);exact pu.elim (fun h=>zUL2 _ (h▸hs)) (fun h=>zUR2 _ (h▸hs)))
      have jz:mb.1∈zNB H (p (C.v a)):=(zNF _ _ _).2 ⟨by
       rw[gz];exact zSV.ne ph,
       C.v a,zSL _ _,C.v (g9 a),
       by
        rw[←hl];exact zSL _ _,
       zIR ⟨C.v (gm a),jc a,C.adj a,ga a⟩⟩
      have pd:g9 a=b:=C.inj (jl (C.v a) mb.1 (gz▸pn) jz _ _ jf gl hl kl)
      have vf:C.v (g9 b)≠C.v a:=fun h=> by
       have h1:=zCA Fin.val (C.inj h);have h2:=zCA Fin.val pd;dsimp[g9] at h1 h2;have rs:=a.2;have
        rt:=b.2
       have hk:(b.1+2)%C.len=if b.1+2<C.len then b.1+2 else b.1+2-C.len:= by
        split_ifs with g
        · exact zML g
        · conv_lhs=>rw[show b.1+2=(b.1+2-C.len)+C.len from by omega]
          exact(Nat.add_mod_right _ _).trans (zML (by omega))
       have ho:(a.1+2)%C.len=if a.1+2<C.len then a.1+2 else a.1+2-C.len:= by
        split_ifs with g
        · exact zML g
        · conv_lhs=>rw[show a.1+2=(a.1+2-C.len)+C.len from by omega]
          exact(Nat.add_mod_right _ _).trans (zML (by omega))
       rw[hk] at h1;rw[ho] at h2;split_ifs at h1 h2<;>omega
      have mw:C.v (g9 b)=g0 (C.v a):=pu.resolve_left vf;have pw:C.v b∈l (C.v a)∩l (g0 (C.v a)):=
       zMN.2 ⟨pd▸(g6 _ _).1 (zIR ⟨C.v (gm a),jc a,C.adj a,ga a⟩),mw▸(g6 _ _).1 (zIR ⟨C.v (gm b),(jc
       b).symm,(ga b).symm,(C.adj b).symm⟩)⟩
      have pr:(l (C.v a)∪l (g0 (C.v a))).card≤7:= by
       have h1:=card_union_add_card_inter (l (C.v a)) (l (g0 (C.v a)));have h2:=zCP.2 ⟨C.v b,pw⟩
       have h3:=gd (C.v a);have h4:=gd (g0 (C.v a));omega
      have kh:H.degree (p (C.v a))≤7:=(by rw[←zCD];exact(zCC (gy _)).trans (zGL.trans pr))
      rw[gz] at kh;omega
     rcases jw i0 hi0' with⟨gz,hl⟩|⟨gz,hl⟩ <;>rcases jw i hi with⟨kl,kk⟩|⟨kl,kk⟩
     · exact gc (js i i0 m0 gi rx ms kl kk gz hl)
     · exact jv i0 i m0 gi rx ms gz hl kl kk
     · exact jv i i0 m0 gi rx ms kl kk gz hl
     · exact gc (js i i0 gi m0 ui ms.symm kl kk gz hl)
 exact ⟨g8, g3, mq, kj⟩
private abbrev q0CE {V} {F : zSG V} (C : zFC F) (i : Fin C.len) : zS2 V :=
 s(C.v i, C.v ⟨(i.1 + 1) % C.len, zMT _ (by have := C.hlen; omega)⟩)
open Finset SimpleGraph in
private lemma q0V {V : Type*} [zFT V] [zDQ V] (g0 : V → V) (gj : ∀ v, g0 (g0 v) = v) (F : zSG V)
 [zRL F.Adj] (hg : ∀ v, F.degree v = 2) (c8 : V → Fin 8) (mq : ∀ u w, F.Adj u w → c8 u ≠ c8 w)
 {r : ℕ} (C : Fin r → zFC F) (kr : ∀ t, 4 ≤ (C t).len)
 (r2 : ∀ (t : Fin r) (i : Fin (C t).len), ((C t).len = 4 ∨ i.1 ≠ (C t).len - 2) →
  c8 ((C t).v i) ≠ c8 ((C t).v ⟨(i.1 + 2) % (C t).len, zMT _ (by have := kr t; omega)⟩))
 (ja : ∀ t1 t2, t1 ≠ t2 → ∀ i j, (C t1).v i ≠ (C t2).v j)
 (d : (t : Fin r) → Fin (C t).len → zS2 V) (hd : ∀ t i, d t i = q0CE (C t) i)
 (j9 : ∀ t1 i1 t2 i2, d t1 i1 = d t2 i2 → t1 = t2 ∧ HEq i1 i2)
 (gg : ∀ e ∈ F.edgeSet, ∃ t i, d t i = e) :
 let j8 : zS2 V → Prop := fun e => ∃ t i, t.1 < r ∧ d t i = e
 ∃ fc : zS2 V → F9, (∀ (t : Fin r) (i : Fin (C t).len), t.1 < r → fc (d t i) ∈ q0v (q0C
  (c8 ((C t).v i)) (c8 ((C t).v ⟨(i.1 + 1) % (C t).len, zMT _ (by have := kr t; omega)⟩)))) ∧
 (∀ e1 e2, j8 e1 → j8 e2 → e1 ≠ e2 → (∃ v, v ∈ e1 ∧ v ∈ e2) → Disjoint (fc e1) (fc e2)) ∧
 (∀ e1 e2, j8 e1 → j8 e2 → e1 ≠ e2 → (∃ v, v ∈ e1 ∧ g0 v ∈ e2) → fc e1 ≠ fc e2) ∧
 (∀ e1 e2, j8 e1 → j8 e2 → e1 ≠ e2 → (∃ e ∈ F.edgeSet, (∃ u, u ∈ e1 ∧ u ∈ e) ∧
  (∃ w, w ∈ e ∧ w ∈ e2)) → fc e1 ≠ fc e2) := by
 classical
 obtain rfl : d = fun t i => q0CE (C t) i := funext fun t => funext (hd t)
 let d:(t:Fin r)→Fin (C t).len→zS2 V:=fun t i=>q0CE (C t) i
 let vp (m:ℕ) (fc:zS2 V→F9):Prop:=
  let j8:zS2 V→Prop:=fun e=>∃(t:Fin r) (i:Fin (C t).len),t.1<m∧d t i=e;
  (∀(t:Fin r) (i:Fin (C t).len),t.1<m→fc (d t i)∈q0v (q0C (c8 ((C t).v i))
   (c8 ((C t).v ⟨(i.1+1)%(C t).len,zMT _ (by have:=kr t;omega)⟩))))∧
  (∀ e1 e2:zS2 V,j8 e1→j8 e2→e1≠e2→(∃ v:V,v∈e1∧v∈e2)→Disjoint (fc e1) (fc e2))∧(∀ e1 e2:zS2 V,j8
  e1→j8 e2→e1≠e2→(∃ v:V,v∈e1∧g0 v∈e2)→fc e1≠fc e2)∧
  (∀ e1 e2:zS2 V,j8 e1→j8 e2→e1≠e2→(∃ e:zS2 V,e∈F.edgeSet∧(∃ u,u∈e1∧u∈e)∧(∃ w,w∈e∧w∈e2))→fc e1≠fc
   e2)
 have tp:∀ m:ℕ,m≤r→∃ fc:zS2 V→F9,vp m fc:= by
  intro m hm
  induction m with
  | zero=>
    refine⟨fun _=>∅,fun _ _ h=> by omega,?_,?_,?_⟩
    · rintro _ _ ⟨_,_,h,_⟩;omega
    · rintro _ _ ⟨_,_,h,_⟩;omega
    · rintro _ _ ⟨_,_,h,_⟩;omega
  | succ n ih=>
    obtain⟨fc,k1,j6,jh,mh⟩:=ih (by omega);let tn:Fin r:=⟨n,by omega⟩;let k:=(C tn).len;have uz:4≤k:=
     kr tn;let a:Fin k→Fin 8:=fun i=>c8 ((C tn).v i)
    have px:∀ i:Fin k,a i≠a ⟨(i.1+1)%k,zMT _ (by omega)⟩:=
     fun i=>mq _ _ ((C tn).adj i)
    have rj:∀ i:Fin k,(k=4∨i.1≠k-2)→ a i≠a ⟨(i.1+2)%k,zMT _ (by omega)⟩:=
     r2 tn;let pf:Fin k→zFS (zS2 V):=fun i=>univ.filter fun e=>(∃(t:Fin r) (j:Fin (C
     t).len),t.1<n∧d t j=e)∨(∃ j:Fin k,j.1< i.1∧d tn j=e);let gk:Fin k→(Fin k→F9)→zS2 V→F9:=fun i g
     e=>if h:∃ j:Fin k,j.1< i.1∧d tn j=e then g (zCH h) else fc e;let gs:V→Fin k→(Fin k→F9)→zFS
     (F9):=fun w i g=>((pf i).filter fun e=>w∈e).image (gk i g)
    let D:Fin k→(Fin k→F9)→zFS (F9):=fun i g=>gs (g0 ((C tn).v i)) i g∪
     gs (g0 ((C tn).v ⟨(i.1+1)%k,zMT _ (by omega)⟩)) i g
    have rz:∀ i kf kq,(∀ j:Fin k,j.1< i.1→kf j=kq j)→D i kf=D i kq:= by
     intro i kf kq g7
     have ud:∀ e:zS2 V,gk i kf e=gk i kq e:=fun e=> by
      dsimp only[gk];split_ifs with h
      · exact g7 _ (zCS h).1
      · rfl
     simp only[D,gs]
     congr 1<;>exact image_congr fun e _=>ud e
    have jo:∀(w:V) (i:Fin k) (g:Fin k→F9),(∀ j:Fin k,j.1< i.1→(g j).card=2)→(∀ j1 j2:Fin
     k,j1.1< i.1→j2.1< i.1→j1≠j2→w∈d tn j1→w∈d tn j2→Disjoint (g j1) (g j2))→
     q0e (gs w i g)∧(gs w i g).card≤2:= by
     intro w i g ur ve;let S:=(pf i).filter fun e=>w∈e
     have va:S.card≤2:= by
      have jg:S⊆(zNB F w).image fun z=>s(w,z):=fun e he=> by
       obtain⟨v1,jy⟩:=zMF.1 he
       have k8:e∈F.edgeSet:= by
        obtain⟨t,j,_,rfl⟩|⟨j,_,rfl⟩:=(zMF.1 v1).2<;>[exact(C t).adj j;exact(C tn).adj j]
       obtain⟨z,rfl⟩:=Sym2.mem_iff_exists.1 jy;exact zIG _ ((zNF _ _ _).2 k8)
      exact(zCC jg).trans (zGL.trans (by rw[zCD,hg w]))
     refine⟨⟨fun c hc=>?_,fun c1 tk c2 tx gc=>?_⟩,zGL.trans va⟩
     · obtain⟨e,he,rfl⟩:=zMG.1 hc;dsimp only[gk];split_ifs with h
       · exact ur _ (zCS h).1
       · obtain⟨t,j,jd,rfl⟩|h2:=(zMF.1 (zMF.1 he).1).2<;>[exact(q0d.1 (k1 t j jd)).2;
          exact(h h2).elim]
     next=>
      obtain⟨e1,kw,rfl⟩:=zMG.1 tk;obtain⟨e2,m7,rfl⟩:=zMG.1 tx;have rh:e1≠e2:=fun h=>gc (zCA (gk i
       g) h);obtain⟨ti,jf⟩:=zMF.1 kw;obtain⟨tt,gl⟩:=zMF.1 m7;dsimp only[gk];split_ifs with h1 h2 h2
      · obtain⟨vd,k6⟩:=zCS h1;obtain⟨uj,k4⟩:=zCS h2;exact ve _ _ vd uj (fun h=>rh (k6.symm.trans
         ((zCA (d tn) h).trans k4))) (k6.symm▸jf) (k4.symm▸gl)
      next=>
       exfalso;rcases zCS h1 with⟨_,k6⟩;rw[←k6] at jf;obtain⟨t,j,jd,k4⟩|h2':=(zMF.1 tt).2
       · rw[←k4] at gl
         have me:tn≠t:=fun h=> by have:=zCA Fin.val h;dsimp[tn] at this;omega
         rcases zSM.1 jf with ha|ha <;>rcases zSM.1 gl with hb|hb <;>
          exact ja tn t me _ _ (ha.symm.trans hb)
       · exact h2 h2'
      next=>
       exfalso;rcases zCS h2 with⟨_,k4⟩;rw[←k4] at gl;obtain⟨t,j,jd,k6⟩|h1':=(zMF.1 ti).2
       · rw[←k6] at jf
         have me:tn≠t:=fun h=> by have:=zCA Fin.val h;dsimp[tn] at this;omega
         rcases zSM.1 gl with ha|ha <;>rcases zSM.1 jf with hb|hb <;>
          exact ja tn t me _ _ (ha.symm.trans hb)
       · exact h1 h1'
      · have gz:∃ t j,t.1<n∧d t j=e1:=((zMF.1 ti).2).resolve_right h1;have hl:∃ t j,t.1<n∧d t j=e2:=
         ((zMF.1 tt).2).resolve_right h2;exact j6 e1 e2 gz hl rh ⟨w,jf,gl⟩
    let D':Fin k→(Fin k→F9)→zFS (F9):=fun i g=>if qV (D i g) then D i g else ∅
    have pv:∀ i g,qV (D' i g):=fun i g=> by
     dsimp only[D'];split_ifs with h
     · exact h
     · exact⟨by
        simp,by
         simp,by simp,fun T hT hs=> by
        have h1:(q0v T).card=3:=(by rw[q08,hT];rfl)
        have h2:=(zCC hs).trans zCE2.le;omega⟩
    have r0:∀ i kf kq,(∀ j:Fin k,j.1< i.1→kf j=kq j)→D' i kf=D' i kq:= by
     intro i kf kq h;simp only[D',rz i kf kq h]
    rcases qq uz a px rj D' pv r0 with
     ⟨g,pz,hgD',r3,r7⟩
    have gp:∀ j1 j2:Fin k,j1≠j2→(∃ w:V,w∈d tn j1∧w∈d tn j2)→Disjoint (g j1) (g j2):= by
     intro j1 j2 gc ⟨w,jf,gl⟩;have pj:∀ x y:Fin k,x≠y→(C tn).v x=(C tn).v y→False:=fun x y ug h=>ug
      ((C tn).inj h)
     have m8:∀ x y:Fin k,x=⟨(y.1+1)%k,zMT _ (by omega)⟩→Disjoint (g y) (g x):= by
      intro x y h;subst h;exact r3 y
     rcases zSM.1 jf with rfl|rfl <;>rcases zSM.1 gl with h|h
     · exact(gc ((C tn).inj h)).elim
     · exact(m8 j1 j2 ((C tn).inj h)).symm
     · exact m8 j2 j1 ((C tn).inj h.symm)
     next=>
      exfalso;apply gc
      have h1:=zCA Fin.val ((C tn).inj h);dsimp at h1;have:=j1.2;have:=j2.2
      have hk:(j1.1+1)%k=if j1.1+1<k then j1.1+1 else 0:= by
       split_ifs with g
       · exact zML g
       · rw[show j1.1+1=k from by omega,zMS3]
      have ho:(j2.1+1)%k=if j2.1+1<k then j2.1+1 else 0:= by
       split_ifs with g
       · exact zML g
       · rw[show j2.1+1=k from by omega,zMS3]
      change (j1.1+1)%k=(j2.1+1)%k at h1
      rw[hk,ho] at h1;apply zFE;split_ifs at h1<;>omega
    have uu:∀ i:Fin k,g i∉D i g:=fun i=> by
     have u2:qV (D i g):= by
      rcases jo (g0 ((C tn).v i)) i g (fun j _=>(q0d.1 (pz j)).2) (fun j1 j2 _ _ gc h1 h2=>gp j1 j2
       gc ⟨_,h1,h2⟩) with⟨hk,vh⟩;rcases jo (g0 ((C tn).v ⟨(i.1+1)%k,zMT _ (by omega)⟩)) i g
       (fun j _=>(q0d.1 (pz j)).2)
       (fun j1 j2 _ _ gc h1 h2=>gp j1 j2 gc ⟨_,h1,h2⟩) with⟨ho,v9⟩;exact qo hk ho vh v9
     have:=hgD' i;dsimp only[D'] at this;rwa[if_pos u2] at this
    let ko:zS2 V→F9:=fun e=>if h:∃ i:Fin k,d tn i=e then g (zCH h) else fc e
    have gu:∀ i:Fin k,ko (d tn i)=g i:=fun i=> by
     have py:∃ j:Fin k,d tn j=d tn i:=⟨i,rfl⟩;dsimp only[ko];rw[zD1 py];exact zCA g (eq_of_heq (j9
      tn _ tn i (zCS py)).2)
    have gn:∀(t:Fin r) (j:Fin (C t).len),t.1<n→ko (d t j)=fc (d t j):=fun t j jd=> by
     dsimp only[ko];rw[zD0];rintro⟨i,g7⟩;have:=zCA Fin.val (j9 tn i t j
      g7).1;dsimp[tn] at this;omega
    have hh:∀(i:Fin k) (e:zS2 V) (v:V),v∈d tn i→ g0 v∈e→((∃ t j,t.1<n∧d t j=e)∨(∃ j:Fin k,j.1< i.1∧d
     tn j=e))→ko (d tn i)≠ko e:= by
     intro i e v hv hm ts g7;apply uu i;rw[gu i] at g7
     have ro:ko e=gk i g e:= by
      dsimp only[gk];obtain⟨t,j,jd,rfl⟩|⟨j,r9,rfl⟩:=ts
      · rw[gn t j jd,zD0];rintro⟨j',hj'⟩;have:=zCA Fin.val (j9 tn j' t j
         hj'.2).1;dsimp[tn] at this;omega
      · rw[gu j,zD1 ⟨j,r9,rfl⟩];exact zCA g (eq_of_heq (j9 tn j tn _ (zCS (⟨j,r9,rfl⟩ : ∃ j':Fin k,
         j'.1< i.1∧d tn j'=d tn j)).2.symm).2)
     have k9:ko e∈gs (g0 v) i g:=ro▸zIG (gk i g) (zMF.2 ⟨zMF.2 ⟨zMU _,ts⟩,hm⟩);rw[g7];obtain
      rfl|rfl:=zSM.1 hv<;>[exact zUL2 _ k9;exact zUR2 _ k9]
    have j7:∀ e:zS2 V,(∃(t:Fin r) (j:Fin (C t).len),t.1<n+1∧d t j=e)→(∃(t:Fin r) (j:Fin (C
     t).len),t.1<n∧d t j=e)∨(∃ i:Fin k,d tn i=e):=fun e ⟨t,j,jd,he⟩=> by
     by_cases h:t.1<n<;>[exact zIL ⟨t,j,h,he⟩;
      (have pl:t=tn:=zFE (by dsimp[tn];omega);subst pl;exact zIR ⟨j,he⟩)]
    refine⟨ko,fun t j jd=>?_,fun e1 e2 gz hl gc hv=>?_,fun e1 e2 gz hl gc ⟨v,kd,jt⟩=>?_,fun e1 e2 gz
     hl gc ⟨e,k8,⟨u,jq,k5⟩,⟨w,jy,gl⟩⟩=>?_⟩
    · by_cases h:t.1<n<;>[(rw[gn t j h];exact k1 t j h);
       (have pl:t=tn:=zFE (by dsimp[tn];omega);subst pl;rw[gu j];exact pz j)]
    next=>
     rcases j7 e1 gz with⟨t1,j1,h1,rfl⟩|⟨i1,rfl⟩ <;>rcases j7 e2 hl with⟨t2,j2,h2,rfl⟩|⟨i2,rfl⟩
     · rw[gn t1 j1 h1,gn t2 j2 h2];exact j6 _ _ ⟨t1,j1,h1,rfl⟩ ⟨t2,j2,h2,rfl⟩ gc hv
     · exfalso;rcases hv with⟨v,kd,jt⟩
       have p5:t1≠tn:=fun h=> by subst h;dsimp[tn] at h1;omega
       rcases zSM.1 kd with rfl|rfl <;>rcases zSM.1 jt with h|h<;>exact ja t1 tn p5 _ _ h
     · exfalso;rcases hv with⟨v,kd,jt⟩
       have p5:tn≠t2:=fun h=> by subst h;dsimp[tn] at h2;omega
       rcases zSM.1 kd with rfl|rfl <;>rcases zSM.1 jt with h|h<;>exact ja tn t2 p5 _ _ h
     · rw[gu i1,gu i2];exact gp i1 i2 (fun h=>gc (zCA (d tn) h)) hv
    next=>
     rcases j7 e1 gz with⟨t1,j1,h1,rfl⟩|⟨i1,rfl⟩ <;>rcases j7 e2 hl with⟨t2,j2,h2,rfl⟩|⟨i2,rfl⟩
     · rw[gn t1 j1 h1,gn t2 j2 h2];exact jh _ _ ⟨t1,j1,h1,rfl⟩ ⟨t2,j2,h2,rfl⟩ gc ⟨v,kd,jt⟩
     · exact(hh i2 _ (g0 v) jt (by rwa[gj])
        (zIL ⟨t1,j1,h1,rfl⟩)).symm
     · exact hh i1 _ v kd jt (zIL ⟨t2,j2,h2,rfl⟩)
     · have ka:i1≠i2:=fun h=>gc (zCA (d tn) h);obtain jd|jd:=zNL2 (zFN ka)
       · exact(hh i2 _ (g0 v) jt (by rwa[gj])
          (zIR ⟨i1,jd,rfl⟩)).symm
       · exact hh i1 _ v kd jt (zIR ⟨i2,jd,rfl⟩)
    next=>
     obtain⟨tm,im,rfl⟩:=gg e k8
     have ju:∀(t1:Fin r) (j1:Fin (C t1).len) (x:V),x∈d t1 j1→x∈d tm im→t1=tm:=fun t1 j1 x r2 ut=> by
      by_contra p5
      rcases zSM.1 r2 with rfl|rfl <;>rcases zSM.1 ut with h|h<;>exact ja t1 tm p5 _ _ h
     rcases j7 e1 gz with⟨t1,j1,h1,rfl⟩|⟨i1,rfl⟩ <;>rcases j7 e2 hl with⟨t2,j2,h2,rfl⟩|⟨i2,rfl⟩
     · rw[gn t1 j1 h1,gn t2 j2 h2];exact mh _ _ ⟨t1,j1,h1,rfl⟩ ⟨t2,j2,h2,rfl⟩ gc ⟨_,k8,⟨u,jq,k5⟩,⟨w,
        jy,gl⟩⟩
     · exfalso;have:=(ju t1 j1 u jq k5).trans (ju tn i2 w gl jy).symm
       subst this;dsimp[tn] at h1;omega
     · exfalso;have:=(ju tn i1 u jq k5).trans (ju t2 j2 w gl jy).symm
       subst this;dsimp[tn] at h2;omega
     next=>
      have v2:tn=tm:=ju tn i1 u jq k5;subst v2;rw[gu i1,gu i2];have ka:i1≠i2:=fun h=>gc (zCA (d
       tn) h)
      by_cases kn:∃ z:V,z∈d tn i1∧z∈d tn i2
      · intro g7;have hd:=gp i1 i2 ka kn;rw[g7,disjoint_self] at hd;have:=(q0d.1 (pz
         i2)).2;rw[hd] at this;simp at this
      next=>
       have mv:∀ a b:Fin k,(∃ z:V,z∈d tn a∧z∈d tn b)→ a=b∨a.1=(b.1+1)%k∨b.1=(a.1+1)%k:= by
        intro a b ⟨z,ha,hb⟩
        rcases zSM.1 ha with rfl|rfl <;>rcases zSM.1 hb with h|h
        · exact zIL ((C tn).inj h)
        · exact zIR (zIL (zCA Fin.val ((C tn).inj h)))
        · exact zIR (zIR (zCA Fin.val ((C tn).inj h.symm)))
        · have h1:=zCA Fin.val ((C tn).inj h);dsimp at h1;have:=a.2;have:=b.2
          have hk:(a.1+1)%k=if a.1+1<k then a.1+1 else 0:= by
           split_ifs with g
           · exact zML g
           · rw[show a.1+1=k from by omega,zMS3]
          have ho:(b.1+1)%k=if b.1+1<k then b.1+1 else 0:= by
           split_ifs with g
           · exact zML g
           · rw[show b.1+1=k from by omega,zMS3]
          change (a.1+1)%k=(b.1+1)%k at h1;rw[hk,ho] at h1;exact zIL (zFE
           (by split_ifs at h1<;>omega))
       have ke:=mv i1 im ⟨u,jq,k5⟩;have km:=mv i2 im ⟨w,gl,jy⟩
       have q2:i2.1=(i1.1+2)%k∨i1.1=(i2.1+2)%k:= by
        have:=i1.2;have:=i2.2;have:=im.2
        have r8:i1.1≠(i2.1+1)%k:=fun h=>kn ⟨(C tn).v i1,zSL _ _,by
         dsimp only[d,q0CE]
         rw[show (⟨(i2.1+1)%(C tn).len,zMT _ (by have:=kr tn;omega)⟩ :
          Fin (C tn).len)=i1 from zFE h.symm]
         exact zSR _ _⟩;have pm:i2.1≠(i1.1+1)%k:=fun h=>kn ⟨(C tn).v i2,by
         dsimp only[d,q0CE]
         rw[show (⟨(i1.1+1)%(C tn).len,zMT _ (by have:=kr tn;omega)⟩ :
          Fin (C tn).len)=i2 from zFE h.symm]
         exact zSR _ _,zSL _ _⟩;have p6:i1.1≠i2.1:=zFN ka
        rcases ke with rfl|ke|ke<;>rcases km with rfl|km|km
        · exact(p6 rfl).elim
        · exact(pm km).elim
        · exact(r8 km).elim
        · exact(r8 ke).elim
        · exact(p6 (ke.trans km.symm)).elim
        · right;rw[ke,km,zMA]
        · exact(pm ke).elim
        · left;rw[km,ke,zMA]
        next=>
         exact(p6 (by
          have m1:(i1.1+1)%k=if i1.1+1<k then i1.1+1 else 0:= by
           split_ifs with g
           · exact zML g
           · rw[show i1.1+1=k from by omega,zMS3]
          have m2:(i2.1+1)%k=if i2.1+1<k then i2.1+1 else 0:= by
           split_ifs with g
           · exact zML g
           · rw[show i2.1+1=k from by omega,zMS3]
          have p4:(i1.1+1)%k=(i2.1+1)%k:=ke.symm.trans km
          rw[m1,m2] at p4;split_ifs at p4<;>omega)).elim
       obtain h2|h2:=q2<;>[(have:i2=⟨(i1.1+2)%k,zMT _ (by omega)⟩:=zFE h2;rw[this];exact r7 i1);
        (have:i1=⟨(i2.1+2)%k,zMT _ (by omega)⟩:=zFE h2;rw[this];exact(r7 i2).symm)]
 exact tp r le_rfl
open Finset SimpleGraph in
private lemma q0 {V : Type*} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj] (ri : ∀ v : V, G.degree v =
 3) (r5 : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) (tv : ∀ e1 e2 : zS2 V, G.IsBridge e1 →
 G.IsBridge e2 → e1 = e2) : ∃ f : zS2 V → F9, z2T G 9 f := by
 classical
 obtain⟨M,hM⟩:=q3 G ri tv;have jk:∀ v:V,∃! w:V,M.Adj v w:=fun v=>hM.1 (hM.2 v);let g0:V→V:=fun v=>
  zCH (jk v);have gw:∀ v:V,M.Adj v (g0 v):=fun v=>(zCS (jk v)).1;have jm:∀ v w:V,M.Adj v w→w=g0 v:=
  fun v w h=>(zCS (jk v)).2 w h;have gj:∀ v:V,g0 (g0 v)=v:=fun v=>(jm (g0 v) v (gw v).symm).symm
 have td:∀ v:V,g0 v≠v:=fun v h=>(M.adj_sub (gw v)).ne h.symm;let k7:V→zS2 V:=fun v=>s(v,g0 v);have
  mg:∀ v:V,k7 (g0 v)=k7 v:=fun v=>(by dsimp[k7];rw[gj,zSW])
 have j5:∀ u v:V,k7 u=k7 v↔u=v∨u=g0 v:=fun u v=> by
  dsimp[k7];rw[zSE];refine⟨fun h=>h.elim (fun h1=>zIL h1.1) (fun h2=>zIR h2.1),fun h=>?_⟩;obtain
   rfl|rfl:=h<;>[exact zIL ⟨rfl,rfl⟩;exact zIR ⟨rfl,gj v⟩]
 let j0:zFS (zS2 V):=univ.image k7;let gv:={e:zS2 V // e∈j0};let p:V→ gv:=fun v=>⟨k7 v,zIG k7
  (zMU v)⟩;let F:zSG V:={
  Adj:=fun u v=>G.Adj u v∧¬M.Adj u v
  symm:=⟨fun _ _ h=>⟨h.1.symm,fun hm=>h.2 hm.symm⟩⟩
  loopless:=⟨fun _ h=>h.1.ne rfl⟩ };have mf:∀ u v:V,M.Adj u v↔v=g0 u:=fun u v=>⟨jm u v,fun h=>
  h▸gw u⟩
 have hg:∀ v:V,F.degree v=2:=fun v=> by
  have vc:g0 v∈zNB G v:=(zNF _ _ _).2 (M.adj_sub (gw v));have g7:zNB F v=(zNB G v).erase (g0 v):=
   (by ext w;simp only[mem_neighborFinset,zME,F,mf,and_comm]);rw[←zCD,g7,zCE vc,zCD,ri v]
 have j3:∀ u w:V,F.Adj u w→p u≠p w:=fun u w h g7=> by
  obtain rfl|h1:=(j5 u w).1 (zCA Subtype.val g7)<;>[exact h.1.ne rfl;exact h.2 ((mf u w).2 (by
   rw[h1,gj]))]
 have ji:∀ u x w:V,u≠w→F.Adj u x→F.Adj x w→p u≠p w:=fun u x w k0 h1 h2 g7=> by
  obtain rfl|hm:=(j5 u w).1 (zCA Subtype.val g7)
  · exact k0 rfl
  · exact r5 u x w h1.1 h2.1 (by rw[hm];exact M.adj_sub (gw w).symm)
 rcases q0B8 g0 mg j5 F hg (fun _ _ _ a b c=>r5 _ _ _ a.1 b.1 c.1) j3 ji with ⟨g8,g3,mq,kj⟩
 obtain⟨r,C0,po,rp⟩:=qJ F hg
 have hp:∀ t:Fin r,∃ C:zFC F,4≤C.len∧(∀ i:Fin C.len,∃ j:Fin (C0 t).len,C.v i=(C0 t).v j)∧
  (∀ j:Fin (C0 t).len,∃ i:Fin C.len,C.v i=(C0 t).v j)∧(∀ i:Fin C.len,(C.len=4∨i.1≠C.len-2)→ g8 (p
   (C.v i))≠g8 (p (C.v ⟨(i.1+2)%C.len,zMT _ (by have:=C.hlen;omega)⟩))):= by
  intro t;obtain⟨h4,mt|⟨h5,i0,kp⟩⟩:=kj (C0 t)
  · exact⟨C0 t,h4,fun i=>⟨i,rfl⟩,fun j=>⟨j,rfl⟩,fun i _=>mt i⟩
  next=>
   obtain⟨C',hlen',hv'⟩:=q0b (C0 t) (i0.1+2)
   have t8:∀ j:Fin (C0 t).len,∃ i:Fin C'.len,C'.v i=(C0 t).v j:=fun j=> by
    refine⟨⟨(j.1+(C0 t).len*2-(i0.1+2))%(C0 t).len,by rw[hlen'];exact zMT _ (by omega)⟩,?_⟩
    rw[hv'];congr 1;apply zFE;have:=i0.2;have:=j.2;simp only[zMA]
    rw[show j.1+(C0 t).len*2-(i0.1+2)+(i0.1+2) =j.1+(C0 t).len*2 from by
     omega,
     Nat.add_mul_mod_self_left,zML j.2]
   refine⟨C',hlen'▸h4,fun i=>⟨_,hv' i⟩,t8,fun i hi=>?_⟩;have ka:i.1≠C'.len-2:=hi.resolve_left
    (by omega)
   have v7:(⟨((i.1+(i0.1+2))%(C0 t).len+2)%(C0 t).len,zMT _ (by omega)⟩:Fin (C0 t).len) =
    ⟨((i.1+2)%C'.len+(i0.1+2))%(C0 t).len,zMT _ (by omega)⟩:= by
    apply zFE;simp only[hlen',zMA]
    congr 1;omega
   rw[hv' i,hv' ⟨(i.1+2)%C'.len,zMT _ (by omega)⟩,← v7];refine kp ⟨(i.1+(i0.1+2))%(C0 t).len,zMT _
    (by omega)⟩ fun g7=>ka ?_;have h1:=zCA Fin.val g7;dsimp at h1;have t0:i.1<(C0 t).len:=
    hlen'▸i.2;have uc:=i0.2;have vu:C'.len=(C0 t).len:=hlen'
   suffices i.1=(C0 t).len-2 by
    omega
   by_cases g1:i.1+(i0.1+2)<(C0 t).len
   · rw[zML g1] at h1;omega
   next=>
    by_cases g2:i.1+(i0.1+2)<2*(C0 t).len
    · have hm:(i.1+(i0.1+2))%(C0 t).len=i.1+(i0.1+2)-(C0 t).len:= by
       conv_lhs=>rw[show i.1+(i0.1+2)=(i.1+(i0.1+2)-(C0 t).len)+(C0 t).len from by omega]
       exact(Nat.add_mod_right _ _).trans (zML (by omega))
      rw[hm] at h1;omega
    · have hm:(i.1+(i0.1+2))%(C0 t).len=i.1+(i0.1+2)-2*(C0 t).len:= by
       conv_lhs=>rw[show i.1+(i0.1+2)=(i.1+(i0.1+2)-2*(C0 t).len)+(C0 t).len*2 from by omega]
       exact(Nat.add_mul_mod_self_left _ _ _).trans (zML (by omega))
      rw[hm] at h1;omega
 let C:Fin r→zFC F:=fun t=>zCH (hp t);have kr:∀ t:Fin r,4≤(C t).len:=fun t=>(zCS (hp
  t)).1
 have ja:∀ t1 t2:Fin r,t1≠t2→∀ i j,(C t1).v i≠(C t2).v j:=fun t1 t2 gc i j g7=> by
  obtain⟨i',hi'⟩:=(zCS (hp t1)).2.1 i;obtain⟨j',hj'⟩:=(zCS (hp t2)).2.1 j;obtain⟨_,_,kp⟩:=po ((C
   t1).v i);have h1:(⟨t1,i'⟩ : Σ t,Fin (C0 t).len)=⟨t2,j'⟩:=(kp ⟨t1,i'⟩ hi'.symm).trans (kp ⟨t2,j'⟩
   (g7▸hj'.symm)).symm;exact gc (zCA Sigma.fst h1)
 let d:(t:Fin r)→Fin (C t).len→zS2 V:=fun t i=>
  s((C t).v i,(C t).v ⟨(i.1+1)%(C t).len,zMT _ (by have:=kr t;omega)⟩)
 have j9:∀ t1 i1 t2 i2,d t1 i1=d t2 i2→t1=t2∧HEq i1 i2:=fun t1 i1 t2 i2 g7=> by
  have pl:t1=t2:=(by by_contra gc;rcases zSE.1 g7 with⟨h1,_⟩|⟨h1,_⟩<;>exact ja t1 t2 gc _ _ h1)
  subst pl;refine⟨rfl,heq_of_eq ?_⟩;have h4:=kr t1;obtain⟨h1,_⟩|⟨h1,h2⟩:=zSE.1 g7
  · exact(C t1).inj h1
  next=>
   exfalso;have a1:=zCA Fin.val ((C t1).inj h1);have a2:=zCA Fin.val ((C t1).inj h2)
   dsimp at a1 a2;have vv:=kr t1;have:=i1.2;have:=i2.2
   have hk:(i2.1+1)%(C t1).len=if i2.1+1<(C t1).len then i2.1+1 else 0:= by
    split_ifs with g
    · exact zML g
    · rw[show i2.1+1=(C t1).len from by omega,zMS3]
   have ho:(i1.1+1)%(C t1).len=if i1.1+1<(C t1).len then i1.1+1 else 0:= by
    split_ifs with g
    · exact zML g
    · rw[show i1.1+1=(C t1).len from by omega,zMS3]
   rw[hk] at a1;rw[ho] at a2;split_ifs at a1 a2<;>omega
 have gg:∀ e:zS2 V,e∈F.edgeSet→∃ t i,d t i=e:= by
  intro e he
  induction e using Sym2.ind with
  | _ u w=>
    obtain⟨t,j,rd⟩:=rp he;obtain⟨i,hi⟩:=(zCS (hp t)).2.2.1 j
    have u1:(C t).len=(C0 t).len:= by
     have h1:Fintype.card (Fin (C t).len)≤Fintype.card (Fin (C0 t).len):=
      Fintype.card_le_of_injective (fun a=>zCH ((zCS (hp t)).2.1 a)) fun a b h=>(C t).inj (by
       have ha:=zCS ((zCS (hp t)).2.1 a);have hb:=zCS ((zCS (hp t)).2.1 b)
       exact ha.trans ((zCA (C0 t).v h).trans hb.symm));have h2:Fintype.card (Fin (C0
      t).len)≤Fintype.card (Fin (C t).len):=Fintype.card_le_of_injective (fun a=>zCH ((zCS (hp
      t)).2.2.1 a)) fun a b h=>(C0 t).inj (by
       have ha:=zCS ((zCS (hp t)).2.2.1 a);have hb:=zCS ((zCS (hp t)).2.2.1 b)
       exact ha.symm.trans ((zCA (C t).v h).trans hb));simp at h1 h2;omega
    have h4:=kr t;let ip:Fin (C t).len:=⟨(i.1+1)%(C t).len,zMT _ (by omega)⟩;let im:Fin (C t).len:=
     ⟨(i.1+(C t).len-1)%(C t).len,zMT _ (by omega)⟩
    have r6:(⟨(im.1+1)%(C t).len,zMT _ (by omega)⟩:Fin (C t).len)=i:= by
     apply zFE;dsimp[im]
     by_cases u7:i.1=0
     · simp[u7,zML (by omega:(C t).len-1<(C t).len),
        show (C t).len-1+1=(C t).len from by omega]
     · have rg:i.1<(C t).len:=i.2;have tu:i.1-1<(C t).len:=Nat.lt_of_le_of_lt (Nat.sub_le _ _) rg
       rw[show i.1+(C t).len-1=(C t).len+(i.1-1) from by
        omega,
        Nat.add_mod_left,zML tu,Nat.sub_add_cancel (Nat.pos_of_ne_zero u7),zML rg]
    have p1:F.Adj ((C t).v i) ((C0 t).v ⟨(j.1+1)%(C0 t).len,
     zMT _ (by omega)⟩):= by rw[hi];exact(C0 t).adj j
    have pq:({(C t).v ip,(C t).v im}:zFS V)=zNB F ((C t).v i):=zEQ (fun z hz=> by
     simp only[zMI,zMS] at hz;obtain rfl|rfl:=hz
     · exact(zNF _ _ _).2 ((C t).adj i)
     · exact(zNF _ _ _).2 (by have:=(C t).adj im;rw[r6] at this;exact this.symm))
     (by
      rw[zCD,hg,zCR ((C t).inj.ne fun h=> by
      have h1:=zCA Fin.val h;dsimp[ip,im] at h1;have:=i.2;have:=kr t
      have mp:(i.1+1)%(C t).len=if i.1+1<(C t).len then i.1+1 else 0:= by
       split_ifs with g
       · exact zML g
       · rw[show i.1+1=(C t).len from by omega,zMS3]
      have mm:(i.1+(C t).len-1)%(C t).len =if i.1=0 then (C t).len-1 else i.1-1:= by
       split_ifs with g
       · rw[g,zero_add,zML (by omega)]
       · rw[show i.1+(C t).len-1=(C t).len+(i.1-1) from by
          omega,
          Nat.add_mod_left,zML (by omega)]
      rw[mp,mm] at h1;split_ifs at h1<;>omega)])
    have rf:(C0 t).v ⟨(j.1+1)%(C0 t).len,zMT _ (by omega)⟩∈
     ({(C t).v ip,(C t).v im}:zFS V):=pq.symm▸(zNF _ _ _).2 p1;simp only[zMI,zMS] at rf;obtain
     k6|k4:=rf
    · exact⟨t,i,by dsimp[d];rw[←k6,hi];exact rd⟩
    · exact⟨t,im,by dsimp[d];rw[r6,← k4,hi,zSW];exact rd⟩
 obtain⟨fc,k1,j6,jh,mh⟩:=q0V g0 gj F hg (fun x=>g8 (p x)) mq C kr
  (fun t=>(zCS (hp t)).2.2.2) ja d (fun _ _=>rfl) j9 gg
 have jn:∀ e:zS2 V,e∈F.edgeSet→∃ t i,t.1<r∧d t i=e:=fun e he=> by
  rcases gg e he with⟨t,i,hi⟩;exact⟨t,i,t.2,hi⟩
 let f:zS2 V→F9:=fun e=>if hm:e∈j0 then {0,q0H (g8 ⟨e,hm⟩)} else fc e
 have ta:∀ u w:V,s(u,w)∈j0↔M.Adj u w:=fun u w=> by
  simp only[j0,zMG,zMU,zTA,k7,zSE,mf];refine⟨fun ⟨v,h⟩=>?_,fun h=>⟨u,zIL ⟨rfl,h.symm⟩⟩⟩;obtain⟨rfl,
   rfl⟩|⟨rfl,rfl⟩:=h<;>[rfl;exact(gj v).symm]
 have gx:∀ e:zS2 V,e∈G.edgeSet→(e∈j0)∨(e∉j0∧e∈F.edgeSet):=fun e he=> by
  induction e using Sym2.ind with
  | _ u w=>
    by_cases hm:s(u,w)∈j0<;>[exact zIL hm;exact zIR ⟨hm,he,fun h=>hm ((ta u w).2 h)⟩]
 have pc:∀ e:zS2 V,e∈j0→(0:Fin 9)∈f e:=fun e hm=> by simp[f,hm]
 have mo:∀ e:zS2 V,e∉j0→e∈F.edgeSet→(0:Fin 9)∉f e:=fun e p8 k8 h0=> by
  simp only[f,zD0 p8] at h0;obtain⟨t,i,rm⟩:=gg e k8;have uh:(0:Fin 9)∈fc (d t i):=rm.symm▸h0
  exact(q0o.1 ((q0d.1 (k1 t i t.2)).1 uh)).1 rfl
 have kc:∀ eN eF:zS2 V,eN∈j0→eF∉j0→eF∈F.edgeSet→(∃ v:V,v∈eN∧v∈eF)→Disjoint (f eN) (f eF):= by
  intro eN eF hm p8 k8 ⟨v,v0,u8⟩;have tw:(⟨eN,hm⟩:gv)=p v:=(g3 ⟨eN,hm⟩ v v0).symm;obtain⟨t,i,g7⟩:=
   gg eF k8;have k2:=(q0d.1 (k1 t i t.2)).1;rw[g7] at k2
  have tg:q0H (g8 (p v))∉fc eF:=fun hc=> by
   have th:=q0o.1 (k2 hc);rw[←g7] at u8;obtain rfl|rfl:=zSM.1 u8<;>[exact th.2.1 rfl;
    exact th.2.2 rfl]
  simp only[f,zD1 hm,zD0 p8,tw];rw[zDL];intro x r2 u6;simp only[zMI,zMS] at r2;obtain rfl|rfl:=r2
   <;>[exact(q0o.1 (k2 u6)).1 rfl;exact tg u6]
 refine⟨f,fun e he=>?_,fun e1 e2 kw m7 gc hv=>?_,fun e1 e2 kw m7 gc ⟨e,he,⟨u,jq,k5⟩,⟨w,jy,gl⟩⟩=>?_⟩
 · obtain hm|⟨p8,k8⟩:=gx e he
   · simp only[f,zD1 hm];exact zCR (q0a _).symm
   · simp only[f,zD0 p8];rcases gg e k8 with⟨t,i,rm⟩;rw[←rm] at *;exact(q0d.1 (k1 t i t.2)).2
 next=>
  rcases gx e1 kw with hk|⟨jx,mc⟩ <;>rcases gx e2 m7 with ho|⟨jr,m3⟩
  · exfalso;rcases hv with⟨v,kd,jt⟩
    exact gc (zCA Subtype.val ((g3 ⟨e1,hk⟩ v kd).symm.trans (g3 ⟨e2,ho⟩ v jt)))
  · exact kc e1 e2 hk jr m3 hv
  · exact(kc e2 e1 ho jx mc (hv.imp fun _ h=>h.symm)).symm
  · simp only[f,zD0 jx,zD0 jr];exact j6 e1 e2 (jn e1 mc) (jn e2 m3) gc hv
 next=>
  rcases gx e1 kw with hk|⟨jx,mc⟩ <;>rcases gx e2 m7 with ho|⟨jr,m3⟩
  next=>
   obtain p9|⟨_,r4⟩:=gx e he
   · have h1:=(g3 ⟨e1,hk⟩ u jq).symm.trans (g3 ⟨e,p9⟩ u k5);have h2:=(g3 ⟨e,p9⟩ w jy).symm.trans
      (g3 ⟨e2,ho⟩ w gl);exact(gc (zCA Subtype.val (h1.trans h2))).elim
   next=>
    have k0:u≠w:=fun h=> by
     subst h;exact gc (zCA Subtype.val ((g3 ⟨e1,hk⟩ u jq).symm.trans (g3 ⟨e2,ho⟩ u gl)))
    have ry:e=s(u,w):= by
     induction e using Sym2.ind with
     | _ a b=>
       rcases zSM.1 k5 with rfl|rfl <;>rcases zSM.1 jy with rfl|rfl
       · exact(k0 rfl).elim
       · rfl
       · exact zSW
       · exact(k0 rfl).elim
    have h6:F.Adj u w:=(by rw[ry] at r4;exact r4)
    have v3:(⟨e1,hk⟩:gv)=p u:=(g3 ⟨e1,hk⟩ u jq).symm;have uq:(⟨e2,ho⟩:gv)=p w:=(g3 ⟨e2,ho⟩ w
     gl).symm;simp only[f,zD1 hk,zD1 ho,v3,uq];intro g7;have hm:q0H (g8 (p u))∈({0,q0H (g8 (p
     w))}:F9):=(by rw[←g7];simp);simp only[zMI,zMS] at hm;exact hm.elim (q0a _) fun h=>mq u w h6
     (q0r h)
  · intro g7;exact mo e2 jr m3 (g7▸pc e1 hk)
  · intro g7;exact mo e1 jx mc (g7.symm▸pc e2 ho)
  next=>
   obtain p9|⟨_,r4⟩:=gx e he
   next=>
    have q1:u=w∨w=g0 u:= by
     have:=(g3 ⟨e,p9⟩ w jy).trans (g3 ⟨e,p9⟩ u k5).symm;exact((j5 w u).1 (zCA Subtype.val this)).imp
      Eq.symm id
    obtain rfl|rfl:=q1
    · intro g7;have hd:=j6 e1 e2 (jn e1 mc) (jn e2 m3) gc ⟨u,jq,gl⟩;simp only[f,zD0 jx,zD0
       jr] at g7;rw[g7,disjoint_self] at hd;obtain⟨t,i,rfl⟩:=gg e2 m3;have:=(q0d.1 (k1 t i
       t.2)).2;rw[hd] at this;simp at this
    · simp only[f,zD0 jx,zD0 jr];exact jh e1 e2 (jn e1 mc) (jn e2 m3) gc ⟨u,jq,gl⟩
   · simp only[f,zD0 jx,zD0 jr];exact mh e1 e2 (jn e1 mc) (jn e2 m3) gc ⟨e,r4,⟨u,jq,k5⟩,⟨w,jy,gl⟩⟩
open Finset in
private lemma qR {V E : Type*} (M : zLM V E) (f : E → F9) (c : ∀ e : E, (f e).card =
 2) (hadj : ∀ ⦃e1 e2 : E⦄, e1 ≠ e2 → (∃ v : V, v ∈ M.inc e1 ∧ v ∈ M.inc e2) →
 Disjoint (f e1) (f e2)) (m : ∀ ⦃e1 e2 e : E⦄, e1 ≠ e2 → e ≠ e1 → e ≠ e2 → (∀ v : V,
 ¬ (v ∈ M.inc e1 ∧ v ∈ M.inc e2)) → (∃ u : V, u ∈ M.inc e1 ∧ u ∈ M.inc e) → (∃ w : V, w ∈ M.inc e ∧
 w ∈ M.inc e2) → f e1 ≠ f e2) : zM2 M 9 f := by
 refine⟨c,hadj,fun e1 e2 hne ⟨e,n,p⟩=>?_⟩
 by_cases b:∃ v:V,v∈M.inc e1∧v∈M.inc e2
 · intro k;have q:=hadj hne b;rw[k,disjoint_self] at q;have:=c e2;rw[q] at this;simp at this
 · have d:∀ v:V,¬(v∈M.inc e1∧v∈M.inc e2):=fun v r=>b ⟨v,r⟩
   by_cases h:e=e1
   · subst h;rcases p with⟨w,l,j⟩;exact(d w ⟨l,j⟩).elim
   · by_cases g:e=e2<;>[(subst g;rcases n with⟨u,l,j⟩;exact(d u ⟨l,j⟩).elim);exact m hne h g d n p]
open Finset in
private lemma q01 {M : zFS (F9)} (r : q0e M) (hc : M.card ≤ 2) : ∃ c b d l : Fin 9, ([c, b, d,
 l].Nodup) ∧ ∀ e ∈ M, e = {c, b} ∨ e = {d, l} := by
 have k:∀ S:F9,S.card≤8→∃ x:Fin 9,x∉S:=fun S hS=> by
  have:0<((univ:F9)\S).card:=(by rw[zCD2 (zSU S),zCU,zFF];omega);rcases zCP.1 this with⟨x,
   w⟩;exact⟨x,(zMD.1 w).2⟩
 by_cases h0:M.card=0
 · rw[card_eq_zero.1 h0];exact⟨0,1,2,3,by simp[zFX],by simp⟩
 next=>
  by_cases h1:M.card=1
  next=>
   obtain⟨q,rfl⟩:=zM1.1 h1;obtain⟨c,b,f,rfl⟩:=zC2.1 (r.1 q (by simp));rcases k {c,
    b} (by rw[zCR f];omega) with⟨d,g⟩;have p:d∉({c,b}:F9):=g;have n:(insert d ({c,b}:F9)).card≤8:=
    (by rw[zCI p,zCR f];omega);obtain⟨l,j⟩:=k (insert d {c,b}) n;simp only[zMI,zMS,not_or] at g j
   have h2:d∉({c,b}:F9):=(by simp[g]);have h3:l∉({c,b,d}:F9):=(by simp[j]);refine⟨c,b,d,l,?_,fun e
    v=>zIL (zMS.1 v)⟩;simp[f,zNY2 g.1,zNY2 g.2,zNY2 j.1,zNY2 j.2.1,zNY2 j.2.2]
  next=>
   have h2:M.card=2:=(by omega);obtain⟨q,z,t,rfl⟩:=zC2.1 h2;have hd:=r.2 q (by simp) z (by simp) t
   obtain⟨c,b,f,rfl⟩:=zC2.1 (r.1 q (by simp));obtain⟨d,l,u,rfl⟩:=zC2.1 (r.1 z (by simp));refine⟨c,b,
    d,l,?_,fun e v=> by simpa using v⟩;have m:∀ x∈({c,b}:F9),∀ y∈({d,l}:F9),x≠y:=fun x w y hy h=>
    zDL.1 hd w (h▸hy);simp[f,u,m c (by simp) d (by simp),m c (by simp) l (by simp),
    m b (by simp) d (by simp),m b (by simp) l (by simp)]
open Finset in
private lemma q02 (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 9) (ha : [a0, a1, a2, a3].Nodup) (hb : [b0, b1, b2,
 b3].Nodup) : ∃ σ : Equiv.Perm (Fin 9), σ a0 = b0 ∧ σ a1 = b1 ∧ σ a2 = b2 ∧ σ a3 = b3 := by
 let A:F9:={a0,a1,a2,a3};let B:F9:={b0,b1,b2,b3};simp only[List.nodup_cons,List.mem_cons,
  List.not_mem_nil,zOF,not_or,List.nodup_nil,zAT,zNU] at ha hb;obtain⟨⟨k,t,q⟩,⟨d,h⟩,m⟩:=
  ha;obtain⟨⟨f,r,p⟩,⟨g,n⟩,j⟩:=hb
 have g6:(univ\A).card=5:= by
  have h4:A.card=4:= by
   rw[zCI (by simp[k,t,q]),
    zCI (by simp[d,h]),zCR m]
  rw[zCD2 (zSU A),zCU,zFF,h4]
 have g5:(univ\B).card=5:= by
  have h4:B.card=4:= by
   rw[zCI (by simp[f,r,p]),
    zCI (by simp[g,n]),zCR j]
  rw[zCD2 (zSU B),zCU,zFF,h4]
 let g0:{x:Fin 9 // x∈univ\A} ≃ {x:Fin 9 // x∈univ\B}:=
  Fintype.equivOfCardEq (by rw[zCC3,zCC3,g6,g5]);let b:Fin 9→Fin 9:=fun x=>if hA:x∈A then
  if x=a0 then b0 else if x=a1 then b1 else if x=a2 then b2 else b3
  else (g0 ⟨x,zMD.2 ⟨zMU x,hA⟩⟩).1;have w:∀ x∈A,b x∈B:=fun x u=>
  (by simp only[b,zD1 u];split_ifs<;>simp[B])
 have l:∀ x,(u:x∉A)→b x∉B:=fun x u=> by
  simp only[b,zD0 u];exact(zMD.1 (g0 ⟨x,zMD.2 ⟨zMU x,u⟩⟩).2).2
 have g1:zIN b:=fun x y c=> by
  by_cases u:x∈A<;>by_cases hy:y∈A
  next=>
   have v:∀ z∈A,(z=a0∧b z=b0)∨(z=a1∧b z=b1)∨(z=a2∧b z=b2)∨(z=a3∧b z=b3):=fun z hz=>(by
    simp only[A,zMI,zMS] at hz;obtain rfl|rfl|rfl|rfl:=hz<;>[exact zIL ⟨rfl,by simp[b,A]⟩;
     exact zIR (zIL ⟨rfl,by simp[b,A,zNY2 k]⟩); exact zIR (zIR (zIL ⟨rfl,
     by simp[b,A,zNY2 t,zNY2 d]⟩)); exact zIR (zIR (zIR ⟨rfl,by simp[b,A,zNY2 q,zNY2 h,zNY2 m]⟩))])
   rcases v x u with⟨rfl,e1⟩|⟨rfl,e1⟩|⟨rfl,e1⟩|⟨rfl,e1⟩ <;>
    obtain⟨rfl,e2⟩|⟨rfl,e2⟩|⟨rfl,e2⟩|⟨rfl,e2⟩:=v y hy
   all_goals first
    | rfl
    | (exfalso;rw[e1,e2] at c;first
       | exact f c | exact r c | exact p c
       | exact g c | exact n c | exact j c
       | exact f c.symm | exact r c.symm | exact p c.symm
       | exact g c.symm | exact n c.symm | exact j c.symm)
  · exact(l y hy (c▸w x u)).elim
  · exact(l x u (c.symm▸w y hy)).elim
  · simp only[b,zD0 u,zD0 hy] at c;exact zCA Subtype.val (g0.injective (zSX c))
 exact⟨Equiv.ofBijective b (Finite.injective_iff_bijective.1 g1),
  by
   simp[b,A],by
    simp[b,A,zNY2 k],
  by
   simp[b,A,zNY2 t,zNY2 d],
  by simp[b,A,zNY2 q,zNY2 h,zNY2 m]⟩
open Finset in
private lemma q03 {fw fz : F9} (hq : fw.card = 2) (hn : fz.card =
 2) (gi : Disjoint fw fz) {Mw Mz : zFS (F9)} (hc : q0e Mw) (gl : q0e Mz) : ∃ fuw fvw fuz fvz fuv :
 F9, fuw.card = 2 ∧ fvw.card = 2 ∧ fuz.card = 2 ∧ fvz.card = 2 ∧ fuv.card = 2 ∧ Disjoint fw fuw ∧
 Disjoint fw fvw ∧ Disjoint fz fuz ∧ Disjoint fz fvz ∧ Disjoint fuv fuw ∧ Disjoint fuv fvw ∧
 Disjoint fuv fuz ∧ Disjoint fuv fvz ∧ Disjoint fuw fvw ∧ Disjoint fuz fvz ∧ Disjoint fuw fuz ∧
 Disjoint fvw fvz ∧ fuw ≠ fvz ∧ fvw ≠ fuz ∧ fuv ≠ fw ∧ fuv ≠ fz ∧ fuw ≠ fz ∧ fvw ≠ fz ∧ fuz ≠ fw ∧
 fvz ≠ fw ∧ fuw ∉ Mw ∧ fvw ∉ Mw ∧ fuz ∉ Mz ∧ fvz ∉ Mz := by
 obtain⟨c0,c1,hu,rfl⟩:=zC2.1 hq;obtain⟨c2,c3,hs,rfl⟩:=zC2.1 hn;let R:=(univ:F9)\({c0,c1}∪{c2,c3})
 have gs:R.card=5:=(by rw[zCD2 (zSU _),zCU,zFF,zCU2 gi,zCR hu,zCR hs]);obtain⟨c4,hd⟩:=zCP.1
  (by omega:0<R.card);rcases q09 (by rw[zCE hd,gs]:4≤(R.erase c4).card) with
  ⟨c5,t,u,c8,gv,gz,hg,gq,hp,hv,hw,g6,gh,gg⟩
 have l:∀(M:zFS (F9)),q0e M→∀(x a b:Fin 9),a≠b→x≠a→x≠b→({x,a}:F9)∉M∨({x,b}:F9)∉M:= by
  intro M hM x a b hab hxa _;by_contra h;rw[not_or,zNN,zNN] at h
  have k:({x,a}:F9)≠{x,b}:=fun he=> by
   have hm:a∈({x,b}:F9):=(by rw[←he];simp);simp only[zMI,zMS] at hm;exact hm.elim (fun h0=>hxa
    h0.symm) hab
  exact zDL.1 (hM.2 _ h.1 _ h.2 k) (zI0 x {a}) (zI0 x {b})
 have m:∀ x∈R,x∉({c0,c1}:F9)∧x∉({c2,c3}:F9):=fun x hx=>not_or.1 (zMU2.not.1 (zMD.1 hx).2);have
  gd:t∈R:=zOE gz;have gf:u∈R:=zOE hg;have gu:c8∈R:=zOE gq
 have h1:∃ z s2 s3:Fin 9,({z,s2,s3}:F9)={t,u,c8}∧z≠s2∧z≠s3∧s2≠s3∧({c2,z}:F9)∉Mw:= by
  rcases l Mw hc c2 t u g6 (fun h=>(m t gd).2 (by simp[h]))
   (fun h=>(m u gf).2 (by simp[h])) with h|h<;>[exact⟨t,u,c8,rfl,g6,gh,gg,h⟩;
   exact⟨u,t,c8,insert_comm u t {c8},g6.symm,gg,gh,h⟩]
 obtain⟨z,s2,s3,q,g8,gb,g2,n⟩:=h1
 have gx:s2∈R:= by
  have:s2∈({t,u,c8}:F9):=q ▸ by
   simp
  simp only[zMI,zMS] at this
  rcases this with rfl|rfl|rfl<;>assumption
 have gy:s3∈R:= by
  have:s3∈({t,u,c8}:F9):=q ▸ by
   simp
  simp only[zMI,zMS] at this
  rcases this with rfl|rfl|rfl<;>assumption
 have h2:∃ r2 r3:Fin 9,({z,r2,r3}:F9)={t,u,c8}∧z≠r2∧z≠r3∧r2≠r3∧({c3,r2}:F9)∉Mw:= by
  rcases l Mw hc c3 s2 s3 g2 (fun h=>(m s2 gx).2 (by simp[h]))
   (fun h=>(m s3 gy).2 (by simp[h])) with h|h<;>[exact⟨s2,s3,q,g8,gb,g2,h⟩;
   exact⟨s3,s2,by rw[←q,zCM s2 s3],gb,g8,g2.symm,h⟩]
 obtain⟨r2,r3,h7,j0,hz,j1,p⟩:=h2;let v:Fin 9→Fin 9:=fun i=>if i.1=0 then c0 else if i.1=1 then
  c1 else if i.1=2 then c2 else if i.1=3 then c3 else if i.1=4 then c4 else if i.1=5 then c5 else if
  i.1=6 then z else if i.1=7 then r2 else r3
 have gk:(univ.image v).card=9:= by
  have hi:univ.image v=(univ:F9):= by
   have h6:{c0,c1}∪{c2,c3}∪{c4,c5}∪{z,r2,r3}⊆univ.image v:= by
    intro x hx;simp only[zMU2,zMI,zMS] at hx;rcases hx with (((rfl|rfl) | (rfl|rfl)) | (rfl |
     rfl)) | (rfl|rfl | rfl)<;>[exact zIG v (zMU 0);exact zIG v (zMU 1);exact zIG v (zMU 2);exact
     zIG v (zMU 3); exact zIG v (zMU 4);exact zIG v (zMU 5);exact zIG v (zMU 6);exact zIG v (zMU 7);
     exact zIG v (zMU 8)]
   have hf:({c0,c1}∪{c2,c3}∪{c4,c5}∪{z,r2,r3}:F9)=univ:= by
    rw[h7];apply eq_univ_of_forall;intro x
    by_cases h0:x∈({c0,c1}∪{c2,c3}:F9)
    · exact zUL2 _ (zUL2 _ h0)
    next=>
     have ht:x∈R:=zMD.2 ⟨zMU x,h0⟩
     have hr:R={c4,c5}∪{t,u,c8}:=Eq.symm (zEQ
      (fun y hy=> by
       obtain r|w:=zMU2.1 hy
       · obtain rfl|r:=zMI.1 r<;>[exact hd;(rw[zMS.1 r];exact zOE gv)]
       · simp only[zMI,zMS] at w;obtain rfl|rfl|rfl:=w
         · exact gd
         · exact gf
         · exact gu)
      (by
       rw[gs,zCU2 (by
       rw[zDL];intro y r w;simp only[zMI,zMS] at r w
       rcases r with rfl|rfl<;>rcases w with h|h|h
       · exact(zME.1 gz).1 h.symm
       · exact(zME.1 hg).1 h.symm
       · exact(zME.1 gq).1 h.symm
       · exact hp h
       · exact hv h
       · exact hw h),
       zCR (zME.1 gv).1.symm,zCI (by simp[g6,gh]),zCR gg]))
     obtain h45|gw:=zMU2.1 (hr▸ht)<;>[exact zUL2 _ (zUR2 _ h45);exact zUR2 _ gw]
   exact eq_univ_iff_forall.2 fun x=>(hf▸h6) (zMU x)
  rw[hi,zCU,zFF]
 have gp:zIN v:=fun i j h=>injOn_of_card_image_eq (by rw[gk,zCU,zFF]) (zMU i) (zMU j) h;have k:∀ i
  j:Fin 9,i≠j→v i≠v j:=fun i j=>gp.ne;have g:∀ a b c d:Fin 9,a≠c→ a≠d→b≠c→b≠d→Disjoint ({v a,
  v b}:F9) {v c,v d}:=fun a b c d h1 h2 h3 h4=>qA (k a c h1) (k a d h2) (k b c h3) (k b d h4)
 have f:∀ a b c d:Fin 9,a≠c→ a≠d→({v a,v b}:F9)≠{v c,v d}:=fun a b c d h1 h2 he=> by
  have hm:v a∈({v c,v d}:F9):=(by rw[←he];simp);simp only[zMI,zMS] at hm;exact hm.elim (k a c h1)
   (k a d h2)
 have hb:({v 0,v 1}:F9)={c0,c1}:=rfl;have h8:({v 2,v 3}:F9)={c2,c3}:=rfl;rw[←hb,← h8];change ({v 2,
  v 6}:F9)∉Mw at n;change ({v 3,v 7}:F9)∉Mw at p
 by_cases g4:({v 0,v 7}:F9)∉Mz
 next=>
  rcases l Mz gl (v 1) (v 6) (v 8) (k 6 8 nofun)
   (k 1 6 nofun) (k 1 8 nofun) with hvz|hvz
  next=>
   refine⟨{v 2,v 6},{v 3,v 7},{v 0,v 7},{v 1,v 6},{v 4,v 5},
    zCR (k 2 6 nofun),zCR (k 3 7 nofun),
    zCR (k 0 7 nofun),zCR (k 1 6 nofun),
    zCR (k 4 5 nofun),?_⟩;refine⟨g 0 1 2 6 nofun nofun nofun nofun,
    g 0 1 3 7 nofun nofun nofun nofun,
    g 2 3 0 7 nofun nofun nofun nofun,
    g 2 3 1 6 nofun nofun nofun nofun,
    g 4 5 2 6 nofun nofun nofun nofun,
    g 4 5 3 7 nofun nofun nofun nofun,
    g 4 5 0 7 nofun nofun nofun nofun,
    g 4 5 1 6 nofun nofun nofun nofun,
    g 2 6 3 7 nofun nofun nofun nofun,
    g 0 7 1 6 nofun nofun nofun nofun,
    g 2 6 0 7 nofun nofun nofun nofun,
    g 3 7 1 6 nofun nofun nofun nofun,
    f 2 6 1 6 nofun nofun,f 3 7 0 7 nofun nofun,
    f 4 5 0 1 nofun nofun,f 4 5 2 3 nofun nofun,
    fun h=>f 3 2 2 6 nofun nofun (by rw[zCM];exact h.symm),
    (f 2 3 3 7 nofun nofun).symm,
    fun h=>f 1 0 0 7 nofun nofun (by rw[zCM];exact h.symm),
    (f 0 1 1 6 nofun nofun).symm,n,p,g4,hvz⟩
  next=>
   refine⟨{v 2,v 6},{v 3,v 7},{v 0,v 7},{v 1,v 8},{v 4,v 5},
    zCR (k 2 6 nofun),zCR (k 3 7 nofun),
    zCR (k 0 7 nofun),zCR (k 1 8 nofun),
    zCR (k 4 5 nofun),
    g 0 1 2 6 nofun nofun nofun nofun,
    g 0 1 3 7 nofun nofun nofun nofun,
    g 2 3 0 7 nofun nofun nofun nofun,
    g 2 3 1 8 nofun nofun nofun nofun,
    g 4 5 2 6 nofun nofun nofun nofun,
    g 4 5 3 7 nofun nofun nofun nofun,
    g 4 5 0 7 nofun nofun nofun nofun,
    g 4 5 1 8 nofun nofun nofun nofun,
    g 2 6 3 7 nofun nofun nofun nofun,
    g 0 7 1 8 nofun nofun nofun nofun,
    g 2 6 0 7 nofun nofun nofun nofun,
    g 3 7 1 8 nofun nofun nofun nofun,
    f 2 6 1 8 nofun nofun,f 3 7 0 7 nofun nofun,
    f 4 5 0 1 nofun nofun,f 4 5 2 3 nofun nofun,
    fun h=>f 3 2 2 6 nofun nofun (by rw[zCM];exact h.symm),
    (f 2 3 3 7 nofun nofun).symm,
    fun h=>f 1 0 0 7 nofun nofun (by rw[zCM];exact h.symm),
    (f 0 1 1 8 nofun nofun).symm,n,p,g4,hvz⟩
 next=>
  rw[zNN] at g4;have ga:({v 0,v 8}:F9)∉Mz:=(l Mz gl (v 0) (v 7) (v 8) (k 7 8 nofun)
   (k 0 7 nofun) (k 0 8 nofun)).resolve_left (zNN.2 g4)
  by_cases g9:({v 1,v 6}:F9)∉Mz
  next=>
   refine⟨{v 2,v 6},{v 3,v 7},{v 0,v 8},{v 1,v 6},{v 4,v 5},
    zCR (k 2 6 nofun),zCR (k 3 7 nofun),
    zCR (k 0 8 nofun),zCR (k 1 6 nofun),
    zCR (k 4 5 nofun),
    g 0 1 2 6 nofun nofun nofun nofun,
    g 0 1 3 7 nofun nofun nofun nofun,
    g 2 3 0 8 nofun nofun nofun nofun,
    g 2 3 1 6 nofun nofun nofun nofun,
    g 4 5 2 6 nofun nofun nofun nofun,
    g 4 5 3 7 nofun nofun nofun nofun,
    g 4 5 0 8 nofun nofun nofun nofun,
    g 4 5 1 6 nofun nofun nofun nofun,
    g 2 6 3 7 nofun nofun nofun nofun,
    g 0 8 1 6 nofun nofun nofun nofun,
    g 2 6 0 8 nofun nofun nofun nofun,
    g 3 7 1 6 nofun nofun nofun nofun,
    f 2 6 1 6 nofun nofun,f 3 7 0 8 nofun nofun,
    f 4 5 0 1 nofun nofun,f 4 5 2 3 nofun nofun,
    fun h=>f 3 2 2 6 nofun nofun (by rw[zCM];exact h.symm),
    (f 2 3 3 7 nofun nofun).symm,
    fun h=>f 1 0 0 8 nofun nofun (by rw[zCM];exact h.symm),
    (f 0 1 1 6 nofun nofun).symm,n,p,ga,g9⟩
  next=>
   rw[zNN] at g9
   have h5:({v 4,v 6}:F9)∉Mz:= by
    have:=(l Mz gl (v 6) (v 1) (v 4) (k 1 4 nofun)
     (k 6 1 nofun) (k 6 4 nofun)).resolve_left
     (zNN.2 (by rwa[zCM]));rwa[zCM] at this
   refine⟨{v 2,v 6},{v 3,v 7},{v 0,v 8},{v 4,v 6},{v 1,v 5},
    zCR (k 2 6 nofun),zCR (k 3 7 nofun),
    zCR (k 0 8 nofun),zCR (k 4 6 nofun),
    zCR (k 1 5 nofun),
    g 0 1 2 6 nofun nofun nofun nofun,
    g 0 1 3 7 nofun nofun nofun nofun,
    g 2 3 0 8 nofun nofun nofun nofun,
    g 2 3 4 6 nofun nofun nofun nofun,
    g 1 5 2 6 nofun nofun nofun nofun,
    g 1 5 3 7 nofun nofun nofun nofun,
    g 1 5 0 8 nofun nofun nofun nofun,
    g 1 5 4 6 nofun nofun nofun nofun,
    g 2 6 3 7 nofun nofun nofun nofun,
    g 0 8 4 6 nofun nofun nofun nofun,
    g 2 6 0 8 nofun nofun nofun nofun,
    g 3 7 4 6 nofun nofun nofun nofun,
    f 2 6 4 6 nofun nofun,f 3 7 0 8 nofun nofun,
    fun h=>f 5 1 0 1 nofun nofun (by rw[zCM];exact h),
    f 1 5 2 3 nofun nofun,
    fun h=>f 3 2 2 6 nofun nofun (by rw[zCM];exact h.symm),
    (f 2 3 3 7 nofun nofun).symm,
    fun h=>f 1 0 0 8 nofun nofun (by rw[zCM];exact h.symm),
    f 4 6 0 1 nofun nofun,n,p,ga,h5⟩
open Finset in
private lemma qX {fu fv fw : F9} (gp : fu.card = 2) (gl : fv.card = 2) (gn : fw.card =
 2) (gd : Disjoint fu fv) (gf : Disjoint fv fw) (g4 : Disjoint fw fu) {Mu Mv Mw : zFS (F9)} (hl :
 q0e Mu) (hi : q0e Mv) (hj : q0e Mw) (k6 : Mu.card ≤ 2) (k7 : Mv.card ≤ 2) (k9 : Mw.card ≤
 2) : ∃ fuv fvw fwu : F9, fuv.card = 2 ∧ fvw.card = 2 ∧ fwu.card = 2 ∧ Disjoint fu fuv ∧
 Disjoint fu fwu ∧ Disjoint fv fuv ∧ Disjoint fv fvw ∧ Disjoint fw fvw ∧ Disjoint fw fwu ∧
 Disjoint fuv fvw ∧ Disjoint fvw fwu ∧ Disjoint fwu fuv ∧ fuv ≠ fw ∧ fvw ≠ fu ∧ fwu ≠ fv ∧
 fuv ∉ Mu ∪ Mv ∧ fvw ∉ Mv ∪ Mw ∧ fwu ∉ Mw ∪ Mu := by
 let R:=(univ:F9)\(fu∪fv∪fw)
 have hs:R.card=3:= by
  have h1:(fu∪fv∪fw).card=6:=(by rw[zCU2 (zDU.2 ⟨g4.symm,gf⟩),zCU2 gd,gp,gl,gn]);rw[zCD2 (zSU _),
   zCU,zFF,h1]
 obtain⟨r0,r1,r2',g7,gg,g6,g1⟩:=zC3.1 hs;have f:∀ r∈R,r∉fu∧r∉fv∧r∉fw:=fun r q=>
  (by have h:=(zMD.1 q).2;simp only[zMU2,not_or] at h;exact⟨h.1.1,h.1.2,h.2⟩)
 let d:F9→zFS (F9)→Fin 9→Prop:=fun P B r=>∃
  c∈P,({c,r}:F9)∉B
 have w:∀ r∈R,¬(¬d fw (Mu∪Mv) r∧¬d fu (Mv∪Mw) r)∧¬(¬d fu (Mv∪Mw) r∧¬d fv (Mw∪Mu) r)∧
  ¬(¬d fv (Mw∪Mu) r∧¬d fw (Mu∪Mv) r):= by
  have gc:∀(P Q:F9) (M1 M2 M3:zFS (F9)) (r:Fin 9),P.card=2→Q.card=2→Disjoint P Q→ r∉P→ r∉Q→
   q0e M1→q0e M2→q0e M3→¬(¬d P (M1∪M2) r∧¬d Q (M2∪M3) r):= by
   intro P Q M1 M2 M3 r hP hQ hPQ hrP hrQ h1 h2 h3 ⟨jd,je⟩;obtain⟨p1,p2,hp,rfl⟩:=zC2.1 hP;obtain⟨q1,
    q2,hq,rfl⟩:=zC2.1 hQ
   have k:∀(M:zFS (F9)),q0e M→∀ a b:Fin 9,a≠b→ a≠r→¬(({a,r}:F9)∈M∧({b,r}:F9)∈M):=
    fun M hM a b hab har ⟨ha,hb⟩=>zDL.1 (hM.2 _ ha _ hb fun he=> by
     have hm:a∈({b,r}:F9):=(by rw[←he];simp)
     simp only[zMI,zMS] at hm;exact hm.elim hab har) (zI1 (zS0 r)) (zI1 (zS0 r))
   have jn:({p1,r}:F9)∈M1∪M2:=zNN.1 fun h=>jd ⟨p1,by simp,h⟩;have jv:({p2,r}:F9)∈M1∪M2:=zNN.1 fun
    h=>jd ⟨p2,by simp,h⟩;have ji:({q1,r}:F9)∈M2∪M3:=zNN.1 fun h=>je ⟨q1,by simp,h⟩;have k0:({q2,
    r}:F9)∈M2∪M3:=zNN.1 fun h=>je ⟨q2,by simp,h⟩;have ga:p1≠r:=fun h=>hrP (by simp[h]);have
    j9:q1≠r:=fun h=>hrQ (by simp[h])
   have jb:({p1,r}:F9)∈M2∨({p2,r}:F9)∈M2:= by
    obtain h|h:=zMU2.1 jn<;>[
     exact zIR ((zMU2.1 jv).resolve_left fun h'=>k M1 h1 p1 p2 hp ga ⟨h,h'⟩);exact zIL h]
   have j1:({q1,r}:F9)∈M2∨({q2,r}:F9)∈M2:= by
    obtain h|h:=zMU2.1 ji<;>[exact zIL h;
     exact zIR ((zMU2.1 k0).resolve_right fun h'=>k M3 h3 q1 q2 hq j9 ⟨h,h'⟩)]
   rcases jb with hp'|hp'<;>rcases j1 with hq'|hq'
   · exact k M2 h2 p1 q1 (fun h=>zDL.1 hPQ (zI0 p1 {p2}) (h▸zI0 q1 {q2})) ga ⟨hp',hq'⟩
   · exact k M2 h2 p1 q2 (fun h=>zDL.1 hPQ (zI0 p1 {p2}) (by rw[h];exact zI1 (zS0 q2))) ga ⟨hp',hq'⟩
   · exact k M2 h2 p2 q1 (fun h=>zDL.1 hPQ (zI1 (zS0 p2)) (h▸zI0 q1 {q2})) (fun h=>hrP (h▸zI1 (zS0
      p2))) ⟨hp',hq'⟩
   · exact k M2 h2 p2 q2 (fun h=>zDL.1 hPQ (zI1 (zS0 p2)) (by rw[h];exact zI1 (zS0 q2)))
      (fun h=>hrP (h▸zI1 (zS0 p2))) ⟨hp',hq'⟩
  intro r q;obtain⟨j8,jc,hw⟩:=f r q;exact⟨gc fw fu Mu Mv Mw r gn gp g4 hw j8 hl hi hj,gc fu fv Mv
   Mw Mu r gp gl gd j8 jc hi hj hl,gc fv fw Mw Mu Mv r gl gn gf jc hw hj hl hi⟩
 have g9:∀(P:F9) (B:zFS (F9)),P.card=2→(∀ r∈R,r∉P)→B.card≤4→d P B r0∨d P B r1∨d P B r2':= by
  intro P B hP hrP hBc;by_contra h9;let S:zFS (F9):=(P ×ˢ R).image fun p=>({p.1,p.2}:F9)
  have j0:S⊆B:=fun e he=> by
   obtain⟨⟨c,r⟩,hcr,rfl⟩:=zMG.1 he;obtain⟨hc,q⟩:=mem_product.1 hcr;rw[g1] at q;simp only[zMI,
    zMS] at q;by_contra hd;obtain rfl|rfl|rfl:=q<;>[exact h9 (zIL ⟨c,hc,hd⟩);exact h9 (zIR (zIL
    ⟨c,hc,hd⟩));exact h9 (zIR (zIR ⟨c,hc,hd⟩))]
  have kc:S.card=6:= by
   have j4:Set.InjOn (fun p:Fin 9 × Fin 9=>({p.1,p.2}:F9)) ((P ×ˢ R:zFS (Fin 9 × Fin 9)):Set (Fin 9
    × Fin 9)):=fun ⟨x1,y1⟩ h1 ⟨x2,y2⟩ h2 heq=> by
    obtain⟨jr,k5⟩:=mem_product.1 (zMC.1 h1);obtain⟨jy,jl⟩:=mem_product.1 (zMC.1 h2);have gy:({x1,
     y1}:F9)={x2,y2}:=heq;have ht:x1∈({x2,y2}:F9):=gy▸zI0 x1 {y1};have ho:y1∈({x2,y2}:F9):=gy▸zI1
     (zS0 y1);simp only[zMI,zMS] at ht ho;have hx:x1=x2:=ht.resolve_right fun h=>hrP y2 jl (h▸jr)
    have hy:y1=y2:=ho.resolve_left fun h=>hrP y1 k5 (h▸jy);exact zPE hx hy
   rw[Finset.card_image_of_injOn j4,card_product,hP,hs]
  have:=(zCC j0).trans hBc;omega
 have hk:∃ s0 s1 s2:Fin 9,s0∈R∧s1∈R∧s2∈R∧s0≠s1∧s0≠s2∧s1≠s2∧
  d fw (Mu∪Mv) s0∧d fu (Mv∪Mw) s1∧d fv (Mw∪Mu) s2:= by
  have g0:r0∈R:=(by simp[g1]);have u:r1∈R:=(by simp[g1]);have v:r2'∈R:=(by simp[g1]);have c0:=w r0
   g0;have c1:=w r1 u;have c2:=w r2' v;have jh:=g9 fw (Mu∪Mv) gn (fun r q=>(f r q).2.2) ((zKL _
   _).trans (by omega));have jq:=g9 fu (Mv∪Mw) gp (fun r q=>(f r q).1) ((zKL _ _).trans (by omega))
  have ju:=g9 fv (Mw∪Mu) gl (fun r q=>(f r q).2.1) ((zKL _ _).trans (by omega))
  have gm:∀(P1 P2 P3:Fin 9→Prop),(P1 r0∨P1 r1∨P1 r2')→(P2 r0∨P2 r1∨P2 r2')→(P3 r0∨P3 r1∨P3 r2')→
   (∀ r∈R,(P1 r∨P2 r)∧(P2 r∨P3 r)∧(P3 r∨P1 r))→∃ s0 s1 s2:Fin 9,s0∈R∧s1∈R∧s2∈R∧
    s0≠s1∧s0≠s2∧s1≠s2∧P1 s0∧P2 s1∧P3 s2:= by
   intro P1 P2 P3 hu row2 row3 j
   have l:∀ x y z:Fin 9,x∈R→y∈R→z∈R→x≠y→x≠z→y≠z→P1 x→(P2 x∨P2 y∨P2 z)→(P3 x∨P3 y∨P3 z)→
    ∃ s0 s1 s2:Fin 9,s0∈R∧s1∈R∧s2∈R∧s0≠s1∧s0≠s2∧s1≠s2∧P1 s0∧P2 s1∧P3 s2:= by
    intro x y z hx hy hz g8 gb g5 hg r2 r3
    by_cases gr:P2 y
    next=>
     by_cases gu:P3 z
     · exact⟨x,y,z,hx,hy,hz,g8,gb,g5,hg,gr,gu⟩
     · by_cases gh:P3 y
       · exact⟨x,z,y,hx,hz,hy,gb,g8,g5.symm,hg,(j z hz).2.1.resolve_right gu,gh⟩
       · exact⟨y,z,x,hy,hz,hx,g5,g8.symm,gb.symm,(j y hy).2.2.resolve_left gh,(j z
          hz).2.1.resolve_right gu,r3.elim id fun h=>h.elim (fun a=>(gh a).elim) (fun a=>(gu
          a).elim)⟩
    · have gh:P3 y:=(j y hy).2.1.resolve_left gr
      by_cases hf:P2 z
      · exact⟨x,z,y,hx,hz,hy,gb,g8,g5.symm,hg,hf,gh⟩
      · exact⟨y,x,z,hy,hx,hz,g8.symm,g5,gb,(j y hy).1.resolve_right gr,r2.elim id fun h=>h.elim (fun
         a=>(gr a).elim) (fun a=>(hf a).elim),(j z hz).2.1.resolve_left hf⟩
   obtain h|h|h:=hu
   · exact l r0 r1 r2' g0 u v g7 gg g6 h row2 row3
   · exact l r1 r0 r2' u g0 v g7.symm g6 gg h (row2.elim (zIR ∘ zIL) fun g=>g.elim zIL (zIR ∘ zIR))
      (row3.elim (zIR ∘ zIL) fun g=>g.elim zIL (zIR ∘ zIR))
   · exact l r2' r0 r1 v g0 u gg.symm g6.symm g7 h (row2.elim (zIR ∘ zIL) fun g=>g.elim (zIR ∘ zIR)
      zIL)
      (row3.elim (zIR ∘ zIL) fun g=>g.elim (zIR ∘ zIR) zIL)
  refine gm _ _ _ jh jq ju fun r q=>?_;obtain⟨k1,k2,k3⟩:=w r q
  exact⟨Classical.or_iff_not_imp_left.2 fun h=>zNN.1 fun h'=>k1 ⟨h,h'⟩,
   Classical.or_iff_not_imp_left.2 fun h=>zNN.1 fun h'=>k2 ⟨h,h'⟩,Classical.or_iff_not_imp_left.2
   fun h=>zNN.1 fun h'=>k3 ⟨h,h'⟩⟩
 obtain⟨s0,s1,s2,jj,jp,jt,jx,jo,jw,⟨cw,t,hv⟩,⟨cu,n,j5⟩,⟨cv,m,j3⟩⟩:=hk;obtain⟨h0,h6,gx⟩:=f s0 jj
 obtain⟨gv,gw,h8⟩:=f s1 jp;obtain⟨h4,h5,gz⟩:=f s2 jt
 have g2:∀(P:F9) (c s:Fin 9),Disjoint P {c}→s∉P→Disjoint P {c,s}:=fun P c s hPc hsP=> by
  rw[zDL];intro x ja j7;simp only[zMI,zMS] at j7;obtain rfl|rfl:=j7
  · exact zDL.1 hPc ja (by simp)
  · exact hsP ja
 refine⟨{cw,s0},{cu,s1},{cv,s2},zCR (fun h=>gx (h▸t)),zCR (fun h=>gv (h▸n)),zCR (fun h=>h5 (h▸m)),
  g2 fu cw s0 (zDR.2 fun h=>zDL.1 g4 t h) h0,g2 fu cv s2 (zDR.2 fun h=>zDL.1 gd h m) h4,g2 fv cw s0
  (zDR.2 fun h=>zDL.1 gf h t) h6,g2 fv cu s1 (zDR.2 fun h=>zDL.1 gd n h) gw,g2 fw cu s1 (zDR.2 fun
  h=>zDL.1 g4 h n) h8,g2 fw cv s2 (zDR.2 fun h=>zDL.1 gf m h) gz,qA (fun h=>zDL.1 g4 t (h▸n)) (fun
   h=>h8 (h▸t)) (fun h=>h0 (h▸n)) jx,
  qA (fun h=>zDL.1 gd n (h▸m)) (fun h=>h4 (h▸n)) (fun h=>gw (h▸m)) jw,qA (fun h=>zDL.1 gf m (h▸t))
   (fun h=>h6 (h▸m)) (fun h=>gz (h▸t)) jo.symm,
  fun h=>gx (h ▸ by simp),fun h=>gv (h ▸ by simp),fun h=>h5 (h ▸ by simp),
  hv,j5,j3⟩
private abbrev q4G {V E : Type*} (M : zLM V E) (S : zFS E) : zSG V where
 Adj := fun u v=> u ≠ v ∧ ∃ e ∈ S, M.inc e = s(u, v)
 symm := ⟨fun _ _ ⟨g, e, h, q⟩ => ⟨g.symm, e, h, by rwa[zSW]⟩⟩
 loopless := ⟨fun _ h => h.1 rfl⟩
private lemma q4P {V E : Type*} (M : zLM V E) (e : E) : ∃ u v : V, u ≠ v ∧ M.inc e = s(u, v) := by
 have hlo:=M.loopless e
 cases h:M.inc e using Sym2.ind with
 | _ u v=>exact⟨u,v,fun he=>hlo (by simp[h,he]),rfl⟩
open Finset in
private lemma q4I {V E' : Type*} [zFT E'] (M' : zLM V E') (f' : E' → F9) (gq : zM2 M' 9 f')
 (S : zFS E') (x : V) (uh : ∀ e ∈ S, x ∈ M'.inc e) :
 q0e (S.image f') ∧ (S.image f').card ≤ S.card := by
 classical
 refine⟨⟨fun c hc=> by rcases zMG.1 hc with⟨e,_,rfl⟩;exact gq.1 e,fun c1 z2 c2 ga7 g6=> by
  obtain⟨l,he1',rfl⟩:=zMG.1 z2;obtain⟨k,mf,rfl⟩:=zMG.1 ga7
  exact gq.2.1 (fun h=>g6 (zCA f' h)) ⟨x,uh l he1',uh k mf⟩⟩,zGL⟩
private abbrev q4C {V E : Type*} [zDQ V] (M : zLM V E) (S : zFS V) :
 zLM (Option V) {e : E // ¬∀ x ∈ M.inc e, x ∈ S} where
 inc := fun e=> (M.inc e.1).map (fun v=> if v ∈ S then none else some v)
 loopless := fun e hd => by
  obtain⟨a,b,hg,g7⟩:=q4P M e.1;simp only[g7,zMM,zKD] at hd
  by_cases ha:a∈S<;>by_cases hb:b∈S <;>simp only[ha,hb,↓reduceIte] at hd
  · exact e.2 fun x hx=>(by rw[g7] at hx;rcases zSM.1 hx with rfl|rfl<;>assumption)
  · exact zAB hd (by simp)
  · exact zAB hd (by simp)
  · exact hg (Option.some.inj hd)
open Finset SimpleGraph in
private lemma q4b.{u1, u2} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} {F : Type u2} [zFT W] [zDQ W]
 [zFT F] [zDQ F] (N : zLM W F), Fintype.card F = m → (∀ v : W, zDG N v ≤ 3) → ∃ f : F → F9, zM2 N 9
 f) {V : Type u1} {E : Type u2} [zFT V] [zDQ V] [zFT E] [zDQ E]
 (M : zLM V E) (mh : Fintype.card E = n) (j3
 : ∀ v : V, zDG M v ≤ 3) (w5 : ∃ (eb : E) (u v : V), M.inc eb = s(u, v) ∧ ¬(q4G M (zUE
 eb)).Reachable u v) : ∃ f : E → F9, zM2 M 9 f := by
 classical
 let mg:=q4G M;have g5:=q4P M
 obtain⟨eb,u,v,jf,tl⟩:=w5
 have rv:u≠v:=fun h=> by subst h;exact tl (zRR u)
 let H':=mg (zUE eb);let A:zFS V:=univ.filter fun x=>zRC2 H' u x;have zl:u∈A:=zMF.2 ⟨zMU u,zRR
  u⟩;have hvA:v∉A:=fun h=>tl (zMF.1 h).2
 have qm:∀ e:E,e≠eb→(∀ x∈M.inc e,x∈A)∨(∀ x∈M.inc e,x∉A):= by
  intro e g6;obtain⟨a,b,hg,he⟩:=g5 e;have hadj:H'.Adj a b:=⟨hg,e,zME.2 ⟨g6,zMU e⟩,he⟩
  by_cases ha:a∈A
  · left;intro x hx;rw[he] at hx
    obtain rfl|rfl:=zSM.1 hx<;>[exact ha;
     exact zMF.2 ⟨zMU _,(zMF.1 ha).2.trans hadj.reachable⟩]
  · right;intro x hx ut;rw[he] at hx
    obtain rfl|rfl:=zSM.1 hx<;>[exact ha ut;
     exact ha (zMF.2 ⟨zMU _,(zMF.1 ut).2.trans hadj.symm.reachable⟩)]
 let E1:=(zUE eb).filter fun e=>∀ x∈M.inc e,x∈A;let E2:=(zUE eb).filter fun e=>∀ x∈M.inc e,x∉A
 have wu:∀ S:zFS E,eb∉S→Fintype.card {e:E // e∈S}<n:=fun S hnS=> by
  rw[zCC3,← mh];exact zCT ⟨zSU S,fun h=>hnS (h (zMU eb))⟩
 have uk:∀ S:zFS E,∀ x:V,zDG (⟨fun e:{e // e∈S}=>M.inc e.1,fun e=>M.loopless e.1⟩) x≤3:=
  fun S x=> by
   dsimp only[zDG,multigraphDegree];rw[← zCG _ zSV];exact(zCC fun e he=> by
    obtain⟨z,hz,rfl⟩:=zMG.1 he
    exact zMF.2 ⟨zMU _,(zMF.1 hz).2⟩).trans (j3 x)
 let M1:zLM V {e:E // e∈E1}:=⟨fun e=>M.inc e.1,fun e=>M.loopless e.1⟩;let M2:zLM V {e:E //
  e∈E2}:=⟨fun e=>M.inc e.1,fun e=>M.loopless e.1⟩;obtain⟨f1,pw⟩:=ih _ (wu E1 (by simp[E1])) M1
  rfl (uk E1);obtain⟨f2,r8⟩:=ih _ (wu E2 (by simp[E2])) M2 rfl (uk E2);let Iu:zFS {e:E //
  e∈E1}:=univ.filter fun e=>u∈M.inc e.1;let Iv:zFS {e:E // e∈E2}:=univ.filter fun e=>
  v∈M.inc e.1
 have gb1:Iu.card≤2:= by
  have gk:insert eb (Iu.image Subtype.val)⊆univ.filter (fun e=>u∈M.inc e):= by
   intro e he;rcases zMI.1 he with rfl|h<;>[exact zMF.2 ⟨zMU _,by simp[jf]⟩;
    (obtain⟨z,hz,rfl⟩:=zMG.1 h;exact zMF.2 ⟨zMU _,(zMF.1 hz).2⟩)]
  have ux:eb∉Iu.image Subtype.val:= by
   rintro h;rcases zMG.1 h with⟨z,_,xt⟩;exact(zME.1 (zMF.1 z.2).1).1 xt
  have:=(zCC gk).trans (j3 u);rw[zCI ux,zCG _ zSV] at this;omega
 have zf:Iv.card≤2:= by
  have gk:insert eb (Iv.image Subtype.val)⊆univ.filter (fun e=>v∈M.inc e):= by
   intro e he;rcases zMI.1 he with rfl|h<;>[exact zMF.2 ⟨zMU _,by simp[jf]⟩;
    (obtain⟨z,hz,rfl⟩:=zMG.1 h;exact zMF.2 ⟨zMU _,(zMF.1 hz).2⟩)]
  have ux:eb∉Iv.image Subtype.val:= by
   rintro h;rcases zMG.1 h with⟨z,_,xt⟩;exact(zME.1 (zMF.1 z.2).1).1 xt
  have:=(zCC gk).trans (j3 v);rw[zCI ux,zCG _ zSV] at this;omega
 rcases q4I M1 f1 pw Iu u (fun e he=> by
  exact(zMF.1 he).2) with⟨hMu,zv⟩;rcases q4I M2 f2 r8 Iv v (fun e he=> by
  exact(zMF.1 he).2) with⟨hMv,ga5⟩;obtain⟨c0,c1,c2,c3,ja,z5⟩:=q01 hMu (zv.trans gb1);obtain⟨d0,
  d1,d2,d3,ga4,yt⟩:=q01 hMv (ga5.trans zf)
 have xn:[c0,c2,c1,c3].Nodup:= by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,zOF,not_or,List.nodup_nil,
   zAT] at ja ⊢;exact⟨⟨ja.1.2.1,ja.1.1,ja.1.2.2⟩,⟨zNY2 ja.2.1.1,ja.2.2.1⟩,ja.2.1.2,not_false⟩
 rcases q02 d0 d1 d2 d3 c0 c2 c1 c3 ga4 xn with
  ⟨σ,hσ0,hσ1,hσ2,hσ3⟩;have gu:∀ e:E,e≠eb→e∉E1→e∈E2:=fun e g6 h1=>zMF.2 ⟨zME.2 ⟨g6,zMU e⟩,(qm e
  g6).resolve_left fun ha=>h1 (zMF.2 ⟨zME.2 ⟨g6,zMU e⟩,ha⟩)⟩;let f0:E→F9:=fun e=>if
  he:e=eb then ∅ else if h1:e∈E1 then f1 ⟨e,h1⟩ else (f2 ⟨e,gu e he h1⟩).image σ;let U4:F9:=
  {c0,c1,c2,c3};let R5:F9:=univ\U4
 have yw:R5.card=5:= by
  have h4:U4.card=4:=(by
   simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,zOF,not_or,List.nodup_nil,
    zAT] at ja;simp[U4,ja.1.1,ja.1.2.1,ja.1.2.2,ja.2.1.1,ja.2.1.2,ja.2.2]);rw[zCD2 (zSU U4),
     zCU,zFF,h4]
 let jy:zFS E:=(zUE eb).filter fun e=>u∈M.inc e∨v∈M.inc e
 have zt:jy.card≤4:= by
  have gk:jy⊆Iu.image Subtype.val∪Iv.image Subtype.val:=fun e he=> by
   obtain⟨xd,tm⟩:=zMF.1 he;have g6:e≠eb:=(zME.1 xd).1;obtain hu'|hv':=tm
   · have mt:e∈E1:=zMF.2 ⟨xd,(qm e g6).resolve_right fun h=>h u hu' zl⟩;exact zUL2 _ (zIG
    Subtype.val
      (zMF.2 ⟨zMU (⟨e,mt⟩:{x:E // x∈E1}),hu'⟩))
   · have pe:e∈E2:=zMF.2 ⟨xd,(qm e g6).resolve_left fun h=>hvA (h v hv')⟩;exact zUR2 _ (zIG
      Subtype.val (zMF.2 ⟨zMU (⟨e,pe⟩:{x:E // x∈E2}),hv'⟩))
  exact(zCC gk).trans ((zKL _ _).trans (by
   rw[zCG _ zSV,
   zCG _ zSV];omega))
 let mn:E→zFS E:=fun e'=>((zUE eb).erase e').filter fun r9=>∃ w:V,w≠u∧w≠v∧w∈M.inc e'∧w∈M.inc r9
 have gb9:∀ e'∈jy,(mn e').card≤2:=fun e' j8=> by
  obtain⟨a,b,hg,jd⟩:=g5 e';have tm:=(zMF.1 j8).2;rw[jd] at tm
  have v2:∃ z:V,∀ w:V,w≠u∧w≠v∧w∈M.inc e'→w=z:= by
   rcases tm with h|h<;>rcases zSM.1 h with rfl|rfl
   · exact⟨b,fun w ⟨k2,_,kj⟩=> by
      rw[jd] at kj;exact(zSM.1 kj).resolve_left k2⟩
   · exact⟨a,fun w ⟨k2,_,kj⟩=> by
      rw[jd] at kj;exact(zSM.1 kj).resolve_right k2⟩
   · exact⟨b,fun w ⟨_,jx,kj⟩=> by
      rw[jd] at kj;exact(zSM.1 kj).resolve_left jx⟩
   · exact⟨a,fun w ⟨_,jx,kj⟩=> by
      rw[jd] at kj;exact(zSM.1 kj).resolve_right jx⟩
  obtain⟨z,hz⟩:=v2
  by_cases hemp':mn e'=∅
  · simp[hemp']
  next=>
   obtain⟨e0,xi⟩:=nonempty_iff_ne_empty.2 hemp'
   have gk:insert e' (mn e')⊆univ.filter (fun e=>z∈M.inc e):=fun e he=> by
    obtain rfl|hd:=zMI.1 he
    · obtain⟨w,k2,jx,kj,_⟩:=(zMF.1 xi).2;exact zMF.2 ⟨zMU _,hz w ⟨k2,jx,kj⟩▸kj⟩
    · obtain⟨w,k2,jx,kj,hw4⟩:=(zMF.1 hd).2;exact zMF.2 ⟨zMU _,hz w ⟨k2,jx,kj⟩▸hw4⟩
   have:=(zCC gk).trans (j3 z);rw[zCI (by simp[mn])] at this;omega
 let pd:zFS (F9):=(jy.biUnion mn).image f0
 have gc5:pd.card≤8:= by
  calc
   pd.card
   ≤(jy.biUnion mn).card:=zGL
   _≤∑ e' ∈ jy, (mn e').card :=zBL
   _≤∑ _e' ∈ jy, 2 :=sum_le_sum gb9
   _=2*jy.card :=(by simp[mul_comm])
   _≤8 :=(by omega)
 rcases qi (S:=R5) (F:=pd) (by rw[yw];change pd.card<10;omega) with⟨cb,wp,yq⟩;let f:E→F9:=fun
  e=>if e=eb then cb else f0 e
 have ri:∀ e:E,e≠eb→u∈M.inc e→f0 e={c0,c1}∨f0 e={c2,c3}:=fun e g6 tn=> by
  have mt:e∈E1:=zMF.2 ⟨zME.2 ⟨g6,zMU e⟩,(qm e g6).resolve_right fun h=>h u tn zl⟩;simp only[f0,
   zD0 g6,zD1 mt];exact z5 _ (zIG f1 (zMF.2 ⟨zMU (⟨e,mt⟩:{x:E // x∈E1}),tn⟩))
 have rl:∀ e:E,e≠eb→v∈M.inc e→f0 e={c0,c2}∨f0 e={c1,c3}:=fun e g6 zg=>(by
  have mt:e∉E1:=fun h=>hvA ((zMF.1 h).2 v zg);have pe:e∈E2:=gu e g6 mt;simp only[f0,zD0 g6,
   zD0 mt];rcases yt _ (zIG f2 (zMF.2 ⟨zMU ⟨e,pe⟩,zg⟩)) with h|h <;>simp[h,hσ0,hσ1,hσ2,hσ3])
 have mm:∀ a b:F9,(a={c0,c1}∨a={c2,c3})→(b={c0,c2}∨b={c1,c3})→ a≠b:= by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,zOF,not_or,List.nodup_nil,zAT] at ja
  intro a b ha hb g7
  rcases ha with rfl|rfl<;>rcases hb with rfl|rfl
  · exact(zMI.1 (g7▸zI1 (zS0 c1))).elim (ja.1.1 ·.symm) (ja.2.1.1∘zMS.1)
  · exact(zMI.1 (g7▸zI0 c0 {c1})).elim ja.1.1 (ja.1.2.2∘zMS.1)
  · exact(zMI.1 (g7▸zI1 (zS0 c3))).elim (ja.1.2.2 ·.symm) fun g=>ja.2.2.1 (zMS.1 g).symm
  · exact(zMI.1 (g7▸zI0 c2 {c3})).elim (ja.2.1.1 ·.symm) (ja.2.2.1∘zMS.1)
 refine⟨f,qR M f (fun e=>?_) (fun l k g6 ⟨w,k2,jx⟩=>?_) (fun l k e g6 mt pe hno ⟨x,mo,mq⟩
  ⟨y,mr,pq⟩=>?_)⟩
 · dsimp only[f];split_ifs with he
   · exact(q0d.1 wp).2
   · dsimp only[f0];rw[zD0 he];split_ifs with h1
     · exact pw.1 _
     · rw[zCG _ σ.injective];exact r8.1 _
 · have mv:∀ e':E,e'≠eb→(∃ z,z∈M.inc eb∧z∈M.inc e')→
    Disjoint cb (f0 e'):=fun e' hne' ⟨z,m6,xs⟩=> by
    have xc:f0 e'⊆U4:= by
     rw[jf] at m6;obtain rfl|rfl:=zSM.1 m6
     · have h4:∀ x y:Fin 9,x∈U4→y∈U4→({x,y}:F9)⊆U4:=fun x y hx hy q hq=>(zMI.1 hq).elim (fun
        g=>g▸hx) (fun g=>(zMS.1 g)▸hy)
       rcases ri e' hne' xs with h|h<;>rw[h]
       · exact h4 _ _ (zI0 _ _) (zI1 (zI0 _ _))
       · exact h4 _ _ (zI1 (zI1 (zI0 _ _))) (zI1 (zI1 (zI1 (zS0 _))))
     · have h4:∀ x y:Fin 9,x∈U4→y∈U4→({x,y}:F9)⊆U4:=fun x y hx hy q hq=>(zMI.1 hq).elim (fun
        g=>g▸hx) (fun g=>(zMS.1 g)▸hy)
       rcases rl e' hne' xs with h|h<;>rw[h]
       · exact h4 _ _ (zI0 _ _) (zI1 (zI1 (zI0 _ _)))
       · exact h4 _ _ (zI1 (zI0 _ _)) (zI1 (zI1 (zI1 (zS0 _))))
    exact disjoint_sdiff_self_left.mono (q0d.1 wp).1 xc
   by_cases k6:l=eb
   · subst k6;simp only[f,if_pos rfl,if_neg g6.symm];exact mv k g6.symm ⟨w,k2,jx⟩
   next=>
    by_cases m0:k=eb
    · subst m0;simp only[f,if_neg k6,if_pos rfl];exact(mv l k6 ⟨w,jx,k2⟩).symm
    · simp only[f,if_neg k6,if_neg m0,f0,zD0 k6,zD0 m0];split_ifs with h1 h2 h2
      · exact pw.2.1 ((fun h=>g6 (zCA Subtype.val h))) ⟨w,k2,jx⟩
      · exact((zMF.1 (gu k m0 h2)).2 w jx ((zMF.1 h1).2 w k2)).elim
      · exact((zMF.1 (gu l k6 h1)).2 w k2 ((zMF.1 h2).2 w jx)).elim
      · rw[disjoint_image σ.injective];exact r8.2.1 ((fun h=>g6 (zCA Subtype.val h))) ⟨w,k2,jx⟩
 · have ve:∀ r9 e':E,r9≠eb→e'≠eb→ r9≠e'→(∀ z,¬(z∈M.inc eb∧z∈M.inc r9))→(∃ a,a∈M.inc
    eb∧a∈M.inc e')→(∃ b,b∈M.inc e'∧b∈M.inc r9)→cb≠f0 r9:= by
    intro r9 e' h1 h2 h3 r4 ⟨a,hab',vq⟩ ⟨b,ub,hb''⟩ g7;apply yq;rw[g7];refine zIG f0 (zMB.2
     ⟨e',?_,?_⟩)
    · rw[jf] at hab';exact zMF.2 ⟨zME.2 ⟨h2,zMU _⟩,(zSM.1 hab').imp (fun h=> by rwa[←h]) (fun
       h=> by rwa[←h])⟩
    · refine zMF.2 ⟨zME.2 ⟨h3,zME.2 ⟨h1,zMU _⟩⟩,b,fun h=>r4 u ⟨by simp[jf],h▸hb''⟩,
       fun h=>r4 v ⟨by simp[jf],h▸hb''⟩,ub,hb''⟩
   by_cases k6:l=eb
   · subst k6;simp only[f,if_pos rfl,if_neg g6.symm];exact ve k e g6.symm mt pe.symm hno ⟨x,mo,
      mq⟩ ⟨y,mr,pq⟩
   next=>
    by_cases m0:k=eb
    · subst m0;simp only[f,if_neg k6,if_pos rfl];exact(ve l e k6 pe mt.symm (fun z hz=>hno z
       hz.symm) ⟨y,pq,mr⟩ ⟨x,mq,mo⟩).symm
    next=>
     by_cases heb':e=eb
     next=>
      subst heb';simp only[f,if_neg k6,if_neg m0];rw[jf] at mq mr
      rcases zSM.1 mq with rfl|rfl <;>rcases zSM.1 mr with rfl|rfl
      · exact(hno _ ⟨mo,pq⟩).elim
      · exact mm _ _ (ri l k6 mo) (rl k m0 pq)
      · exact(mm _ _ (ri k m0 pq) (rl l k6 mo)).symm
      · exact(hno _ ⟨mo,pq⟩).elim
     next=>
      simp only[f,if_neg k6,if_neg m0,f0,zD0 k6,zD0 m0];have ml:∀ a b:E,a≠eb→b≠eb→(∃ z,z∈M.inc
       a∧z∈M.inc b)→(a∈E1↔b∈E1):=fun a b ha hb ⟨z,ms,m6⟩=>⟨fun h=>zNN.1 fun hn=>(zMF.1 (gu b hb
       hn)).2 z m6 ((zMF.1 h).2 z ms),fun h=>zNN.1 fun hn=>(zMF.1 (gu a ha hn)).2 z ms ((zMF.1
       h).2 z m6)⟩;have ue:=ml l e k6 heb' ⟨x,mo,mq⟩;have x9:=ml e k heb' m0 ⟨y,mr,pq⟩
      by_cases h1:l∈E1
      · have px:e∈E1:=ue.1 h1;have h2:k∈E1:=x9.1 px;simp only[zD1 h1,zD1 h2];exact pw.2.2
         ((fun h=>g6 (zCA Subtype.val h))) ⟨⟨e,px⟩,⟨x,mo,mq⟩,⟨y,mr,pq⟩⟩
      next=>
       have px:e∉E1:=fun h=>h1 (ue.2 h);have h2:k∉E1:=fun h=>px (x9.2 h);simp only[zD0 h1,zD0
        h2];intro g7;refine @r8.2.2 ⟨l,gu l k6 h1⟩ ⟨k,gu k m0 h2⟩ (fun h=>g6 (zCA Subtype.val h))
         ⟨⟨e,
        gu e heb' px⟩,⟨x,mo,mq⟩,⟨y,mr,pq⟩⟩ ?_
       ext c;constructor<;>intro hc
       · obtain⟨c',hc',y2⟩:=zMG.1 (g7▸zIG σ hc);rwa[←σ.injective y2]
       · obtain⟨c',hc',y2⟩:=zMG.1 (g7.symm▸zIG σ hc);rwa[←σ.injective y2]
open Finset SimpleGraph in
private lemma q4p.{u1, u2} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} {F : Type u2} [zFT W] [zDQ W]
 [zFT F] [zDQ F] (N : zLM W F), Fintype.card F = m → (∀ v : W, zDG N v ≤ 3) → ∃ f : F → F9, zM2 N 9
 f) {V : Type u1} {E : Type u2} [zFT V] [zDQ V] [zFT E] (M : zLM V E) (mh : Fintype.card E = n) (j3
 : ∀ v : V, zDG M v ≤ 3) (pk : ¬∃ A : zFS V, (univ.filter fun e : E=> ∀ v ∈ M.inc e, v ∈
 A).Nonempty ∧ (univ.filter fun e : E=> ∀ v ∈ M.inc e, v ∉ A).Nonempty ∧ ∀ e : E, (∀ v ∈ M.inc e,
 v ∈ A) ∨ (∀ v ∈ M.inc e, v ∉ A)) (gi2 : ¬Fintype.card E ≤ 3) (x2 : ∃ l k : E, l ≠ k ∧ M.inc l =
 M.inc k) : ∃ f : E → F9, zM2 M 9 f := by
 classical
 have g5:=q4P M
 obtain⟨l,k,ke,tf⟩:=x2;obtain⟨u,v,rv,h8⟩:=g5 l;have j4:M.inc k=s(u,v):=tf.symm.trans h8
 have gi6:∀ e:E,e≠l→e≠k→M.inc e≠s(u,v):=fun e v5 ug he=> by
  have u6:∀ x:V,x=u∨x=v→univ.filter (fun e':E=>x∈M.inc e')={l,k,e}:=fun x hx=>
   (zEQ (fun e' j8=> by
    simp only[zMI,zMS] at j8
    rcases j8 with rfl|rfl|rfl <;>exact zMF.2 ⟨zMU _,by
     rcases hx with rfl|rfl<;>simp[h8,j4,he]⟩)
    (by
     have h3:({l,k,e}:zFS E).card=3:= by
      rw[zCI (by simp[ke,v5.symm]),
       zCR ug.symm]
     exact h3▸j3 x)).symm;have hgt:3<Fintype.card E:=(by omega)
  have v7:0<(univ\({l,k,e}:zFS E)).card:= by
   have h3:=(zCL l ({k,e}:zFS E)).trans (zAR (zCL k {e}) 1);rw[zCS1] at h3;rw[zCD2 (zSU _),
    zCU];omega
  obtain⟨e4,he4⟩:=zCP.1 v7;have gc9:e4∉({l,k,e}:zFS E):=(zMD.1 he4).2
  exact pk ⟨{u,v},⟨l,zMF.2 ⟨zMU _,fun x hx=> by
   rw[h8] at hx;simpa using zSM.1 hx⟩⟩,⟨e4,zMF.2 ⟨zMU _,fun x hx kn=>gc9 (by
    have:=u6 x (by simpa using kn)
    exact this▸zMF.2 ⟨zMU _,hx⟩)⟩⟩,
   fun e'=> by
    by_cases hm:e'∈({l,k,e}:zFS E)
    · left;intro x hx
      simp only[zMI,zMS] at hm
      rcases hm with rfl|rfl|rfl <;>(
       rw[show M.inc e'=s(u,v) from by assumption] at hx;
       simpa using zSM.1 hx)
    · right;intro x hx zx
      exact hm ((u6 x (by simpa using zx))▸zMF.2 ⟨zMU _,hx⟩)⟩
 let E':=zUE k;let M':zLM V {e:E // e∈E'}:=⟨fun e=>M.inc e.1,fun e=>M.loopless e.1⟩;have
  py:Fintype.card {e:E // e∈E'}<n:=(by rw[zCC3,zCE (zMU k),zCU];omega)
 have me:∀ x:V,zDG M' x≤3:=fun x=> by
  dsimp only[zDG,multigraphDegree];rw[← zCG _ zSV];exact(zCC fun e he=> by
   obtain⟨z,hz,rfl⟩:=zMG.1 he
   exact zMF.2 ⟨zMU _,(zMF.1 hz).2⟩).trans (j3 x)
 obtain⟨f',gq⟩:=ih _ py M' rfl me;let gy:=(zUE l).erase k
 have m4:∀ x:V,x=u∨x=v→(gy.filter fun e=>x∈M.inc e).card≤1:=fun x hx=> by
  have gk:insert l (insert k (gy.filter fun e=>x∈M.inc e))⊆
   univ.filter (fun e=>x∈M.inc e):=fun e he=> by
   simp only[zMI] at he;obtain rfl|rfl|hr:=he
   · exact zMF.2 ⟨zMU _,by rcases hx with rfl|rfl<;>simp[h8]⟩
   · exact zMF.2 ⟨zMU _,by rcases hx with rfl|rfl<;>simp[j4]⟩
   · exact zMF.2 ⟨zMU _,(zMF.1 hr).2⟩
  have:=(zCC gk).trans (j3 x);rw[zCI (by simp[gy,ke]),
   zCI (by simp[gy])] at this;omega
 let f0:E→F9:=fun e=>if h:e∈E' then f' ⟨e,h⟩ else ∅;let gz:=gy.filter fun e=>u∈M.inc e∨
  v∈M.inc e
 have yk:gz.card≤2:= by
  have g7:gz=(gy.filter fun e=>u∈M.inc e)∪ (gy.filter fun e=>v∈M.inc e):= by
   ext e;simp only[gz,zMU2,zMF,and_or_left]
  rw[g7];exact(zKL _ _).trans (zAA (m4 u (zIL rfl)) (m4 v (zIR rfl)))
 let un:F9:=gz.biUnion f0
 have xm:un.card≤4:= by
  calc
   un.card
   ≤∑ e ∈ gz, (f0 e).card :=zBL
   _≤∑ _e ∈ gz, 2 :=sum_le_sum fun e he=> by
    have j8:e∈E':=zME.2 ⟨(zME.1 (zMF.1 he).1).1,zMU e⟩;simp only[f0,zD1 j8];exact le_of_eq
     (gq.1 _)
   _=2*gz.card :=(by simp[mul_comm])
   _≤4 :=(by omega)
 let U5:F9:=univ\un;have gc2:5≤U5.card:=(by rw[zCD2 (zSU _),zCU,zFF];omega);let js:V→zFS
  (F9):=fun x=>((gy.filter fun e=>x∈M.inc e).biUnion fun ex=>((gy.erase ex).filter fun e3=>∃
  w:V,w≠x∧w∈M.inc ex∧w∈M.inc e3)).image f0
 have kg:∀ x:V,x=u∨x=v→q0e (js x)∧(js x).card≤2:=fun x hx=> by
  let Sx:=gy.filter fun e=>x∈M.inc e;have hc:=m4 x hx
  by_cases h0:Sx.card=0
  · have:Sx=∅:=card_eq_zero.1 h0;simp[js,Sx,this,q0e]
  next=>
   rcases zM1.1 (show Sx.card=1 by change Sx.card≤1 at hc;omega) with⟨ex,po⟩;obtain⟨a,b,hg,
    jt⟩:=g5 ex;have hh:x∈M.inc ex:=(zMF.1 (po▸zS0 ex:ex∈Sx)).2
   have v2:∃ z:V,z≠x∧M.inc ex=s(x,z):= by
    rw[jt] at hh ⊢;obtain rfl|rfl:=zSM.1 hh<;>[exact⟨b,hg.symm,rfl⟩;exact⟨a,hg,zSW⟩]
   obtain⟨z,wa,xe⟩:=v2;let T:zFS {e:E // e∈E'}:=univ.filter fun e=>e.1∈gy.erase ex∧
    z∈M.inc e.1
   have hTc:T.card≤2:= by
    have gi1:ex∈E':=zME.2 ⟨(zME.1 (zMF.1 (po▸zS0 ex:ex∈Sx)).1).1,zMU ex⟩
    have gk:insert ex (T.image Subtype.val)⊆univ.filter (fun e=>z∈M.inc e):=fun e he=> by
     obtain rfl|ht:=zMI.1 he<;>[exact zMF.2 ⟨zMU _,by simp[xe]⟩;
      (obtain⟨q,hq,rfl⟩:=zMG.1 ht;exact zMF.2 ⟨zMU _,(zMF.1 hq).2.2⟩)]
    have:=(zCC gk).trans (j3 z);rw[zCI (by
     rintro h;rcases zMG.1 h with⟨q,hq,hqv⟩
     exact(zME.1 (zMF.1 hq).2.1).1 hqv),zCG _ zSV] at this;omega
   have gb5:js x=T.image f':= by
    change (Sx.biUnion _).image f0=T.image f';rw[po,singleton_biUnion];ext col;simp only[zMG,
     zMF,T,zMU,zTA];constructor
    · rintro⟨e3,⟨ry,w,hwx,x5,gb2⟩,rfl⟩;have jc:w=z:=
       (by rw[xe] at x5;exact(zSM.1 x5).resolve_left hwx)
      have pm:e3∈E':=zME.2 ⟨(zME.1 (zOE ry)).1,zMU e3⟩;exact⟨⟨e3,pm⟩,⟨ry,
       jc▸gb2⟩,by simp[f0,pm]⟩
    · rintro⟨⟨e3,pm⟩,⟨ry,z6⟩,rfl⟩;exact⟨e3,⟨ry,z,wa,by simp[xe],z6⟩,by simp[f0,pm]⟩
   rw[gb5];rcases q4I M' f' gq T z (fun e he=> by have h:=zMF.1 he;exact h.2.2) with⟨hm,tx⟩
   exact⟨hm,tx.trans hTc⟩
 let D:=js u∪js v;have u7:qV D:=qo (kg u (zIL rfl)).1 (kg v (zIR rfl)).1 (kg u (zIL rfl)).2
  (kg v (zIR rfl)).2;have gg2:10≤U5.card.choose 2:=Nat.choose_le_choose 2 gc2;rcases qi (S:=
  U5) (F:=D) (by have:=u7.2.1;omega) with⟨c1,pu,ws⟩;have y1:3≤(U5\c1).card:=
  (by rw[zCD2 (q0d.1 pu).1,(q0d.1 pu).2];omega);obtain⟨T3,x0,ga6⟩:=zEX y1;obtain⟨c2,ur,wt⟩:=
  qd ga6 u7;have v3:c2∈q0v U5:=q0d.2 ⟨(q0d.1 ur).1.trans (x0.trans zSB2),(q0d.1 ur).2⟩;have
  vg:Disjoint c1 c2:=disjoint_sdiff_self_right.mono_right ((q0d.1 ur).1.trans x0);let f:E→
  F9:=fun e=>if e=l then c1 else if e=k then c2 else f0 e;have gg:∀ e:E,e∈gy↔e≠l∧e≠k:=fun e=>
  (by simp only[gy,zME,zMU,zAT];exact and_comm)
 have kt:∀ c:F9,c⊆U5→∀ e∈gy,(∃ z,z∈s(u,v)∧z∈M.inc e)→Disjoint c (f0 e):=
  fun c hcU e wi ⟨z,m6,xs⟩=> by
   have kn:e∈gz:=zMF.2 ⟨wi,by
    rcases(@Sym2.mem_iff _ z u v).1 m6 with rfl|rfl<;>[exact zIL xs;exact zIR xs]⟩
   exact
    zDL.2 fun x hx hf=>(zMD.1 (hcU hx)).2 (zMB.2 ⟨e,kn,hf⟩)
 have ph:∀ c:F9,c∉D→∀ e em:E,e∈gy→em∈gy→e≠em→(∀ z,¬(z∈s(u,v)∧z∈M.inc e))→
  (∃ a,a∈s(u,v)∧a∈M.inc em)→(∃ b,b∈M.inc em∧b∈M.inc e)→
  c≠f0 e:=fun c hcD e em wi wq xa r4 ⟨a,ki,hk⟩ ⟨b,kq,k7⟩ g7=> by
   apply hcD;rw[g7];obtain rfl|rfl:=zSM.1 ki
   · refine zUL2 _ (zIG f0 (zMB.2 ⟨em,zMF.2 ⟨wq,hk⟩,zMF.2
      ⟨zME.2 ⟨xa,wi⟩,b,fun h=>r4 a ⟨by simp,h▸k7⟩,kq,k7⟩⟩))
   · refine zUR2 _ (zIG f0 (zMB.2 ⟨em,zMF.2 ⟨wq,hk⟩,zMF.2
      ⟨zME.2 ⟨xa,wi⟩,b,fun h=>r4 a ⟨by simp,h▸k7⟩,kq,k7⟩⟩))
 refine⟨f,qR M f (fun e=>?_) (fun a b g6 ⟨z,ms,m6⟩=>?_) (fun a b em g6 hma hmb hno ⟨x,kf,hh⟩
  ⟨y,k5,jz⟩=>?_)⟩
 · dsimp only[f];split_ifs with h1 h2
   · exact(q0d.1 pu).2
   · exact(q0d.1 v3).2
   · have j8:e∈E':=zME.2 ⟨h2,zMU e⟩;simp only[f0,zD1 j8];exact gq.1 _
 next=>
  by_cases ki:a=l
  · subst ki;by_cases k7:b=k
    · subst k7;simp[f,ke.symm,vg]
    · simp only[f,if_pos rfl,if_neg g6.symm,if_neg k7];exact kt c1 (q0d.1 pu).1 b ((gg b).2
       ⟨g6.symm,k7⟩) ⟨z,h8▸ms,m6⟩
  next=>
   by_cases hk:a=k
   · subst hk;by_cases kq:b=l
     · subst kq;simp[f,ke.symm,vg.symm]
     · simp only[f,if_neg ki,↓reduceIte,if_neg kq,if_neg g6.symm];exact kt c2 (q0d.1 v3).1 b
        ((gg b).2 ⟨kq,g6.symm⟩) ⟨z,j4▸ms,m6⟩
   next=>
    by_cases kq:b=l
    · subst kq;simp only[f,if_neg ki,if_neg hk,if_pos rfl];exact(kt c1 (q0d.1 pu).1 a ((gg
       a).2 ⟨ki,hk⟩) ⟨z,h8▸m6,ms⟩).symm
    next=>
     by_cases k7:b=k
     · subst k7;simp only[f,if_neg ki,if_neg hk,if_neg kq,↓reduceIte];exact(kt c2 (q0d.1
        v3).1 a ((gg a).2 ⟨ki,hk⟩) ⟨z,j4▸m6,ms⟩).symm
     · have vq:a∈E':=zME.2 ⟨hk,zMU a⟩;have ub:b∈E':=zME.2 ⟨k7,zMU b⟩;simp only[f,if_neg ki,
        if_neg hk,if_neg kq,if_neg k7,f0,zD1 vq,zD1 ub];exact gq.2.1 ((fun h=>g6 (zCA Subtype.val
        h))) ⟨z,ms,m6⟩
 next=>
  have t0:∀ p q:E,(p=l∨p=k)→(q=l∨q=k)→(∀ z,¬(z∈M.inc p∧z∈M.inc q))→False:=fun p q hp hq
  gw=>gw u ⟨by
   rcases hp with rfl|rfl<;>simp[h8,j4],
   by rcases hq with rfl|rfl<;>simp[h8,j4]⟩
  have jj:∀ p q:E,p=l∨p=k→p≠q→em≠p→em≠q→(∀ z,¬(z∈M.inc p∧z∈M.inc q))→
   (∃ z,z∈M.inc em∧z∈M.inc q)→em∈gy∧q∈gy:= by
   intro p q hp _ hmp _ gw ⟨z,hzm,hzq⟩;have hqr:q∈gy:=(gg q).2 ⟨fun h=>t0 p q hp (zIL h) gw,
    fun h=>t0 p q hp (zIR h) gw⟩
   have pp:em∈gy:=(gg em).2 ⟨fun h=>(by
    subst h;rcases hp with rfl|rfl
    · exact hmp rfl
    · exact gw z ⟨by rwa[j4,← h8],hzq⟩),
    fun h=>(by
     subst h;rcases hp with rfl|rfl
     · exact gw z ⟨by rwa[h8,← j4],hzq⟩
     · exact hmp rfl)⟩
   exact⟨pp,hqr⟩
  by_cases ki:a=l
  · obtain⟨pp,hbr'⟩:=jj a b (zIL ki) g6 hma hmb hno ⟨y,k5,jz⟩;subst ki;simp only[f,if_pos
     rfl,if_neg ((gg b).1 hbr').1,if_neg ((gg b).1 hbr').2];exact ph c1 ws b em hbr' pp
     hmb.symm (fun z hz=>hno z ⟨h8.symm▸hz.1,hz.2⟩) ⟨x,h8▸kf,hh⟩ ⟨y,k5,jz⟩
  next=>
   by_cases hk:a=k
   · obtain⟨pp,hbr'⟩:=jj a b (zIR hk) g6 hma hmb hno ⟨y,k5,jz⟩;subst hk;simp only[f,if_neg
      ki,↓reduceIte,if_neg ((gg b).1 hbr').1,if_neg ((gg b).1 hbr').2];exact ph c2 wt b em
      hbr' pp hmb.symm (fun z hz=>hno z ⟨j4.symm▸hz.1,hz.2⟩) ⟨x,j4▸kf,hh⟩ ⟨y,k5,jz⟩
   next=>
    by_cases kq:b=l
    · rcases jj b a (zIL kq) g6.symm hmb hma (fun z hz=>hno z hz.symm) ⟨x,hh,kf⟩ with⟨pp,xg⟩
      subst kq;simp only[f,if_neg ki,if_neg hk,if_pos rfl];exact(ph c1 ws a em xg pp
       hma.symm (fun z hz=>hno z ⟨hz.2,h8.symm▸hz.1⟩) ⟨y,h8▸jz,k5⟩ ⟨x,hh,kf⟩).symm
    next=>
     by_cases k7:b=k
     · rcases jj b a (zIR k7) g6.symm hmb hma (fun z hz=>hno z hz.symm) ⟨x,hh,kf⟩ with⟨pp,xg⟩
       subst k7;simp only[f,if_neg ki,if_neg hk,if_neg kq,↓reduceIte];exact(ph c2 wt a em xg
        pp hma.symm (fun z hz=>hno z ⟨hz.2,j4.symm▸hz.1⟩) ⟨y,j4▸jz,k5⟩ ⟨x,hh,kf⟩).symm
     next=>
      have vq:a∈E':=zME.2 ⟨hk,zMU a⟩;have ub:b∈E':=zME.2 ⟨k7,zMU b⟩;simp only[f,if_neg ki,
       if_neg hk,if_neg kq,if_neg k7,f0,zD1 vq,zD1 ub];let j7:{e:E // e∈E'}:=if y4:em=k then
       ⟨l,zME.2 ⟨ke,zMU l⟩⟩ else ⟨em,zME.2 ⟨y4,zMU em⟩⟩
      have mz:M.inc j7.1=M.inc em:= by
       dsimp[j7];split_ifs with y4
       · rw[y4,tf]
       · rfl
      exact gq.2.2 ((fun h=>g6 (zCA Subtype.val h))) ⟨j7,⟨x,kf,mz.symm▸hh⟩,⟨y,mz.symm▸k5,jz⟩⟩
open Finset SimpleGraph in
private lemma q4k {V E : Type*} [zFT V] [zDQ V] [zFT E] (M : zLM V E) (j3 : ∀ v : V, zDG M v ≤ 3)
 (pk : ¬∃ A : zFS V, (univ.filter fun e : E=> ∀ v ∈ M.inc e, v ∈ A).Nonempty ∧ (univ.filter fun e
 : E=> ∀ v ∈ M.inc e, v ∉ A).Nonempty ∧ ∀ e : E, (∀ v ∈ M.inc e, v ∈ A) ∨ (∀ v ∈ M.inc e, v ∉ A))
 (h5 : zIN M.inc) (pg : ∀ v : V, (q4G M univ).degree v = zDG M v) {u v w z : V} (jc : w ≠ z) (rv :
 (q4G M univ).Adj u v) (ya : (q4G M univ).Adj u w) (xk : (q4G M univ).Adj v w) (y9 : (q4G M
 univ).Adj u z) (yb : (q4G M univ).Adj v z) (zy : (q4G M univ).Adj w z) : ∃ f : E → F9, zM2 M 9 f
 := by
 classical
 let G0:=q4G M univ;have g5:=q4P M;
  have m:u≠v∧u≠w∧u≠z∧v≠w∧v≠z∧w≠z:=⟨rv.ne,ya.ne,y9.ne,xk.ne,yb.ne,jc⟩
 let S4:zFS V:={u,v,w,z}
 have va:∀ x∈S4,∀ y:V,G0.Adj x y→y∈S4:=fun x hx y u4=> by
  have gk:(S4.erase x)⊆zNB G0 x:=fun q hq=> by
   obtain⟨hqx,yp⟩:=zME.1 hq;simp only[S4,zMI,zMS] at hx yp;apply (zNF _ _ _).2
   rcases hx with rfl|rfl|rfl|rfl <;>rcases yp with rfl|rfl|rfl|rfl
   all_goals first | exact(hqx rfl).elim | assumption | exact Adj.symm (by assumption)
  have h3:(S4.erase x).card=3:= by
   have h4:S4.card=4:=(by simp[S4,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,jc]);rw[zCE
    hx,h4]
  have g7:S4.erase x=zNB G0 x:=zEQ gk (by rw[zCD,pg x,h3];exact j3 x)
  exact zOE (g7.symm▸(zNF _ _ _).2 u4)
 have tb:∀ e:E,∀ x∈M.inc e,x∈S4:= by
  intro e;by_contra yr
  have wy:∀ e':E,(∀ x∈M.inc e',x∈S4)∨(∀ x∈M.inc e',x∉S4):=fun e'=> by
   obtain⟨a,b,hg,j8⟩:=g5 e';have hadj:G0.Adj a b:=⟨hg,e',zMU e',j8⟩
   by_cases ha:a∈S4
   · left;intro x hx;rw[j8] at hx
     obtain rfl|rfl:=zSM.1 hx<;>[exact ha;exact va a ha x hadj]
   · right;intro x hx uh;rw[j8] at hx
     obtain rfl|rfl:=zSM.1 hx<;>[exact ha uh;exact ha (va x uh a hadj.symm)]
  obtain⟨jn,_,g9⟩:=rv.2;exact pk ⟨S4,⟨jn,zMF.2 ⟨zMU _,fun x hx=> by
   rw[g9] at hx;rcases zSM.1 hx with rfl|rfl<;>simp[S4]⟩⟩,⟨e,zMF.2 ⟨zMU _,(wy
   e).resolve_left yr⟩⟩,wy⟩
 let j5:E→Fin 6:=fun e=>if M.inc e=s(u,v) then 0 else if M.inc e=s(w,z) then 1 else if
  M.inc e=s(u,w) then 2 else if M.inc e=s(v,z) then 3
  else if M.inc e=s(u,z) then 4 else 5;let gs:Fin 6→F9:=fun i=>if i.1=0 then {0,1} else
  if i.1=1 then {0,2} else if i.1=2 then {3,4} else if i.1=3 then {3,5}
  else if i.1=4 then {6,7} else {6,8};have kp:∀{a b c d:V},a≠c→ a≠d→(s(a,b):zS2 V)≠s(c,
  d):=fun g1 g2 h=>(zSE.1 h).elim (fun p=>g1 p.1) (fun p=>g2 p.1);obtain⟨jh,kc,ks,jg,kz,
  mi⟩:=m
 have h6:∀ e:E,M.inc e=s(u,v)∨M.inc e=s(w,z)∨M.inc e=s(u,w)∨M.inc e=s(v,z)∨
  M.inc e=s(u,z)∨M.inc e=s(v,w):=fun e=> by
  obtain⟨a,b,hg,g7⟩:=g5 e;have ha4:a=u∨a=v∨a=w∨a=z:=
   (by simpa [S4] using tb e a (g7▸zSL a b));have hb4:b=u∨b=v∨b=w∨b=z:=
   (by simpa [S4] using tb e b (g7▸zSR a b));rw[g7]
  rcases ha4 with rfl|rfl|rfl|rfl <;>rcases hb4 with rfl|rfl|rfl|rfl <;>
   (first
    | exact(hg rfl).elim
    | exact zIL rfl | exact zIL zSW
    | exact zIR (zIL rfl) | exact zIR (zIL zSW)
    | exact zIR (zIR (zIL rfl))
    | exact zIR (zIR (zIL zSW))
    | exact zIR (zIR (zIR (zIL rfl)))
    | exact zIR (zIR (zIR (zIL zSW)))
    | exact zIR (zIR (zIR (zIR (zIL rfl))))
    | exact zIR (zIR (zIR (zIR (zIL zSW))))
    | exact zIR (zIR (zIR (zIR (zIR rfl))))
    | exact zIR (zIR (zIR (zIR (zIR zSW)))))
 have pa:∀ e:E,(j5 e=0∧M.inc e=s(u,v))∨(j5 e=1∧M.inc e=s(w,z))∨(j5 e=2∧M.inc
  e=s(u,w))∨(j5 e=3∧M.inc e=s(v,z))∨(j5 e=4∧M.inc e=s(u,z))∨(j5 e=5∧M.inc e=s(v,w)):= by
  intro e;rcases h6 e with h|h|h|h|h|h
  · exact zIL ⟨by simp[j5,h],h⟩
  · exact zIR (zIL ⟨by simp[j5,h,kp kc.symm jg.symm],h⟩)
  · exact zIR (zIR (zIL ⟨by
     simp only[j5,h,if_neg (fun g=>kp kc.symm jg.symm (zSW.trans g)),if_neg (kp kc
      ks),↓reduceIte],h⟩))
  · exact zIR (zIR (zIR (zIL ⟨by
     simp only[j5,h,if_neg (fun g=>kp ks.symm kz.symm (zSW.trans g)),if_neg (kp jg
      kz),if_neg (kp jh.symm jg),↓reduceIte],h⟩)))
  · exact zIR (zIR (zIR (zIR (zIL ⟨by
     simp only[j5,h,if_neg (fun g=>kp ks.symm kz.symm (zSW.trans g)),if_neg (kp kc
      ks),if_neg (fun g=>kp ks.symm mi.symm (zSW.trans g)),if_neg (kp jh
      ks),↓reduceIte],h⟩))))
  · exact zIR (zIR (zIR (zIR (zIR ⟨by
     simp only[j5,h,if_neg (fun g=>kp kc.symm jg.symm (zSW.trans g)),if_neg (kp jg
      kz),if_neg (kp jh.symm jg),if_neg (fun g=>kp jg.symm mi (zSW.trans g)),if_neg (kp
      jh.symm kz)],h⟩))))
 have p5:zIN j5:=fun a b h=> by
  rcases pa a with⟨ia,ea⟩|⟨ia,ea⟩|⟨ia,ea⟩|⟨ia,ea⟩|⟨ia,ea⟩|⟨ia,ea⟩ <;>
   rcases pa b with⟨ib,eb⟩|⟨ib,eb⟩|⟨ib,eb⟩|⟨ib,eb⟩|⟨ib,eb⟩|⟨ib,eb⟩ <;>
   (first
    | exact h5 (ea.trans eb.symm)
    | cases ia.symm.trans (h.trans ib))
 have z0:∀ i:Fin 6,(gs i).card=2:=fun i=>(by dsimp only[gs];split_ifs<;>simp)
 have gsc:∀ i:Fin 6,gs i={⟨3*(i.1/2),by omega⟩,⟨3*(i.1/2)+1+i.1%2,by omega⟩}:=fun i=> by
  have:=i.2;rcases(by omega:i.1=0∨i.1=1∨i.1=2∨i.1=3∨i.1=4∨i.1=5) with g|g|g|g|g|g<;>
   simp only[gs,g,↓reduceIte]<;>rfl
 have ga9:∀ i j:Fin 6,i≠j→ gs i≠gs j:=fun i j hij h=> by
  have:=i.2;have:=j.2;have:=zFN hij
  have m1:⟨3*(i.1/2)+1+i.1%2,by omega⟩∈gs j:=h▸(gsc i).symm▸zI1 (zS0 _)
  rw[gsc j,zMI,zMS,zFX,zFX] at m1;dsimp only at m1;omega
 have gc7:∀ i j:Fin 6,i.1/2≠j.1/2→Disjoint (gs i) (gs j):= by
  intro i j t5;have hi:=i.2;have hj:=j.2
  rw[gsc i,gsc j,zDL];intro c a b;simp only[zMI,zMS,zFX] at a b;omega
 have tv:∀{a b c d q:V},a≠c→ a≠d→b≠c→b≠d→q∈(s(a,b):zS2 V)→q∈(s(c,d):zS2 V)→False:= by
  intro a b c d q g1 g2 g3 g4 m1 m2
  rcases zSM.1 m1 with rfl|rfl<;>rcases zSM.1 m2 with h|h
  · exact g1 h
  · exact g2 h
  · exact g3 h
  · exact g4 h
 exact⟨fun e=>gs (j5 e),fun e=>z0 (j5 e),
  fun l k g6 ⟨q,q1,q2⟩=>gc7 _ _ fun t5=> by
   have uv:=zFN (p5.ne g6)
   rcases pa l with⟨i1,p1⟩|⟨i1,p1⟩|⟨i1,p1⟩|⟨i1,p1⟩|⟨i1,p1⟩|⟨i1,p1⟩ <;>
    rcases pa k with⟨i2,p2⟩|⟨i2,p2⟩|⟨i2,p2⟩|⟨i2,p2⟩|⟨i2,p2⟩|⟨i2,p2⟩ <;>
    (rw[i1] at t5 uv;rw[i2] at t5 uv;dsimp at t5 uv) <;>
    (first
     | omega
     | exact tv kc ks jg kz (p1▸q1) (p2▸q2)
     | exact tv kc.symm jg.symm ks.symm kz.symm (p1▸q1) (p2▸q2)
     | exact tv jh ks jg.symm mi (p1▸q1) (p2▸q2)
     | exact tv jh.symm jg ks.symm mi.symm (p1▸q1) (p2▸q2)
     | exact tv jh kc kz.symm mi.symm (p1▸q1) (p2▸q2)
     | exact tv jh.symm kz kc.symm mi (p1▸q1) (p2▸q2)),
  fun l k g6 _=>ga9 _ _ (p5.ne g6)⟩
open Finset SimpleGraph in
private lemma q4m.{u1, u2} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} {F : Type u2} [zFT W] [zDQ W]
 [zFT F] [zDQ F] (N : zLM W F), Fintype.card F = m → (∀ v : W, zDG N v ≤ 3) → ∃ f : F → F9, zM2 N 9
 f) {V : Type u1} {E : Type u2} [zFT V] [zDQ V] [zFT E] (M : zLM V E) (mh : Fintype.card E = n) (j3
 : ∀ v : V, zDG M v ≤ 3) (h5 : zIN M.inc) (pg : ∀ v : V, (q4G M univ).degree v = zDG M v) {u v w z
 : V} (jc : w ≠ z) (rv : (q4G M univ).Adj u v) (ya : (q4G M univ).Adj u w) (xk : (q4G M univ).Adj v
 w) (y9 : (q4G M univ).Adj u z) (yb : (q4G M univ).Adj v z) (zy : ¬(q4G M univ).Adj w z) : ∃ f : E
 → F9, zM2 M 9 f := by
 classical
 let G0:=q4G M univ;let g0:=q4C M;have g5:=q4P M
 have m:u≠v∧u≠w∧u≠z∧v≠w∧v≠z∧w≠z:=⟨rv.ne,ya.ne,y9.ne,xk.ne,yb.ne,jc⟩
 let D4:zFS V:={u,v,w,z};have dU:u∈D4:=zI0 _ _;have dV:v∈D4:=zI1 (zI0 _ _)
 have dW:w∈D4:=zI1 (zI1 (zI0 _ _));have dZ:z∈D4:=zI1 (zI1 (zI1 (zS0 _)))
 obtain⟨jn,_,g9⟩:=rv.2;obtain⟨rh,_,j2⟩:=ya.2;obtain⟨k9,_,ga⟩:=
  xk.2;obtain⟨rr,_,ho⟩:=y9.2;obtain⟨tj,_,hl⟩:=yb.2
 have ji:∀ x:V,x=u∨x=v→∀ e:E,x∈M.inc e→∀ y∈M.inc e,y∈D4:=fun x hx e mq y mr=> by
  have h3s:({(if x=u then v else u),w,z}:zFS V)=zNB G0 x:=zEQ (fun q hq=> by
   simp only[zMI,zMS] at hq;apply (zNF _ _ _).2
   rcases hx with rfl|rfl<;>rcases hq with rfl|rfl|rfl <;>
    first | (rw[if_pos rfl];exact rv) | (rw[if_neg m.1.symm];exact rv.symm) | assumption)
   (by
    have hc3:({(if x=u then v else u),w,z}:zFS V).card=3:= by
     rcases hx with rfl|rfl<;>[simp[m.2.2.2.1,m.2.2.2.2.1,jc];
      (rw[if_neg m.1.symm];simp[m.2.1,m.2.2.1,jc])]
    rw[hc3,zCD,pg x];exact j3 x)
  by_cases wh:y=x
  · subst wh;rcases hx with rfl|rfl<;>[exact dU;exact dV]
  next=>
   have hadj:G0.Adj x y:=⟨Ne.symm wh,e,zMU e,by
    rcases g5 e with⟨a,b,_,he⟩
    rw[he] at mq mr ⊢
    rcases zSM.1 mq with rfl|rfl <;>rcases zSM.1 mr with rfl|rfl
    · exact(wh rfl).elim
    · rfl
    · exact zSW
    · exact(wh rfl).elim⟩
   have hm:y∈({(if x=u then v else u),w,z}:zFS V):=h3s.symm▸(zNF _ _ _).2 hadj;simp
    only[zMI,zMS] at hm
   rcases hm with rfl|rfl|rfl<;>[(split_ifs<;>first | exact dV | exact dU);exact dW;exact dZ]
 let M':=g0 D4
 have py:Fintype.card {e:E // ¬∀ x∈M.inc e,x∈D4}<n:= by
  rw[←mh,Fintype.card_subtype_compl];have:0<Fintype.card {e:E // ∀ x∈M.inc e,x∈D4}:=
   Fintype.card_pos_iff.2 ⟨⟨jn,fun x hx=> by
    rw[g9] at hx;rcases zSM.1 hx with rfl|rfl<;>[exact dU;exact dV]⟩⟩;have:=
   Fintype.card_subtype_le (fun e:E=>∀ x∈M.inc e,x∈D4);omega
 have jm:∀ x:V,x=w∨x=z→(univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>
  x∈M.inc e.1).card≤1:=fun x hx=> by
  let e1:=if x=w then rh else rr;let e2:=if x=w then k9 else tj
  have ke:e1≠e2:=fun h=> by
   obtain rfl|rfl:=hx
   · simp only[e1,e2,↓reduceIte] at h;have:=j2.symm.trans (h▸ga)
     exact(zSE.1 this).elim (fun e=>m.1 e.1) (fun e=>m.2.1 e.1)
   · simp only[e1,e2,if_neg jc.symm] at h;have:=ho.symm.trans (h▸hl)
     exact(zSE.1 this).elim (fun e=>m.1 e.1) (fun e=>m.2.2.1 e.1)
  have za:∀ q∈M.inc e1,q∈D4:=fun q hq=> by
   obtain rfl|rfl:=hx
   · simp only[e1,if_pos rfl,j2,zSM] at hq
     rcases hq with rfl|rfl<;>[exact dU;exact dW]
   · simp only[e1,if_neg jc.symm,ho,zSM] at hq
     rcases hq with rfl|rfl<;>[exact dU;exact dZ]
  have z1:∀ q∈M.inc e2,q∈D4:=fun q hq=> by
   obtain rfl|rfl:=hx
   · simp only[e2,if_pos rfl,ga,zSM] at hq
     rcases hq with rfl|rfl<;>[exact dV;exact dW]
   · simp only[e2,if_neg jc.symm,hl,zSM] at hq
     rcases hq with rfl|rfl<;>[exact dV;exact dZ]
  let S:=(univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>x∈M.inc e.1).image Subtype.val
  have gk:insert e1 (insert e2 S)⊆univ.filter (fun e=>x∈M.inc e):= by
   intro e he;simp only[zMI] at he;obtain rfl|rfl|hs:=he
   · exact zMF.2 ⟨zMU _,by rcases hx with rfl|rfl<;>simp[e1,j2,ho,jc.symm]⟩
   · exact zMF.2 ⟨zMU _,by rcases hx with rfl|rfl<;>simp[e2,ga,hl,jc.symm]⟩
   · obtain⟨q,hq,rfl⟩:=zMG.1 hs;exact zMF.2 ⟨zMU _,(zMF.1 hq).2⟩
  have:=(zCC gk).trans (j3 x);have v5:e1∉S:=fun h=>
   (by rcases zMG.1 h with⟨q,_,hq⟩;exact q.2 (hq▸za))
  have ug:e2∉S:=fun h=>(by rcases zMG.1 h with⟨q,_,hq⟩;exact q.2 (hq▸z1))
  rw[zCI (by simp[ke,v5]),
   zCI ug,zCG _ zSV] at this;omega
 have me:∀ p:Option V,zDG M' p≤3:=fun p=> by
  cases p with
  | none=>
    let Sw:=univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>w∈M.inc e.1;let Sz:=
     univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>z∈M.inc e.1
    have gk:(univ.filter fun e=>(none:Option V)∈M'.inc e)⊆Sw∪Sz:=fun e he=> by
     have hm:=(zMF.1 he).2;simp only[M',g0,zMP] at hm;obtain⟨q,ky,y8⟩:=hm
     split_ifs at y8 with ul
     · simp only[D4,zMI,zMS] at ul;obtain rfl|rfl|rfl|rfl:=ul<;>[
        exact(e.2 (ji q (zIL rfl) e.1 ky)).elim;
        exact(e.2 (ji q (zIR rfl) e.1 ky)).elim;exact zUL2 _ (zMF.2 ⟨zMU _,ky⟩);
        exact zUR2 _ (zMF.2 ⟨zMU _,ky⟩)]
    exact(zCC gk).trans ((zKL _ _).trans ((zAA (jm w (zIL rfl))
     (jm z (zIR rfl))).trans (by omega)))
  | some y=>
    dsimp only[zDG,multigraphDegree];rw[← zCG _ zSV]
    refine(zCC fun e he=>?_).trans (j3 y)
    obtain⟨q,hq,rfl⟩:=zMG.1 he;have hm:=(zMF.1 hq).2;simp only[M',g0,zMP] at hm;obtain⟨a,
     ha,u8⟩:=hm;split_ifs at u8
    cases u8;exact zMF.2 ⟨zMU _,ha⟩
 obtain⟨f',gq⟩:=ih _ py M' rfl me;let Sw:=univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>
  w∈M.inc e.1;let Sz:=univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>z∈M.inc e.1
 have rg:∀ a∈Sw,∀ b∈Sz,Disjoint (f' a) (f' b):=fun a ha b hb=> by
  have g6:a≠b:=fun h=> by
   subst h;obtain⟨p,q,_,tq⟩:=g5 a.1;have yx:=(zMF.1 ha).2;have yn:=(zMF.1 hb).2
   have gk:∀ t∈M.inc a.1,t∈D4:=fun t ht=> by
    rw[tq] at yx yn ht
    rcases zSM.1 yx with rfl|rfl <;>rcases zSM.1 yn with rfl|rfl <;>
     rcases zSM.1 ht with rfl|rfl <;>
     first | exact(jc rfl).elim | exact dW | exact dZ
   exact a.2 gk
  refine gq.2.1 g6 ⟨none,?_,?_⟩
  · simp only[M',g0,zMP];exact⟨w,(zMF.1 ha).2,if_pos dW⟩
  · simp only[M',g0,zMP];exact⟨z,(zMF.1 hb).2,if_pos dZ⟩
 have ga8:∃ fw fz:F9,fw.card=2∧fz.card=2∧
  Disjoint fw fz∧(∀ a∈Sw,f' a=fw)∧(∀ b∈Sz,f' b=fz):= by
  have hc1:Sw.card≤1:=by convert jm w (zIL rfl)
  have hc2:Sz.card≤1:=by convert jm z (zIR rfl)
  by_cases k2:Sw.card=1<;>by_cases ym:Sz.card=1
  · obtain⟨a,ha⟩:=zM1.1 k2;obtain⟨b,hb⟩:=zM1.1 ym
    exact⟨f' a,f' b,gq.1 a,gq.1 b,rg a (by simp[ha]) b (by simp[hb]),
     fun x hx=> by rw[show x=a from zMS.1 (ha▸hx)],
     fun x hx=> by rw[show x=b from zMS.1 (hb▸hx)]⟩
  · obtain⟨a,ha⟩:=zM1.1 k2;have xh:Sz=∅:=card_eq_zero.1 (by omega)
    rcases zEX (s:=univ\f' a) (n:=2) (by
     rw[zCD2 (zSU _),zCU,
     zFF,gq.1 a];omega) with⟨fz,zb,uo⟩
    exact⟨f' a,fz,gq.1 a,uo,disjoint_sdiff_self_right.mono_right zb,
     fun x hx=> by rw[show x=a from zMS.1 (ha▸hx)],by simp[xh]⟩
  · obtain⟨b,hb⟩:=zM1.1 ym;have y6:Sw=∅:=card_eq_zero.1 (by omega)
    rcases zEX (s:=univ\f' b) (n:=2) (by
     rw[zCD2 (zSU _),zCU,
     zFF,gq.1 b];omega) with⟨fw,zh,mp⟩
    exact⟨fw,f' b,mp,gq.1 b,disjoint_sdiff_self_left.mono_left zh,
     by simp[y6],fun x hx=> by rw[show x=b from zMS.1 (hb▸hx)]⟩
  · have y6:Sw=∅:=card_eq_zero.1 (by omega);have xh:Sz=∅:=card_eq_zero.1 (by omega)
    exact⟨{0,1},{2,3},zCR (by omega),zCR (by omega),
     qA (by omega) (by omega) (by omega) (by omega),
     by simp[y6],by simp[xh]⟩
 obtain⟨fw,fz,mp,uo,xb,vn,w7⟩:=ga8;let th:zFS {e:E // ¬∀ q∈M.inc e,q∈D4}→zFS (F9):=fun
  Sx=>(Sx.biUnion fun ex=>(zUE ex).filter fun e3=>∃ p:V,p∉D4∧p∈M.inc ex.1∧p∈M.inc
  e3.1).image f'
 have p7:∀ x:V,x=w∨x=z→q0e (th (univ.filter fun e=>x∈M.inc e.1)):=fun x hx=> by
  let Sx:=univ.filter fun e:{e:E // ¬∀ q∈M.inc e,q∈D4}=>x∈M.inc e.1
  have hc:Sx.card≤1:=by convert jm x hx
  by_cases h0:Sx.card=0
  · change q0e (th Sx);rw[card_eq_zero.1 h0];simp[th,q0e]
  next=>
   obtain⟨ex,po⟩:=zM1.1 (by omega:Sx.card=1);obtain⟨a,b,hg,jt⟩:=g5 ex.1;have hh:x∈M.inc
    ex.1:=(zMF.1 (po▸zS0 ex:ex∈Sx)).2
   have u1:∃ p:V,p∉D4∧M.inc ex.1=s(x,p):= by
    rw[jt] at hh ⊢;obtain rfl|rfl:=zSM.1 hh
    · exact⟨b,fun hb=>ex.2 fun q hq=> by
       rw[jt] at hq;rcases zSM.1 hq with rfl|rfl
       · rcases hx with rfl|rfl<;>[exact dW;exact dZ]
       · exact hb,rfl⟩
    · exact⟨a,fun ha=>ex.2 fun q hq=> by
       rw[jt] at hq;rcases zSM.1 hq with rfl|rfl
       · exact ha
       · rcases hx with rfl|rfl<;>[exact dW;exact dZ],zSW⟩
   obtain⟨p,hpD,uf⟩:=u1;change q0e ((Sx.biUnion _).image f');rw[po,singleton_biUnion]
   refine(q4I M' f' gq _ (some p) fun e3 rt=>?_).1
   obtain⟨p',z8,m7,pv⟩:=(zMF.1 rt).2
   have:p'=p:= by
    rw[uf] at m7;exact(zSM.1 m7).resolve_left fun h=>z8
     (by subst h;rcases hx with rfl|rfl<;>[exact dW;exact dZ])
   subst this;simp only[M',g0,zMP];exact⟨p',pv,if_neg hpD⟩
 rcases q03 mp uo xb (p7 w (zIL rfl)) (p7 z (zIR rfl)) with
  ⟨fuw,fvw,fuz,fvz,fuv,gc4,vb,z7,z3,vc,w6,we,wc,wl,gc8,zn,zz,zo,zu,zc,gb4,yy,
   ga0,zm,wn,vj,vl,vz,wj,wg,xq,xo,xr,xu⟩
 have md:∀ e:E,(∀ q∈M.inc e,q∈D4)→e=jn∨e=rh∨e=k9∨e=rr∨e=tj:=fun e he=> by
  obtain⟨a,b,hg,g7⟩:=g5 e;have ha:=he a (by simp[g7]);have hb:=he b (by simp[g7]);simp
   only[D4,zMI,zMS] at ha hb;have kb:∀ e':E,M.inc e'=s(a,b)∨M.inc e'=s(b,a)→e=e':=fun e'
   tm=>h5 (g7.trans (tm.elim Eq.symm fun h=>zSW.trans h.symm))
  rcases ha with rfl|rfl|rfl|rfl <;>rcases hb with rfl|rfl|rfl|rfl
  all_goals first
   | exact(hg rfl).elim
   | exact zIL (kb jn (zIL g9)) | exact zIL (kb jn (zIR g9))
   | exact zIR (zIL (kb rh (zIL j2))) | exact zIR (zIL (kb rh (zIR j2)))
   | exact zIR (zIR (zIL (kb k9 (zIL ga)))) | exact zIR (zIR (zIL (kb k9 (zIR ga))))
   | exact zIR (zIR (zIR (zIL (kb rr (zIL ho))))) | exact zIR (zIR (zIR (zIL (kb rr (zIR ho)))))
   | exact zIR (zIR (zIR (zIR (kb tj (zIL hl))))) | exact zIR (zIR (zIR (zIR (kb tj (zIR hl)))))
   | exact(zy ⟨jc,e,zMU e,g7⟩).elim | exact(zy ⟨jc,e,zMU e,g7.trans zSW⟩).elim
 have k8:[jn,rh,k9,rr,tj].Nodup:= by
  have km:∀(e1 e2:E) (a b c d:V),M.inc e1=s(a,b)→M.inc e2=s(c,d)→ a≠c→ a≠d→e1≠e2:=
   fun e1 e2 a b c d h1 h2 n1 n2 he=> by
    rcases zSE.1 (h1.symm.trans (he▸h2)) with⟨e,_⟩|⟨e,_⟩<;>[exact n1 e;exact n2 e]
  obtain⟨jh,kc,ks,jg,kz,mi⟩:=m;simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,
   zOF,not_or,List.nodup_nil,zAT,zNU];exact⟨⟨km _ _ v u u w (g9.trans zSW) j2 jh.symm jg,km
   _ _ u v v w g9 ga jh kc,km _ _ v u u z (g9.trans zSW) ho jh.symm kz,km _ _ u v v z g9
   hl jh ks⟩,⟨km _ _ u w v w j2 ga jh kc,km _ _ w u u z (j2.trans zSW) ho kc.symm mi,km _
   _ u w v z j2 hl jh ks⟩,⟨km _ _ v w u z ga ho jh.symm kz,km _ _ w v v z (ga.trans zSW)
   hl jg.symm mi⟩,km _ _ u z v z ho hl jh ks⟩
 let f:E→F9:=fun e=>if h:¬∀ q∈M.inc e,q∈D4 then f' ⟨e,h⟩ else if e=jn then fuv else if
  e=rh then fuw
  else if e=k9 then fvw else if e=rr then fuz else fvz
 have k4:f jn=fuv∧f rh=fuw∧f k9=fvw∧f rr=fuz∧f tj=fvz:= by
  have hd:∀(e:E) (a b:V),M.inc e=s(a,b)→ a∈D4→b∈D4→
   ¬(¬∀ q∈M.inc e,q∈D4):=fun e a b he ha hb hn=>hn fun q hq=> by
   rw[he] at hq;rcases zSM.1 hq with rfl|rfl<;>assumption
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,zOF,not_or,List.nodup_nil,zAT,
   zNU] at k8;refine⟨?_,?_,?_,?_,?_⟩
  · dsimp only[f];rw[dif_neg (hd jn u v g9 dU dV),if_pos rfl]
  · dsimp only[f];rw[dif_neg (hd rh u w j2 dU dW)];simp[
     zNY2 k8.1.1]
  · dsimp only[f];rw[dif_neg (hd k9 v w ga dV dW)];simp[
     zNY2 k8.1.2.1,zNY2 k8.2.1.1]
  · dsimp only[f];rw[dif_neg (hd rr u z ho dU dZ)];simp[
     zNY2 k8.1.2.2.1,zNY2 k8.2.1.2.1,zNY2 k8.2.2.1.1]
  · dsimp only[f];rw[dif_neg (hd tj v z hl dV dZ)];simp[
     zNY2 k8.1.2.2.2,zNY2 k8.2.1.2.2,zNY2 k8.2.2.1.2,zNY2 k8.2.2.2]
 have k3:∀(e:{e:E // ¬∀ q∈M.inc e,q∈D4}) (q:V),q∈D4→q∈M.inc e.1→(q=w∧e∈Sw∧f' e=fw)∨
  (q=z∧e∈Sz∧f' e=fz):=fun e q ul ky=> by
  simp only[D4,zMI,zMS] at ul;obtain rfl|rfl|rfl|rfl:=ul
  · exact(e.2 (ji q (zIL rfl) e.1 ky)).elim
  · exact(e.2 (ji q (zIR rfl) e.1 ky)).elim
  · have hm:e∈Sw:=zMF.2 ⟨zMU e,ky⟩;exact zIL ⟨rfl,hm,vn e hm⟩
  · have hm:e∈Sz:=zMF.2 ⟨zMU e,ky⟩;exact zIR ⟨rfl,hm,w7 e hm⟩
 refine⟨f,qR M f (fun e=>?_) (fun a b g6 ⟨q,rk,rq⟩=>?_) (fun a b em g6 hma hmb hno
  ⟨x,kf,hh⟩ ⟨y,k5,jz⟩=>?_)⟩
 · by_cases h:¬∀ q∈M.inc e,q∈D4
   · simp only[f,zD1 h];exact gq.1 _
   · rcases md e (zNN.1 h) with rfl|rfl|rfl|rfl|rfl <;>simp only[k4,vc,gc4,vb,z7,z3]
 · have kv:∀(ea:{e:E // ¬∀ q∈M.inc e,q∈D4}) (eb:E),(∀ t∈M.inc eb,t∈D4)→(∃ p,p∈M.inc
    ea.1∧p∈M.inc eb)→Disjoint (f' ea) (f eb):=fun ea eb jf ⟨p,h7,jl⟩=> by
    obtain⟨rfl,_,xj⟩|⟨rfl,_,xj⟩:=k3 ea p (jf p jl) h7
    next=>
     rw[xj];obtain rfl|rfl|rfl|rfl|rfl:=md eb jf
     · rw[g9] at jl;exfalso;rcases zSM.1 jl with h|h<;>[exact m.2.1 h.symm;exact m.2.2.2.1 h.symm]
     · rw[k4.2.1];exact w6
     · rw[k4.2.2.1];exact we
     · rw[ho] at jl;exfalso;rcases zSM.1 jl with h|h <;>[exact m.2.1 h.symm;exact jc h]
     · rw[hl] at jl;exfalso;rcases zSM.1 jl with h|h <;>
        [exact m.2.2.2.1 h.symm;exact jc h]
    next=>
     rw[xj];obtain rfl|rfl|rfl|rfl|rfl:=md eb jf
     · rw[g9] at jl;exfalso;rcases zSM.1 jl with h|h <;>
        [exact m.2.2.1 h.symm;exact m.2.2.2.2.1 h.symm]
     · rw[j2] at jl;exfalso;rcases zSM.1 jl with h|h <;>
        [exact m.2.2.1 h.symm;exact jc h.symm]
     · rw[ga] at jl;exfalso;rcases zSM.1 jl with h|h <;>
        [exact m.2.2.2.2.1 h.symm;exact jc h.symm]
     · rw[k4.2.2.2.1];exact wc
     · rw[k4.2.2.2.2];exact wl
   by_cases ha:¬∀ t∈M.inc a,t∈D4 <;>by_cases hb:¬∀ t∈M.inc b,t∈D4
   · simp only[f,zD1 ha,zD1 hb]
     refine gq.2.1 ((fun h=>g6 (zCA Subtype.val h))) ⟨if q∈D4 then none else some q,?_,?_⟩ <;>
      (simp only[M',g0,zMP];exact⟨q,by assumption,rfl⟩)
   · simp only[f,zD1 ha];exact kv ⟨a,ha⟩ b (zNN.1 hb) ⟨q,rk,rq⟩
   · simp only[f,zD1 hb];exact(kv ⟨b,hb⟩ a (zNN.1 ha) ⟨q,rq,rk⟩).symm
   next=>
    obtain⟨jh,kc,ks,jg,kz,mi⟩:=m
    rcases md a (zNN.1 ha) with rfl|rfl|rfl|rfl|rfl <;>
     obtain rfl|rfl|rfl|rfl|rfl:=md b (zNN.1 hb)
    all_goals (first
     | exact(g6 rfl).elim
     | (simp only[k4];first | assumption | exact Disjoint.symm (by assumption))
     | (exfalso
        (first | rw[g9] at rk | rw[j2] at rk | rw[ga] at rk | rw[ho] at rk | rw[hl] at rk)
        (first | rw[g9] at rq | rw[j2] at rq | rw[ga] at rq | rw[ho] at rq | rw[hl] at rq)
        rw[Sym2.mem_iff] at rk rq;rcases rk with rfl|rfl<;>rcases rq with h|h<;>
         (first | exact zAB h (by assumption) | exact zAB h.symm (by assumption))))
 next=>
  have k1:∀(ea:E) (eb:{e:E // ¬∀ t∈M.inc e,t∈D4}) (j7:E),(∀ t∈M.inc
   ea,t∈D4)→j7≠ea→j7≠eb.1→(∀ t,¬(t∈M.inc ea∧t∈M.inc eb.1))→(∃ p,p∈M.inc ea∧p∈M.inc
   j7)→(∃ s,s∈M.inc j7∧s∈M.inc eb.1)→f ea≠f' eb:= by
   intro ea eb j7 hea hma' hmb' gw ⟨p,h7,pc⟩ ⟨s,mb,je⟩
   by_cases hm':¬∀ t∈M.inc j7,t∈D4
   next=>
    rcases k3 ⟨j7,hm'⟩ p (hea p h7) pc with
     ⟨rfl,gb3,_⟩|⟨rfl,yu,_⟩
    next=>
     have rn:s∉D4:=fun rn=> by
      obtain⟨rfl,_,_⟩|⟨rfl,_,vm⟩:=k3 eb s rn je
      · exact gw s ⟨h7,je⟩
      next=>
       obtain⟨p1,p2,_,vf⟩:=g5 j7
       exact hm' fun t ht=> by
        rw[vf] at pc mb ht
        rcases zSM.1 pc with rfl|rfl <;>rcases zSM.1 mb with rfl|rfl <;>
         rcases zSM.1 ht with rfl|rfl <;>
         first | exact(jc rfl).elim | exact dW | exact dZ
     have ud:f' eb∈th Sw:=zIG f' (zMB.2 ⟨⟨j7,hm'⟩,gb3,zMF.2 ⟨zME.2 ⟨(fun h=>hmb'.symm
      (zCA Subtype.val h)),zMU eb⟩,s,rn,mb,je⟩⟩);obtain rfl|rfl|rfl|rfl|rfl:=md ea hea
     · rw[g9] at h7;exfalso;rcases zSM.1 h7 with h|h <;>
        [exact m.2.1 h.symm;exact m.2.2.2.1 h.symm]
     · rw[k4.2.1];exact fun h=>xq (h▸ud)
     · rw[k4.2.2.1];exact fun h=>xo (h▸ud)
     · rw[ho] at h7;exfalso;rcases zSM.1 h7 with h|h <;>[exact m.2.1 h.symm;exact jc h]
     · rw[hl] at h7;exfalso;rcases zSM.1 h7 with h|h <;>
        [exact m.2.2.2.1 h.symm;exact jc h]
    next=>
     have rn:s∉D4:=fun rn=> by
      obtain⟨rfl,_,_⟩|⟨rfl,_,_⟩:=k3 eb s rn je
      next=>
       obtain⟨p1,p2,_,vf⟩:=g5 j7
       exact hm' fun t ht=> by
        rw[vf] at pc mb ht
        rcases zSM.1 pc with rfl|rfl <;>rcases zSM.1 mb with rfl|rfl <;>
         rcases zSM.1 ht with rfl|rfl <;>
         first | exact(jc.symm rfl).elim | exact dW | exact dZ
      · exact gw s ⟨h7,je⟩
     have us:f' eb∈th Sz:=zIG f' (zMB.2 ⟨⟨j7,hm'⟩,yu,zMF.2 ⟨zME.2 ⟨(fun h=>hmb'.symm
      (zCA Subtype.val h)),zMU eb⟩,s,rn,mb,je⟩⟩);obtain rfl|rfl|rfl|rfl|rfl:=md ea hea
     · rw[g9] at h7;exfalso;rcases zSM.1 h7 with h|h <;>
        [exact m.2.2.1 h.symm;exact m.2.2.2.2.1 h.symm]
     · rw[j2] at h7;exfalso;rcases zSM.1 h7 with h|h <;>
        [exact m.2.2.1 h.symm;exact jc h.symm]
     · rw[ga] at h7;exfalso;rcases zSM.1 h7 with h|h <;>
        [exact m.2.2.2.2.1 h.symm;exact jc h.symm]
     · rw[k4.2.2.2.1];exact fun h=>xr (h▸us)
     · rw[k4.2.2.2.2];exact fun h=>xu (h▸us)
   next=>
    rcases k3 eb s (zNN.1 hm' s mb) je with
     ⟨rfl,_,vm⟩|⟨rfl,_,vm⟩
    next=>
     rw[vm];obtain rfl|rfl|rfl|rfl|rfl:=md ea hea
     · rw[k4.1];exact wn
     · exact(gw s ⟨by simp[j2],je⟩).elim
     · exact(gw s ⟨by simp[ga],je⟩).elim
     · rw[k4.2.2.2.1];exact wj
     · rw[k4.2.2.2.2];exact wg
    next=>
     rw[vm];obtain rfl|rfl|rfl|rfl|rfl:=md ea hea
     · rw[k4.1];exact vj
     · rw[k4.2.1];exact vl
     · rw[k4.2.2.1];exact vz
     · exact(gw s ⟨by simp[ho],je⟩).elim
     · exact(gw s ⟨by simp[hl],je⟩).elim
  by_cases ha:¬∀ t∈M.inc a,t∈D4 <;>by_cases hb:¬∀ t∈M.inc b,t∈D4
  next=>
   simp only[f,zD1 ha,zD1 hb]
   by_cases hm':¬∀ t∈M.inc em,t∈D4
   next=>
    exact gq.2.2 ((fun h=>g6 (zCA Subtype.val h))) ⟨⟨em,hm'⟩,⟨if x∈D4 then none else some x,
     by
      simp only[M',g0,zMP];exact⟨x,kf,rfl⟩,
     by simp only[M',g0,zMP];exact⟨x,hh,rfl⟩⟩,
     ⟨if y∈D4 then none else some y,
      by
       simp only[M',g0,zMP];exact⟨y,k5,rfl⟩,
      by simp only[M',g0,zMP];exact⟨y,jz,rfl⟩⟩⟩
   next=>
    have hxD:=zNN.1 hm' x hh;have hyD:=zNN.1 hm' y k5
    have hd:=gq.2.1 (show (⟨a,ha⟩:{e:E // ¬∀ q∈M.inc e,q∈D4})≠⟨b,hb⟩ from
     fun h=>g6 (zCA Subtype.val h)) ⟨none,zMP.2 ⟨x,kf,if_pos hxD⟩,zMP.2 ⟨y,jz,if_pos hyD⟩⟩
    intro g7;rw[g7,disjoint_self] at hd;have:=gq.1 ⟨b,hb⟩;rw[hd] at this;simp at this
  · simp only[f,zD1 ha];exact(k1 b ⟨a,ha⟩ em (zNN.1 hb) hmb hma (fun t ht=>hno t
     ht.symm) ⟨y,jz,k5⟩ ⟨x,hh,kf⟩).symm
  · simp only[f,zD1 hb];exact k1 a ⟨b,hb⟩ em (zNN.1 ha) hma hmb hno ⟨x,kf,hh⟩ ⟨y,k5,jz⟩
  next=>
   rcases md a (zNN.1 ha) with rfl|rfl|rfl|rfl|rfl <;>
    obtain rfl|rfl|rfl|rfl|rfl:=md b (zNN.1 hb)
   all_goals first
    | exact(g6 rfl).elim
    | (exfalso;first
       | exact hno u ⟨by simp[g9,j2,ho],by simp[g9,j2,ho]⟩
       | exact hno v ⟨by simp[g9,ga,hl],by simp[g9,ga,hl]⟩
       | exact hno w ⟨by simp[j2,ga],by simp[j2,ga]⟩
       | exact hno z ⟨by simp[ho,hl],by simp[ho,hl]⟩)
    | (simp only[k4];first | assumption | exact zNY2 (by assumption))
open Finset SimpleGraph in
private lemma q4t.{u1, u2} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} {F : Type u2} [zFT W] [zDQ W]
 [zFT F] [zDQ F] (N : zLM W F), Fintype.card F = m → (∀ v : W, zDG N v ≤ 3) → ∃ f : F → F9, zM2 N 9
 f) {V : Type u1} {E : Type u2} [zFT V] [zDQ V] [zFT E] (M : zLM V E) (mh : Fintype.card E = n) (j3
 : ∀ v : V, zDG M v ≤ 3) (h5 : zIN M.inc) {u0 v0 w0 : V} (wv : (q4G M univ).Adj u0 v0) (x7 : (q4G M
 univ).Adj v0 w0) (x4 : (q4G M univ).Adj u0 w0) : ∃ f : E → F9, zM2 M 9 f := by
 classical
 let g0:=q4C M;have g5:=q4P M
 let T3:zFS V:={u0,v0,w0};have tU:u0∈T3:=zI0 _ _;have tV:v0∈T3:=zI1 (zI0 _ _)
 have tW:w0∈T3:=zI1 (zI1 (zS0 _));have ku:u0≠v0∧u0≠w0∧v0≠w0:=⟨wv.ne,x4.ne,x7.ne⟩;obtain⟨jn,_,g9⟩:=
  wv.2;obtain⟨k9,_,ga⟩:=x7.2;obtain⟨ps,_,j6⟩:=x4.2;have xz:M.inc ps=s(w0,u0):=j6.trans zSW
 let M':=g0 T3
 have py:Fintype.card {e:E // ¬∀ q∈M.inc e,q∈T3}<n:= by
  rw[←mh,Fintype.card_subtype_compl]
  have:0<Fintype.card {e:E // ∀ q∈M.inc e,q∈T3}:=Fintype.card_pos_iff.2 ⟨⟨jn,fun q hq=> by
    rw[g9] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tU;exact tV]⟩⟩;have:=
   Fintype.card_subtype_le (fun e:E=>∀ q∈M.inc e,q∈T3);omega
 let v8:={e:E // ¬∀ q∈M.inc e,q∈T3};let Sx:V→zFS v8:=fun x=>univ.filter fun e=>x∈M.inc e.1
 have jk:∀ e:E,(∀ q∈M.inc e,q∈T3)→e=jn∨e=k9∨e=ps:=fun e he=> by
  obtain⟨a,b,hg,g7⟩:=g5 e;have ha:=he a (by simp[g7]);have hb:=he b (by simp[g7]);simp
   only[T3,zMI,zMS] at ha hb;have hi:∀ e':E,M.inc e'=s(a,b)∨M.inc e'=s(b,a)→e=e':=fun e'
   h=>h5 (g7.trans (h.elim Eq.symm fun h2=>zSW.trans h2.symm))
  rcases ha with rfl|rfl|rfl<;>rcases hb with rfl|rfl|rfl
  all_goals (first
   | exact(hg rfl).elim
   | exact zIL (hi jn (zIL g9)) | exact zIL (hi jn (zIR g9))
   | exact zIR (zIL (hi k9 (zIL ga))) | exact zIR (zIL (hi k9 (zIR ga)))
   | exact zIR (zIR (hi ps (zIL j6))) | exact zIR (zIR (hi ps (zIR j6))))
 have p0:jn≠k9∧jn≠ps∧k9≠ps:=⟨fun h=>(zSE.1 (g9.symm.trans (h▸ga))).elim
  (fun e=>ku.1 e.1) (fun e=>ku.2.1 e.1),fun h=>(zSE.1 (g9.symm.trans (h▸j6))).elim
  (fun e=>ku.2.2 e.2) (fun e=>ku.2.1 e.1),fun h=>(zSE.1 (ga.symm.trans (h▸j6))).elim
  (fun e=>ku.1 e.1.symm) (fun e=>ku.2.2 e.1)⟩
 have jb:∀ x∈T3,(Sx x).card≤1:=fun x hx=> by
  have zi:∃ e1 e2:E,e1≠e2∧(∀ q∈M.inc e1,q∈T3)∧
   (∀ q∈M.inc e2,q∈T3)∧x∈M.inc e1∧x∈M.inc e2:= by
   simp only[T3,zMI,zMS] at hx;obtain rfl|rfl|rfl:=hx
   · exact⟨jn,ps,p0.2.1,
      fun q hq=> by rw[g9] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tU;exact tV],
      fun q hq=> by rw[j6] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tU;exact tW],
      by simp[g9],by simp[j6]⟩
   · exact⟨jn,k9,p0.1,fun q hq=> by rw[g9] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tU;exact tV],
      fun q hq=> by rw[ga] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tV;exact tW],
      by simp[g9],by simp[ga]⟩
   · exact⟨k9,ps,p0.2.2,
      fun q hq=> by rw[ga] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tV;exact tW],
      fun q hq=> by rw[j6] at hq;rcases zSM.1 hq with rfl|rfl<;>[exact tU;exact tW],
      by simp[ga],by simp[j6]⟩
  obtain⟨e1,e2,ke,h1T,h2T,mo,hx2⟩:=zi;let S:=(Sx x).image Subtype.val
  have gk:insert e1 (insert e2 S)⊆univ.filter (fun e=>x∈M.inc e):= by
   intro e he;simp only[zMI] at he;obtain rfl|rfl|hs:=he<;>[exact zMF.2 ⟨zMU _,mo⟩;
    exact zMF.2 ⟨zMU _,hx2⟩;
    (obtain⟨q,hq,rfl⟩:=zMG.1 hs;exact zMF.2 ⟨zMU _,(zMF.1 hq).2⟩)]
  have v5:e1∉S:=fun h=>(by rcases zMG.1 h with⟨q,_,hq⟩;exact q.2 (hq▸h1T))
  have ug:e2∉S:=fun h=>(by rcases zMG.1 h with⟨q,_,hq⟩;exact q.2 (hq▸h2T))
  have:=(zCC gk).trans (j3 x);rw[zCI (by simp[ke,v5]),zCI ug,
   zCG _ zSV] at this;omega
 have me:∀ p:Option V,zDG M' p≤3:=fun p=> by
  cases p with
  | none=>
    have gk:(univ.filter fun e:v8=>(none:Option V)∈M'.inc e)⊆
     Sx u0∪Sx v0∪Sx w0:=fun e he=> by
     have hm:=(zMF.1 he).2;simp only[M',g0,zMP] at hm;obtain⟨q,ky,y8⟩:=hm
     split_ifs at y8 with hqT;simp only[T3,zMI,zMS] at hqT;obtain rfl|rfl|rfl:=hqT
      <;>[exact zUL2 _ (zUL2 _ (zMF.2 ⟨zMU _,ky⟩));
      exact zUL2 _ (zUR2 _ (zMF.2 ⟨zMU _,ky⟩));exact zUR2 _ (zMF.2 ⟨zMU _,ky⟩)]
    exact(zCC gk).trans ((zKL _ _).trans ((zAR (zKL _ _) _).trans (by
     have:=jb u0 tU;have:=jb v0 tV
     have:=jb w0 tW;omega)))
  | some y=>
    dsimp only[zDG,multigraphDegree];rw[← zCG _ zSV]
    refine(zCC fun e he=>?_).trans (j3 y)
    obtain⟨q,hq,rfl⟩:=zMG.1 he;have hm:=(zMF.1 hq).2;simp only[M',g0,zMP] at hm;obtain⟨a,
     ha,u8⟩:=hm;split_ifs at u8;cases u8;exact zMF.2 ⟨zMU _,ha⟩
 obtain⟨f',gq⟩:=ih _ py M' rfl me
 have tp:∀ x y:V,x∈T3→y∈T3→x≠y→∀ a∈Sx x,∀ b∈Sx y,Disjoint (f' a) (f' b):=
  fun x y hx hy u4 a ha b hb=> by
   have g6:a≠b:=fun h=> by
    subst h;obtain⟨p,q,_,tq⟩:=g5 a.1;have h1:=(zMF.1 ha).2;have h2:=(zMF.1 hb).2
    exact a.2 fun t ht=> by
     rw[tq] at h1 h2 ht
     rcases zSM.1 h1 with rfl|rfl <;>rcases zSM.1 h2 with rfl|rfl <;>
      rcases zSM.1 ht with rfl|rfl <;>
      first | exact(u4 rfl).elim | assumption
   exact gq.2.1 g6 ⟨none,
    by
     simp only[M',g0,zMP];exact⟨x,(zMF.1 ha).2,if_pos hx⟩,
    by simp only[M',g0,zMP];exact⟨y,(zMF.1 hb).2,if_pos hy⟩⟩
 have xv:∃ fu fv fw:F9,fu.card=2∧fv.card=2∧fw.card=2∧Disjoint fu fv∧Disjoint fv
  fw∧Disjoint fw fu∧(∀ a∈Sx u0,f' a=fu)∧(∀ b∈Sx v0,f' b=fv)∧(∀ c∈Sx w0,f' c=fw):= by
  let mj:F9:=((Sx u0).biUnion f')∪((Sx v0).biUnion f')∪((Sx w0).biUnion f')
  have ye:∀ x∈T3,((Sx x).biUnion f').card≤2:=fun x hx=>zBL.trans (by
   have hc:=jb x hx
   calc
    ∑ e ∈ Sx x, (f' e).card
     = ∑ _e ∈ Sx x, 2 :=sum_congr rfl fun e _=>gq.1 e
    _=2*(Sx x).card :=(by simp[mul_comm])
    _≤2 := by omega)
  have yh:mj.card≤6:=(zKL _ _).trans ((zAR (zKL _ _) _).trans (by
   have:=ye u0 tU;have:=ye v0 tV
   have:=ye w0 tW;omega));let uz:=(univ:F9)\mj
  have v1:∀(x:V) (pf:F9),x∈T3→Disjoint pf mj→(Sx x=∅→2≤pf.card)→
   ∃ fx rem':F9,fx.card=2∧rem'⊆pf∧(Sx x=∅→ rem'.card+2=pf.card∧fx⊆pf)∧(Sx x≠∅→
    rem'=pf∧fx⊆(Sx x).biUnion f')∧Disjoint fx rem'∧(∀ a∈Sx x,f' a=fx):= by
   intro x pf hx hrr xf
   by_cases he:Sx x=∅
   · have h2:=xf he;obtain⟨fx,x8,wz⟩:=zEX h2;refine⟨fx,pf\fx,wz,zSB2,
      fun _=>⟨by rw[zCD2 x8,wz];omega,x8⟩,
      fun h=>(h he).elim,disjoint_sdiff_self_right,by simp[he]⟩
   next=>
    have hc:=jb x hx;have v7:=zCP.2 (nonempty_iff_ne_empty.2 he);obtain⟨a,ha⟩:=zM1.1
     (by omega:(Sx x).card=1);refine⟨f' a,pf,gq.1 a,Subset.rfl,fun h=>(he h).elim,
     fun _=>⟨rfl,subset_biUnion_of_mem f' (by simp[ha])⟩,?_,
     fun b hb=> by rw[show b=a from zMS.1 (ha▸hb)]⟩
    have gk:f' a⊆mj:= by
     have hm:f' a⊆(Sx x).biUnion f':=subset_biUnion_of_mem f' (by simp[ha]);simp only[T3,
      zMI,zMS] at hx;obtain rfl|rfl|rfl:=hx<;>[exact hm.trans (zUL.trans zUL);exact
      hm.trans (zUR.trans zUL); exact hm.trans zUR]
    exact(hrr.mono_right gk).symm
  have rf:∀ x∈T3,(if Sx x=∅ then 2 else 0) +((Sx x).biUnion f').card=2:=fun x hx=> by
   by_cases he:Sx x=∅
   · simp[he]
   · have hc:=jb x hx;have hp:=zCP.2 (nonempty_iff_ne_empty.2 he);obtain⟨a,ha⟩:=zM1.1
      (by omega:(Sx x).card=1);rw[if_neg he];simp[ha,gq.1 a]
  have m3:(if Sx u0=∅ then 2 else 0)+(if Sx v0=∅ then 2 else 0) +
   (if Sx w0=∅ then 2 else 0)≤uz.card:= by
   have z0:uz.card=9-mj.card:=(by rw[zCD2 (zSU _),zCU,zFF]);have gh4:mj.card≤((Sx
    u0).biUnion f').card +((Sx v0).biUnion f').card+((Sx w0).biUnion f').card:=(zKL _
    _).trans (zAR (zKL _ _) _);have n1:=rf u0 tU;have n2:=rf v0 tV
   have n3:=rf w0 tW;omega
  rcases v1 u0 uz tU disjoint_sdiff_self_left
   (fun hu=> by simp[hu] at m3;omega) with
   ⟨fu,r1,v9,u3,u5,uy,ta,vy⟩
  have pj:(if Sx v0=∅ then 2 else 0) +(if Sx w0=∅ then 2 else 0)≤r1.card:= by
   by_cases hu:Sx u0=∅<;>[(have:=(u5 hu).1;simp[hu] at m3;omega);
    (rw[(uy hu).1];simp[hu] at m3;omega)]
  rcases v1 v0 r1 tV (disjoint_sdiff_self_left.mono_left u3)
   (fun hv=> by simp[hv] at pj;omega) with
   ⟨fv,r2,uc,x1,v4,td,w3,vp⟩
  have vu:(if Sx w0=∅ then 2 else 0)≤r2.card:= by
   by_cases hv:Sx v0=∅<;>[(have:=(v4 hv).1;simp[hv] at pj;omega);
    (rw[(td hv).1];simp[hv] at pj;omega)]
  rcases v1 w0 r2 tW
   (disjoint_sdiff_self_left.mono_left (x1.trans u3))
   (fun hw=> by simp[hw] at vu;omega) with
   ⟨fw,_,mp,_,wx,t8,_,vx⟩;have pn:∀ x y:V,x∈T3→y∈T3→x≠y→Disjoint ((Sx x).biUnion f') ((Sx
   y).biUnion f'):=fun x y hx hy u4=>zDL.2 fun c h1 h2=> by
   obtain⟨a,ha,h1⟩:=zMB.1 h1;obtain⟨b,hb,h2⟩:=zMB.1 h2
   exact zDL.1 (tp x y hx hy u4 a ha b hb) h1 h2
  have kr:∀ x∈T3,(Sx x).biUnion f'⊆mj:=fun x hx=> by
   simp only[T3,zMI,zMS] at hx;obtain rfl|rfl|rfl:=hx<;>[exact zUL.trans zUL;
    exact zUR.trans zUL;exact zUR]
  have uj:Disjoint fu fv:= by
   by_cases hv:Sx v0=∅
   · exact ta.mono_right (v4 hv).2
   · by_cases hu:Sx u0=∅
     · exact disjoint_sdiff_self_left.mono (u5 hu).2
        ((td hv).2.trans (kr v0 tV))
     · exact(pn u0 v0 tU tV ku.1).mono
        (uy hu).2 (td hv).2
  have u9:Disjoint fv fw:= by
   by_cases hw:Sx w0=∅
   · exact w3.mono_right (wx hw).2
   · by_cases hv:Sx v0=∅
     · exact disjoint_sdiff_self_left.mono ((v4 hv).2.trans u3)
        ((t8 hw).2.trans (kr w0 tW))
     · exact(pn v0 w0 tV tW ku.2.2).mono
        (td hv).2 (t8 hw).2
  have u2:Disjoint fw fu:= by
   by_cases hw:Sx w0=∅
   · exact(ta.mono_right ((wx hw).2.trans x1)).symm
   · by_cases hu:Sx u0=∅
     · exact(disjoint_sdiff_self_left.mono (u5 hu).2
        ((t8 hw).2.trans (kr w0 tW))).symm
     · exact(pn w0 u0 tW tU ku.2.1.symm).mono
        (t8 hw).2 (uy hu).2
  exact⟨fu,fv,fw,v9,uc,mp,uj,u9,u2,vy,vp,vx⟩
 obtain⟨fu,fv,fw,v9,uc,mp,uj,u9,u2,vy,vp,vx⟩:=xv;let t4:V→zFS (F9):=fun x=>((Sx
  x).biUnion fun ex=>(zUE ex).filter fun e3=>∃ p:V,p∉T3∧p∈M.inc ex.1∧p∈M.inc e3.1).image
  f'
 have jr:∀ x∈T3,q0e (t4 x)∧(t4 x).card≤2:=fun x hx=> by
  have hc:=jb x hx
  by_cases h0:(Sx x).card=0
  · simp[t4,card_eq_zero.1 h0,q0e]
  next=>
   obtain⟨ex,po⟩:=zM1.1 (by omega:(Sx x).card=1);obtain⟨a,b,hg,jt⟩:=g5 ex.1;have
    hh:x∈M.inc ex.1:=(zMF.1 (show ex∈Sx x by rw[po];exact zS0 ex)).2
   have u1:∃ p:V,p∉T3∧M.inc ex.1=s(x,p):= by
    rw[jt] at hh ⊢;obtain rfl|rfl:=zSM.1 hh
    · exact⟨b,fun hb=>ex.2 fun q hq=> by
       rw[jt] at hq;rcases zSM.1 hq with rfl|rfl<;>assumption,rfl⟩
    · exact⟨a,fun ha=>ex.2 fun q hq=> by
       rw[jt] at hq;rcases zSM.1 hq with rfl|rfl<;>assumption,zSW⟩
   obtain⟨p,rp,uf⟩:=u1;let Fp:=(zUE ex).filter fun e3:v8=>∃ p':V,p'∉T3∧p'∈M.inc ex.1∧
    p'∈M.inc e3.1
   have z4:Fp.card≤2:= by
    have gk:insert ex.1 (Fp.image Subtype.val)⊆univ.filter (fun e=>p∈M.inc e):=fun e he=> by
     obtain rfl|hf:=zMI.1 he
     · exact zMF.2 ⟨zMU _,by simp[uf]⟩
     · obtain⟨e3,rt,rfl⟩:=zMG.1 hf;obtain⟨p',ui,m7,pv⟩:=(zMF.1 rt).2;have:p'=p:=
        (by rw[uf] at m7;exact(zSM.1 m7).resolve_left fun h=>ui (h▸hx))
       exact zMF.2 ⟨zMU _,this▸pv⟩
    have:=(zCC gk).trans (j3 p);rw[zCI (by
     rintro h;rcases zMG.1 h with⟨e3,rt,h3v⟩
     exact(zME.1 (zMF.1 rt).1).1 (zSX h3v)),zCG _ zSV] at this;omega
   change q0e (((Sx x).biUnion _).image f')∧(((Sx x).biUnion _).image f').card≤2;rw[po,
    singleton_biUnion];rcases q4I M' f' gq Fp (some p) (fun e3 rt=> by
    obtain⟨p',ui,m7,pv⟩:=(zMF.1 rt).2
    have:p'=p:=(by rw[uf] at m7;exact(zSM.1 m7).resolve_left fun h=>ui (h▸hx))
    subst this;simp only[M',g0,zMP]
    exact⟨p',pv,if_neg rp⟩) with⟨hm,tx⟩;exact⟨hm,tx.trans z4⟩
 rcases qX v9 uc mp uj u9 u2 (jr u0 tU).1 (jr v0 tV).1
  (jr w0 tW).1 (jr u0 tU).2
  (jr v0 tV).2 (jr w0 tW).2 with
  ⟨fuv,fvw,fwu,vc,vb,zk,wm,w4,w9,wb,vs,wf,ze,zq,ys,wd,vr,w8,te,tc,rz⟩;let f:E→F9:=fun e=>
  if h:¬∀ q∈M.inc e,q∈T3 then f' ⟨e,h⟩ else if e=jn then fuv else if e=k9 then fvw else
  fwu
 have k0:f jn=fuv∧f k9=fvw∧f ps=fwu:= by
  have hd:∀(e:E) (a b:V),M.inc e=s(a,b)→ a∈T3→b∈T3→
   ¬(¬∀ q∈M.inc e,q∈T3):=fun e a b he ha hb hn=>hn fun q hq=> by
   rw[he] at hq;rcases zSM.1 hq with rfl|rfl<;>assumption
  exact⟨by
   dsimp only[f];rw[dif_neg (hd jn u0 v0 g9 tU tV),if_pos rfl],
   by
    dsimp only[f];rw[dif_neg (hd k9 v0 w0 ga tV tW)];simp[p0.1.symm],
   by
    dsimp only[f];rw[dif_neg (hd ps w0 u0 xz tW tU)]
    simp[p0.2.1.symm,p0.2.2.symm]⟩
 refine⟨f,qR M f (fun e=>?_) (fun a b g6 ⟨q,rk,rq⟩=>?_) (fun a b em g6 hma hmb hno
  ⟨x,kf,hh⟩ ⟨y,k5,jz⟩=>?_)⟩
 · by_cases h:¬∀ q∈M.inc e,q∈T3
   · simp only[f,zD1 h];exact gq.1 _
   · rcases jk e (zNN.1 h) with rfl|rfl|rfl <;>simp only[k0,vc,vb,zk]
 · have kv:∀(ea:v8) (eb:E),(∀ t∈M.inc eb,t∈T3)→(∃ p,p∈M.inc ea.1∧p∈M.inc eb)→Disjoint (f'
    ea) (f eb):=fun ea eb jf ⟨p,h7,jl⟩=> by
     have rp:p∈T3:=jf p jl;simp only[T3,zMI,zMS] at rp;obtain⟨jh,kc,jg⟩:=ku;obtain
      rfl|rfl|rfl:=rp
     · rw[vy ea (zMF.2 ⟨zMU _,h7⟩)];obtain rfl|rfl|rfl:=jk eb jf
       · rw[k0.1];exact wm
       · rw[ga] at jl;exact(zSM.1 jl).elim (fun h=>(jh h).elim) (fun h=>(kc h).elim)
       · rw[k0.2.2];exact w4
     · rw[vp ea (zMF.2 ⟨zMU _,h7⟩)];obtain rfl|rfl|rfl:=jk eb jf
       · rw[k0.1];exact w9
       · rw[k0.2.1];exact wb
       · rw[j6] at jl;exfalso;rcases zSM.1 jl with h|h <;>[exact jh h.symm;exact jg h]
     · rw[vx ea (zMF.2 ⟨zMU _,h7⟩)];obtain rfl|rfl|rfl:=jk eb jf
       · rw[g9] at jl;exfalso;rcases zSM.1 jl with h|h <;>[exact kc h.symm;exact jg
          h.symm]
       · rw[k0.2.1];exact vs
       · rw[k0.2.2];exact wf
   by_cases ha:¬∀ t∈M.inc a,t∈T3 <;>by_cases hb:¬∀ t∈M.inc b,t∈T3
   · simp only[f,zD1 ha,zD1 hb]
     refine gq.2.1 ((fun h=>g6 (zCA Subtype.val h))) ⟨if q∈T3 then none else some q,?_,?_⟩ <;>
      (simp only[M',g0,zMP];exact⟨q,by assumption,rfl⟩)
   · simp only[f,zD1 ha];exact kv ⟨a,ha⟩ b (zNN.1 hb) ⟨q,rk,rq⟩
   · simp only[f,zD1 hb];exact(kv ⟨b,hb⟩ a (zNN.1 ha) ⟨q,rq,rk⟩).symm
   · rcases jk a (zNN.1 ha) with rfl|rfl|rfl <;>rcases jk b (zNN.1 hb) with rfl|rfl|rfl
     all_goals (first
      | exact(g6 rfl).elim
      | (simp only[k0];first | assumption | exact Disjoint.symm (by assumption)))
 next=>
  have k1:∀(ea:E) (eb:v8) (j7:E),(∀ t∈M.inc ea,t∈T3)→j7≠ea→j7≠eb.1→(∀ t,¬(t∈M.inc
   ea∧t∈M.inc eb.1))→(∃ p,p∈M.inc ea∧p∈M.inc j7)→
   (∃ s,s∈M.inc j7∧s∈M.inc eb.1)→f ea≠f' eb:= by
   intro ea eb j7 hea _ hmb' gw ⟨p,h7,pc⟩ ⟨s,mb,je⟩;obtain⟨jh,kc,jg⟩:=ku
   by_cases hm':¬∀ t∈M.inc j7,t∈T3
   · have rp:p∈T3:=hea p h7
     have tz:s∉T3:=fun tz=> by
      by_cases yz:s=p
      · exact gw s ⟨yz▸h7,je⟩
      next=>
       obtain⟨q1,q2,_,zp⟩:=g5 j7
       exact hm' fun t ht=> by
        rw[zp] at pc mb ht
        rcases zSM.1 pc with rfl|rfl <;>rcases zSM.1 mb with rfl|rfl <;>
         rcases zSM.1 ht with rfl|rfl <;>
         first | exact(yz rfl).elim | assumption
     have p8:f' eb∈t4 p:=zIG f' (zMB.2 ⟨⟨j7,hm'⟩,zMF.2 ⟨zMU _,pc⟩,zMF.2 ⟨zME.2 ⟨(fun
      h=>hmb'.symm (zCA Subtype.val h)),zMU eb⟩,s,tz,mb,je⟩⟩);simp only[T3,zMI,zMS] at rp
     rcases rp with rfl|rfl|rfl <;>rcases jk ea hea with rfl|rfl|rfl
     · rw[k0.1];exact fun h=>te (zUL2 _ (h▸p8))
     · rw[ga] at h7;exact(zSM.1 h7).elim (fun h=>(jh h).elim) (fun h=>(kc h).elim)
     · rw[k0.2.2];exact fun h=>rz (zUR2 _ (h▸p8))
     · rw[k0.1];exact fun h=>te (zUR2 _ (h▸p8))
     · rw[k0.2.1];exact fun h=>tc (zUL2 _ (h▸p8))
     · rw[j6] at h7;exfalso;rcases zSM.1 h7 with h|h <;>[exact jh h.symm;exact jg h]
     · rw[g9] at h7;exfalso;rcases zSM.1 h7 with h|h <;>[exact kc h.symm;exact jg h.symm]
     · rw[k0.2.1];exact fun h=>tc (zUR2 _ (h▸p8))
     · rw[k0.2.2];exact fun h=>rz (zUL2 _ (h▸p8))
   next=>
    have tz:s∈T3:=zNN.1 hm' s mb;simp only[T3,zMI,zMS] at tz
    rcases tz with rfl|rfl|rfl <;>rcases jk ea hea with rfl|rfl|rfl
    · exact(gw s ⟨by simp[g9],je⟩).elim
    · rw[k0.2.1,vy eb (zMF.2 ⟨zMU _,je⟩)];exact vr
    · exact(gw s ⟨by simp[j6],je⟩).elim
    · exact(gw s ⟨by simp[g9],je⟩).elim
    · exact(gw s ⟨by simp[ga],je⟩).elim
    · rw[k0.2.2,vp eb (zMF.2 ⟨zMU _,je⟩)];exact w8
    · rw[k0.1,vx eb (zMF.2 ⟨zMU _,je⟩)];exact wd
    · exact(gw s ⟨by simp[ga],je⟩).elim
    · exact(gw s ⟨by simp[j6],je⟩).elim
  by_cases ha:¬∀ t∈M.inc a,t∈T3 <;>by_cases hb:¬∀ t∈M.inc b,t∈T3
  next=>
   simp only[f,zD1 ha,zD1 hb]
   by_cases hm':¬∀ t∈M.inc em,t∈T3
   next=>
    exact gq.2.2 ((fun h=>g6 (zCA Subtype.val h))) ⟨⟨em,hm'⟩,⟨if x∈T3 then none else some x,
     by
      simp only[M',g0,zMP];exact⟨x,kf,rfl⟩,
     by simp only[M',g0,zMP];exact⟨x,hh,rfl⟩⟩,
     ⟨if y∈T3 then none else some y,
      by
       simp only[M',g0,zMP];exact⟨y,k5,rfl⟩,
      by simp only[M',g0,zMP];exact⟨y,jz,rfl⟩⟩⟩
   next=>
    have hxT:=zNN.1 hm' x hh;have hyT:=zNN.1 hm' y k5
    have hd:=gq.2.1 (show (⟨a,ha⟩:{e:E // ¬∀ q∈M.inc e,q∈T3})≠⟨b,hb⟩ from
     fun h=>g6 (zCA Subtype.val h)) ⟨none,zMP.2 ⟨x,kf,if_pos hxT⟩,zMP.2 ⟨y,jz,if_pos hyT⟩⟩
    intro g7;rw[g7,disjoint_self] at hd;have:=gq.1 ⟨b,hb⟩;rw[hd] at this;simp at this
  · simp only[f,zD1 ha];exact(k1 b ⟨a,ha⟩ em (zNN.1 hb) hmb hma (fun t ht=>hno t ht.symm)
     ⟨y,jz,k5⟩ ⟨x,hh,kf⟩).symm
  · simp only[f,zD1 hb];exact k1 a ⟨b,hb⟩ em (zNN.1 ha) hma hmb hno ⟨x,kf,hh⟩ ⟨y,k5,jz⟩
  next=>
   exfalso
   rcases jk a (zNN.1 ha) with rfl|rfl|rfl <;>rcases jk b (zNN.1 hb) with rfl|rfl|rfl
   all_goals (first
    | exact g6 rfl
    | exact hno u0 ⟨by simp[g9,j6],by simp[g9,j6]⟩
    | exact hno v0 ⟨by simp[g9,ga],by simp[g9,ga]⟩
    | exact hno w0 ⟨by simp[ga,j6],by simp[ga,j6]⟩)
open Finset SimpleGraph in
private lemma q4f {V E : Type*} [zFT V] [zDQ V] [zFT E] [zDQ E] (M : zLM V E)
 (j3 : ∀ v : V, zDG M v ≤ 3)
 (gc3 : zNY E) (ro : ∀ u v : V, u ∈ (univ.filter fun v=> 0 < zDG M v) → v ∈ (univ.filter fun v=>
 0 < zDG M v) → (q4G M univ).Reachable u v) (w5 : ¬∃ (eb : E) (u v : V), M.inc eb = s(u, v) ∧ ¬(q4G
 M (zUE eb)).Reachable u v) (h5 : zIN M.inc) (pg : ∀ v : V, (q4G M univ).degree v = zDG M v) (wo :
 ¬∃ u v w : V, (q4G M univ).Adj u v ∧ (q4G M univ).Adj v w ∧ (q4G M univ).Adj u w) : ∃ f : E → F9,
 zM2 M 9 f := by
 classical
 let mg:=q4G M;let G0:=mg univ;let kd:zFS V:=univ.filter fun v=>0<zDG M v;have g5:=q4P M
 let V':={v:V // v∈kd};let G:zSG V':={
  Adj:=fun a b=>G0.Adj a.1 b.1
  symm:=⟨fun _ _ h=>h.symm⟩
  loopless:=⟨fun _ h=>h.ne rfl⟩ }
 have um:∀ a:V',G.degree a=2∨G.degree a=3:=fun a=> by
  have g7:G.degree a=G0.degree a.1:=(by
   rw[←zCD,← zCD,←zCG _ zSV];congr 1;ext y;simp only[zMG,mem_neighborFinset,
    Subtype.exists,G];refine⟨fun ⟨_,_,ha,rfl⟩=>ha,fun ha=>⟨y,zMF.2 ⟨zMU y,?_⟩,ha,
    rfl⟩⟩;obtain⟨e,_,he⟩:=ha.2;exact zCP.2 ⟨e,zMF.2 ⟨zMU e,by simp[he]⟩⟩)
  rw[g7];have hp:=pg a.1;change G0.degree a.1=zDG M a.1 at hp;rw[hp]
  have tx:=j3 a.1;have v7:0<zDG M a.1:=(zMF.1 a.2).2;by_contra hn
  have h1:(univ.filter fun e:E=>a.1∈M.inc e).card=1:=by change zDG M a.1=1;omega
  obtain⟨eb,jf⟩:=zM1.1 h1;obtain⟨p,q,tq,ru⟩:=g5 eb;have
   ham:a.1∈s(p,q):=ru▸(zMF.1 (show eb∈_ by rw[jf];exact zS0 eb)).2
  have p3:∀ z:V,z≠a.1→¬(mg (zUE eb)).Reachable a.1 z:= by
   intro z ms hr
   cases hr.some with
   | nil=>exact ms rfl
   | @cons _ w _ hadj _=>
     obtain⟨e',j8,jd⟩:=hadj.2;have:e'=eb:=zMS.1 (jf▸zMF.2 ⟨zMU e',by simp[jd]⟩)
     exact(zME.1 j8).1 this
  obtain he|he:=zSM.1 ham<;>[exact w5 ⟨eb,p,q,ru,he▸p3 q (he▸tq.symm)⟩;
   exact w5 ⟨eb,q,p,ru.trans (Sym2.eq_swap (a:=p) (b:=q)),he▸p3 p (he▸tq)⟩]
 have vo:zCN2 G:= by
  obtain⟨e0'⟩:=gc3;obtain⟨u0,_,_,xi⟩:=g5 e0';have hu0:u0∈kd:=zMF.2 ⟨zMU _,zCP.2 ⟨e0',zMF.2
   ⟨zMU _,by simp[xi]⟩⟩⟩;refine {nonempty:=⟨⟨u0,hu0⟩⟩,preconnected:=fun a b=>?_}
  have xw:∀{p q:V} (_:G0.Walk p q),(hp:p∈kd)→(hq:q∈kd)→zRC2 G ⟨p,hp⟩ ⟨q,hq⟩:= by
   intro p q wk;induction wk with
   | nil=>exact fun _ _=>zRR _
   | @cons p s q hadj _ ih=>
     intro hp hq
     have hs:s∈kd:= by
      obtain⟨e,_,he⟩:=hadj.2;exact zMF.2 ⟨zMU _,zCP.2 ⟨e,zMF.2 ⟨zMU _,by simp[he]⟩⟩⟩
     exact(Adj.reachable (G:=G) hadj).trans (ih hs hq)
  exact xw (ro a.1 b.1 a.2 b.2).some a.2 b.2
 have tg:∀ e:zS2 V',¬G.IsBridge e:= by
  intro e r3
  induction e using Sym2.ind with
  | _ a b=>
    have rb:=isBridge_iff.1 r3
    have ra:G.Adj a b:=zNN.1 fun hn=>rb ((vo.preconnected a b).map
     ⟨fun x=>x,fun {x y} h=>zDA.2 ⟨h,fun e=>hn (G.mem_edgeSet.1 (by
      have m:s(x,y)∈G.edgeSet:=h;rwa[zMS2.1 e] at m))⟩⟩)
    obtain⟨eb,_,jf⟩:=ra.2
    refine w5 ⟨eb,a.1,b.1,jf,fun hr=>rb ?_⟩
    have xw:∀{p q:V} (_:(mg (zUE eb)).Walk p q),(hp:p∈kd)→(hq:q∈kd)→
     (zDE G {s(a,b)}).Reachable ⟨p,hp⟩ ⟨q,hq⟩:= by
     intro p q wk;induction wk with
     | nil=>exact fun _ _=>zRR _
     | @cons p s q hadj _ ih=>
       intro hp hq;obtain⟨e',j8,jd⟩:=hadj.2;have hs:s∈kd:=zMF.2 ⟨zMU _,zCP.2 ⟨e',zMF.2
        ⟨zMU _,by simp[jd]⟩⟩⟩
       have xx:(zDE G {s(a,b)}).Adj ⟨p,hp⟩ ⟨s,hs⟩:= by
        rw[zDA];refine⟨⟨hadj.1,e',zMU e',jd⟩,?_⟩;simp only[zMS2];intro vd;apply (zME.1
         j8).1;apply h5;rw[jd,jf];obtain⟨h1,h2⟩|⟨h1,h2⟩:=zSE.1 vd
        · cases a;cases b;cases h1;cases h2;rfl
        · cases a;cases b;cases h1;cases h2;exact zSW
       exact xx.reachable.trans (ih hs hq)
    exact xw hr.some a.2 b.2
 have uu:∀ a b c:V',G.Adj a b→G.Adj b c→¬G.Adj a c:=fun a b c h1 h2 h3=>wo
  ⟨a.1,b.1,c.1,h1,h2,h3⟩
 have xp:(∃ fg:zS2 V'→F9,z2T G 9 fg)→∃ f:E→F9,zM2 M 9 f:= by
  rintro⟨fg,y3⟩;have jq:∀ e:E,∀ x∈M.inc e,x∈kd:=fun e x hx=>zMF.2 ⟨zMU _,zCP.2 ⟨e,zMF.2
   ⟨zMU _,hx⟩⟩⟩;let j0:E→zS2 V':=fun e=>(M.inc e).pmap (fun x hx=>⟨x,hx⟩) (jq e)
  have kh:∀ e:E,j0 e∈G.edgeSet:=fun e=> by
   obtain⟨a,b,hg,g7⟩:=g5 e
   have:j0 e=s(⟨a,jq e a (by simp[g7])⟩,
    ⟨b,jq e b (by simp[g7])⟩):= by
    dsimp[j0];simp[g7,Sym2.pmap_pair]
   rw[this];exact⟨hg,e,zMU e,g7⟩
  have t7:zIN j0:=fun l k h=> by
   apply h5;obtain⟨a1,b1,_,h1⟩:=g5 l;obtain⟨a2,b2,_,h2⟩:=g5 k
   have s1:j0 l=s(⟨a1,jq l a1 (by simp[h1])⟩,
    ⟨b1,jq l b1 (by simp[h1])⟩):= by simp[j0,h1,Sym2.pmap_pair]
   have s2:j0 k=s(⟨a2,jq k a2 (by simp[h2])⟩,
    ⟨b2,jq k b2 (by simp[h2])⟩):= by simp[j0,h2,Sym2.pmap_pair]
   rw[s1,s2] at h;rw[h1,h2];obtain⟨e1',e2'⟩|⟨e1',e2'⟩:=zSE.1 h
   · rw[show a1=a2 from zCA Subtype.val e1',show b1=b2 from zCA Subtype.val e2']
   · rw[show a1=b2 from zCA Subtype.val e1',show b1=a2 from zCA Subtype.val e2',zSW]
  have jp:∀(e:E) (x:V) (hx:x∈M.inc e),(⟨x,jq e x hx⟩:V')∈j0 e:=fun e x hx=> by
   obtain⟨a,b,_,g7⟩:=g5 e
   have s1:j0 e=s(⟨a,jq e a (by simp[g7])⟩,
    ⟨b,jq e b (by simp[g7])⟩):= by simp[j0,g7,Sym2.pmap_pair]
   rw[s1];have hh:x∈s(a,b):=g7▸hx
   rcases zSM.1 hh with rfl|rfl<;>simp
  exact⟨fun e=>fg (j0 e),fun e=>y3.1 (kh e),fun l k g6 ⟨x,h1,h2⟩=>y3.2.1 (kh l) (kh k)
   (t7.ne g6) ⟨⟨x,jq l x h1⟩,jp l x h1,jp k x h2⟩,fun l k g6 ⟨e,⟨x,h1,h2⟩,⟨y,h3,h4⟩⟩=>
    y3.2.2 (kh l) (kh k) (t7.ne g6) ⟨j0 e,kh e,⟨⟨x,jq l x h1⟩,jp l x h1,jp e x h2⟩,⟨⟨y,jq e
     y h3⟩,jp e y h3,jp k y h4⟩⟩⟩
 apply xp;let S2:zFS V':=univ.filter fun a=>G.degree a=2
 by_cases hS2:S2=∅
 · refine q0 G (fun a=>(um a).resolve_left fun h2=>zNE a (hS2▸zMF.2 ⟨zMU a,h2⟩)) uu (fun e
    _ h=>(tg e h).elim)
 next=>
  let j1:zSG (Bool × V'):={
  Adj:=fun p q=>(p.1=q.1∧G.Adj p.2 q.2)∨(p.1≠q.1∧p.2=q.2∧p.2∈S2)
  symm:=⟨fun _ _ h=>h.elim (fun h=>zIL ⟨h.1.symm,h.2.symm⟩) (fun h=>zIR
   ⟨h.1.symm,h.2.1.symm,h.2.1▸h.2.2⟩)⟩
  loopless:=⟨fun _ h=>h.elim (fun h1=>h1.2.ne rfl) (fun h2=>h2.1 rfl)⟩ }
  have ti:∀ p:Bool × V',j1.degree p=3:=fun ⟨b,a⟩=> by
   by_cases hk:a∈S2
   · have g7:zNB j1 (b,a) =insert (!b,a) ((zNB G a).image fun c=>(b,c)):= by
      ext ⟨b',c⟩;simp only[mem_neighborFinset,j1,zMI,zMG,zPX]
      cases b<;>cases b'<;>simp[hk,eq_comm]
     rw[←zCD,g7,zCI (by simp),
      zCG _ (fun _ _ h=>(Prod.mk.inj h).2),zCD,(zMF.1 hk).2]
   · have g7:zNB j1 (b,a) =(zNB G a).image fun c=>(b,c):= by
      ext ⟨b',c⟩;simp only[mem_neighborFinset,j1,zMG,zPX]
      cases b<;>cases b'<;>simp[hk,eq_comm]
     rw[←zCD,g7,zCG _ (fun _ _ h=>(Prod.mk.inj h).2),zCD,(um a).resolve_left fun h=>hk
      (zMF.2 ⟨zMU a,h⟩)]
  have tw:∀ p q r:Bool × V',j1.Adj p q→j1.Adj q r→¬j1.Adj p r:=fun p q r h1 h2 h3=> by
   rcases h1 with⟨b1,a1⟩|⟨b1,e1,_⟩ <;>rcases h2 with⟨b2,a2⟩|⟨b2,e2,_⟩ <;>
    obtain⟨b3,a3⟩|⟨b3,e3,_⟩:=h3
   · exact uu p.2 q.2 r.2 a1 a2 a3
   · exact b3 (b1.trans b2)
   · exact b2 (b1.symm.trans b3)
   · exact a1.ne (e3.trans e2.symm)
   · exact b1 (b3.trans b2.symm)
   · exact a2.ne (e1.symm.trans e3)
   · exact a3.ne (e1.trans e2)
   · cases hp:p.1<;>cases hq:q.1<;>cases hr:r.1<;>(first
      | exact b1 (hp.trans hq.symm) | exact b2 (hq.trans hr.symm) | exact b3 (hp.trans hr.symm))
  have ju:∀(e:zS2 (Bool × V')) (b:Bool) (x y:V'),(∀ u w:V',e=s((b,u),(b,w))→(zDE G
   {s(u,w)}).Reachable x y)→(zDE j1 {e}).Reachable (b,x) (b,y):= by
   intro e b x y hyp
   by_cases ml:∃ u w:V',e=s((b,u),(b,w))
   · obtain⟨u,w,rfl⟩:=ml
     refine(hyp u w rfl).map ⟨fun z=>(b,z),fun hadj=>?_⟩
     rw[zDA] at hadj ⊢;refine⟨zIL ⟨rfl,hadj.1⟩,fun h=>hadj.2 (zMS2.2 (zSE.2 ?_))⟩
     rcases zSE.1 (zMS2.1 h) with⟨e1,e2⟩|⟨e1,e2⟩<;>
      [exact zIL ⟨(Prod.mk.inj e1).2,(Prod.mk.inj e2).2⟩;
       exact zIR ⟨(Prod.mk.inj e1).2,(Prod.mk.inj e2).2⟩]
   · refine(vo.preconnected x y).map ⟨fun z=>(b,z),fun hadj=>?_⟩
     rw[zDA];exact⟨zIL ⟨rfl,hadj⟩,fun h=>ml ⟨_,_,(zMS2.1 h).symm⟩⟩
  have ts:∀ l k:zS2 (Bool × V'),j1.IsBridge l→j1.IsBridge k→ l=k:= by
   have kw:∀ e:zS2 (Bool × V'),j1.IsBridge e→∃ a∈S2,e=s((false,a),(true,a))∧S2={a}:= by
    intro e r3
    induction e using Sym2.ind with
    | _ p q=>
      have rb:=isBridge_iff.1 r3
      have jp:∀ x y:Bool × V',j1.Reachable x y:=fun ⟨b1,x⟩ ⟨b2,y⟩=> by
       obtain⟨a0,ha0⟩:=nonempty_iff_ne_empty.2 hS2
       have cp:∀ b u w,j1.Reachable (b,u) (b,w):=fun b u w=>
        (vo.preconnected u w).map ⟨fun z=>(b,z),fun h=>zIL ⟨rfl,h⟩⟩
       exact if hb:b1=b2 then hb▸cp b1 x y
        else (cp b1 x a0).trans ((Adj.reachable (zIR ⟨hb,rfl,ha0⟩)).trans (cp b2 a0 y))
      have ra:j1.Adj p q:=zNN.1 fun hn=>rb ((jp p q).map
       ⟨fun x=>x,fun {x y} h=>zDA.2 ⟨h,fun e=>hn (j1.mem_edgeSet.1 (by
        have m:s(x,y)∈j1.edgeSet:=h;rwa[zMS2.1 e] at m))⟩⟩)
      obtain⟨hb,hadj⟩|⟨hb,g7,hk⟩:=ra
      next=>
       exfalso;apply rb
       rcases p with⟨b,u⟩;rcases q with⟨b',w⟩;dsimp at hb hadj;subst hb;refine ju s((b,u),
        (b,w)) b u w fun u' w' hs=>?_
       have h1:s(u',w')=s(u,w):= by
        obtain⟨h1,h2⟩|⟨h1,h2⟩:=zSE.1 hs
        · rw[(Prod.mk.inj h1).2,(Prod.mk.inj h2).2]
        · rw[(Prod.mk.inj h1).2,(Prod.mk.inj h2).2,zSW]
       rw[h1];exact zNN.1 fun tl=>tg s(u,w) (isBridge_iff.2 tl)
      next=>
       rcases p with⟨b1,a⟩;rcases q with⟨b2,a'⟩;dsimp at hb g7 hk;subst g7
       have vd:s((b1,a),(b2,a))=s((false,a),(true,a)):= by
        cases b1<;>cases b2<;>first | exact(hb rfl).elim | rfl | exact zSW
       refine⟨a,hk,vd,eq_singleton_iff_unique_mem.2 ⟨hk,fun c hc=>?_⟩⟩;by_contra hca;apply rb
       have hr1:(zDE j1 {s((b1,a),(b2,a))}).Reachable
        (b1,a) (b1,c):=ju _ b1 a c fun _ _ hs=> by
        rcases zSE.1 hs with⟨h1,h2⟩|⟨h1,h2⟩ <;>
         exact(hb ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)).elim
       have hr2:(zDE j1 {s((b1,a),(b2,a))}).Adj (b1,c) (b2,c):=(by
        rw[zDA];refine⟨zIR ⟨hb,rfl,hc⟩,fun e=>?_⟩
        exact(zSE.1 (zMS2.1 e)).elim (fun p=>hca (Prod.mk.inj p.1).2)
         (fun p=>hb (Prod.mk.inj p.1).1))
       have hr3:(zDE j1 {s((b1,a),(b2,a))}).Reachable
        (b2,c) (b2,a):=ju _ b2 c a fun _ _ hs=> by
        rcases zSE.1 hs with⟨h1,h2⟩|⟨h1,h2⟩ <;>
         exact(hb ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)).elim
       exact hr1.trans (hr2.reachable.trans hr3)
   intro l k h1 h2;obtain⟨a1',_,rfl,hs1⟩:=kw l h1;obtain⟨a2',hk,rfl,_⟩:=kw k h2
   rw[(show a2'=a1' from zMS.1 (hs1▸hk)).symm]
  rcases q0 j1 ti tw ts with
   ⟨fh,yc⟩;let rs:V'→Bool × V':=fun a=>(false,a);have p6:zIN rs:=fun _ _ h=>(Prod.mk.inj
   h).2
  have j9:∀ e:zS2 V',e∈G.edgeSet→e.map rs∈j1.edgeSet:= by
   intro e he;induction e using Sym2.ind with
   | _ a b=>exact zIL ⟨rfl,he⟩
  exact⟨fun e=>fh (e.map rs),fun e he=>yc.1 (j9 e he),fun l k he1' mf g6 ⟨a,h1,h2⟩=>yc.2.1
   (j9 l he1') (j9 k mf) (fun h=>g6 (Sym2.map.injective p6 h)) ⟨rs a,zMP.2 ⟨_,h1,rfl⟩,zMP.2
    ⟨_,h2,rfl⟩⟩,
   fun l k he1' mf g6 ⟨e,he,⟨a,h1,h2⟩,⟨b,h3,h4⟩⟩=>yc.2.2 (j9 l he1') (j9 k mf) (fun h=>g6
    (Sym2.map.injective p6 h))
    ⟨e.map rs,j9 e he,⟨rs a,zMP.2 ⟨_,h1,rfl⟩,zMP.2 ⟨_,h2,rfl⟩⟩,⟨rs b,zMP.2 ⟨_,h3,rfl⟩,zMP.2
     ⟨_,h4,rfl⟩⟩⟩⟩
open Finset SimpleGraph in
private lemma q4.{u1, u2} : ∀ n : ℕ, ∀ {V : Type u1} {E : Type u2} [zFT V] [zDQ V] [zFT E] [zDQ E]
 (M : zLM V E), Fintype.card E = n → (∀ v : V, zDG M v ≤ 3) → ∃ f : E → F9, zM2 M 9 f := by
 classical
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
   intro V E _ _ _ _ M mh j3
   classical
   let mg:=q4G M;have g5:=q4P M
   by_cases pz:IsEmpty E
   · exact⟨fun e=>(pz.false e).elim,fun e=>(pz.false e).elim,fun e=>(pz.false e).elim,fun
      e=>(pz.false e).elim⟩
   next=>
    have gc3:zNY E:=not_isEmpty_iff.1 pz;let kd:zFS V:=univ.filter fun v=>0<zDG M v;let G0:=mg univ
    by_cases pk:∃ A:zFS V,(univ.filter fun e:E=>∀ v∈M.inc e,v∈A).Nonempty∧(univ.filter fun e:E=>∀
     v∈M.inc e,v∉A).Nonempty∧∀ e:E,(∀ v∈M.inc e,v∈A)∨(∀ v∈M.inc e,v∉A)
    next=>
     obtain⟨A,xl,xy,pb⟩:=pk;let E1:=univ.filter fun e:E=>∀ v∈M.inc e,v∈A;let E2:=univ.filter fun
      e:E=>∀ v∈M.inc e,v∉A
     have t3:Disjoint E1 E2:=zDL.2 fun e h1 h2=> by
      obtain⟨u,_,_,hu⟩:=g5 e;exact(zMF.1 h2).2 u (by simp[hu]) ((zMF.1 h1).2 u (by simp[hu]))
     have yo:Fintype.card {e:E // e∈E1}<n:= by
      rw[zCC3,← mh];refine zCT ⟨zSU _,fun h=>?_⟩;rcases xy with⟨e,he⟩;exact zDL.1 t3 (h (zMU e)) he
     have gb6:Fintype.card {e:E // e∈E2}<n:= by
      rw[zCC3,← mh];refine zCT ⟨zSU _,fun h=>?_⟩;rcases xl with⟨e,he⟩;exact zDL.1 t3 he (h (zMU e))
     let M1:zLM V {e:E // e∈E1}:=⟨fun e=>M.inc e.1,fun e=>M.loopless e.1⟩;let M2:zLM V {e:E //
      e∈E2}:=⟨fun e=>M.inc e.1,fun e=>M.loopless e.1⟩
     have p4:∀ S:zFS E,∀ v:V,zDG (⟨fun e:{e // e∈S}=>M.inc e.1,fun e=>M.loopless e.1⟩) v≤3:=
      fun S v=> by
       have tx:(univ.filter fun e:{e // e∈S}=>v∈M.inc e.1).card≤zDG M v:= by
        rw[←zCG _ zSV];exact zCC fun e he=>
         (by obtain⟨x,hx,rfl⟩:=zMG.1 he;exact zMF.2 ⟨zMU _,(zMF.1 hx).2⟩)
       exact tx.trans (j3 v)
     obtain⟨f1,pw⟩:=ih _ yo M1 rfl (p4 E1);obtain⟨f2,r8⟩:=ih _ gb6 M2 rfl (p4 E2)
     refine⟨fun e=>if h:e∈E1 then f1 ⟨e,h⟩ else f2 ⟨e,zMF.2 ⟨zMU e,(pb e).resolve_left fun ha=>h
      (zMF.2 ⟨zMU e,ha⟩)⟩⟩,
      fun e=> by by_cases h:e∈E1<;>[simp[h,pw.1];simp[h,r8.1]],
      fun l k g6 ⟨v,vk,vw⟩=>?_,fun l k g6 ⟨e,⟨u,yd,tn⟩,⟨w,y5,jx⟩⟩=>?_⟩
     next=>
      have gu:∀ x:E,x∉E1→x∈E2:=fun x hx=>zMF.2 ⟨zMU x,(pb x).resolve_left fun h=>hx (zMF.2 ⟨zMU
       x,h⟩)⟩;dsimp only;split_ifs with h1 h2 h2
      · exact pw.2.1 ((fun h=>g6 (zCA Subtype.val h))) ⟨v,vk,vw⟩
      · exact((zMF.1 (gu k h2)).2 v vw ((zMF.1 h1).2 v vk)).elim
      · exact((zMF.1 (gu l h1)).2 v vk ((zMF.1 h2).2 v vw)).elim
      · exact r8.2.1 ((fun h=>g6 (zCA Subtype.val h))) ⟨v,vk,vw⟩
     next=>
      have gu:∀ x:E,x∉E1→x∈E2:=fun x hx=>zMF.2 ⟨zMU x,(pb x).resolve_left fun h=>hx (zMF.2 ⟨zMU
       x,h⟩)⟩;have ww:∀ x y:E,∀ z:V,z∈M.inc x→z∈M.inc y→(x∈E1↔y∈E1):=
       fun x y z wa zw=>⟨fun hx=>zNN.1 fun hy=>(zMF.1 (gu y hy)).2 z zw ((zMF.1 hx).2 z wa),
        fun hy=>zNN.1 fun hx=>(zMF.1 (gu x hx)).2 z wa ((zMF.1 hy).2 z zw)⟩;have ue:=ww l e u yd
       tn;have pe:=ww e k w y5 jx
      by_cases h1:l∈E1
      · have j8:e∈E1:=ue.1 h1;have h2:k∈E1:=pe.1 j8;simp only[zD1 h1,zD1 h2];exact pw.2.2 ((fun h=>
         g6 (zCA Subtype.val h))) ⟨⟨e,j8⟩,⟨u,yd,tn⟩,⟨w,y5,jx⟩⟩
      · have j8:e∉E1:=fun h=>h1 (ue.2 h);have h2:k∉E1:=fun h=>j8 (pe.2 h);simp only[zD0 h1,zD0 h2]
        exact r8.2.2 ((fun h=>g6 (zCA Subtype.val h))) ⟨⟨e,gu e j8⟩,⟨u,yd,tn⟩,⟨w,y5,jx⟩⟩
    next=>
     have ro:∀ u v:V,u∈kd→v∈kd→zRC2 G0 u v:=fun u v hu hv=> by
      by_contra tl;let A:zFS V:=univ.filter fun x=>zRC2 G0 u x
      have qm:∀ e:E,(∀ x∈M.inc e,x∈A)∨(∀ x∈M.inc e,x∉A):=fun e=> by
       obtain⟨a,b,hg,he⟩:=g5 e;have hadj:G0.Adj a b:=⟨hg,e,zMU e,he⟩
       by_cases ha:a∈A
       · left;intro x hx;rw[he] at hx
         obtain rfl|rfl:=zSM.1 hx<;>[exact ha;
          exact zMF.2 ⟨zMU _,(zMF.1 ha).2.trans hadj.reachable⟩]
       · right;intro x hx ut;rw[he] at hx
         obtain rfl|rfl:=zSM.1 hx<;>[exact ha ut;
          exact ha (zMF.2 ⟨zMU _,(zMF.1 ut).2.trans hadj.symm.reachable⟩)]
      obtain⟨eu,heu⟩:=zCP.1 (zMF.1 hu).2;obtain⟨ev,hev⟩:=zCP.1 (zMF.1 hv).2;exact pk ⟨A,⟨eu,zMF.2
       ⟨zMU _,(qm eu).resolve_right fun h=>h u (zMF.1 heu).2 (zMF.2 ⟨zMU _,zRR u⟩)⟩⟩,⟨ev,zMF.2 ⟨zMU
       _,(qm ev).resolve_left fun h=>tl (zMF.1 (h v (zMF.1 hev).2)).2⟩⟩,qm⟩
     by_cases w5:∃(eb:E) (u v:V),M.inc eb=s(u,v)∧¬(mg (zUE eb)).Reachable u v
     next=>
      exact q4b ih M mh j3 w5
     next=>
      by_cases gi2:Fintype.card E≤3
      next=>
       let rj:=Fintype.equivFin E;let uw:Fin 3→F9:=fun i=>if i.1=0 then {0,1} else if i.1=1 then {2,
        3} else {4,5};let f:E→F9:=fun e=>uw ⟨(rj e).1,by have:=(rj e).2;omega⟩
       have t1:∀ a:Fin 3,(uw a).card=2:=fun a=> by fin_cases a<;>simp[uw]
       have t2:∀ a b:Fin 3,a≠b→Disjoint (uw a) (uw b):=fun a b hg=> by
        fin_cases a<;>fin_cases b<;>(
         first
         | exact(hg rfl).elim
         | exact qA (by simp) (by simp) (by simp) (by simp))
       have t6:∀{l k:E},l≠k→(⟨(rj l).1,by have:=(rj l).2;omega⟩:Fin 3)≠
        ⟨(rj k).1,by have:=(rj k).2;omega⟩:=fun h h'=>h (rj.injective (zFE (Fin.mk.inj_iff.1 h')))
       exact⟨f,fun e=>t1 _,fun l k g6 _=>t2 _ _ (t6 g6),
        fun l k g6 _ g7=> by
         have hd:=t2 _ _ (t6 g6);change Disjoint (f l) (f k) at hd;rw[g7,disjoint_self] at hd
         have hc:(f k).card=2:=t1 _;rw[show f k=∅ from hd,zCE2] at hc;omega⟩
      next=>
       by_cases x2:∃ l k:E,l≠k∧M.inc l=M.inc k
       next=>
        exact q4p ih M mh j3 pk gi2 x2
       · have h5:zIN M.inc:=fun a b h=>zNN.1 fun g6=>x2 ⟨a,b,g6,h⟩
         have pg:∀ v:V,G0.degree v=zDG M v:=fun v=> by
          rw[←zCD,zDG]
          refine card_bij (fun w hw=>zCH ((zNF _ _ _).1 hw).2) (fun w hw=>zMF.2 ⟨zMU _,by
           rw[(zCS ((zNF _ _ _).1 hw).2).2];simp⟩)
           (fun w1 wr w2 gb8 g7=> by
            have h1:=(zCS ((zNF _ _ _).1 wr).2).2;have h2:=(zCS ((zNF _ _ _).1 gb8).2).2;have hs:=
             h1.symm.trans (g7▸h2);obtain⟨_,g⟩|⟨_,g⟩:=zSE.1 hs
            · exact g
            · exact(((zNF G0 _ _).1 wr).ne g.symm).elim)
           (fun e he=> by
            obtain⟨a,b,hg,g7⟩:=g5 e;have hvm:v∈s(a,b):=g7▸(zMF.1 he).2;obtain rfl|rfl:=zSM.1 hvm
            · have hbn:b∈zNB G0 v:=(zNF _ _ _).2 ⟨hg,e,zMU e,g7⟩;exact⟨b,hbn,h5 ((zCS ((zNF _ _
               _).1 hbn).2).2.trans g7.symm)⟩
            · have han:a∈zNB G0 v:=(zNF _ _ _).2 ⟨hg.symm,e,zMU e,by rwa[zSW]⟩
              exact⟨a,han,h5 ((zCS ((zNF _ _ _).1 han).2).2.trans (g7.trans zSW).symm)⟩)
         by_cases wo:∃ u v w:V,G0.Adj u v∧G0.Adj v w∧G0.Adj u w
         · obtain⟨u0,v0,w0,wv,x7,x4⟩:=wo
           by_cases y0:∃ u v w z:V,w≠z∧G0.Adj u v∧G0.Adj u w∧G0.Adj v w∧G0.Adj u z∧G0.Adj v z
           · obtain⟨u,v,w,z,jc,rv,ya,xk,y9,yb⟩:=y0
             by_cases zy:G0.Adj w z
             · exact q4k M j3 pk h5 pg jc rv ya xk y9 yb zy
             · exact q4m ih M mh j3 h5 pg jc rv ya xk y9 yb zy
           · exact q4t ih M mh j3 h5 wv x7 x4
         · exact q4f M j3 gc3 ro w5 h5 pg wo

/-- Subcubic Multigraph Two-Tone Edge-Coloring Theorem: every finite loopless multigraph `M` of
maximum degree at most `3` satisfies `multigraphTwoToneIndex M <= 9`. -/
theorem multigraph_subcubic_twoToneIndex_le_nine {V E : Type*}
    [DecidableEq V] [Fintype E]
    (M : LooplessMultigraph V E) (hdeg : ∀ v : V, multigraphDegree M v ≤ 3) :
    multigraphTwoToneIndex M ≤ 9 := by
 classical
 let A:zFS V:=zFU.biUnion fun e:E=>{(M.inc e).out.1,(M.inc e).out.2};have c:∀ e:E,s((M.inc e).out.1,
  (M.inc e).out.2)=M.inc e:=fun e=>Quot.out_eq _
 have d:∀(e:E) {v:V},v∈M.inc e→v∈A:=fun e {v} hv=> by
  refine zMB.2 ⟨e,zMU e,?_⟩;rw[←c e] at hv;obtain rfl|rfl:=zSM.1 hv<;>[exact zI0 _ _;
   exact zI1 (zS0 _)]
 let h:zLM (A:Set V) E:={
  inc:=fun e=>s(⟨_,d e (c e▸zSL (M.inc e).out.1 _)⟩,⟨_,d e (c e▸zSR _ (M.inc e).out.2)⟩),
  loopless:=fun e q=>M.loopless e (by
   rw[←(Quot.out_eq (M.inc e):s((M.inc e).out.1,(M.inc e).out.2)=M.inc e),zKD]
   exact zCA Subtype.val (zKD.1 q))}
 have b:∀(e:E) (x:(A:Set V)),x∈h.inc e↔x.1∈M.inc e:=fun e x=> by
  have j:x∈h.inc e↔x.1=(M.inc e).out.1∨x.1=(M.inc e).out.2:=(by simp only[h,zSM,Subtype.ext_iff])
  have l:x.1∈M.inc e↔x.1=(M.inc e).out.1∨x.1=(M.inc e).out.2:= by
   exact @Eq.rec (zS2 V) s((M.inc e).out.1,(M.inc e).out.2) (fun s _=>x.1∈s↔x.1=(M.inc e).out.1∨x.1=
    (M.inc e).out.2) zSM (M.inc e) (c e)
  exact j.trans l.symm
 have g:∀ x:(A:Set V),zDG h x≤3:=fun x=> by
  have m:zDG h x=zDG M x.1:=(by simp only[multigraphDegree,b]);exact m▸hdeg x.1
 obtain⟨f,k⟩:=q4 (Fintype.card E) h rfl g;exact Nat.sInf_le ⟨f,k.1,fun _ _ hne ⟨v,j,l⟩=>k.2.1 hne
  ⟨⟨v,d _ j⟩,(b _ _).2 j,(b _ _).2 l⟩,fun _ _ hne ⟨e,⟨u,p,r⟩,⟨w,n,t⟩⟩=>k.2.2 hne ⟨e,⟨⟨u,d _ p⟩,(b _
  _).2 p,(b _ _).2 r⟩,⟨⟨w,d _ n⟩,(b _ _).2 n,(b _ _).2 t⟩⟩⟩

private lemma qf {V : Type*} (G : zSG V) (t : zSB G) : ∃ f : zS2 V → F9, z2T G 9 f := by
 classical
 refine qb G 9 fun S=>?_;let d:=zID3 G (S:Set V)
 have r:∀ x:(S:Set V),zDG (toLooplessMultigraph d) x≤3:=fun x=> by
  refine zLT ?_ (qp t S x);dsimp only[zDG,multigraphDegree];rw[← d.card_neighborFinset_eq_degree x]
  refine Finset.card_le_card_of_injOn (fun e:d.edgeSet=>if q:x∈e.1 then zMO2 q else x) (fun e c=> by
   have q:x∈e.1:=(zMF.1 c).2;simp only[zD1 q];have b:s(x,zMO2 q)=e.1:=zOS q
   exact zMC.2 ((zNF d _ _).2 (d.mem_edgeSet.1 (b.symm▸e.2))))
   (fun m k n j b=> by
    have l:x∈m.1:=(zMF.1 k).2;have p:x∈n.1:=(zMF.1 j).2;simp only[zD1 l,zD1 p] at b
    exact zSX (by rw[←zOS l,← zOS p,b]))
 obtain⟨f,u⟩:=q4 (Fintype.card d.edgeSet) (toLooplessMultigraph d) rfl r;refine⟨fun e=>if
  c:e∈d.edgeSet then f ⟨e,c⟩ else ∅,fun e c=>?_,fun m n k j g w=>?_,fun m n k j g ⟨e,c,y,v⟩=>?_⟩
 · dsimp only;rw[zD1 c];exact u.1 ⟨e,c⟩
 · dsimp only;rw[zD1 k,zD1 j];exact @u.2.1 ⟨m,k⟩ ⟨n,j⟩ (fun h=>g (zCA Subtype.val h)) w
 · dsimp only;rw[zD1 k,zD1 j];exact @u.2.2 ⟨m,k⟩ ⟨n,j⟩ (fun h=>g (zCA Subtype.val h)) ⟨⟨e,c⟩,y,v⟩

/-- Every subcubic simple graph `G` (finite or infinite) satisfies `twoToneChromaticIndex G <= 9`.
-/
theorem subcubic_twoToneChromaticIndex_le_nine {V : Type*} (G : SimpleGraph V)
    (hsub : IsSubcubic G) :
    twoToneChromaticIndex G ≤ 9 :=
  Nat.sInf_le (qf G hsub)

/-- Resolution of Al Bazzal (2026), Conjecture 2.1: every cubic (`3`-regular) simple graph `G`
satisfies `twoToneChromaticIndex G <= 9` (and `6 <= twoToneChromaticIndex G` whenever `V` is
nonempty). -/
theorem conjecture_2_1_cubic_twoToneChromaticIndex_le_nine {V : Type*}
    (G : SimpleGraph V) (hcub : IsCubic G) :
    twoToneChromaticIndex G ≤ 9 ∧ (Nonempty V → 6 ≤ twoToneChromaticIndex G) := by
 classical
 have c:zSB G:=fun v=>⟨Set.finite_of_ncard_ne_zero (by rw[hcub v];omega),(hcub v).le⟩
 refine⟨Nat.sInf_le (qf G c),fun ⟨d⟩=>?_⟩;obtain⟨f,t⟩:=Nat.sInf_mem (s:={k:ℕ|∃ f,z2T G k f}) ⟨9,qf
  G c⟩;let N:zFS V:=(c d).1.toFinset;have n:N.card=3:=
  (by have h:=hcub d;rwa[←Set.Finite.coe_toFinset (c d).1,zSC] at h)
 have j:N.biUnion (fun w=>f s(d,w))⊆zFU:=zSU _;have b:∀{w:V},w∈N→G.Adj d w:=fun q=>
  (Set.Finite.mem_toFinset (c d).1).1 q;have g:(N.biUnion (fun w=>f s(d, w))).card = ∑ w ∈ N, (f
  s(d, w)).card :=zCB fun y x z u r=>t.2.1 (G.mem_edgeSet.2 (b x)) (G.mem_edgeSet.2 (b u)) (fun
  h=>(zSE.1 h).elim (fun p=>r p.2) (fun p=>(b u).ne p.1)) ⟨d,zSL _ _,zSL _ _⟩
 have m : ∑ w ∈ N, (f s(d, w)).card=6 := by
  rw[Finset.sum_const_nat fun w q=>t.1 (G.mem_edgeSet.2 (b q)),n]
 have l:=zCC j;rw[g,m,zCU,zFF] at l;exact l

open Finset SimpleGraph in
private lemma q8 {V E : Type*} [zFT E] [zDQ V] (M : zLM V E) (g0 : ∀ v : V, zDG M v ≤ 3) : ∃ c : E →
 Fin 4, ∀ ⦃e1 e2 : E⦄, e1 ≠ e2 → (∃ v : V, v ∈ M.inc e1 ∧ v ∈ M.inc e2) → c e1 ≠ c e2 := by
 classical
 let L:zSG E:={
  Adj:=fun e1 e2=>e1≠e2∧∃ v:V,v∈M.inc e1∧v∈M.inc e2
  symm:=⟨fun _ _ ⟨n,v,h1,h2⟩=>⟨n.symm,v,h2,h1⟩⟩
  loopless:=⟨fun _ ⟨h,_⟩=>h rfl⟩ };let d:V→zFS E:=fun v=>univ.filter fun e:E=>v∈M.inc e
 have gl:∀ e:E,L.degree e≤4:=fun e=> by
  obtain⟨⟨u,v⟩,l⟩:=zMK (M.inc e)
  have r:zNB L e⊆(d u).erase e∪(d v).erase e:=fun f hf=> by
   obtain⟨n,x,g8,g9⟩:=(zNF L e f).1 hf;rw[←l] at g8;obtain rfl|rfl:=zSM.1 g8<;>[
    exact zUL2 _ (zME.2 ⟨n.symm,zMF.2 ⟨zMU f,g9⟩⟩);exact zUR2 _ (zME.2 ⟨n.symm,zMF.2 ⟨zMU f,g9⟩⟩)]
  have j7:((d u).erase e).card≤2:= by
   rw[zCE (zMF.2 ⟨zMU e,by rw[←l];exact zSL u v⟩)]
   have:=g0 u;dsimp only[zDG,multigraphDegree] at this;omega
  have j5:((d v).erase e).card≤2:= by
   rw[zCE (zMF.2 ⟨zMU e,by rw[←l];exact zSR u v⟩)]
   have:=g0 v;dsimp only[zDG,multigraphDegree] at this;omega
  rw[←zCD];exact(zCC r).trans ((zKL _ _).trans (by omega))
 have gf:¬∃ g:Fin 5→E,∀ i j:Fin 5,i≠j→L.Adj (g i) (g j):= by
  rintro⟨g,hg⟩;have k:zIN g:=fun i j h=>zNN.1 fun n=>(hg i j n).1 h;let S:zFS E:=univ.image g;have
   hk:S.card=5:=(by rw[zCG _ k,zCU,zFF])
  have g2:∀{e:E} {u v:V},M.inc e=s(u,v)→
   ∀ f:E,e≠f→L.Adj e f→f∈d u∨f∈d v:=fun {e u v} he f _ hadj=> by
   obtain⟨x,g8,g9⟩:=hadj.2;rw[he] at g8;obtain rfl|rfl:=zSM.1 g8<;>[exact zIL (zMF.2 ⟨zMU f,g9⟩);
    exact zIR (zMF.2 ⟨zMU f,g9⟩)]
  by_cases gd:∃ i j:Fin 5,i≠j∧M.inc (g i)=M.inc (g j)
  next=>
   obtain⟨i,j,g7,gq⟩:=gd;obtain⟨⟨u,v⟩,l⟩:=zMK (M.inc (g i))
   have r:S⊆d u∪d v:=fun f hf=>(by
    obtain⟨t,_,rfl⟩:=zMG.1 hf;by_cases gk:t=i<;>[(subst gk;exact zUL2 _ (zMF.2 ⟨zMU _,l▸zSL u v⟩));
     exact(zMU2.2 (g2 l.symm (g t) (k.ne (zNY2 gk)) (hg i t (zNY2 gk))))])
   have gn:({g i,g j}:zFS E)⊆d u∩d v:=fun f hf=> by
    simp only[zMI,zMS] at hf;obtain rfl|rfl:=hf
    · exact zMN.2 ⟨zMF.2 ⟨zMU _,l▸zSL u v⟩,zMF.2 ⟨zMU _,l▸zSR u v⟩⟩
    · exact zMN.2 ⟨zMF.2 ⟨zMU _,gq▸l▸zSL u v⟩,zMF.2 ⟨zMU _,gq▸l▸zSR u v⟩⟩
   have h1:=card_union_add_card_inter (d u) (d v);have h2:5≤(d u∪d v).card:=hk▸zCC r;have h3:2≤(d
    u∩d v).card:=(zCR (k.ne g7))▸zCC gn;have h4:(d u).card≤3:=g0 u;have h5:(d v).card≤3:=g0 v;omega
  next=>
   have gb:∀ i j:Fin 5,i≠j→M.inc (g i)≠M.inc (g j):=fun i j g7 h=>gd ⟨i,j,g7,h⟩;obtain⟨u,gg,gh⟩:=
    (hg 0 1 (by simp)).2;let v:=zMO2 gg;let w:=zMO2 gh;have h0:M.inc (g 0)=s(u,v):=(zOS
    gg).symm;have h1:M.inc (g 1)=s(u,w):=(zOS gh).symm;have gr:v≠w:=fun h=>gb 0 1 (by simp)
    (by rw[h0,h1,h]);have l:u≠v:=fun h=>M.loopless (g 0) (by rw[h0,h];exact zKD.2 rfl)
   have jb:u≠w:=fun h=>M.loopless (g 1) (by rw[h1,h];exact zKD.2 rfl)
   let T:zFS (Fin 5):=({2,3,4}:zFS (Fin 5)).filter fun t=>u∉M.inc (g t)
   have jd:2≤T.card:= by
    by_contra j8;let H3:=({2,3,4}:zFS (Fin 5)).filter fun t=>u∈M.inc (g t)
    have hv:2≤H3.card:= by
     have:=card_filter_add_card_filter_not (s:=({2,3,4}:zFS (Fin 5))) (fun t=>u∈M.inc (g t));have
      j9:({2,3,4}:zFS (Fin 5)).card=3:=(by simp);change H3.card+T.card=_ at this;omega
    rcases one_lt_card.1 (show 1<H3.card by omega) with⟨a,ha,b,hb,ga⟩
    have hd:({g 0,g 1,g a,g b}:zFS E)⊆d u:=fun f hf=> by
     simp only[zMI,zMS] at hf;obtain rfl|rfl|rfl|rfl:=hf<;>[exact zMF.2 ⟨zMU _,gg⟩;
      exact zMF.2 ⟨zMU _,gh⟩;exact zMF.2 ⟨zMU _,(zMF.1 ha).2⟩;exact zMF.2 ⟨zMU _,(zMF.1 hb).2⟩]
    have j0:a∈({2,3,4}:zFS (Fin 5)):=(zMF.1 ha).1;have j4:b∈({2,3,4}:zFS (Fin 5)):=(zMF.1 hb).1
    have ho:({g 0,g 1,g a,g b}:zFS E).card=4:= by
     simp only[zMI,zMS,zFX] at j0 j4
     rw[zCI (by simp only[zMI,zMS,k.eq_iff,zFX];omega),
      zCI (by simp only[zMI,zMS,k.eq_iff,zFX];omega),zCR (k.ne ga)]
    have:=(ho▸zCC hd).trans (g0 u);omega
   obtain⟨a,ha,b,hb,ga⟩:=one_lt_card.1 (by omega:1<T.card)
   have g4:∀ t∈T,M.inc (g t)=s(v,w):=fun t ht=> by
    have gy:u∉M.inc (g t):=(zMF.1 ht).2;have hu:t∈({2,3,4}:zFS (Fin 5)):=(zMF.1 ht).1
    simp only[zMI,zMS,zFX] at hu
    have hr:(0:Fin 5)≠t:=fun h=> by have:=zCA Fin.val h;dsimp at this;omega
    have hq:(1:Fin 5)≠t:=fun h=> by have:=zCA Fin.val h;dsimp at this;omega
    obtain⟨x,h6,gv⟩:=(hg 0 t hr).2;rw[h0] at h6;have gw:v∈M.inc (g t):=
     (by obtain rfl|rfl:=zSM.1 h6<;>[exact(gy gv).elim;exact gv])
    obtain⟨y,gz,gx⟩:=(hg 1 t hq).2;rw[h1] at gz;have gp:w∈M.inc (g t):=
     (by obtain rfl|rfl:=zSM.1 gz<;>[exact(gy gx).elim;exact gx])
    obtain⟨⟨p,q⟩,hpq⟩:=zMK (M.inc (g t));rw[←hpq] at gw gp ⊢
    rcases zSM.1 gw with rfl|rfl<;>rcases zSM.1 gp with h|h
    · exact(gr h.symm).elim
    · subst h;rfl
    · subst h;exact zSW
    · exact(gr h.symm).elim
   exact gb a b ga ((g4 a ha).trans (g4 b hb).symm)
 have m:∀ K:L.ConnectedComponent,
  ∃ c:K.supp→Fin 4,∀⦃x y:K.supp⦄,(zID3 L K.supp).Adj x y→c x≠c y:=fun K=> by
  let LK:=zID3 L K.supp
  have gj:∀ x:K.supp,LK.degree x≤4:=fun x=> by
   have r:(zNB LK x).image Subtype.val⊆zNB L x.1:=fun y hy=> by
    obtain⟨z,hz,rfl⟩:=zMG.1 hy;rw[zNF] at hz ⊢;exact hz
   rw[←zCD,← zCG _ zSV];exact(zCC r).trans (gl x.1)
  by_cases g3:∃ a b:K.supp,a≠b∧¬LK.Adj a b
  · exact @qW K.supp (Fintype.ofFinite _) (Classical.typeDecidableEq _) LK (Classical.decRel _) 4
     (Nat.le_succ 3) K.connected_toSimpleGraph
     (fun x=> by convert gj x) g3
  next=>
   have hj:∀ a b:K.supp,a≠b→LK.Adj a b:=fun a b ga=>zNN.1 fun h=>g3 ⟨a,b,ga,h⟩
   by_cases j3:Fintype.card K.supp≤4
   · let g5:=Fintype.equivFin K.supp;exact⟨fun x=>⟨(g5 x).1,by have:=(g5 x).2;omega⟩,fun x y hadj
      h=>hadj.ne (g5.injective (zFE (Fin.mk.inj_iff.1 h)))⟩
   · exfalso;have h5:5≤Fintype.card K.supp:=(by omega);let g5:=Fintype.equivFin K.supp
     exact gf ⟨fun i=>(g5.symm ⟨i.1,by omega⟩).1,fun i j g7=>hj _ _ fun h=>g7 (zFE (Fin.mk.inj_iff.1
      (g5.symm.injective h)))⟩
 exact⟨fun e=>(zCH (m (zCM2 L e))) ⟨e,rfl⟩,
  fun e1 e2 n hc=> by
   have hadj:L.Adj e1 e2:=⟨n,hc⟩
   have hK:zCM2 L e1=zCM2 L e2:=ConnectedComponent.sound hadj.reachable;let K2:=zCM2 L e2
   have hs:e1∈K2.supp:=hK;have hn:e2∈K2.supp:=rfl
   have hp:=(zCS (m K2)) (x:=⟨e1,hs⟩) (y:=⟨e2,hn⟩) hadj
   have gi:∀{K':L.ConnectedComponent} (hm:zCM2 L e1=K'),(zCH (m (zCM2 L e1))) ⟨e1,rfl⟩ =
    (zCH (m K')) ⟨e1,hm⟩:=(by rintro _ rfl;rfl)
   exact fun he=>hp ((gi hK).symm.trans he)⟩
open Finset in
private def q0s (M : Finset (Finset (Fin 8))) : Prop :=
  (∀ e ∈ M, e.card = 2) ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2
open Finset in
private lemma qD {U : F8} (g : 4 ≤ U.card) {F : zFS (F8)} (l : F.card ≤ 5) : ∃ p : F8, p ⊆ U ∧
 p.card = 2 ∧ p ∉ F := by
 have j:6≤(U.powersetCard 2).card:=(by rw[Finset.card_powersetCard];exact Nat.choose_le_choose 2 g)
 have c:0<(U.powersetCard 2\F).card:= by
  have k:=zCSI (U.powersetCard 2) F;have h:(U.powersetCard 2∩F).card≤F.card:=zCC zIR2;omega
 obtain⟨p,f⟩:=zCP.1 c;obtain⟨b,d⟩:=zMD.1 f;exact⟨p,(zMP2.1 b).1,(zMP2.1 b).2,d⟩
open Finset in
private lemma qK {M : zFS (F8)} (l : q0s M) (x : Fin 8) (R : F8) (m : x ∉ R) : (R.filter fun r=>
 ({x, r} : F8) ∈ M).card ≤ 1 := by
 refine zCL1.2 fun a f b k=>?_;by_contra c
 have d:({x,a}:F8)≠{x,b}:=fun j=> by
  have g:a∈({x,b}:F8):=j▸zI1 (zS0 a);simp only[zMI,zMS] at g;exact g.elim (fun h=>m (h▸(zMF.1
   f).1)) c
 exact zDL.1 (l.2 _ (zMF.1 f).2 _ (zMF.1 k).2 d) (zI0 x {a}) (zI0 x {b})
open Finset in
private lemma qS {R : F8} {M1 M2 : zFS (F8)} (n : q0s M1) (m : q0s M2) (x1 x2 : Fin 8) (j : x1 ∉ R)
 (k : x2 ∉ R) : R.card - 2 ≤ (R.filter fun r=> ({x1, r} : F8) ∉ M1 ∧ ({x2, r} : F8) ∉ M2).card :=
 by
 let f:=R.filter fun r=>({x1,r}:F8)∈M1;let d:=R.filter fun r=>({x2,r}:F8)∈M2
 have l:(R.filter fun r=>({x1,r}:F8)∉M1∧({x2,r}:F8)∉M2)=R\(f∪d):= by
  ext r;simp only[f,d,zMF,zMD,zMU2];exact⟨fun ⟨c,a,b⟩=>⟨c,fun h=>h.elim (fun g=>a g.2) (fun g=>b
   g.2)⟩,fun ⟨c,h⟩=>⟨c,fun a=>h (zIL ⟨c,a⟩),fun b=>h (zIR ⟨c,b⟩)⟩⟩
 rw[l];have p:=zCSI R (f∪d);have q:(R∩(f∪d)).card≤2:=(zCC zIR2).trans ((zKL f d).trans (zAA (qK n
  x1 R j) (qK m x2 R k)));omega
open Finset in
private lemma qx {eu ev : F8} (hk : eu.card = 2) (he : ev.card = 2) (jd : eu ≠
 ev) {Mu Mv : zFS (F8)} (gw : q0s Mu) (gv : q0s Mv) : ∃ uw uz vw vz wz : F8, uw.card = 2 ∧ uz.card =
 2 ∧ vw.card = 2 ∧ vz.card = 2 ∧ wz.card = 2 ∧ Disjoint uw eu ∧ Disjoint uz eu ∧ Disjoint vw ev ∧
 Disjoint vz ev ∧ Disjoint uw uz ∧ Disjoint vw vz ∧ Disjoint uw vw ∧ Disjoint uz vz ∧
 Disjoint wz uw ∧ Disjoint wz uz ∧ Disjoint wz vw ∧ Disjoint wz vz ∧ uw ∉ Mu ∧ uz ∉ Mu ∧ vw ∉ Mv ∧
 vz ∉ Mv ∧ uw ≠ vz ∧ uz ≠ vw ∧ uw ≠ ev ∧ uz ≠ ev ∧ vw ≠ eu ∧ vz ≠ eu ∧ wz ≠ eu ∧ wz ≠ ev := by
 have f:∀{a b c d:Fin 8},a≠c→ a≠d→b≠c→b≠d→Disjoint ({a,b}:F8) {c,d}:=fun h1 h2 h3 h4=> by
  rw[zDL];intro x hx hy;simp only[zMI,zMS] at hx hy
  rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>contradiction
 have jL:∀{a b c d:Fin 8},a≠c→ a≠d→({a,b}:F8)≠{c,d}:=fun {a b _ _} p q h=>
  (zMI.1 (h▸zI0 a {b})).elim p fun g=>q (zMS.1 g)
 have jR:∀{a b c d:Fin 8},b≠c→b≠d→({a,b}:F8)≠{c,d}:=fun {_ b _ _} p q h=>
  (zMI.1 (h▸zI1 (zS0 b))).elim p fun g=>q (zMS.1 g)
 let R:F8:=univ\(eu∪ev);have k:∀
  r∈R,r∉eu∧r∉ev:=fun r hr=>not_or.1 (zMU2.not.1 (zMD.1 hr).2)
 by_cases hh:Disjoint eu ev
 next=>
  have hd:R.card=4:=(by rw[zCD2 (zSU _),zCU,zFF,zCU2 hh,hk,he]);obtain⟨a0,a1,ha,rfl⟩:=zC2.1
   hk;obtain⟨b0,b1,hb,rfl⟩:=zC2.1 he;have z:∀ x∈({a0,a1}:F8),∀ y∈({b0,b1}:F8),x≠y:=fun x hx y hy h=>
   zDL.1 hh hx (h▸hy)
  have hl:0<(R.filter fun r=>({b0,r}:F8)∉Mu∧({a1,r}:F8)∉Mv).card:= by
   have:=qS gw gv b0 a1 (fun h=>(k b0 h).2 (by simp)) (fun h=>(k a1 h).1 (by simp));omega
  obtain⟨q,jg⟩:=zCP.1 hl;obtain⟨v,j7,j2⟩:=zMF.1 jg;let R1:=R.erase q;have j6:R1.card=3:=
   (by rw[zCE v,hd])
  have hf:0<(R1.filter fun r=>({b1,r}:F8)∉Mu∧({a0,r}:F8)∉Mv).card:= by
   have:=qS (R:=R1) gw gv b1 a0 (fun h=>(k b1 (zOE h)).2 (by simp))
    (fun h=>(k a0 (zOE h)).1 (by simp));omega
  obtain⟨n,jm⟩:=zCP.1 hf;obtain⟨l,hu,hz⟩:=zMF.1 jm;have m:n≠q:=(zME.1 l).1;have gc:n∈R:=zOE l;let
   wz:=R1.erase n;have hw:wz.card=2:=(by rw[zCE l,j6]);obtain⟨w,r3,j0,h8⟩:=zC2.1 hw;have gm:w∈wz:=
   h8▸zI0 w {r3};have gn:r3∈wz:=h8▸zI1 (zS0 r3);have gd:w∈R:=zOE (zOE gm);have gg:r3∈R:=zOE (zOE
   gn);have g6:=(k q v).1;have g2:=(k q v).2;have ga:=(k n gc).1;have g4:=(k n gc).2;have gi:=(k w
   gd).1;have gl:=(k w gd).2;have hm:=(k r3 gg).1;have hn:=(k r3 gg).2;simp only[zMI,zMS,
   not_or] at g6 g2 ga g4 gi gl hm hn;have gr:=z a0 (zI0 _ _) b0 (zI0 _ _);have gp:=z a0 (zI0 _ _)
   b1 (zI1 (zS0 _));have gs:=z a1 (zI1 (zS0 _)) b0 (zI0 _ _);have gq:=z a1 (zI1 (zS0 _))
   b1 (zI1 (zS0 _));have
   g9:w≠n:=(zME.1 gm).1;have g8:w≠q:=(zME.1 (zOE gm)).1;have g5:r3≠n:=(zME.1 gn).1;have gb:r3≠q:=
   (zME.1 (zOE gn)).1
  exact⟨{b0,q},{b1,n},{a0,n},{a1,q},{w,r3},zCR (zNY2 g2.1),zCR (zNY2 g4.2),zCR (zNY2 ga.1),zCR (zNY2
   g6.2),zCR j0,f (zNY2 gr) (zNY2 gs) g6.1 g6.2,f (zNY2 gp) (zNY2 gq) ga.1 ga.2,f gr gp
   g4.1 g4.2,f gs gq g2.1 g2.2,f hb (zNY2 g4.1) g2.2 (zNY2 m),f ha (zNY2 g6.1) ga.2 m,f (zNY2 gr)
   (zNY2 g4.1) g6.1 (zNY2 m),f (zNY2 gq) (zNY2 g2.2) ga.2 m,f gl.1 g8 hn.1 gb,f gl.2 g9 hn.2 g5,
   f gi.1 g9 hm.1 g5,f gi.2 g8 hm.2 gb,j7,hu,hz,j2,
   jL (zNY2 gs) (zNY2 g2.1),jL (zNY2 gp) (zNY2 g4.2),jR g2.1 g2.2,jR g4.1 g4.2,
   jR ga.1 ga.2,jR g6.1 g6.2,jL gi.1 gi.2,jL gl.1 gl.2⟩
 next=>
  obtain⟨c,hs,hq⟩:=not_disjoint_iff.1 hh;obtain⟨a,ha⟩:=zM1.1 (by rw[zCE hs,hk]:(eu.erase c).card=1)
  obtain⟨b,hb⟩:=zM1.1 (by rw[zCE hq,he]:(ev.erase c).card=1);have gx:eu={c,a}:=(by rw[←zIE2 hs,ha])
  have h0:ev={c,b}:=(by rw[←zIE2 hq,hb]);have hj:a≠c:=(zME.1 (ha▸zS0 a)).1;have hi:b≠c:=(zME.1
   (hb▸zS0 b)).1;have z:a≠b:=fun h=>jd (by rw[gx,h0,h]);subst gx;subst h0
  have hd:R.card=5:= by
   have jf:({c,a}∪{c,b}:F8)={c,a,b}:=(by
    ext x;simp only[zMU2,zMI,zMS];exact⟨fun h=>h.elim (fun g=>g.elim zIL (zIR ∘ zIL)) (fun g=>g.elim
     zIL (zIR ∘ zIR)), fun h=>h.elim (zIL ∘ zIL) fun g=>g.elim (zIL ∘ zIR) (zIR ∘ zIR)⟩)
   rw[zCD2 (zSU _),zCU,zFF,jf,zCI (by simp[zNY2 hj,zNY2 hi]),
    zCI (by simp[z]),zCS1]
  have g0:∀(S:F8),2≤S.card→∀(M:zFS (F8)),q0s M→∀ x:Fin 8,x∉S→∃ r∈S,({x,r}:F8)∉M:=
   fun S hSc M hM x hx=> by
    have jr:=qK hM x S hx;have hc:=card_filter_add_card_filter_not (s:=S) (fun r=>({x,r}:F8)∈M)
    rcases zCP.1 (by omega:0<(S.filter fun r=>({x,r}:F8)∉M).card)
     with⟨r,hr⟩;exact⟨r,(zMF.1 hr).1,(zMF.1 hr).2⟩
  obtain⟨q,v,jl⟩:=g0 R (by omega) Mu gw b (fun h=>(k b h).2 (by simp));let R1:=R.erase q;have
   jp:R1.card=4:=(by rw[zCE v,hd])
  rcases g0 R1 (by omega) Mv gv a (fun h=>(k a (zOE h)).1 (by simp))
   with⟨n,l,jh⟩;let R2:=R1.erase n;have jj:R2.card=3:=(by rw[zCE l,jp]);obtain⟨w,g1,jo⟩:=g0 R2
   (by omega) Mu gw n (zNE2 n R1);let R3:=R2.erase w;have jk:R3.card=2:=(by rw[zCE g1,jj])
  rcases g0 R3 (by omega) Mv gv q
   (fun h=>zNE2 q R (zOE (zOE h))) with⟨r3,u,jq⟩;rcases zM1.1 (by rw[zCE u,jk]:(R3.erase r3).card=1)
   with⟨r4,ji⟩;have g7:r4∈R3.erase r3:=ji▸zS0 r4;have gc:n∈R:=zOE l;have gd:w∈R:=zOE (zOE g1);have
   gg:r3∈R:=zOE (zOE (zOE u));have ht:r4∈R:=zOE (zOE (zOE (zOE g7)));have m:n≠q:=(zME.1 l).1;have
   g9:w≠n:=(zME.1 g1).1;have g8:w≠q:=(zME.1 (zOE g1)).1;have j4:r3≠w:=(zME.1 u).1;have g5:r3≠n:=
   (zME.1 (zOE u)).1;have gb:r3≠q:=(zME.1 (zOE (zOE u))).1;have hv:r4≠r3:=(zME.1 g7).1;have
   j5:r4≠w:=(zME.1 (zOE g7)).1;have h6:r4≠n:=(zME.1 (zOE (zOE g7))).1;have gy:r4≠q:=(zME.1 (zOE
   (zOE (zOE g7)))).1
  have nr:∀ x∈R,x≠c∧x≠a∧x≠b:=fun x hx=> by
   have p:=k x hx;simp only[zMI,zMS,not_or] at p;exact⟨p.1.1,p.1.2,p.2.2⟩
  have n0:=nr q v;have n1:=nr n gc;have n2:=nr w gd;have n3:=nr r3 gg;have n4:=nr r4 ht
  exact⟨{b,q},{n,w},{a,n},{q,r3},{c,r4},zCR n0.2.2.symm,zCR g9.symm,zCR n1.2.1.symm,zCR gb.symm,zCR
   n4.1.symm,f hi z.symm n0.1 n0.2.1,f n1.1 n1.2.1 n2.1 n2.2.1,f hj z n1.1 n1.2.2,f n0.1 n0.2.2
   n3.1 n3.2.2,f n1.2.2.symm n2.2.2.symm m.symm g8.symm,f n0.2.1.symm n3.2.1.symm m g5.symm,f z.symm
   n1.2.2.symm n0.2.1 m.symm,f m g5.symm g8 j4.symm,f hi.symm n0.1.symm n4.2.2 gy,f
   n1.1.symm n2.1.symm h6 j5,f hj.symm n1.1.symm n4.2.1 h6,f n0.1.symm n3.1.symm gy hv,jl,jo,jh,jq,
   jL n0.2.2.symm n3.2.2.symm,jR n2.2.1 g9,jR n0.1 n0.2.2,jL n1.1 n1.2.2,
   jR n1.1 n1.2.1,jL n0.1 n0.2.1,jR n4.1 n4.2.1,jR n4.1 n4.2.2⟩
private def q0D (a : Fin 4) : Fin 8:=⟨4 + a.1, Nat.add_lt_add_left a.2 4⟩
private def q0E (b : Bool) : Fin 8:=if b then 1 else 0
open Finset in
private lemma qE {A1 A2 A3 : F8} (u : 2 ≤ A1.card) (r : 2 ≤ A2.card) (q : 2 ≤ A3.card) : (∃ c ∈ A1,
 ∃ d ∈ A2, ∃ g ∈ A3, c ≠ d ∧ c ≠ g ∧ d ≠ g) ∨ (A1 = A3 ∧ A2 = A3 ∧ A3.card = 2) := by
 have b:∀{S:F8} (hS:2≤S.card) (x:Fin 8),0<(S.erase x).card:=fun {S} hS x=> by
  by_cases z:x∈S<;>[(rw[zCE z];omega);(rw[zEN z];omega)]
 by_cases j:∃ c∈A1,∃ d∈A2,∃ g∈A3,c≠d∧c≠g∧d≠g
 · exact zIL j
 next=>
  right
  have t:A3.card=2:= by
   by_contra g0;obtain⟨c,p⟩:=zCP.1 (by omega:0<A1.card);obtain⟨d,k⟩:=zCP.1 (b r c)
   have v:0<((A3.erase c).erase d).card:= by
    have w:2≤(A3.erase c).card:=(by by_cases y:c∈A3<;>[(rw[zCE y];omega);(rw[zEN y];omega)])
    exact b w d
   obtain⟨g,f⟩:=zCP.1 v;exact j ⟨c,p,d,zOE k,g,zOE (zOE f),(zME.1 k).1.symm,(zME.1 (zOE f)).1.symm,
    (zME.1 f).1.symm⟩
  have m:A1⊆A3:=fun c p=> by
   by_contra l;obtain⟨d,k⟩:=zCP.1 (b r c);obtain⟨g,f⟩:=zCP.1 (b q d);exact j ⟨c,p,d,zOE k,g,zOE f,
    (zME.1 k).1.symm,fun h=>l (h▸zOE f),(zME.1 f).1.symm⟩
  have n:A2⊆A3:=fun d k=> by
   by_contra l;obtain⟨c,p⟩:=zCP.1 (b u d);obtain⟨g,f⟩:=zCP.1 (b q c);exact j ⟨c,zOE p,d,k,g,zOE f,
    (zME.1 p).1,(zME.1 f).1.symm,fun h=>l (h▸zOE f)⟩
  exact⟨(zEQ m (by omega)).symm.symm,
   zEQ n (by omega),t⟩
open Finset in
private lemma qk (l0 l1 l2 : Bool) (a0 a1 a2 q : Fin 4) (hi : a0 ≠ a1) (ji : a0 ≠ a2) (jm : a1 ≠
 a2) (g9 : a0 ≠ q) (g4 : a1 ≠ q) (g2 : a2 ≠
 q) (M0 M1 M2 : zFS (F8)) (gf : q0s M0) (gk : q0s M1) (ki : q0s M2) (_ : l0 = true → ∀ e ∈ M0,
 (0 : Fin 8) ∈ e) (k7 : l1 = true → ∀ e ∈ M1, (0 : Fin 8) ∈ e) (j3 : l2 = true → ∀ e ∈ M2,
 (0 : Fin 8) ∈ e) (kg : (l0 = false ∧ l1 = false) ∨ (l1 = true ∧ l2 = true)) : ∃ e0' e1' e2' : F8,
 e0'.card = 2 ∧ e1'.card = 2 ∧ e2'.card = 2 ∧ Disjoint e0' e1' ∧ Disjoint e1' e2' ∧
 Disjoint e0' e2' ∧ Disjoint e0' {q0E l1, q0D a1} ∧ Disjoint e0' {q0E l2, q0D a2} ∧
 Disjoint e1' {q0E l2, q0D a2} ∧ Disjoint e1' {q0E l0, q0D a0} ∧ Disjoint e2' {q0E l0, q0D a0} ∧
 Disjoint e2' {q0E l1, q0D a1} ∧ e0' ∉ M1 ∧ e0' ∉ M2 ∧ e0' ≠ {q0E l0, q0D a0} ∧ e1' ∉ M2 ∧
 e1' ∉ M0 ∧ e1' ≠ {q0E l1, q0D a1} ∧ e2' ∉ M0 ∧ e2' ∉ M1 ∧ e2' ≠ {q0E l2, q0D a2} := by
 have hw:∀{x y:Fin 4},q0D x=q0D y→x=y:=fun h=>zFE (by have:=zCA Fin.val h;dsimp[q0D] at this;omega)
 have gc:∀ x:Fin 4,4≤(q0D x).1:=fun x=> by dsimp[q0D];omega
 let Q:F8:={2,3,q0D q};let Q':F8:=insert 1 Q
 have jz:Q.card=3:= by
  rw[zCI (by
   have:=gc q;simp only[zMI,zMS,zFX];omega),
   zCR (fun h=> by have h1:(3:ℕ)=(q0D q).1:=zCA Fin.val h;have:=gc q;omega)]
 have k4:Q'.card=4:=(by rw[zCI (by have:=gc q;simp only[Q,zMI,zMS,zFX];omega),jz]);have gg:∀ s∈Q,
  s≠0∧s≠1:=fun s hs=>(by
   simp only[Q,zMI,zMS] at hs;rcases hs with rfl|rfl|rfl<;>(
    simp
  only[ne_eq,zFX];have:=gc q;omega))
 have r:∀ s∈Q',s≠0:=fun s hs=> by
  obtain rfl|h:=zMI.1 hs
  · simp
  · exact(gg s h).1
 have f:∀ s∈Q',∀ a:Fin 4,a≠q→s≠q0D a:=fun s hs a ha h=> by
  simp only[Q',Q,zMI,zMS] at hs;obtain rfl|rfl|rfl|rfl:=hs<;>[(have:=gc a;simp[zFX] at h;omega);
   (have:=gc a;simp[zFX] at h;omega);(have:=gc a;simp[zFX] at h;omega);exact ha (hw h.symm)]
 have j:∀(S:F8) (l:Bool),(S=Q∨l=false)→S⊆Q'→∀ s∈S,s≠q0E l:=fun S l hc kb s hs=> by
  obtain rfl|rfl:=hc<;>[(cases l<;>[exact(gg s hs).1;exact(gg s hs).2]);exact r s (kb hs)]
 have v:∀{M:zFS (F8)} {l:Bool},l=true→(l=true→∀ e∈M,(0:Fin 8)∈e)→∀ s∈Q',∀ a:Fin 4,
  ({s,q0D a}:F8)∉M:=fun hl hM s hs a hm=> by
  have h0:=hM hl _ hm;simp only[zMI,zMS] at h0;obtain h0|h0:=h0
  · exact r s hs h0.symm
  · have:=gc a;simp[zFX] at h0;omega
 have g8:∀{a b c d:Fin 8},a≠c→ a≠d→b≠c→b≠d→Disjoint ({a,b}:F8) {c,d}:=fun h1 h2 h3 h4=> by
  rw[zDL];intro x hx hy;simp only[zMI,zMS] at hx hy
  rcases hx with rfl|rfl<;>rcases hy with rfl|rfl<;>contradiction
 have gx:∀(S0 S1 S2:F8),S0⊆Q'→S1⊆Q'→S2⊆Q'→(S0=Q∨(l1=false∧l2=false))→(S1=Q∨(l2=false∧l0=false))→
  (S2=Q∨(l0=false∧l1=false))→∀ n∈S0,∀ m∈S1,∀ s2∈S2,n≠m→ n≠s2→m≠s2→({n,q0D a0}:F8)∉M1∪M2→({m,
  q0D a1}:F8)∉M2∪M0→({s2,q0D a2}:F8)∉M0∪M1→({n,q0D a0}:F8)≠{q0E l0,q0D a0}→({m,q0D a1}:F8)≠{q0E l1,
  q0D a1}→({s2,q0D a2}:F8)≠{q0E l2,q0D a2}→∃ e0' e1' e2':F8,e0'.card=2∧e1'.card=2∧e2'.card=2∧
   Disjoint e0' e1'∧Disjoint e1' e2'∧Disjoint e0' e2'∧Disjoint e0' {q0E l1,q0D a1}∧
   Disjoint e0' {q0E l2,q0D a2}∧Disjoint e1' {q0E l2,q0D a2}∧Disjoint e1' {q0E l0,q0D a0}∧
   Disjoint e2' {q0E l0,q0D a0}∧Disjoint e2' {q0E l1,q0D a1}∧e0'∉M1∧e0'∉M2∧e0'≠{q0E l0,q0D a0}∧
   e1'∉M2∧e1'∉M0∧e1'≠{q0E l1,q0D a1}∧e2'∉M0∧e2'∉M1∧e2'≠{q0E l2,q0D a2}:= by
  intro S0 S1 S2 u0 u1 u2 c0 c1 c2 n h0 m h1 s2 h2 gl j5 j6 m0 m1 m2 e0 e1 e2
  have tl:∀ a:Fin 4,∀ l:Bool,q0D a≠q0E l:=fun a l h=> by
   have:=gc a;cases l<;>(have hv:=zCA Fin.val h;dsimp[q0E] at hv;omega)
  have tt:∀{x y:Fin 4},x≠y→q0D x≠q0D y:=fun h e=>h (hw e);exact⟨{n,q0D a0},{m,q0D a1},{s2,q0D a2},
   zCR (f n (u0 h0) a0 g9),zCR (f m (u1 h1) a1 g4),zCR (f s2 (u2 h2) a2 g2),g8 gl (f n (u0 h0) a1
   g4) (f m (u1 h1) a0 g9).symm (tt hi),g8 j6 (f m (u1 h1) a2 g2) (f s2 (u2 h2) a1 g4).symm (tt
   jm),g8 j5 (f n (u0 h0) a2 g2) (f s2 (u2 h2) a0 g9).symm (tt ji),g8 (j S0 l1 (c0.imp_right
   And.left) u0 n h0) (f n (u0 h0) a1 g4) (tl a0 l1) (tt hi),g8 (j S0 l2 (c0.imp_right And.right) u0
   n h0) (f n (u0 h0) a2 g2) (tl a0 l2) (tt ji),g8 (j S1 l2 (c1.imp_right And.left) u1 m h1) (f m
   (u1 h1) a2 g2) (tl a1 l2) (tt jm),g8 (j S1 l0 (c1.imp_right And.right) u1 m h1) (f m (u1 h1) a0
   g9) (tl a1 l0) (tt hi.symm),g8 (j S2 l0 (c2.imp_right And.left) u2 s2 h2) (f s2 (u2 h2) a0 g9)
   (tl a2 l0) (tt ji.symm),g8 (j S2 l1 (c2.imp_right And.right) u2 s2 h2) (f s2 (u2 h2) a1 g4) (tl
   a2 l1) (tt jm.symm),fun h=>m0 (zUL2 _ h),fun h=>m0 (zUR2 _ h),e0,fun h=>m1 (zUL2 _ h),fun h=>m1
   (zUR2 _ h),e1,fun h=>m2 (zUL2 _ h),fun h=>m2 (zUR2 _ h),e2⟩
 have p:∀{s:Fin 8} {l:Bool} {a:Fin 4},s≠q0E l→ a≠q→s∈Q'→
  ({s,q0D a}:F8)≠{q0E l,q0D a}:=fun {s l a} hne ha hs he=> by
  have hm:s∈({q0E l,q0D a}:F8):=he▸zI0 s _;simp only[zMI,zMS] at hm;exact hm.elim hne (f s hs a ha)
 have k0:∀(S:F8) (a:Fin 4) (Ma Mb:zFS (F8)),(S.filter fun s=>({s,q0D a}:F8)∉Ma∧({s,q0D a}:F8)∉Mb) =
  (S.filter fun s=>({q0D a,s}:F8)∉Ma∧({q0D a,s}:F8)∉Mb):=fun S a Ma Mb=> by
  congr 1;ext s;rw[zCM]
 obtain⟨gy,h7⟩|⟨kl,k5⟩:=kg
 next=>
  have tl:∀ a:Fin 4,∀ l:Bool,q0D a≠q0E l:=fun a l h=> by
   have:=gc a;cases l<;>(have hv:=zCA Fin.val h;dsimp[q0E] at hv;omega)
  have tt:∀{x y:Fin 4},x≠y→q0D x≠q0D y:=fun h e=>h (hw e);have ho:q0D a0∉Q':=fun h=>f _ h a0 g9 rfl
  have gp:q0D a1∉Q':=fun h=>f _ h a1 g4 rfl;have gj:q0D a2∉Q':=fun h=>f _ h a2 g2 rfl;have _:=k0
  have hd:∀(S:F8) (ga:S⊆Q') (ju:S=Q∨(l1=false∧l2=false)) (j1:S=Q∨(l2=false∧l0=false)) {n m z0 z1:Fin
   8},n∈S→m∈S→z0∈Q'→z1∈Q'→ n≠m→z0≠z1→z0≠n→z1≠n→z0≠m→z1≠m→({q0D a0,n}:F8)∉M1→
   ({q0D a0,n}:F8)∉M2→({q0D a1,m}:F8)∉M2→({q0D a1,m}:F8)∉M0→({z0,z1}:F8)∉M0→({z0,z1}:F8)∉M1→
   ∃ e0' e1' e2':F8,e0'.card=2∧e1'.card=2∧e2'.card=2∧Disjoint e0' e1'∧Disjoint e1' e2'∧Disjoint e0'
    e2'∧Disjoint e0' {q0E l1,q0D a1}∧Disjoint e0' {q0E l2,q0D a2}∧Disjoint e1' {q0E l2,
    q0D a2}∧Disjoint e1' {q0E l0,q0D a0}∧Disjoint e2' {q0E l0,q0D a0}∧Disjoint e2' {q0E l1,q0D a1}∧
    e0'∉M1∧e0'∉M2∧e0'≠{q0E l0,q0D a0}∧e1'∉M2∧e1'∉M0∧e1'≠{q0E l1,q0D a1}∧e2'∉M0∧e2'∉M1∧e2'≠
    {q0E l2,q0D a2}:=
   fun S ga ju j1 {n m z0 z1} g3 w g5 g6 gl hz z0s0 z1s0 z0s1 z1s1 je jh jf jk ka k2=>
    ⟨{n,q0D a0},{m,q0D a1},{z0,z1},zCR (f n (ga g3) a0 g9),zCR (f m (ga w) a1 g4),zCR hz,g8 gl (f n
     (ga g3) a1 g4) (f m (ga w) a0 g9).symm (tt hi),g8 z0s1.symm z1s1.symm (f z0 g5 a1 g4).symm (f
     z1 g6 a1 g4).symm,g8 z0s0.symm z1s0.symm (f z0 g5 a0 g9).symm (f z1 g6 a0 g9).symm,g8 (j S l1
     (ju.imp_right And.left) ga n g3) (f n (ga g3) a1 g4) (tl a0 l1) (tt hi),g8 (j S l2
     (ju.imp_right And.right) ga n g3) (f n (ga g3) a2 g2) (tl a0 l2) (tt ji),g8 (j S l2
     (j1.imp_right And.left) ga m w) (f m (ga w) a2 g2) (tl a1 l2) (tt jm),g8 (j S l0 (j1.imp_right
     And.right) ga m w) (f m (ga w) a0 g9) (tl a1 l0) (tt hi.symm),
     g8 (by rw[gy];exact r z0 g5) (f z0 g5 a0 g9)
      (by rw[gy];exact r z1 g6) (f z1 g6 a0 g9),
     g8 (by rw[h7];exact r z0 g5) (f z0 g5 a1 g4)
      (by rw[h7];exact r z1 g6) (f z1 g6 a1 g4),
     by
      rwa[zCM],by
       rwa[zCM],
     p (by rw[gy];exact r n (ga g3)) g9 (ga g3),
     by
      rwa[zCM],by
       rwa[zCM],
     p (by rw[h7];exact r m (ga w)) g4 (ga w),
     ka,k2,fun he=> by
      have hm:q0D a2∈({z0,z1}:F8):=he.symm▸zI1 (zS0 _);simp only[zMI,zMS] at hm
      exact hm.elim (fun g=>f z0 g5 a2 g2 g.symm) (fun g=>f z1 g6 a2 g2 g.symm)⟩
  have gh:∀{M:zFS (F8)},q0s M→∀{p1 p2 x:Fin 8},p1≠p2→({p1,x}:F8)∈M→({p2,x}:F8)∉M:=
   fun {M} hM {p1 p2 x} hne h1 h2=>zDL.1 (hM.2 _ h1 _ h2 fun he=> by
    have hm:p1∈({p2,x}:F8):=he▸zI0 p1 {x};simp only[zMI,zMS] at hm
    exact hm.elim hne fun hp=> by
     have hc:=hM.1 _ h1;rw[hp,pair_eq_singleton,zCS1] at hc;omega)
    (zI1 (zS0 _)) (zI1 (zS0 _))
  cases u:l2
  next=>
   let A0:=Q'.filter fun s=>({q0D a0,s}:F8)∉M1∧({q0D a0,s}:F8)∉M2;let A1:=Q'.filter fun s=>({q0D a1,
    s}:F8)∉M2∧({q0D a1,s}:F8)∉M0;let A2:=Q'.filter fun s=>({q0D a2,s}:F8)∉M0∧({q0D a2,s}:F8)∉M1
   have jb:2≤A0.card:= by
    have h:=qS (R:=Q') gk ki (q0D a0) (q0D a0) ho ho;change Q'.card-2≤A0.card at h;omega
   have km:2≤A1.card:= by
    have h:=qS (R:=Q') ki gf (q0D a1) (q0D a1) gp gp;change Q'.card-2≤A1.card at h;omega
   have kn:2≤A2.card:= by
    have h:=qS (R:=Q') gf gk (q0D a2) (q0D a2) gj gj;change Q'.card-2≤A2.card at h;omega
   rcases qE jb km kn with
    ⟨n,h0,m,h1,s2,h2,gl,j5,j6⟩|⟨kv,ks,kc⟩
   next=>
    obtain⟨g3,je,jh⟩:=zMF.1 h0;obtain⟨w,jf,jk⟩:=zMF.1 h1;obtain⟨gv,jw,jy⟩:=zMF.1 h2
    rw[←u];exact gx Q' Q' Q' Subset.rfl Subset.rfl Subset.rfl (zIR ⟨h7,u⟩) (zIR ⟨u,gy⟩) (zIR
     ⟨gy,h7⟩)
     n g3 m w s2 gv gl j5 j6
     (by rw[zCM,zMU2,not_or];exact⟨je,jh⟩)
     (by rw[zCM,zMU2,not_or];exact⟨jf,jk⟩)
     (by rw[zCM,zMU2,not_or];exact⟨jw,jy⟩)
     (p (by rw[gy];exact r n g3) g9 g3)
     (p (by rw[h7];exact r m w) g4 w)
     (p (by rw[u];exact r s2 gv) g2 gv)
   next=>
    obtain⟨n,m,gl,ja⟩:=zC2.1 kc;rcases zMF.1 (show n∈A0 by rw[kv,ja];simp) with⟨g3,je,jh⟩
    rcases zMF.1 (show m∈A1 by rw[ks,ja];simp) with⟨w,jf,jk⟩;rcases zC2.1 (show (Q'\A2).card=2 by
     rw[zCD2 (filter_subset _ Q'),k4,kc]) with⟨z0,z1,hz,hj⟩;have hh:z0∈Q'\A2:=hj▸zI0 z0 {z1};have
     hf:z1∈Q'\A2:=hj▸zI1 (zS0 z1);have g5:=(zMD.1 hh).1;have g6:=(zMD.1 hf).1;have k6:({q0D a2,
     z0}:F8)∈M0∨({q0D a2,z0}:F8)∈M1:=zNN.1 fun h=>(zMD.1 hh).2 (zMF.2 ⟨g5,not_or.1 h⟩);have
     kd:({q0D a2,z1}:F8)∈M0∨({q0D a2,z1}:F8)∈M1:=zNN.1 fun h=>(zMD.1 hf).2 (zMF.2 ⟨g6,not_or.1 h⟩)
    have hu:(({z0,z1}:F8)∉M0)∧(({z0,z1}:F8)∉M1):= by
     rcases k6 with g0|g0<;>rcases kd with g1|g1
     · exact zAB (gh gf hz (by rwa[zCM] at g0)) (by rw[zCM];exact not_not.2 g1)
     · exact⟨by
        rw[zCM];exact gh gf (f z1 g6 a2 g2).symm g0,
        gh gk (f z0 g5 a2 g2).symm g1⟩
     · exact⟨gh gf (f z0 g5 a2 g2).symm g1,by rw[zCM];exact gh gk (f z1 g6 a2 g2).symm g0⟩
     · exact zAB (gh gk hz (by rwa[zCM] at g0)) (by rw[zCM];exact not_not.2 g1)
    have zn:∀ z∈Q'\A2,z≠n∧z≠m:=fun z hn=> by
     have:=(zMD.1 hn).2;rw[ja] at this;simpa only [zMI,zMS,not_or] using this
    rw[←u];exact hd Q' Subset.rfl (zIR ⟨h7,u⟩) (zIR ⟨u,gy⟩) g3 w g5 g6 gl hz (zn z0 hh).1 (zn z1
     hf).1 (zn z0 hh).2 (zn z1 hf).2
     je jh jf jk hu.1 hu.2
  next=>
   have gb:Q⊆Q':=zSI2 1 Q;let A0:=Q.filter fun s=>({q0D a0,s}:F8)∉M1;let A1:=Q.filter fun s=>
    ({q0D a1,s}:F8)∉M0;let A2:=Q.filter fun s=>({q0D a2,s}:F8)∉M0∧({q0D a2,s}:F8)∉M1;have
    jb:2≤A0.card:=(by
     have:=qK gk (q0D a0) Q (fun h=>ho (gb h));have
    h:=card_filter_add_card_filter_not (s:=Q) (fun
    s=>({q0D a0,s}:F8)∈M1);change _+A0.card=Q.card at h;omega);have km:2≤A1.card:=(by
    have:=qK gf (q0D a1) Q (fun h=>gp (gb h));have h:=card_filter_add_card_filter_not (s:=Q) (fun
     s=>({q0D a1,s}:F8)∈M0);change _+A1.card=Q.card at h;omega)
   have kn:1≤A2.card:= by
    have h:=qS (R:=Q) gf gk (q0D a2) (q0D a2) (fun h=>gj (gb h)) (fun h=>gj (gb h))
    change Q.card-2≤A2.card at h;omega
   by_cases hg:∃ n∈A0,∃ m∈A1,∃ s2∈A2,n≠m∧n≠s2∧m≠s2
   next=>
    obtain⟨n,h0,m,h1,s2,h2,gl,j5,j6⟩:=hg;have g3:=(zMF.1 h0).1;have w:=(zMF.1 h1).1;obtain⟨gv,jw,
     jy⟩:=zMF.1 h2
    rw[←u];exact gx Q Q Q gb gb gb (zIL rfl) (zIL rfl) (zIL rfl) n g3 m w s2 gv gl j5 j6
     (zMU2.not.2 (not_or.2 ⟨by
      rw[zCM];exact(zMF.1 h0).2,
      v u j3 n (gb g3) a0⟩))
     (zMU2.not.2 (not_or.2 ⟨v u j3 m (gb w) a1,by rw[zCM];exact(zMF.1 h1).2⟩))
     (by rw[zCM,zMU2,not_or];exact⟨jw,jy⟩)
     (p (j Q l0 (zIL rfl) gb n g3) g9 (gb g3))
     (p (j Q l1 (zIL rfl) gb m w) g4 (gb w))
     (p (by rw[u];exact(gg s2 gv).2) g2 (gb gv))
   next=>
    obtain⟨x,k1⟩:=zCP.1 (by omega:0<A2.card);have jj:x∈Q:=(zMF.1 k1).1
    have jx:0<(A1.erase x).card:=(by by_cases hm:x∈A1<;>[rw[zCE hm];rw[zEN hm]]<;>omega)
    obtain⟨y,j9⟩:=zCP.1 jx;have j0:y≠x:=(zME.1 j9).1;have jc:y∈Q:=(zMF.1 (zOE j9)).1
    rcases zM1.1 (show ((Q.erase x).erase y).card=1 by
     rw[zCE (zME.2 ⟨j0,jc⟩),zCE jj,jz])
     with⟨z,hj⟩;have hn:z∈(Q.erase x).erase y:=hj▸zS0 z;have jd:z≠y:=(zME.1 hn).1;have jl:z≠x:=
     (zME.1 (zOE hn)).1;have j2:z∈Q:=zOE (zOE hn);have j8:z∉A0:=fun h0=>hg ⟨z,h0,y,zOE j9,x,k1,jd,
     jl,j0⟩
    have k8:x∈A0:= by
     by_contra m3
     have:A0⊆{y}:=fun t ht=>(by
      have kw:t∈Q:=(zMF.1 ht).1;by_contra jp;by_cases jg:t=x<;>[exact m3 (jg▸ht);
       (have:t=z:=zMS.1 (hj▸zME.2 ⟨zMS.not.1 jp,zME.2 ⟨jg,kw⟩⟩);exact j8 (this▸ht))])
     have:=jb.trans ((zCC this).trans (by rw[zCS1]));omega
    have kh:z∉A2:=fun kq=>hg ⟨x,k8,y,zOE j9,z,kq,j0.symm,jl.symm,jd.symm⟩;have kx:({q0D a2,
     z}:F8)∈M0∨({q0D a2,z}:F8)∈M1:=zNN.1 fun h=>kh (zMF.2 ⟨j2,not_or.1 h⟩);have jn:(1:Fin 8)∈Q':=
     zI0 1 Q;have js:∀ t∈Q,(1:Fin 8)≠t:=fun t ht=>(gg t ht).2.symm
    have jq:∀ t∈Q,∀ a:Fin 4,({q0D a,t}:F8)∉M2:=fun t ht a=> by rw[zCM];exact v u j3 t (gb ht) a
    by_cases jo:({1,z}:F8)∉M0∧({1,z}:F8)∉M1
    · rw[←u];exact hd Q gb (zIL rfl) (zIL rfl) jj jc jn (gb j2) j0.symm (js z j2) (js x jj) jl (js y
       jc) jd
       (zMF.1 k8).2 (jq x jj a0) (jq y jc a1)
       (zMF.1 (zOE j9)).2 jo.1 jo.2
    next=>
     have hq:(1:Fin 8)≠q0D a2:=f 1 jn a2 g2;obtain k9|ke:=kx
     · have gz:({1,z}:F8)∉M0:=gh gf hq.symm k9;have h5:({1,z}:F8)∈M1:=zNN.1 fun h=>jo ⟨gz,h⟩;have
        ku:({q0D a0,z}:F8)∉M1:=gh gk (f 1 jn a0 g9) h5;exact(j8 (zMF.2 ⟨j2,ku⟩)).elim
     next=>
      have h5:({1,z}:F8)∉M1:=gh gk hq.symm ke;have gz:({1,z}:F8)∈M0:=zNN.1 fun h=>jo ⟨h,h5⟩;have
       kp:({q0D a1,z}:F8)∉M0:=gh gf (f 1 jn a1 g4) gz;have kk:y∉A0:=fun kz=>hg ⟨y,kz,z,zMF.2 ⟨j2,
       kp⟩,x,k1,jd.symm,j0,jl⟩
      have:A0⊆{x}:=fun t ht=>(by
       by_contra jg;by_cases jp:t=y<;>[exact kk (jp▸ht);
        (have:t=z:=zMS.1 (hj▸zME.2 ⟨jp,zME.2 ⟨zMS.not.1 jg,(zMF.1 ht).1⟩⟩);exact j8 (this▸ht))])
      have:=jb.trans ((zCC this).trans (by rw[zCS1]));omega
 next=>
  have k:Q⊆Q':=zSI2 1 Q;have gp:q0D a1∉Q:=fun h=>f _ (k h) a1 g4 rfl;have gj:q0D a2∉Q:=fun h=>f _
   (k h) a2 g2 rfl;let A2:=Q.filter fun s=>({q0D a2,s}:F8)∉M0;let A1:=Q.filter fun s=>({q0D a1,
   s}:F8)∉M0;have m5:2≤A2.card:=(by
   have hb:=qK gf (q0D a2) Q gj;have hc:=card_filter_add_card_filter_not (s:=Q) (fun s=>({q0D a2,
    s}:F8)∈M0);change _+A2.card=Q.card at hc;omega);have m6:2≤A1.card:=(by
   have hb:=qK gf (q0D a1) Q gp;have hc:=card_filter_add_card_filter_not (s:=Q) (fun s=>({q0D a1,
    s}:F8)∈M0);change _+A1.card=Q.card at hc;omega);obtain⟨s2,kf⟩:=zCP.1 (by omega:0<A2.card)
  have jx:0<(A1.erase s2).card:=(by by_cases hm:s2∈A1<;>[rw[zCE hm];rw[zEN hm]]<;>omega)
  obtain⟨m,jv⟩:=zCP.1 jx;have hr:m≠s2:=(zME.1 jv).1;have gm:s2∈Q:=(zMF.1 kf).1;have gr:m∈Q:=(zMF.1
   (zOE jv)).1;have kt:0<((Q.erase s2).erase m).card:=(by rw[zCE (zME.2 ⟨hr,gr⟩),zCE gm,jz];omega)
  obtain⟨n,jr⟩:=zCP.1 kt;have gn:n∈Q:=zOE (zOE jr)
  exact gx Q Q Q k k k (zIL rfl) (zIL rfl) (zIL rfl) n gn m gr s2 gm (zME.1 jr).1 (zME.1 (zOE jr)).1
   hr
   (zMU2.not.2 (not_or.2 ⟨v kl k7 n (k gn) a0,v k5 j3 n (k gn) a0⟩))
   (zMU2.not.2 (not_or.2 ⟨v k5 j3 m (k gr) a1,by rw[zCM];exact(zMF.1 (zOE jv)).2⟩))
   (zMU2.not.2 (not_or.2 ⟨by
    rw[zCM];exact(zMF.1 kf).2,
    v kl k7 s2 (k gm) a2⟩))
   (p (j Q l0 (zIL rfl) k n gn) g9 (k gn))
   (p (j Q l1 (zIL rfl) k m gr) g4 (k gr))
   (p (j Q l2 (zIL rfl) k s2 gm) g2 (k gm))
open Finset in
private lemma qy (l : Fin 3 → Bool) (a : Fin 3 → Fin 4) (q : Fin 4) (c : zIN a) (h : ∀ i : Fin 3,
 a i ≠ q) (M : Fin 3 → zFS (F8)) (p : ∀ i, q0s (M i)) (r : ∀ i, l i = true → ∀ e ∈ M i,
 (0 : Fin 8) ∈ e) : ∃ e : Fin 3 → F8, (∀ i, (e i).card = 2) ∧ (∀ i j, i ≠ j →
 Disjoint (e i) (e j)) ∧ (∀ i j, i ≠ j → Disjoint (e i) {q0E (l j), q0D (a j)}) ∧ (∀ i j, i ≠ j →
 e i ∉ M j) ∧ (∀ i, e i ≠ {q0E (l i), q0D (a i)}) := by
 have b:∀ σ : Equiv.Perm (Fin 3),((l (σ 0)=false∧l (σ 1)=false)∨(l (σ 1)=true∧l (σ 2)=true))→
  ∃ e:Fin 3→F8,(∀ i,(e i).card=2)∧(∀ i j,i≠j→Disjoint (e i) (e j))∧(∀ i j,i≠j→Disjoint (e i) {q0E (l
   j),q0D (a j)})∧(∀ i j,i≠j→e i∉M j)∧(∀ i,e i≠{q0E (l i),q0D (a i)}):= by
  intro σ m;rcases qk (l (σ 0)) (l (σ 1)) (l (σ 2)) (a (σ 0)) (a (σ 1)) (a (σ 2)) q
   (c.ne (σ.injective.ne (by simp))) (c.ne (σ.injective.ne (by simp)))
   (c.ne (σ.injective.ne (by simp))) (h _) (h _) (h _)
   (M (σ 0)) (M (σ 1)) (M (σ 2)) (p _) (p _) (p _) (r _) (r _) (r _) m
   with⟨e0,e1,e2,c0,c1,c2,d01,d12,d02,x01,x02,x12,x10,x20,x21,m01,m02,n0,m12,m10,n1,m20,m21,n2⟩
  let g:Fin 3→F8:=fun k=>if k=0 then e0 else if k=1 then e1 else e2;refine⟨fun i=>g (σ.symm i),fun
   i=>?_,fun i j d=>?_,fun i j d=>?_,fun i j d=>?_,fun i=>?_⟩
  · dsimp only[g];split_ifs<;>assumption
  · have f : σ.symm i≠σ.symm j:=σ.symm.injective.ne d
    rcases(show σ.symm i=0∨σ.symm i=1∨σ.symm i=2 by
     have:=(σ.symm i).2;simp only[zFX];omega) with hi|hi|hi <;>
     rcases(show σ.symm j=0∨σ.symm j=1∨σ.symm j=2 by
      have:=(σ.symm j).2;simp only[zFX];omega) with hj|hj|hj <;>
     simp only[hi,hj,g] at f ⊢ <;>
     (first
      | exact(f rfl).elim | exact d01 | exact d01.symm | exact d02 | exact d02.symm
      | exact d12 | exact d12.symm)
  · have f : σ.symm i≠σ.symm j:=σ.symm.injective.ne d;rw[←σ.apply_symm_apply j]
    rcases(show σ.symm i=0∨σ.symm i=1∨σ.symm i=2 by
     have:=(σ.symm i).2;simp only[zFX];omega) with hi|hi|hi <;>
     rcases(show σ.symm j=0∨σ.symm j=1∨σ.symm j=2 by
      have:=(σ.symm j).2;simp only[zFX];omega) with hj|hj|hj <;>
     simp only[hi,hj,g] at f ⊢<;>(first | exact(f rfl).elim | simp_all)
  · have f : σ.symm i≠σ.symm j:=σ.symm.injective.ne d;rw[←σ.apply_symm_apply j]
    rcases(show σ.symm i=0∨σ.symm i=1∨σ.symm i=2 by
     have:=(σ.symm i).2;simp only[zFX];omega) with hi|hi|hi <;>
     rcases(show σ.symm j=0∨σ.symm j=1∨σ.symm j=2 by
      have:=(σ.symm j).2;simp only[zFX];omega) with hj|hj|hj <;>
     simp only[hi,hj,g] at f ⊢<;>(first | exact(f rfl).elim | simp_all)
  · rw[←σ.apply_symm_apply i]
    rcases(show σ.symm i=0∨σ.symm i=1∨σ.symm i=2 by
     have:=(σ.symm i).2;simp only[zFX];omega) with hi|hi|hi <;>
     simp[hi,g,n0,n1,n2]
 cases t:l 0<;>cases n:l 1<;>cases u:l 2
 · exact b 1 (zIL ⟨t,n⟩)
 · exact b 1 (zIL ⟨t,n⟩)
 · exact b (Equiv.swap 1 2) (zIL ⟨by
    rwa[Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)],by rwa[Equiv.swap_apply_left]⟩)
 · exact b 1 (zIR ⟨n,u⟩)
 · exact b (Equiv.swap 0 2) (zIL ⟨by
    rwa[Equiv.swap_apply_left],
    by rwa[Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]⟩)
 · exact b (Equiv.swap 0 1) (zIR ⟨by
    rwa[Equiv.swap_apply_right],
    by rwa[Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]⟩)
 · exact b (Equiv.swap 0 2) (zIR ⟨by
    rwa[Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)],by rwa[Equiv.swap_apply_right]⟩)
 · exact b 1 (zIR ⟨n,u⟩)
private lemma q9v {V : Type*} {v0 v1 v2 : V} (pt : v0 ≠ v1) (ph : v0 ≠ v2) (pp : v1 ≠ v2) :
 zIN (fun i : Fin 3=> if i = 0 then v0 else if i = 1 then v1 else v2) := fun i j h=> by
 fin_cases i <;> fin_cases j <;> dsimp at h <;> first
  | rfl | exact (pt h).elim | exact (ph h).elim | exact (pp h).elim
  | exact (pt h.symm).elim | exact (ph h.symm).elim | exact (pp h.symm).elim
private lemma q9g {V : Type*} {v : Fin 3 → V} (jj : zIN v) :
 ∀ i j : Fin 3, v j ∈ (if i = 0 then s(v 1, v 2) else if i = 1 then s(v 2, v 0) else s(v 0, v 1)) ↔
  j ≠ i := fun i j=> by
 fin_cases i <;> fin_cases j <;> simp [jj.eq_iff]
private lemma q9f {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
 ∀ i : Fin 3, P i | ⟨0, _⟩=> h0 | ⟨1, _⟩=> h1 | ⟨2, _⟩=> h2
private lemma q9j {V : Type*} [zDQ V] {v0 v1 v2 x y : V} (j5 : x ≠ y)
 (hx : x ∈ ({v0, v1, v2} : zFS V))
 (hy : y ∈ ({v0, v1, v2} : zFS V)) :
 s(x, y) = s(v1, v2) ∨ s(x, y) = s(v2, v0) ∨ s(x, y) = s(v0, v1) := by
 simp only [zMI, zMS] at hx hy
 rcases hx with rfl|rfl | rfl <;> rcases hy with rfl|rfl | rfl <;> (first
  | exact (j5 rfl).elim | exact zIL rfl | exact zIL zSW | exact zIR (zIL rfl)
  | exact zIR (zIL zSW) | exact zIR (zIR rfl) | exact zIR (zIR zSW))
open Finset in
private lemma q9m {α : Type*} (g3 : Fin 3 → Option α) (gd : α → Fin 4)
 (gu : ∀ i j e1 e2, i ≠ j → g3 i = some e1 → g3 j = some e2 → gd e1 ≠ gd e2) :
 ∃ (a : Fin 3 → Fin 4) (q : Fin 4), zIN a ∧ (∀ i, a i ≠ q) ∧ ∀ i e, g3 i = some e → a i = gd e :=
 by
 have jh:∀(U:zFS (Fin 4)),U.card≤3→∃ c:Fin 4,c∉U:=fun U hU=> by
  rcases zCP.1 (show 0<(univ\U).card by
   rw[zCD2 (zSU U),zCU,zFF];omega)
   with⟨c,hc⟩;exact⟨c,(zMD.1 hc).2⟩
 let mi:zFS (Fin 4):=((g3 1).elim ∅ fun e=>{gd e})∪ ((g3 2).elim ∅ fun e=>{gd e});have
  rs:mi.card≤2:=(zKL _ _).trans (by cases g3 1<;>cases g3 2<;>simp)
 obtain⟨a0,pl,m5⟩:∃ a0:Fin 4,(∀ e,g3 0=some e→ a0=gd e)∧a0∉mi:= by
  cases h0:g3 0 with
  | some e=>
    refine⟨gd e,fun _ h=> by cases h;rfl,fun hm=>?_⟩;obtain g|g:=zMU2.1 hm
    · cases h1:g3 1 with
      | none=>simp[h1] at g
      | some e'=>exact gu 0 1 e e' (by simp) h0 h1 (by simpa[h1] using g)
    · cases h2:g3 2 with
      | none=>simp[h2] at g
      | some e'=>exact gu 0 2 e e' (by simp) h0 h2 (by simpa[h2] using g)
  | none=>rcases jh mi (by omega) with⟨c,hc⟩;exact⟨c,fun _ h=> by simp at h,hc⟩
 let S2:zFS (Fin 4):=insert a0 ((g3 2).elim ∅ fun e=>{gd e});have t2:S2.card≤2:=(zCL _ _).trans
  (by cases g3 2<;>simp)
 obtain⟨a1,pz,k9⟩:∃ a1:Fin 4,(∀ e,g3 1=some e→ a1=gd e)∧a1∉S2:= by
  cases h1:g3 1 with
  | some e=>
    refine⟨gd e,fun _ h=> by cases h;rfl,fun hm=>?_⟩;obtain g|g:=zMI.1 hm
    · exact m5 (zUL2 _ (by simp[h1,g.symm]))
    · cases h2:g3 2 with
      | none=>simp[h2] at g
      | some e'=>exact gu 1 2 e e' (by simp) h1 h2 (by simpa[h2] using g)
  | none=>rcases jh S2 (by omega) with⟨c,hc⟩;exact⟨c,fun _ h=> by simp at h,hc⟩
 obtain⟨a2,p9,k8⟩:∃ a2:Fin 4,(∀ e,g3 2=some e→ a2=gd e)∧a2∉({a0,a1}:zFS (Fin 4)):= by
  cases h2:g3 2 with
  | some e=>
    refine⟨gd e,fun _ h=> by cases h;rfl,fun hm=>?_⟩;simp only[zMI,zMS] at hm;obtain g|g:=hm
    · exact m5 (zUR2 _ (by simp[h2,g.symm]))
    · exact k9 (zI1 (by simp[h2,g.symm]))
  | none=>
    rcases jh {a0,a1} (by have:=zCL a0 {a1};simp at this ⊢;omega)
     with⟨c,hc⟩;exact⟨c,fun _ h=> by simp at h,hc⟩
 rcases jh {a0,a1,a2} (by
  refine(zCL _ _).trans (zAR ?_ 1)
  exact(zCL _ _).trans (by simp)) with⟨q,hq⟩;simp only[S2,zMI,zMS,not_or] at k9 k8 hq;let a:Fin
  3→Fin 4:=fun i=>if i=0 then a0 else if i=1 then a1 else a2;have kn:a0≠a1:=zNY2 k9.1;have
  ko:a0≠a2:=zNY2 k8.1;have kj:a1≠a2:=zNY2 k8.2
 exact⟨a,q,q9v kn ko kj,
  q9f (zNY2 hq.1) (zNY2 hq.2.1) (zNY2 hq.2.2),q9f pl pz p9⟩
open Finset SimpleGraph in
private lemma q9 {V : Type*} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj] (k1 : ∀ v : V, G.degree v = 2 ∨
 G.degree v = 3) (kr : ∀ u v : V, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v =
 2)) (mm : zCW G) (_ : zKF G) (jz : ∀ w z u v : V, u ≠ v → ¬ (G.Adj w z ∧ G.Adj u w ∧ G.Adj u z ∧
 G.Adj v w ∧ G.Adj v z)) : ∃ f : zS2 V → F8, z2T G 8 f := by
 classical
 let t:V→zFS V:=fun v=>insert v (univ.filter fun u:V=>G.Adj v u∧∃ w:V,G.Adj v w∧G.Adj u w);let p:V→
  Prop:=fun v=>∃ a b:V,G.Adj v a∧G.Adj v b∧G.Adj a b
 have j3:∀ v:V,G.degree v=3→p v:=fun v hv=> by
  rw[←zCD] at hv;obtain⟨a,b,c,gn,rn,ri,he⟩:=zC3.1 hv;have ha:G.Adj v a:=(zNF G v a).1
   (by rw[he];simp);have hb:G.Adj v b:=(zNF G v b).1 (by rw[he];simp);have hc:G.Adj v c:=(zNF G v
   c).1 (by rw[he];simp);by_contra mp;exact mm ⟨v,a,b,c,gn,rn,ri,ha,hb,hc,fun h=>mp ⟨a,b,ha,hb,h⟩,
   fun h=>mp ⟨a,c,ha,hc,h⟩,fun h=>mp ⟨b,c,hb,hc,h⟩⟩
 have gb:∀ v a b:V,G.Adj v a→G.Adj v b→G.Adj a b→t v={v,a,b}∧(t v).card=3∧
  ∀ x∈({v,a,b}:zFS V),∀ y∈({v,a,b}:zFS V),x≠y→G.Adj x y:= by
  intro v a b gx gy gn
  have kh:∀ x∈({v,a,b}:zFS V),∀ y∈({v,a,b}:zFS V),x≠y→G.Adj x y:= by
   intro x hx y hy j5;simp only[zMI,zMS] at hx hy
   rcases hx with rfl|rfl|rfl<;>rcases hy with rfl|rfl|rfl <;>
    first | exact(j5 rfl).elim | assumption | exact gx.symm | exact gy.symm | exact gn.symm
  have ja:t v⊆{v,a,b}:=fun u hu=> by
   obtain rfl|hu':=zMI.1 hu
   · simp
   next=>
    obtain⟨p0,w,t3,mn⟩:=(zMF.1 hu').2;by_contra kl;simp only[zMI,zMS,not_or] at kl
    have ki:w=a∨w=b:= by
     by_contra mj;rw[not_or] at mj
     have h4:({a,b,u,w}:zFS V)⊆zNB G v:=fun z hz=> by
      simp only[zMI,zMS] at hz
      rcases hz with rfl|rfl|rfl|rfl<;>exact(zNF G v _).2 (by assumption)
     have mt:({a,b,u,w}:zFS V).card=4:= by
      rw[zCI (by simp[gn.ne,zNY2 kl.2.1,zNY2 mj.1]),
       zCI (by simp[zNY2 kl.2.2,zNY2 mj.2]),
       zCR mn.ne]
     have:=k1 v;rw[←zCD] at this;have:=mt▸zCC h4;omega
    obtain ki|ki:=ki<;>[exact jz v a b u (zNY2 kl.2.2) ⟨gx,gy.symm,gn.symm,p0.symm,ki▸mn⟩;
     exact jz v b a u (zNY2 kl.2.1) ⟨gy,gx.symm,gn,p0.symm,ki▸mn⟩]
  have p3:({v,a,b}:zFS V)⊆t v:=fun u hu=> by
   simp only[zMI,zMS] at hu;obtain rfl|rfl|rfl:=hu<;>[exact zI0 u _;
    exact zI1 (zMF.2 ⟨zMU u,gx,b,gy,gn⟩);exact zI1 (zMF.2 ⟨zMU u,gy,a,gx,gn.symm⟩)]
  have jd:=Subset.antisymm ja p3;refine⟨jd,?_,kh⟩;rw[jd,zCI (by simp[gx.ne,gy.ne]),zCR gn.ne]
 have g7:∀{u v:V},p v→u∈t v→t u=t v:= by
  rintro u v ⟨a,b,gx,gy,gn⟩ hu;rw[(gb v a b gx gy gn).1] at hu ⊢;simp only[zMI,zMS] at hu;obtain
   rfl|rfl|rfl:=hu
  · exact(gb u a b gx gy gn).1
  · rw[(gb u v b gx.symm gn gy).1,insert_comm u v {b}]
  · rw[(gb u v a gy.symm gn.symm gx).1];ext x
    simp only[zMI,zMS];exact⟨fun h=>h.elim (zIR∘zIR) (Or.imp_right zIL),
     fun h=>h.elim (zIR∘zIL) fun h=>h.elim (zIR∘zIR) zIL⟩
 have h5:∀ u v:V,t u=t v↔(p u∧p v∧u∈t v)∨(¬p u∧¬p v∧u=v):=fun u v=> by
  have jk:∀ x:V,¬p x→t x={x}:=fun x hx=>
   Subset.antisymm (fun y hy=>(zMI.1 hy).elim (fun h=>zMS.2 h) fun h=>(hx ⟨y,(zMF.1
    h).2.2.choose,(zMF.1 h).2.1,(zMF.1 h).2.2.choose_spec.1,(zMF.1 h).2.2.choose_spec.2⟩).elim)
    (singleton_subset_iff.2 (zI0 x _));constructor
  next=>
   intro h
   by_cases hu:p u<;>by_cases hv:p v
   · exact zIL ⟨hu,hv,h▸zI0 u _⟩
   · obtain⟨a,b,h1,h2,h3⟩:=hu;have:=zCA Finset.card h;rw[(gb u a b h1 h2 h3).2.1,jk v hv,
      zCS1] at this;omega
   · obtain⟨a,b,h1,h2,h3⟩:=hv;have:=zCA Finset.card h;rw[(gb v a b h1 h2 h3).2.1,jk u hu,
      zCS1] at this;omega
   · rw[jk u hu,jk v hv,singleton_inj] at h;exact zIR ⟨hu,hv,h⟩
  · rintro(⟨_,hv,hm⟩|⟨_,_,rfl⟩)
    · exact g7 hv hm
    · rfl
 let g0:V→zFS V:=t;let r:zFS (zS2 V):=G.edgeFinset.filter fun e=>¬(Sym2.lift ⟨fun u v=>g0 u=g0 v,
  fun u v=>propext eq_comm⟩ e);let g4:={e:zS2 V // e∈r};let M:zLM (zFS V) g4:={
  inc:=fun e=>e.1.map g0
  loopless:=fun e hd=> by
   obtain⟨⟨u,v⟩,mo⟩:=zMK e.1;have hm:=(zMF.1 e.2).2
   rw[←mo] at hd hm;change (Sym2.map g0 s(u,v)).IsDiag at hd;rw[zMM,zKD] at hd;exact hm hd }
 have g8:∀{u v:V},s(u,v)∈r↔G.Adj u v∧g0 u≠g0 v:= by
  intro u v;simp only[r,zMF,mem_edgeFinset,mem_edgeSet,Sym2.lift_mk]
 have gr:∀ v:V,p v→(univ.filter fun e:g4=>v∈e.1).card≤1:= by
  rintro v ⟨a,b,gx,gy,gn⟩;have kz:=(gb v a b gx gy gn).1;refine zCL1.2 fun e1 h1 e2 h2=>zSX ?_
  have kc:v∈e1.1:=(zMF.1 h1).2;have kk:v∈e2.1:=(zMF.1 h2).2;let u1:=zMO2 kc;let u2:=zMO2 kk;have
   p1:s(v,u1)=e1.1:=zOS kc;have p2:s(v,u2)=e2.1:=zOS kk;obtain⟨t4,px⟩:=g8.1 (p1.symm▸e1.2)
  obtain⟨t1,qm⟩:=g8.1 (p2.symm▸e2.2);have ma:u1≠a∧u1≠b:=⟨fun h=>px (g7 ⟨a,b,gx,gy,gn⟩
   (by rw[kz,h];simp)).symm,fun h=>px (g7 ⟨a,b,gx,gy,gn⟩
   (by rw[kz,h];simp)).symm⟩;have mb:u2≠a∧u2≠b:=⟨fun h=>qm (g7 ⟨a,b,gx,gy,gn⟩
   (by rw[kz,h];simp)).symm,fun h=>qm (g7 ⟨a,b,gx,gy,gn⟩
   (by rw[kz,h];simp)).symm⟩;by_contra gl;have q1:u1≠u2:=fun h=>gl (by rw[←p1,← p2,h])
  have h4:({a,b,u1,u2}:zFS V)⊆zNB G v:=fun z hz=> by
   simp only[zMI,zMS] at hz
   rcases hz with rfl|rfl|rfl|rfl<;>exact(zNF G v _).2 (by assumption)
  have mt:({a,b,u1,u2}:zFS V).card=4:= by
   rw[zCI (by simp[gn.ne,ma.1.symm,mb.1.symm]),
    zCI (by simp[ma.2.symm,mb.2.symm]),zCR q1]
  have:=k1 v;rw[←zCD] at this;have:=mt▸zCC h4;omega
 have mc:∀ S:zFS V,zDG M S≤3:=fun S=> by
  by_cases jm:∃ v:V,g0 v=S
  next=>
   obtain⟨v,rfl⟩:=jm
   have ja:(univ.filter fun e:g4=>g0 v∈M.inc e)⊆
    (g0 v).biUnion fun x=>univ.filter fun e:g4=>x∈e.1:=fun e he=> by
    obtain⟨x,gw,rh⟩:=zMP.1 (zMF.1 he).2;exact zMB.2 ⟨x,rh▸zI0 x _,zMF.2 ⟨zMU e,gw⟩⟩
   by_cases hv:p v
   next=>
    obtain⟨a,b,h1,h2,h3⟩:=hv
    refine(zCC ja).trans (zBL.trans ?_)
    have rj : ∑ x ∈ g0 v, (univ.filter fun e:g4=>x ∈ e.1).card≤
     ∑ _x ∈ g0 v, 1 :=sum_le_sum fun x hx=>
     gr x (by
      have:g0 x=g0 v:=g7 ⟨a,b,h1,h2,h3⟩ hx
      exact((h5 x v).1 this).elim And.left fun g=>(g.2.1 ⟨a,b,h1,h2,h3⟩).elim);refine rj.trans
     ?_;rw[zSC3,zSM2,mul_one,(gb v a b h1 h2 h3).2.1]
   next=>
    have hs:g0 v={v}:= by
     ext x;exact⟨fun hx=>zMS.2 (((h5 x v).1 (by
      rcases zMI.1 hx with rfl|h'
      · rfl
      · exact(hv ⟨x,_,(zMF.1 h').2.1,(zMF.1 h').2.2.choose_spec.1,(zMF.1
         h').2.2.choose_spec.2⟩).elim)).resolve_left
      (fun g=>hv g.2.1)).2.2,fun hx=> by rw[zMS.1 hx];exact zI0 v _⟩
    have r4:G.degree v=2:=(k1 v).resolve_right fun h3=>hv (j3 v h3)
    refine(zCC ja).trans ?_
    simp only[hs,singleton_biUnion];have ju:(univ.filter fun e:g4=>v∈e.1).card≤(zNB G v).card:=
     card_le_card_of_injOn (fun e=>if h:v∈e.1 then zMO2 h else v) (fun e he=> by
      have kd:v∈e.1:=(zMF.1 (zMC.1 he)).2;simp only[zD1 kd,zMC,zNF]
      exact G.mem_edgeSet.1 ((zOS kd).symm ▸mem_edgeFinset.1 (zMF.1 e.2).1))
      (fun e1 h1 e2 h2 jd=> by
       have kc:v∈e1.1:=(zMF.1 (zMC.1 h1)).2;have kk:v∈e2.1:=(zMF.1 (zMC.1 h2)).2
       simp only[zD1 kc,zD1 kk] at jd
       exact zSX (by rw[←zOS kc,← zOS kk,jd]));rw[zCD,r4] at ju;omega
  · refine Nat.le_trans (Nat.le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 ?_))) (Nat.zero_le 3)
    intro e _ hm;rcases zMP.1 hm with⟨v,_,hv⟩;exact jm ⟨v,hv⟩
 obtain⟨gd,ht⟩:=q8 M mc;have hl:∀ x:V,¬p x→G.degree x=2:=fun x hx=>(k1 x).resolve_right fun h=>hx
  (j3 x h)
 have jy:∀ e:g4,∀ x∈e.1,∀ y∈e.1,x≠y→¬(¬p x∧¬p y):=fun e x hx y hy j5 ⟨h1,h2⟩=> by
  have hp:e.1=s(x,y):= by
   obtain⟨⟨a,b⟩,gn⟩:=zMK e.1;rw[←gn] at hx hy ⊢
   rcases zSM.1 hx with rfl|rfl<;>rcases zSM.1 hy with rfl|rfl
   · exact(j5 rfl).elim
   · rfl
   · exact zSW
   · exact(j5 rfl).elim
  exact kr x y (g8.1 (hp▸e.2)).1 ⟨hl x h1,hl y h2⟩
 let h9:V→Option g4:=fun x=>if hx:∃ e:g4,¬p x∧x∈e.1 then some (zCH hx) else none;let ld:g4→Bool:=
  fun e=>if ∃ x:V,¬p x∧x∈e.1∧h9 x≠some e then true else false
 have jb:∀ x:V,¬p x→∀ e1 e2:g4,e1≠e2→x∈e1.1→x∈e2.1→ ld e1≠ld e2:=fun x hx e1 e2 gl h1 h2=> by
  have jm:∃ e:g4,¬p x∧x∈e.1:=⟨e1,hx,h1⟩;let e0:=zCH jm;have k6:h9 x=some e0:=zD1 jm;have kq:∀(e:g4),
   x∈e.1→∀ y:V,¬p y→y∈e.1→y=x:=fun e gw y hy jo=>zNN.1 fun r5=>jy e y jo x gw r5 ⟨hy,hx⟩
  have hk:∀ e:g4,x∈e.1→(ld e=true↔e≠e0):=fun e gw=> by
   simp only[ld,ite_eq_left_iff];constructor
   · intro h he;subst he;exact Bool.false_ne_true (h fun ⟨y,hy,jo,rp⟩=>rp
      (by rw[kq e0 gw y hy jo,k6]))
   · intro py hn;exact(hn ⟨x,hx,gw,by rw[k6];exact fun h=>py (Option.some.inj h).symm⟩).elim
  by_cases kx:e1=e0
  · have l1:ld e1=false:=Bool.eq_false_iff.2 fun h=>(hk e1 h1).1 h kx;have l2:ld e2=true:=(hk e2
     h2).2 (kx▸gl.symm);rw[l1,l2];simp
  · have l1:ld e1=true:=(hk e1 h1).2 kx
    have pa:e2=e0:= by
     have ru:x∈e0.1:=(zCS jm).2;by_contra rl;have h3:({e0,e1,e2}:zFS g4).card=3:=
      (by rw[zCI (by simp[zNY2 kx,zNY2 rl]),zCR gl])
     have ja:({e0,e1,e2}:zFS g4)⊆univ.filter fun e:g4=>x∈e.1:= by
      intro e he;simp only[zMI,zMS] at he
      rcases he with rfl|rfl|rfl<;>exact zMF.2 ⟨zMU _,by assumption⟩
     have ju:(univ.filter fun e:g4=>x∈e.1).card≤(zNB G x).card:=
      card_le_card_of_injOn (fun e=>if h:x∈e.1 then zMO2 h else x) (fun e he=> by
       have gw:x∈e.1:=(zMF.1 (zMC.1 he)).2;simp only[zD1 gw,zMC,zNF]
       exact G.mem_edgeSet.1 ((zOS gw).symm ▸mem_edgeFinset.1 (zMF.1 e.2).1))
       (fun a ha b hb hq=> by
        have pw:x∈a.1:=(zMF.1 (zMC.1 ha)).2;have ps:x∈b.1:=(zMF.1 (zMC.1 hb)).2
        simp only[zD1 pw,zD1 ps] at hq
        exact zSX (by rw[←zOS pw,← zOS ps,hq]));rw[zCD,hl x hx] at ju;have:=(h3▸zCC ja).trans
      ju;omega
    have l2:ld e2=false:=Bool.eq_false_iff.2 fun h=>(hk e2 h2).1 h pa;rw[l1,l2];simp
 let j0:g4→F8:=fun e=>{q0E (ld e),q0D (gd e)};have ka:∀ e:g4,(j0 e).card=2:=fun e=>zCR
  (by cases ld e<;>simp[q0E,q0D,zFX]<;>omega);let j7:zFS (zFS V):=(univ.filter p).image t
 have gh:∀ T∈j7,T.card=3∧(∀ x∈T,p x∧t x=T)∧(∀ x∈T,∀ y∈T,x≠y→G.Adj x y):=fun T hT=> by
  obtain⟨v,hv,rfl⟩:=zMG.1 hT;obtain⟨a,b,h1,h2,h3⟩:=(zMF.1 hv).2;obtain⟨he,hc,kh⟩:=gb v a b h1 h2 h3
  refine⟨hc,fun x hx=>?_,fun x hx y hy=>kh x (he▸hx) y (he▸hy)⟩;have hs:=g7 ⟨a,b,h1,h2,h3⟩ hx
  exact⟨((h5 x v).1 hs).elim And.left fun g=>(g.2.1 ⟨a,b,h1,h2,h3⟩).elim,hs⟩
 have hf:∀{e:zS2 V},e∈G.edgeSet→e∉r→∃! T:zFS V,T∈j7∧∀ x∈e,x∈T:= by
  intro e he gl;obtain⟨⟨u,v⟩,rfl⟩:=zMK e;have hadj:G.Adj u v:=G.mem_edgeSet.1 he;have je:t u=t v:=
   zNN.1 fun h=>gl (g8.2 ⟨hadj,h⟩);obtain⟨hu,_,mo⟩|⟨_,_,rfl⟩:=(h5 u v).1 je
  · refine⟨t v,⟨je▸zIG t (zMF.2 ⟨zMU u,hu⟩),fun x hx=>(zSM.1 hx).elim (fun h=>h▸mo) (fun h=>h▸zI0 v
     _)⟩,fun T' ⟨hT',hm⟩=>((gh T' hT').2.1 v (hm v (zSR u v))).2.symm⟩
  · exact(hadj.ne rfl).elim
 have p5:∀(n:ℕ) (S:zFS (zFS V)),S⊆j7→S.card=n→∃ f:zS2 V→F8,(∀ e:g4,f e.1=j0 e)∧
  (∀ e:zS2 V,(he:e∈r∨∃ T∈S,e∈G.edgeSet∧∀ x∈e,x∈T)→(f e).card=2)∧(∀ e1 e2:zS2 V,(e1∈r∨∃
   T∈S,e1∈G.edgeSet∧∀ x∈e1,x∈T)→(e2∈r∨∃ T∈S,e2∈G.edgeSet∧∀ x∈e2,x∈T)→e1≠e2→(∃
   x:V,x∈e1∧x∈e2)→Disjoint (f e1) (f e2))∧
  (∀ e1 e2 e:zS2 V,(e1∈r∨∃ T∈S,e1∈G.edgeSet∧∀ x∈e1,x∈T)→(e2∈r∨∃ T∈S,e2∈G.edgeSet∧∀ x∈e2,x∈T)→
   e∈G.edgeSet→e1≠e2→(∃ x:V,x∈e1∧x∈e)→(∃ y:V,y∈e∧y∈e2)→f e1≠f e2):= by
  intro n;induction n with
  | zero=>
    intro S _ h0;rw[card_eq_zero.1 h0];let f:zS2 V→F8:=fun e=>if h:e∈r then j0 ⟨e,h⟩ else ∅;have
     jn:∀{e},(e∈r∨∃ T∈(∅:zFS (zFS V)),e∈G.edgeSet∧∀ x∈e,x∈T)→e∈r:=fun h=>h.resolve_right fun
     ⟨_,hm,_⟩=>zNE _ hm;refine⟨f,fun e=>zD1 e.2,fun e he=> by simp only[f,zD1 (jn he)];exact ka _,
     fun e1 e2 h1 h2 gl ⟨x,h6,jt⟩=>?_,fun e1 e2 e h1 h2 he gl ⟨x,h6,gw⟩ ⟨y,jo,j1⟩=>?_⟩
    next=>
     have m1:=jn h1;have m2:=jn h2;simp only[f,zD1 m1,zD1 m2,j0];have h7:(⟨e1,m1⟩:g4)≠⟨e2,m2⟩:=fun
      h=>gl (zCA Subtype.val h)
     by_cases hx:p x
     · have:=zCL1.1 (gr x hx) ⟨e1,m1⟩ (zMF.2 ⟨zMU _,h6⟩) ⟨e2,m2⟩ (zMF.2 ⟨zMU _,jt⟩);exact(h7
        this).elim
     next=>
      have rt:=jb x hx ⟨e1,m1⟩ ⟨e2,m2⟩ h7 h6 jt;have ml:=ht h7 ⟨g0 x,zMP.2 ⟨x,h6,rfl⟩,zMP.2 ⟨x,jt,
       rfl⟩⟩;rw[zDL];intro c pu pc;simp only[zMI,zMS] at pu pc
      rcases pu with rfl|rfl<;>rcases pc with h|h
      · cases h1b:ld ⟨e1,m1⟩<;>cases h2b:ld ⟨e2,m2⟩ <;>simp_all[q0E,zFX]
      · cases hb:ld ⟨e1,m1⟩<;>(rw[hb] at h;have hv:=zCA Fin.val h;dsimp[q0E,q0D] at hv;omega)
      · cases hb:ld ⟨e2,m2⟩<;>(rw[hb] at h;have hv:=zCA Fin.val h;dsimp[q0E,q0D] at hv;omega)
      · exact ml (zFE (by simp[q0D,zFX] at h;omega))
    next=>
     have m1:=jn h1;have m2:=jn h2;simp only[f,zD1 m1,zD1 m2,j0];have h7:(⟨e1,m1⟩:g4)≠⟨e2,m2⟩:=fun
      h=>gl (zCA Subtype.val h)
     have ml:gd ⟨e1,m1⟩≠gd ⟨e2,m2⟩:= by
      by_cases j5:x=y
      · exact ht h7 ⟨g0 x,zMP.2 ⟨x,h6,rfl⟩,zMP.2 ⟨y,j1,zCA g0 j5.symm⟩⟩
      next=>
       have k4:e=s(x,y):= by
        obtain⟨⟨a,b⟩,rfl⟩:=zMK e
        rcases zSM.1 gw with rfl|rfl<;>rcases zSM.1 jo with rfl|rfl
        · exact(j5 rfl).elim
        · rfl
        · exact zSW
        · exact(j5 rfl).elim
       by_cases gp:e∈r
       next=>
        by_cases hx:p x
        · have rq:=zCA Subtype.val (zCL1.1 (gr x hx) ⟨e1,m1⟩ (zMF.2 ⟨zMU _,h6⟩) ⟨e,gp⟩ (zMF.2 ⟨zMU
           _,gw⟩));exact ht h7 ⟨g0 y,zMP.2 ⟨y,rq.symm▸jo,rfl⟩,zMP.2 ⟨y,j1,rfl⟩⟩
        · have hy:p y:=zNN.1 fun hy=>jy ⟨e,gp⟩ x gw y jo j5 ⟨hx,hy⟩;have rk:=zCA Subtype.val
           (zCL1.1 (gr y hy) ⟨e2,m2⟩ (zMF.2 ⟨zMU _,j1⟩) ⟨e,gp⟩ (zMF.2 ⟨zMU _,jo⟩));exact ht h7 ⟨g0
           x,zMP.2 ⟨x,h6,rfl⟩,zMP.2 ⟨x,rk.symm▸gw,rfl⟩⟩
       · have je:g0 x=g0 y:=zNN.1 fun h=>gp (k4▸g8.2 ⟨G.mem_edgeSet.1 (k4▸he),h⟩);exact ht h7 ⟨g0 x,
          zMP.2 ⟨x,h6,rfl⟩,je▸zMP.2 ⟨y,j1,rfl⟩⟩
     intro pm;have hm:q0D (gd ⟨e1,m1⟩)∈({q0E (ld ⟨e2,m2⟩),q0D (gd ⟨e2,m2⟩)} : F8):=pm▸zI1 (zS0 _)
     simp only[zMI,zMS] at hm;obtain h|h:=hm
     · cases hb:ld ⟨e2,m2⟩<;>(rw[hb] at h;have hv:=zCA Fin.val h;dsimp[q0E,q0D] at hv;omega)
     · exact ml (zFE (by simp[q0D,zFX] at h;omega))
  | succ m ih=>
    intro S hSt hSc;obtain⟨T,p7⟩:=zCP.1 (by omega:0<S.card);let S':=S.erase T
    rcases ih S' ((zEB T S).trans hSt) (by rw[zCE p7,hSc];rfl)
     with⟨f,ji,kw,k0,kb⟩;have pq:T∈j7:=hSt p7;obtain⟨rb,gv,mv⟩:=gh T pq;obtain⟨v0,v1,v2,pt,ph,pp,
     mg⟩:=zC3.1 rb;let v:Fin 3→V:=fun i=>if i=0 then v0 else if i=1 then v1 else v2
    have h8:∀ i:Fin 3,v i∈T:=q9f (by simp[v,mg]) (by simp[v,mg]) (by simp[v,mg])
    have jj:zIN v:=q9v pt ph pp
    let g3:Fin 3→Option g4:=fun i=>if h:∃ e:g4,v i∈e.1 then some (zCH h) else none
    have g5:∀ i e,g3 i=some e→v i∈e.1:=fun i e h=> by
     dsimp only[g3] at h;split_ifs at h with hx
     · cases h;exact zCS hx
    have j4:∀ i (e:g4),v i∈e.1→ g3 i=some e:=fun i e kd=> by
     have hx:∃ e':g4,v i∈e'.1:=⟨e,kd⟩;simp only[g3,zD1 hx,Option.some.injEq];exact zCL1.1 (gr (v i)
      (gv (v i) (h8 i)).1) _ (zMF.2 ⟨zMU _,zCS hx⟩) e (zMF.2 ⟨zMU e,kd⟩)
    have gu:∀ i j e1 e2,i≠j→ g3 i=some e1→ g3 j=some e2→ gd e1≠gd e2:=fun i j e1 e2 ky h1 h2=> by
     have gl:e1≠e2:=fun he=> by
      subst he;have p1:=g5 i e1 h1;have p2:=g5 j e1 h2
      have k4:e1.1=s(v i,v j):= by
       obtain⟨⟨a,b⟩,hab'⟩:=zMK e1.1;change s(a,b)=e1.1 at hab';rw[←hab'] at p1 p2 ⊢
       rcases zSM.1 p1 with g1|g1<;>rcases zSM.1 p2 with g2|g2
       · exact(jj.ne ky (g1.trans g2.symm)).elim
       · rw[g1,g2]
       · rw[g1,g2,zSW]
       · exact(jj.ne ky (g1.trans g2.symm)).elim
      exact(g8.1 (k4▸e1.2)).2 ((gv (v i) (h8 i)).2.trans (gv (v j) (h8 j)).2.symm)
     exact ht gl ⟨T,(gv (v i) (h8 i)).2▸zMP.2 ⟨v i,g5 i e1 h1,rfl⟩,(gv (v j) (h8 j)).2▸zMP.2 ⟨v j,g5
      j e2 h2,rfl⟩⟩
    obtain⟨a,q,mq,rc,kp⟩:=q9m g3 gd gu
    let l:Fin 3→Bool:=fun i=>match g3 i with | some e=>ld e | none=>false
    let j9:zS2 V→Prop:=fun d=>d∈r∨∃ T'∈S',d∈G.edgeSet∧∀ x∈d,x∈T'
    let Mi:Fin 3→zFS (F8):=fun i=>(g3 i).elim ∅ fun e=>
     if hv:v i∈e.1 then (G.edgeFinset.filter fun d=>j9 d∧d≠e.1∧zMO2 hv∈d).image f else ∅
    have r9:∀ i,q0s (Mi i):=fun i=> by
     cases h:g3 i with
     | none=>simp only[Mi,h,Option.elim_none];exact⟨fun _ m=>(zNE _ m).elim,fun _ m=>(zNE _ m).elim⟩
     | some e=>
       simp only[Mi,h,Option.elim_some,dif_pos (g5 i e h)]
       refine⟨fun c hc=>?_,fun c1 h1 c2 h2 gl=>?_⟩
       · obtain⟨d,hd,rfl⟩:=zMG.1 hc;exact kw d (zMF.1 hd).2.1
       · obtain⟨d1,pk,rfl⟩:=zMG.1 h1;obtain⟨d2,hd2',rfl⟩:=zMG.1 h2;exact k0 d1 d2 (zMF.1 pk).2.1
          (zMF.1 hd2').2.1 (fun he=>gl (he▸rfl)) ⟨_,(zMF.1 pk).2.2.2,(zMF.1 hd2').2.2.2⟩
    have ro:∀ i,l i=true→∀ c∈Mi i,(0:Fin 8)∈c:=fun i k2 c hc=> by
     cases h:g3 i with
     | none=>simp[l,h] at k2
     | some e=>
       have hv:=g5 i e h;simp only[l,Mi,h,Option.elim_some,dif_pos hv] at k2 hc
       rw[zMG] at hc;obtain⟨d,hd,rfl⟩:=hc;rw[zMF] at hd;obtain⟨r3,pb,p8⟩:=hd.2
       let w:=zMO2 hv;have r6:w∈e.1:=Sym2.other_mem hv
       have m6:¬p w:= by
        simp only[ld,ite_eq_left_iff] at k2
        have jm:∃ x:V,¬p x∧x∈e.1∧h9 x≠some e:=zNN.1 fun hn=> by have:=k2 hn;cases this
        obtain⟨x,m8,gw,_⟩:=jm;have k4:s(v i,w)=e.1:=zOS (g5 i e h);rw[←k4] at gw;obtain rfl|rfl:=
         zSM.1 gw<;>[exact(m8 (gv (v i) (h8 i)).1).elim;exact m8]
       have gj:d∈r:=r3.resolve_right fun ⟨T',hT',_,gc⟩=>m6 ((gh T' (hSt (zOE hT'))).2.1 w (gc w
        p8)).1
       have pf:ld ⟨d,gj⟩=false:= by
        have h7:=jb w m6 e ⟨d,gj⟩ (fun he=>pb (zCA Subtype.val he).symm) r6 p8
        cases h2:ld ⟨d,gj⟩<;>[rfl;exact(h7 (k2.trans h2.symm)).elim]
       rw[ji ⟨d,gj⟩];simp[j0,pf,q0E]
    rcases qy l a q mq rc Mi r9 ro with
     ⟨ec,jg,jx,j6,md,kv⟩;let gi:Fin 3→zS2 V:=fun i=>if i=0 then s(v 1,v 2) else if i=1 then s(v 2,v
     0) else s(v 0,v 1)
    have gz:∀ i j:Fin 3,v j∈gi i↔j≠i:=q9g jj
    have k5:zIN gi:=fun i j h=> by
     by_contra ky;have:v j∈gi i:=(gz i j).2 (Ne.symm ky);rw[h] at this;exact(gz j j).1 this rfl
    have jv:∀{d:zS2 V},d∈G.edgeSet→(∀ x∈d,x∈T)→∃! i:Fin 3,d=gi i:=fun {d} hd gc=> by
     obtain⟨⟨x,y⟩,rfl⟩:=zMK d
     have ex:∃ i:Fin 3,s(x,y)=gi i:=
      (q9j (G.mem_edgeSet.1 hd).ne (mg▸gc x (zSL x y)) (mg▸gc y (zSR x y))).elim (fun h=>⟨0,h⟩)
       fun h=>h.elim (fun h=>⟨1,h⟩) (fun h=>⟨2,h⟩)
     obtain⟨i,hi⟩:=ex;exact⟨i,hi,fun j hj=>k5 (hj.symm.trans hi)⟩
    let f':zS2 V→F8:=fun d=>
     if d=gi 0 then ec 0 else if d=gi 1 then ec 1 else if d=gi 2 then ec 2 else f d
    have g9:∀ i:Fin 3,f' (gi i)=ec i:=q9f (if_pos rfl)
     (by simp[f',k5.eq_iff]) (by simp[f',k5.eq_iff])
    have gm:∀ i:Fin 3,gi i∈G.edgeSet:=
     q9f (mv (v 1) (h8 1) (v 2) (h8 2) (jj.ne (by simp)))
      (mv (v 2) (h8 2) (v 0) (h8 0) (jj.ne (by simp)))
      (mv (v 0) (h8 0) (v 1) (h8 1) (jj.ne (by simp)))
    have gT:∀ i:Fin 3,∀ x∈gi i,x∈T:=q9f (fun _ h=>(zSM.1 h).elim (·▸h8 1) (·▸h8 2))
     (fun _ h=>(zSM.1 h).elim (·▸h8 2) (·▸h8 0)) (fun _ h=>(zSM.1 h).elim (·▸h8 0) (·▸h8 1))
    have gR:∀ i:Fin 3,gi i∉r:=q9f (fun h=>(g8.1 h).2 ((gv _ (h8 1)).2.trans (gv _ (h8 2)).2.symm))
     (fun h=>(g8.1 h).2 ((gv _ (h8 2)).2.trans (gv _ (h8 0)).2.symm))
     (fun h=>(g8.1 h).2 ((gv _ (h8 0)).2.trans (gv _ (h8 1)).2.symm))
    have gq:∀ i:Fin 3,¬j9 (gi i):=fun i h=>h.elim (gR i) fun ⟨T',hT',_,hl⟩=>
     (zME.1 hT').1 ((hf (gm i) (gR i)).unique ⟨hSt (zOE hT'),hl⟩ ⟨pq,gT i⟩)
    have g6:∀{d},j9 d→f' d=f d:=fun {d} hd=> by
     simp only[f',if_neg (fun h:d=gi 0=>gq 0 (h▸hd)),if_neg (fun h:d=gi 1=>gq 1 (h▸hd)),if_neg (fun
      h:d=gi 2=>gq 2 (h▸hd))]
    have hh:∀{d},(d∈r∨∃ T'∈S,d∈G.edgeSet∧∀ x∈d,x∈T')→j9 d∨∃ i:Fin 3,d=gi i:=fun {d} h=> by
     obtain gp|⟨T',hT',hd,gc⟩:=h
     · exact zIL (zIL gp)
     · by_cases he:T'=T<;>[(subst he;exact zIR ⟨(jv hd gc).choose,(jv hd gc).choose_spec.1⟩);
        exact zIL (zIR ⟨T',zME.2 ⟨he,hT'⟩,hd,gc⟩)]
    have hr:∀{d} (i:Fin 3),j9 d→v i∈d→∃ e:g4,d=e.1∧g3 i=some e∧f d={q0E (l i),q0D (a i)}:= by
     intro d i hd q2;obtain gp|⟨T',hT',_,hall'⟩:=hd
     · have ho:=j4 i ⟨d,gp⟩ q2;refine⟨⟨d,gp⟩,rfl,ho,?_⟩;rw[ji ⟨d,gp⟩];simp only[j0,l,ho,kp i ⟨d,
        gp⟩ ho]
     · exfalso;have pv:=hSt (zOE hT')
       have jd:=((gh T' pv).2.1 (v i) (hall' (v i) q2)).2.symm.trans (gv (v i) (h8 i)).2
       exact(zME.1 hT').1 jd
    have jl:∀ x,(∃ i,x∈gi i)→∃ j:Fin 3,x=v j:=(by
     rintro x ⟨i,hx⟩;exact q9f (P:=fun i=>x∈gi i→∃ j,x=v j)
      (fun h=>(zSM.1 h).elim (⟨1,·⟩) (⟨2,·⟩)) (fun h=>(zSM.1 h).elim (⟨2,·⟩) (⟨0,·⟩))
      (fun h=>(zSM.1 h).elim (⟨0,·⟩) (⟨1,·⟩)) i hx);refine⟨f',fun e=>
     (g6 (zIL e.2)).trans (ji e),fun d hd=>?_,fun d1 d2 h1 h2 gl ⟨x,h6,jt⟩=>?_,fun d1 d2 d h1 h2 hd
     gl ⟨x,h6,jp⟩ ⟨y,js,j1⟩=>?_⟩
    · obtain h|⟨i,rfl⟩:=hh hd<;>[(rw[g6 h];exact kw d h);(rw[g9 i];exact jg i)]
    next=>
     have m9:∀ i:Fin 3,∀{d},j9 d→∀ x∈gi i,x∈d→Disjoint (ec i) (f d):= by
      intro i d hd x km jp;obtain⟨j,rfl⟩:=jl x ⟨i,km⟩;have m0:j≠i:=(gz i j).1 km;obtain⟨_,rfl,_,
       k6⟩:=hr j hd jp;rw[k6];exact j6 i j m0.symm
     rcases hh h1 with g1|⟨i,rfl⟩<;>rcases hh h2 with g2|⟨j,rfl⟩
     · rw[g6 g1,g6 g2];exact k0 d1 d2 g1 g2 gl ⟨x,h6,jt⟩
     · rw[g6 g1,g9 j];exact(m9 j g1 x jt h6).symm
     · rw[g9 i,g6 g2];exact m9 i g2 x h6 jt
     · rw[g9 i,g9 j];exact jx i j fun h=>gl (h▸rfl)
    next=>
     have ks:∀ i:Fin 3,∀{d2 d:zS2 V},j9 d2→d∈G.edgeSet→∀ x∈gi i,x∈d→∀ y∈d,y∈d2→ec i≠f d2:= by
      intro i d2 d m4 hd x km jp y js j1;obtain⟨j,rfl⟩:=jl x ⟨i,km⟩;have m0:j≠i:=(gz i j).1 km
      by_cases gj:d∈r
      next=>
       have ho:=j4 j ⟨d,gj⟩ jp
       by_cases ke:d2=d
       · rw[ke,ji ⟨d,gj⟩];dsimp only[j0];rw[←kp j ⟨d,gj⟩ ho,show ld ⟨d,gj⟩=l j by simp only[l,ho]]
         exact fun he=>zND.2 (by rw[he,inter_self];exact zCP.1 (by rw[←he,jg i];omega))
          (j6 i j m0.symm)
       next=>
        have r8:y=zMO2 (g5 j ⟨d,gj⟩ ho):= by
         have hp:s(v j,zMO2 (g5 j ⟨d,gj⟩ ho))=d:=zOS (g5 j ⟨d,gj⟩ ho);rw[←hp] at js;obtain rfl|rfl:=
          zSM.1 js
         · obtain⟨e2,rfl,rf,_⟩:=hr j m4 j1;exact(ke (zCA Subtype.val (Option.some.inj (rf.symm.trans
            ho)))).elim
         · rfl
        have me:f d2∈Mi j:=(by
          simp only[Mi,ho,Option.elim_some,dif_pos (g5 j ⟨d,gj⟩ ho)]
          refine zIG f (zMF.2 ?_);have pn:d2∈G.edgeFinset:=
          mem_edgeFinset.2 (m4.elim (fun h=>mem_edgeFinset.1 (zMF.1 h).1) fun ⟨_,_,h,_⟩=>h);
          exact⟨pn,m4,ke,r8▸j1⟩)
        exact fun he=>md i j m0.symm (he▸me)
      next=>
       obtain⟨T',⟨hT',gc⟩,_⟩:=(hf hd gj);have po:T'=T:=((gh T' hT').2.1 (v j) (gc (v j)
        jp)).2.symm.trans (gv (v j) (h8 j)).2;have mw:y∈T:=po▸gc y js;rw[mg] at mw
       obtain⟨k,rfl⟩:∃ k:Fin 3,y=v k:= by
        simp only[zMI,zMS] at mw;obtain rfl|rfl|rfl:=mw<;>[exact⟨0,rfl⟩;exact⟨1,rfl⟩;exact⟨2,rfl⟩]
       obtain⟨_,rfl,_,k6⟩:=hr k m4 j1;rw[k6]
       by_cases pg:k=i
       · subst pg;exact kv k
       · exact fun he=>zND.2 (by rw[he,inter_self];exact zCP.1 (by rw[←he,jg i];omega))
          (j6 i k (zNY2 pg))
     rcases hh h1 with g1|⟨i,rfl⟩<;>rcases hh h2 with g2|⟨j,rfl⟩
     · rw[g6 g1,g6 g2];exact kb d1 d2 d g1 g2 hd gl ⟨x,h6,jp⟩ ⟨y,js,j1⟩
     · rw[g6 g1,g9 j];exact(ks j g1 hd y j1 js x jp h6).symm
     · rw[g9 i,g6 g2];exact ks i g2 hd x h6 jp y js j1
     · rw[g9 i,g9 j];intro he;exact zND.2 (by rw[←he,inter_self];exact zCP.1 (by rw[jg i];omega))
        (jx i j fun h=>gl (h▸rfl))
 obtain⟨f,_,kw,k0,kb⟩:=p5 j7.card j7 Subset.rfl rfl
 have gc:∀{e:zS2 V},e∈G.edgeSet→e∈r∨∃ T∈j7,e∈G.edgeSet∧∀ x∈e,x∈T:=fun {e} he=> by
  by_cases hx:e∈r<;>[exact zIL hx;(rcases hf he hx with⟨T,⟨hT,hm⟩,_⟩;exact zIR ⟨T,hT,he,hm⟩)]
 exact⟨f,fun e he=>kw e (gc he),fun e1 e2 h1 h2 gl hx=>k0 e1 e2 (gc h1) (gc h2) gl hx,fun e1 e2 h1
  h2 gl ⟨e,he,hx,hy⟩=>kb e1 e2 e (gc h1) (gc h2) he gl hx hy⟩
open Finset SimpleGraph in
private lemma qF {V : Type*} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj] (S : zFS V) [zRL (G.induce (S :
 Set V)).Adj] (g : ∀ v : V, G.degree v ≤ 3) (f : zCW G) (m : zKF G) : (∀ x : (S : Set V),
 (G.induce (S : Set V)).degree x ≤ 3) ∧ zCW (G.induce (S : Set V)) ∧ zKF (G.induce (S : Set V)) :=
 by
 classical
 refine⟨fun x=>?_,?_,?_⟩
 · have h:((zID3 G (S:Set V)).neighborFinset x).image Subtype.val⊆zNB G x.1:=fun y w=> by
    obtain⟨z,n,rfl⟩:=zMG.1 w;rw[zNF] at n ⊢;exact n
   rw[←zCD,← zCG _ zSV];exact(zCC h).trans (g x.1)
 · rintro⟨v,a,b,c,l,k,j,a1,t,q,r,n2,p⟩;exact f ⟨v.1,a.1,b.1,c.1,zSV.ne l,zSV.ne k,zSV.ne j,a1,t,q,r,
    n2,p⟩
 · rintro⟨a,b,c,d,l,k,j,h4,h5,u⟩;exact m ⟨a.1,b.1,c.1,d.1,l,k,j,h4,h5,u⟩
private lemma q0c {A β : Type*} {f : A → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := fun x y h=> by
  induction x using Sym2.ind with | _ a b =>
  induction y using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  exact h.imp (fun g => ⟨hf g.1, hf g.2⟩) (fun g => ⟨hf g.1, hf g.2⟩)
open Finset SimpleGraph in
private lemma qL {V : Type*} [zFT V] [zDQ V] {G : zSG V} [zRL G.Adj] {S : zFS V} (h3 : ∀ v : V,
 G.degree v ≤ 3) {f : zS2 V → F8} (hf : z2T (G.induce (S : Set V)) 8 (fun e=>
 f (e.map Subtype.val))) {x u : V} (g0 : x ∉ S) (jd : u ∈ S) (jj : G.Adj x u) (gi : ∀ w ∈ insert x
  S,
 G.Adj x w → w = u) {X : zFS (F8)} (js : X.card ≤ 1) : ∃ p : F8, p ∉ X ∧
 z2T (G.induce ((insert x S : zFS V) : Set V)) 8 (fun e=> (if e.map Subtype.val = s(x,
 u) then p else f (e.map Subtype.val))) := by
 classical
 let j:=zID3 G (S:Set V);let k:(S:Set V):=⟨u,jd⟩
 have jq:j.degree k≤2:= by
  have m:insert x ((zNB j k).image Subtype.val)⊆zNB G u:= by
   intro w hw;rcases zMI.1 hw with rfl|hw'<;>[exact(zNF G u w).2 jj.symm;
    (obtain⟨z,hz,rfl⟩:=zMG.1 hw';exact(zNF G u z.1).2 ((zNF j k z).1 hz))]
  have j1:x∉(zNB j k).image Subtype.val:=fun hm=>(by rcases zMG.1 hm with⟨z,_,jk⟩;exact g0 (jk▸z.2))
  have hr:=h3 u;rw[←zCD] at hr;have:=(zCC m).trans hr;rw[zCI j1,zCG _ zSV,zCD] at this;omega
 let gh:F8:=(zNB j k).biUnion fun z=>f s(u,z.1);have jg:gh.card≤4:=zBL.trans (by
  have: ∑ z ∈ zNB j k, (f s(u, z.1)).card≤∑ _z ∈ zNB j k, 2 :=
   sum_le_sum fun z hz=> by
    have ha:j.Adj k z:=(zNF j k z).1 hz;exact le_of_eq (hf.1 (j.mem_edgeSet.2 ha))
  refine this.trans ?_
  rw[zSC3,zSM2,zCD];omega);have h8:4≤(univ\gh).card:=(by rw[zCD2 (zSU _),zCU,zFF];omega);let D:zFS
  (F8):=(zNB j k).biUnion fun z=>((zNB j z).erase k).image fun t=>f s(z.1,t.1)
 have jp:D.card≤4:=zBL.trans (by
  have: ∑ z ∈ zNB j k,
   (((zNB j z).erase k).image fun t=>f s(z.1,t.1)).card≤
   ∑ _z ∈ zNB j k, 2 :=sum_le_sum fun z hz=>zGL.trans (by
   rw[zCE ((zNF j z k).2 ((zNF j k z).1 hz).symm),zCD]
   have m:(zNB j z).image Subtype.val⊆zNB G z.1:=fun w hw=> by
    obtain⟨q,hq,rfl⟩:=zMG.1 hw;exact(zNF G z.1 q.1).2 ((zNF j z q).1 hq)
   have j8:=h3 z.1;rw[←zCD] at j8;have:=(zCC m).trans j8;rw[zCG _ zSV,zCD] at this
   omega)
  refine this.trans ?_
  rw[zSC3,zSM2,zCD];omega);rcases qD h8 (F:=X∪D) ((zKL X D).trans (by omega))
  with⟨p,hu,ji,h4⟩;rw[zMU2,not_or] at h4;let S':=insert x S;let hv:=zID3 G (S':Set V)
 have d:∀{e:zS2 (S':Set V)},e∈hv.edgeSet→e.map Subtype.val=s(x,u)∨
  (e.map Subtype.val≠s(x,u)∧∃ e0∈j.edgeSet,e0.map Subtype.val=e.map Subtype.val):= by
  intro e he;rcases zMK e with⟨⟨a,b⟩,rfl⟩;have y:G.Adj a.1 b.1:=hv.mem_edgeSet.1 he
  rcases zMI.1 a.2 with ha|ha<;>rcases zMI.1 b.2 with hb|hb
  · exact(y.ne (ha.trans hb.symm)).elim
  · left;change Sym2.map Subtype.val s(a,b)=_;rw[zMM,ha,gi b.1 b.2 (ha▸y)]
  · left;change Sym2.map Subtype.val s(a,b)=_
    rw[zMM,hb,gi a.1 a.2 (hb▸y.symm),zSW]
  · right;refine⟨fun h=>?_,s(⟨a.1,ha⟩,⟨b.1,hb⟩),j.mem_edgeSet.2 y,rfl⟩
    change s(a.1,b.1)=s(x,u) at h;have hm:x∈s(a.1,b.1):=h.symm▸zSL x u;obtain g|g:=zSM.1 hm<;>[
     exact g0 (g▸ha);exact g0 (g▸hb)]
 have ga:∀{e0:zS2 (S:Set V)},e0∈j.edgeSet→u∈e0.map Subtype.val→
  Disjoint p (f (e0.map Subtype.val)):=fun {e0} g4 hue=> by
  obtain⟨⟨a,b⟩,rfl⟩:=zMK e0;have y:j.Adj a b:=j.mem_edgeSet.1 g4;obtain h|h:=zSM.1 hue
  · have ha:a=k:=zSX h.symm;subst ha;have m:f s(u,b.1)⊆gh:=subset_biUnion_of_mem (fun z=>f s(u,
     z.1)) ((zNF j k b).2 y);exact disjoint_sdiff_self_left.mono hu m
  · have hb:b=k:=zSX h.symm;subst hb;have m:f s(u,a.1)⊆gh:=subset_biUnion_of_mem (fun z=>f s(u,
     z.1)) ((zNF j k a).2 y.symm);change Disjoint p (f s(a.1,
     u));rw[zSW];exact disjoint_sdiff_self_left.mono hu m
 have h0:∀{e0 em:zS2 (S:Set V)},e0∈j.edgeSet→em∈j.edgeSet→u∈em.map Subtype.val→(∃ w:(S:Set
  V),w∈em∧w∈e0)→
  p≠f (e0.map Subtype.val):=fun {e0 em} g4 hem ht ⟨w,hg,gj⟩=> by
  by_cases gr:w=k
  · subst gr;have hd:=ga g4 (zMP.2 ⟨k,gj,rfl⟩);intro he;exact zND.2
     (by rw[←he,inter_self];exact zCP.1 (by omega)) hd
  next=>
   have j2:w∈zNB j k:= by
    obtain⟨⟨a,b⟩,rfl⟩:=zMK em;have y:j.Adj a b:=j.mem_edgeSet.1 hem
    rcases zSM.1 ht with h|h<;>rcases zSM.1 hg with g|g
    · exact(gr (g.trans (zSX h.symm))).elim
    · have ha:a=k:=zSX h.symm;exact g▸(zNF j k b).2 (ha▸y)
    · have hb:b=k:=zSX h.symm;exact g▸(zNF j k a).2 (hb▸y.symm)
    · exact(gr (g.trans (zSX h.symm))).elim
   let t:=zMO2 gj;have h6:s(w,t)=e0:=zOS gj;have j9:j.Adj w t:=j.mem_edgeSet.1 (h6.symm▸g4)
   by_cases hs:t=k
   · have hd:=ga g4 (by rw[←h6,hs];exact zMP.2 ⟨k,zSR _ _,rfl⟩)
     intro he;exact zND.2 (by rw[←he,inter_self];exact zCP.1 (by omega)) hd
   · have jl:f (e0.map Subtype.val)∈D:=zMB.2 ⟨w,j2,zMG.2 ⟨t,zME.2 ⟨hs,(zNF j w t).2 j9⟩,by
    rw[←h6,zMM]⟩⟩
     exact fun he=>h4.2 (he▸jl)
 have hi:zIN (Sym2.map (Subtype.val : ↥(S:Set V)→V)):=q0c (fun(a b:(S:Set V)) (h:a.1=b.1)=>zSX h);
  have
  l:zIN (Sym2.map (Subtype.val : ↥(S':Set V)→V)):=q0c zSV;refine⟨p,h4.1,fun e he=>?_,fun e1 e2 h1
   h2 hne ⟨w,
  hj,h9⟩=>?_,fun e1 e2 h1 h2 hne ⟨em,hem,⟨w1,gc,gl⟩,⟨w2,gk,gd⟩⟩=>?_⟩
 · obtain h|⟨hn,e0,g4,ja⟩:=d he
   · dsimp only;rw[if_pos h];exact ji
   · dsimp only;rw[if_neg hn,← ja];exact hf.1 g4
 · have gp:∀{e:zS2 (S':Set V)} {e0:zS2 (S:Set V)},e.map Subtype.val=s(x,u)→e0∈j.edgeSet→(∃ w:(S':Set
    V),w∈e∧w.1∈e0.map Subtype.val)→Disjoint p (f (e0.map Subtype.val)):=fun he g4 ⟨w,je,gj⟩=> by
    have hg:w.1∈s(x,u):=he▸zMP.2 ⟨w,je,rfl⟩;obtain hwx|gr:=zSM.1 hg<;>[
     (rcases zMP.1 gj with⟨z,_,jb⟩;exact(g0 (hwx▸jb▸z.2)).elim);exact ga g4 (gr▸gj)]
   rcases d h1 with g1|⟨n1,a1,gb,q1⟩<;>rcases d h2 with g2|⟨n2,a2,gf,q2⟩
   · exact(hne (l (g1.trans g2.symm))).elim
   · dsimp only;rw[if_pos g1,if_neg n2,← q2];exact gp g1 gf ⟨w,hj,q2▸zMP.2 ⟨w,h9,rfl⟩⟩
   · dsimp only;rw[if_pos g2,if_neg n1,← q1];exact(gp g2 gb ⟨w,h9,q1▸zMP.2 ⟨w,hj,rfl⟩⟩).symm
   · dsimp only;rw[if_neg n1,if_neg n2,← q1,← q2];obtain⟨z₁,hk,hx⟩:=zMP.1 (q1▸zMP.2 ⟨w,hj,rfl⟩)
     obtain⟨z₂,h7,j4⟩:=zMP.1 (q2▸zMP.2 ⟨w,h9,rfl⟩);have hl:z₁=z₂:=zSX (hx.trans j4.symm);subst hl
     exact hf.2.1 gb gf (fun h=>hne (l (q1.symm.trans ((zCA _ h).trans q2)))) ⟨z₁,hk,h7⟩
 next=>
  have c:∀{a:zS2 (S:Set V)} {z:V},z∈a.map Subtype.val→∃ zs:(S:Set V),zs.1=z∧zs∈a:=fun hm=> by
   rcases zMP.1 hm with⟨zs,jf,hl⟩;exact⟨zs,hl,jf⟩
  rcases d h1 with g1|⟨n1,a1,gb,q1⟩<;>rcases d h2 with g2|⟨n2,a2,gf,q2⟩
  · exact(hne (l (g1.trans g2.symm))).elim
  next=>
   dsimp only;rw[if_pos g1,if_neg n2,← q2];obtain gm|⟨_,am,gs,qm⟩:=d hem
   · have gx:w2.1∈s(x,u):=gm▸zMP.2 ⟨w2,gk,rfl⟩;obtain r|gg:=zSM.1 gx
     · obtain⟨zs,n,_⟩:=c (q2▸zMP.2 ⟨w2,gd,rfl⟩);exact(g0 (r▸n▸zs.2)).elim
     · have hd:=ga gf (gg▸q2▸zMP.2 ⟨w2,gd,rfl⟩);exact fun he=>zND.2
        (by rw[←he,inter_self];exact zCP.1 (by omega)) hd
   · have gu:w1.1∈s(x,u):=g1▸zMP.2 ⟨w1,gc,rfl⟩
     have gg:w1.1=u:=(zSM.1 gu).resolve_left fun r=> by
      obtain⟨zs,n,_⟩:=c (qm▸zMP.2 ⟨w1,gl,rfl⟩);exact g0 (r▸n▸zs.2)
     obtain⟨zm,h5,gv⟩:=c (qm▸zMP.2 ⟨w2,gk,rfl⟩);obtain⟨z2,gw,g8⟩:=c (q2▸zMP.2 ⟨w2,gd,rfl⟩)
     have:zm=z2:=zSX (h5.trans gw.symm);subst this;exact h0 gf gs (gg▸qm▸zMP.2 ⟨w1,gl,rfl⟩) ⟨zm,
      gv,g8⟩
  next=>
   dsimp only;rw[if_pos g2,if_neg n1,← q1];symm;obtain gm|⟨_,am,gs,qm⟩:=d hem
   · have gu:w1.1∈s(x,u):=gm▸zMP.2 ⟨w1,gl,rfl⟩
     have gg:w1.1=u:=(zSM.1 gu).resolve_left fun r=> by
      obtain⟨zs,n,_⟩:=c (q1▸zMP.2 ⟨w1,gc,rfl⟩);exact g0 (r▸n▸zs.2)
     have hd:=ga gb (gg▸q1▸zMP.2 ⟨w1,gc,rfl⟩);exact fun he=>zND.2
      (by rw[←he,inter_self];exact zCP.1 (by omega)) hd
   · have gx:w2.1∈s(x,u):=g2▸zMP.2 ⟨w2,gd,rfl⟩
     have gg:w2.1=u:=(zSM.1 gx).resolve_left fun r=> by
      obtain⟨zs,n,_⟩:=c (qm▸zMP.2 ⟨w2,gk,rfl⟩);exact g0 (r▸n▸zs.2)
     obtain⟨zm,h5,gv⟩:=c (qm▸zMP.2 ⟨w1,gl,rfl⟩);obtain⟨z1,gq,g9⟩:=c (q1▸zMP.2 ⟨w1,gc,rfl⟩)
     have:zm=z1:=zSX (h5.trans gq.symm);subst this;exact h0 gb gs (gg▸qm▸zMP.2 ⟨w2,gk,rfl⟩) ⟨zm,
      gv,g9⟩
  next=>
   dsimp only;rw[if_neg n1,if_neg n2,← q1,← q2];obtain gm|⟨_,am,gs,qm⟩:=d hem
   next=>
    have j0:w1.1=u:=((@Sym2.mem_iff _ w1.1 x u).1 (gm▸zMP.2 ⟨w1,gl,rfl⟩)).resolve_left
     fun r=> by obtain⟨zs,n,_⟩:=c (q1▸zMP.2 ⟨w1,gc,rfl⟩);exact g0 (r▸n▸zs.2)
    have j6:w2.1=u:=((@Sym2.mem_iff _ w2.1 x u).1 (gm▸zMP.2 ⟨w2,gk,rfl⟩)).resolve_left
     fun r=> by obtain⟨zs,n,_⟩:=c (q2▸zMP.2 ⟨w2,gd,rfl⟩);exact g0 (r▸n▸zs.2)
    obtain⟨z1,gq,g9⟩:=c (j0▸q1▸zMP.2 ⟨w1,gc,rfl⟩);obtain⟨z2,gw,g8⟩:=c (j6▸q2▸zMP.2 ⟨w2,gd,rfl⟩)
    have:z1=z2:=zSX (gq.trans gw.symm);subst this;have hd:=hf.2.1 gb gf (fun h=>hne (l
     (q1.symm.trans ((zCA _ h).trans q2)))) ⟨z1,g9,g8⟩;exact fun he=>zND.2
     (by obtain⟨cc,hc⟩:=zCP.1 (by rw[hf.1 gb];omega);exact⟨cc,zMN.2 ⟨hc,
      show cc∈f (a2.map Subtype.val) from he▸hc⟩⟩) hd
   next=>
    obtain⟨z1,gq,g9⟩:=c (q1▸zMP.2 ⟨w1,gc,rfl⟩);obtain⟨z1',hz1',hh⟩:=c (qm▸zMP.2 ⟨w1,gl,rfl⟩)
    obtain⟨z2',hz2',hc⟩:=c (qm▸zMP.2 ⟨w2,gk,rfl⟩);obtain⟨z2,gw,g8⟩:=c (q2▸zMP.2 ⟨w2,gd,rfl⟩);have
     jh:z1'=z1:=zSX (hz1'.trans gq.symm);subst jh;have jc:z2'=z2:=zSX (hz2'.trans gw.symm);subst
     jc;have _:=hi;exact hf.2.2 gb gf (fun h=>hne (l (q1.symm.trans ((zCA _ h).trans q2))))
     ⟨am,gs,⟨z1',g9,hh⟩,⟨z2',hc,g8⟩⟩
open Finset SimpleGraph in
private lemma q06 {V : Type*} [zDQ V] {G : zSG V} {S : zFS V} (x : ∀ v : V,
 v ∈ S) {g : zS2 (S : Set V) → F8} (t : z2T (G.induce (S : Set V)) 8 g) : z2T G 8 (fun e=>
 g (e.map fun v=> ⟨v, x v⟩)) := by
 classical
 let d:V→(S:Set V):=fun v=>⟨v,x v⟩;have j:zIN d:=fun a b h=>zCA Subtype.val h
 have c:∀{e:zS2 V},e∈G.edgeSet→e.map d∈(zID3 G (S:Set V)).edgeSet:= by
  intro e k;rcases zMK e with⟨⟨a,b⟩,rfl⟩;exact k
 refine⟨fun e k=>t.1 (c k),fun e1 e2 h1 h2 hne ⟨v,p,q⟩=>t.2.1 (c h1) (c h2) (fun h=>hne ((q0c (f:=d)
  j) h)) ⟨d v,zMP.2 ⟨v,p,rfl⟩,zMP.2 ⟨v,q,rfl⟩⟩,fun e1 e2 h1 h2 hne ⟨e,k,⟨u,m,n⟩,⟨w,r,l⟩⟩=>
   t.2.2 (c h1) (c h2) (fun h=>hne ((q0c (f:=d) j) h)) ⟨e.map d,c k,⟨d u,zMP.2 ⟨u,m,rfl⟩,zMP.2
    ⟨u,n,rfl⟩⟩,⟨d w,zMP.2 ⟨w,r,rfl⟩,zMP.2 ⟨w,l,rfl⟩⟩⟩⟩
open Finset SimpleGraph in
private lemma qT {V : Type*} [zDQ V] {G : zSG V} {S : zFS V} (j : ∀ u ∈ S, ∀ v : V, G.Adj u v →
 v ∈ S) {fS : zS2 (S : Set V) → F8} (g1 : z2T (G.induce (S : Set V)) 8 fS) (fC : zS2 V →
 F8) (r : ∀ ⦃e : zS2 V⦄, e ∈ G.edgeSet → (∀ v ∈ e, v ∉ S) → (fC e).card =
 2) (g4 : ∀ ⦃e1 e2 : zS2 V⦄, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 → (∀ v ∈ e1, v ∉ S) →
 (∀ v ∈ e2, v ∉ S) → (∃ v, v ∈ e1 ∧ v ∈ e2) → Disjoint (fC e1) (fC e2)) (g3 : ∀ ⦃e1 e2 : zS2 V⦄,
 e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 → (∀ v ∈ e1, v ∉ S) → (∀ v ∈ e2, v ∉ S) →
 (∃ e ∈ G.edgeSet, (∀ v ∈ e, v ∉ S) ∧ (∃ u, u ∈ e1 ∧ u ∈ e) ∧ (∃ w, w ∈ e ∧ w ∈ e2)) → fC e1 ≠
 fC e2) : ∃ f : zS2 V → F8, z2T G 8 f := by
 classical
 have c:∀{e:zS2 V},e∈G.edgeSet→(∃ k:zS2 (S:Set V),k∈(zID3 G (S:Set V)).edgeSet∧
  k.map Subtype.val=e)∨(∀ v∈e,v∉S):= by
  intro e m;rcases zMK e with⟨⟨a,b⟩,rfl⟩
  by_cases ha:a∈S
  · have hb:b∈S:=j a ha b m;exact zIL ⟨s(⟨a,ha⟩,⟨b,hb⟩),m,rfl⟩
  · exact zIR fun v hv=>(zSM.1 hv).elim (fun h=>h▸ha)
     fun h=>fun hb=>ha (j v hb a (by have gf:v=b:=h;exact(gf▸m).symm))
 let f:zS2 V→F8:=fun e=>if h:∃ k:zS2 (S:Set V),k.map Subtype.val=e then fS (zCH h) else fC e
 have g:∀ k:zS2 (S:Set V),f (k.map Subtype.val)=fS k:=fun k=> by
  have h:∃ es':zS2 (S:Set V),es'.map Subtype.val=k.map Subtype.val:=⟨k,rfl⟩;simp only[f,zD1 h];
   exact zCA fS ((q0c
   (f:=Subtype.val) zSV) (zCS h))
 have d:∀{e:zS2 V},e∈G.edgeSet→(∀ v∈e,v∉S)→f e=fC e:= by
  intro e m ho;refine zD0 ?_;rintro⟨k,rfl⟩;obtain⟨⟨a,b⟩,rfl⟩:=zMK k;exact ho a.1 (zSL a.1 b.1) a.2
 refine⟨f,fun e m=>?_,fun e1 e2 h1 h2 hne ⟨v,x,q⟩=>?_,fun e1 e2 h1 h2 hne ⟨e,m,⟨u,p,z⟩,⟨w,y,t⟩⟩=>?_⟩
 · obtain⟨k,g8,rfl⟩|ho:=c m<;>[(rw[g];exact g1.1 g8);(rw[d m ho];exact r m ho)]
 next=>
  rcases c h1 with⟨a1,g0,rfl⟩|o1<;>rcases c h2 with⟨a2,g2,rfl⟩|o2
  · rw[g,g];obtain⟨z1,n,rfl⟩:=zMP.1 x;obtain⟨z2,l,gc⟩:=zMP.1 q;rw[show z2=z1 from zSX gc] at l
    exact g1.2.1 g0 g2 (fun h=>hne (zCA _ h)) ⟨z1,n,l⟩
  · rcases zMP.1 x with⟨z1,_,rfl⟩;exact(o2 z1.1 q z1.2).elim
  · rcases zMP.1 q with⟨z2,_,rfl⟩;exact(o1 z2.1 x z2.2).elim
  · rw[d h1 o1,d h2 o2];exact g4 h1 h2 hne o1 o2 ⟨v,x,q⟩
 next=>
  obtain⟨am,gb,rfl⟩|om:=c m
  next=>
   obtain⟨zu,g9,rfl⟩:=zMP.1 z;obtain⟨zw,ga,rfl⟩:=zMP.1 y;obtain⟨a1,g0,rfl⟩|o1:=c h1
   · obtain⟨a2,g2,rfl⟩|o2:=c h2
     · rw[g,g];obtain⟨z1,n,gh⟩:=zMP.1 p;obtain⟨z2,l,gd⟩:=zMP.1 t;rw[show z1=zu from zSX gh] at n
       rw[show z2=zw from zSX gd] at l;let z1:=zu;let z2:=zw;exact g1.2.2 g0 g2 (fun h=>hne (zCA _
        h)) ⟨am,gb,⟨z1,n,g9⟩,⟨z2,ga,l⟩⟩
     · exact(o2 zw.1 t zw.2).elim
   · exact(o1 zu.1 p zu.2).elim
  · obtain⟨a1,_,rfl⟩|o1:=c h1
    · rcases zMP.1 p with⟨z1,_,rfl⟩;exact(om z1.1 z z1.2).elim
    · obtain⟨a2,_,rfl⟩|o2:=c h2<;>[(rcases zMP.1 t with⟨z2,_,rfl⟩;exact(om z2.1 y z2.2).elim);
       (rw[d h1 o1,d h2 o2];exact g3 h1 h2 hne o1 o2 ⟨e,m,om,⟨u,p,z⟩,⟨w,y,t⟩⟩)]
open Finset SimpleGraph in
private lemma q0f {V : Type*} {S : zFS V} (c : zS2 (S : Set V) → F8) : ∃ f : zS2 V → F8,
 ∀ e : zS2 (S : Set V), f (e.map Subtype.val) = c e := by
 classical
 refine⟨fun e=>if h:∃ b:zS2 (S:Set V),b.map Subtype.val=e then c (zCH h) else ∅,fun b=>?_⟩;have
  h:∃ es':zS2
  (S:Set V),es'.map Subtype.val=b.map Subtype.val:=⟨b,rfl⟩;simp only[zD1 h];exact zCA c ((q0c
   (f:=Subtype.val) zSV) (zCS h))
open Finset SimpleGraph in
private lemma q0k {V : Type*} [zFT V] [zDQ V] {G : zSG V} [zRL G.Adj] {f : zS2 V →
 F8} (x : z2T G 8 f) (u : V) (g : zS2 V) : let E := (G.edgeFinset.erase g).filter fun e=> u ∈ e;
 q0s (E.image f) ∧ (E.image f).card ≤ if g ∈ G.edgeFinset ∧
 u ∈ g then G.degree u - 1 else G.degree u := by
 classical
 intro E;have hM:q0s (E.image f):=⟨fun p hp=> by
  obtain⟨e,j,rfl⟩:=zMG.1 hp
  exact x.1 (mem_edgeFinset.1 (zOE (zMF.1 j).1)),fun p1 t p2 q n=> by
   obtain⟨y,l,rfl⟩:=zMG.1 t;obtain⟨z,k,rfl⟩:=zMG.1 q
   exact x.2.1 (mem_edgeFinset.1 (zOE (zMF.1 l).1)) (mem_edgeFinset.1 (zOE (zMF.1 k).1)) (fun h=>n
    (zCA f h)) ⟨u,(zMF.1 l).2,(zMF.1 k).2⟩⟩
 have d:(G.edgeFinset.filter fun e=>u∈e).card=G.degree u:= by
  rw[←zCD]
  refine card_bij (fun e j=>zMO2 (zMF.1 j).2) (fun e j=>(zNF G u _).2 (G.mem_edgeSet.1 ((zOS (zMF.1
   j).2).symm▸mem_edgeFinset.1 (zMF.1 j).1)))
   (fun y t z q h=> by
    rw[←zOS (zMF.1 t).2,← zOS (zMF.1 q).2,h])
   (fun w v=>⟨s(u,w),zMF.2 ⟨mem_edgeFinset.2 ((zNF G u w).1 v),zSL u w⟩,by
    have m:=zOS (zSL u w)
    obtain⟨_,h⟩|⟨h,_⟩:=zSE.1 m
    · exact h
    · exact(((zNF G u w).1 v).ne h).elim⟩)
 refine⟨hM,zGL.trans ?_⟩
 have r:E=(G.edgeFinset.filter fun e=>u∈e).erase g:= by
  ext e;simp only[E,zMF,zME];exact⟨fun ⟨⟨a,b⟩,c⟩=>⟨a,b,c⟩,fun ⟨a,b,c⟩=>⟨⟨a,b⟩,c⟩⟩
 rw[r];split_ifs with hs
 · rw[zCE (zMF.2 hs),d]
 · exact(card_erase_le).trans (by rw[d])
open Finset SimpleGraph in
private lemma q0l {V : Type*} [zFT V] [zDQ V] {G : zSG V} [zRL G.Adj] {x y : V} (d : G.degree x =
 2) (c : G.Adj x y) : ∃ u : V, u ≠ y ∧ G.Adj x u ∧ zNB G x = {y, u} := by
 rw[←zCD] at d;have f:y∈zNB G x:=(zNF G x y).2 c;have h:((zNB G x).erase y).card=1:=(by rw[zCE f,d])
 obtain⟨u,g⟩:=zM1.1 h;have b:u∈(zNB G x).erase y:=g▸zS0 u;refine⟨u,(zME.1 b).1,(zNF G x u).1 (zME.1
  b).2,?_⟩;rw[←zIE2 f,g]
open Finset SimpleGraph in
private lemma q0m {V : Type*} [zFT V] [zDQ V] {G : zSG V} [zRL G.Adj] {x a b : V} (p : G.degree x =
 3) (f : a ≠ b) (l : G.Adj x a) (k : G.Adj x b) : ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj x c ∧ zNB G x = {a,
 b, c} := by
 rw[←zCD] at p;have n:a∈zNB G x:=(zNF G x a).2 l;have m:b∈(zNB G x).erase a:=zME.2 ⟨f.symm,(zNF G x
  b).2 k⟩;have r:(((zNB G x).erase a).erase b).card=1:=(by rw[zCE m,zCE n,p]);obtain⟨c,q⟩:=zM1.1
  r;have j:c∈((zNB G x).erase a).erase b:=q▸zS0 c;obtain⟨h,hca'⟩:=zME.1 j;obtain⟨d,g⟩:=zME.1
  hca';refine⟨c,d,h,(zNF G x c).1 g,?_⟩;rw[←zIE2 n,← zIE2 m,q]
open Finset SimpleGraph in
private lemma qg {V : Type*} [zFT V] [zDQ V] {G : zSG V} [zRL G.Adj] {u u' : V} (h5 : G.Adj u u')
 {S : zFS V} (q : u ∈ S) (j : u' ∈ S) (r : ∀ z ∈ S, G.Adj u z → z =
 u') (gx : (G.induce (S : Set V)).degree ⟨u', j⟩ ≤ 3) {f0 : zS2 (S : Set V) →
 F8} (gk : z2T (G.induce (S : Set V)) 8 f0) {K : zFS (zS2 V)} (gl : ∀ e ∈ G.edgeSet, ¬ (∀ v ∈ e,
 v ∈ S) → e ∈ K) (gs : ∀ e ∈ K, e ∈ G.edgeSet ∧ ¬ (∀ v ∈ e, v ∈ S)) (t : ∀ e ∈ K, ∀ z ∈ e, z ∈ S →
 z = u) {g : zS2 V → F8} (g8 : ∀ e ∈ K, (g e).card = 2) (gr : ∀ e1' ∈ K, ∀ e2' ∈ K, e1' ≠ e2' →
 (∃ v, v ∈ e1' ∧ v ∈ e2') → Disjoint (g e1') (g e2')) (gp : ∀ e1' ∈ K, ∀ e2' ∈ K, e1' ≠ e2' →
 g e1' ≠ g e2') (n : ∀ e ∈ K, u ∈ e → Disjoint (g e) (f0 s(⟨u, q⟩, ⟨u', j⟩))) (g3 : ∀ e ∈ K, g e ≠
 f0 s(⟨u, q⟩, ⟨u', j⟩)) (gm : ∀ e ∈ K, u ∈ e → ∀ c ∈ ((G.induce (S : Set V)).edgeFinset.erase s(⟨u,
 q⟩, ⟨u', j⟩)).filter (fun d => (⟨u', j⟩ : (S : Set V)) ∈ d), g e ≠ f0 c) : ∃ f : zS2 V → F8,
 z2T G 8 f := by
 classical
 let GS:=zID3 G (S:Set V);let m:zS2 (S:Set V):=s(⟨u,q⟩,⟨u',j⟩);obtain⟨fL,g0⟩:=q0f f0;let f:zS2 V→
  F8:=fun e=>if e∈K then g e else fL e
 have w:∀{e:zS2 V},e∈G.edgeSet→e∈K∨∃ c∈GS.edgeSet,c.map Subtype.val=e:= by
  intro e he;by_cases h:∀ v∈e,v∈S
  · obtain⟨⟨a,b⟩,rfl⟩:=zMK e;exact zIR ⟨s(⟨a,h a (zSL a b)⟩,⟨b,h b (zSR a b)⟩),he,rfl⟩
  · exact zIL (gl e he h)
 have p:∀ c:zS2 (S:Set V),c.map Subtype.val∉K:=fun c hk=>
  (gs _ hk).2 fun v hv=> by rcases zMP.1 hv with⟨z,_,rfl⟩;exact z.2
 have g1:∀{c:zS2 (S:Set V)},c∈GS.edgeSet→(⟨u,q⟩:(S:Set V))∈c→c=m:= by
  intro c l hm;rcases zMK c with⟨⟨a,b⟩,rfl⟩;obtain h|h:=zSM.1 hm
  · dsimp at h;have ha:a=⟨u,q⟩:=h.symm;have hadj:G.Adj a.1 b.1:=l;rw[ha] at hadj;have hb:b=⟨u',j⟩:=
     zSX (r b.1 b.2 hadj);change s(a,b)=m;rw[ha,hb]
  · dsimp at h;have hb:b=⟨u,q⟩:=h.symm;have hadj:G.Adj a.1 b.1:=l;rw[hb] at hadj;have ha:a=⟨u',j⟩:=
     zSX (r a.1 a.2 hadj.symm);change s(a,b)=m;rw[ha,hb,zSW]
 have k:∀{ek:zS2 V} {c:zS2 (S:Set V)} {v:V},ek∈K→c∈GS.edgeSet→v∈ek→v∈c.map Subtype.val→v=u∧c=m:= by
  intro ek c v hk l hg hi;obtain⟨z,hz,rfl⟩:=zMP.1 hi;have g9:z.1=u:=t ek hk z.1 hg z.2;have h9:z=⟨u,
   q⟩:=zSX g9;exact⟨g9,g1 l (h9▸hz)⟩
 have _:=gx;have _:=h5;refine⟨f,fun e he=>?_,fun e1' e2' h1 h2 hne ⟨v,gb,ga⟩=>?_,fun e1' e2' h1
  h2 hne ⟨e,he,⟨x,gi,gg⟩,⟨y,gh,gf⟩⟩=>?_⟩
 · obtain hk|⟨c,l,rfl⟩:=w he
   · simp only[f,if_pos hk];exact g8 e hk
   · simp only[f,if_neg (p c),g0];exact gk.1 l
 next=>
  rcases w h1 with k1|⟨a1,g4,rfl⟩<;>rcases w h2 with k2|⟨a2,g5,rfl⟩
  · simp only[f,if_pos k1,if_pos k2];exact gr e1' k1 e2' k2 hne ⟨v,gb,ga⟩
  · simp only[f,if_pos k1,if_neg (p a2),g0];rcases k k1 g5 gb ga with⟨rfl,rfl⟩;exact n e1' k1 gb
  · simp only[f,if_neg (p a1),if_pos k2,g0];rcases k k2 g4 ga gb with⟨rfl,rfl⟩;exact(n e2' k2
     ga).symm
  · simp only[f,if_neg (p a1),if_neg (p a2),g0];obtain⟨z1,gj,rfl⟩:=zMP.1 gb;obtain⟨z2,g7,hh⟩:=zMP.1
     ga;rw[show z2=z1 from zSX hh] at g7;exact gk.2.1 g4 g5 (fun h=>hne (zCA _ h)) ⟨z1,gj,g7⟩
 · have h4:∀{ek:zS2 V} {c:zS2 (S:Set V)},ek∈K→c∈GS.edgeSet→
    ((∃ a,a∈ek∧a∈e)∧(∃ b,b∈e∧b∈c.map Subtype.val))→ g ek≠f0 c:= by
    intro ek c hk l ⟨⟨a,gy,hd⟩,⟨b,h0,h3⟩⟩
    by_cases g2:c=m
    · rw[g2];exact g3 ek hk
    next=>
     obtain km|⟨am,gq,rfl⟩:=w he
     · rcases k km l h0 h3 with⟨_,hc⟩;exact(g2 hc).elim
     · obtain⟨za,hf,rfl⟩:=zMP.1 hd;have g9:za.1=u:=t ek hk za.1 gy za.2;have gd:am=m:=g1 gq ((show
        za=⟨u,q⟩ from zSX g9)▸hf);obtain⟨zb,gz,rfl⟩:=zMP.1 h0;obtain⟨zb',hzb',hj⟩:=zMP.1 h3;rw[show
        zb'=zb from zSX hj] at hzb';rw[gd] at gz;obtain rfl|rfl:=zSM.1 gz<;>[exact(g2 (g1 l
        hzb')).elim; exact gm ek hk (g9▸gy) c (zMF.2 ⟨zME.2 ⟨g2,mem_edgeFinset.2 l⟩,hzb'⟩)]
   rcases w h1 with k1|⟨a1,g4,rfl⟩<;>rcases w h2 with k2|⟨a2,g5,rfl⟩
   · simp only[f,if_pos k1,if_pos k2];exact gp e1' k1 e2' k2 hne
   · simp only[f,if_pos k1,if_neg (p a2),g0];exact h4 k1 g5 ⟨⟨x,gi,gg⟩,⟨y,gh,gf⟩⟩
   · simp only[f,if_neg (p a1),if_pos k2,g0];exact(h4 k2 g4 ⟨⟨y,gf,gh⟩,⟨x,gg,gi⟩⟩).symm
   next=>
    simp only[f,if_neg (p a1),if_neg (p a2),g0];obtain km|⟨am,gq,rfl⟩:=w he
    · obtain⟨_,rfl⟩:=k km g4 gg gi;rcases k km g5 gh gf with⟨_,rfl⟩;exact(hne rfl).elim
    · obtain⟨z1,gj,rfl⟩:=zMP.1 gi;obtain⟨z1',hz1',e1⟩:=zMP.1 gg;obtain⟨z2',hz2',rfl⟩:=zMP.1 gh
      obtain⟨z2,g7,e2⟩:=zMP.1 gf;rw[show z1'=z1 from zSX e1] at hz1';rw[show z2=z2' from zSX
       e2] at g7;exact gk.2.2 g4 g5 (fun h=>hne (zCA _ h)) ⟨am,gq,⟨z1,gj,hz1'⟩,⟨z2',hz2',g7⟩⟩
open Finset in
private lemma q0g {V : Type*} [zFT V] {S : zFS V} [zFT (S : Set V)] {n : ℕ} (b : Fintype.card V =
 n) (x : V) (f : x ∉ S) : Fintype.card (S : Set V) < n := by
 classical
 have c:((@univ (S:Set V) _).image (fun z:(S:Set V)=>z.1)).card < (univ:zFS V).card:=
  zCT ⟨zSU _,fun h=> by
   rcases zMG.1 (h (zMU x)) with⟨y,_,d⟩;exact f (d▸y.2)⟩
 rw[zCG _ zSV,zCU,zCU,b] at c;exact c
open Finset SimpleGraph in
private lemma q7a.{u1} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} [zFT W] [zDQ W] (H : zSG W) [zRL
 H.Adj], Fintype.card W = m → (∀ v : W, H.degree v ≤ 3) → zCW H → zKF H → ∃ f : zS2 W → F8, z2T H 8
 f) {V : Type u1} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj] (gz : Fintype.card V = n) (gn :
 ∀ v : V, G.degree v ≤ 3) (gp
 : zCW G) (hk4 : zKF G) (t0 : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3) (rd : ∃ x1 x2 : V, G.Adj x1
 x2 ∧ G.degree x1 = 2 ∧ G.degree x2 = 2) : ∃ f : zS2 V → F8, z2T G 8 f := by
 classical
 obtain⟨x1,x2,p5,wa,wz⟩:=rd;have h8:x1≠x2:=p5.ne;obtain⟨u,hr,k5,mw⟩:=q0l wa p5;obtain⟨v,pt,ky,
  mm⟩:=q0l wz (zAY p5);have jq:u≠x1:=k5.ne.symm;have vf:v≠x2:=ky.ne.symm
 by_cases j1:u=v
 next=>
  subst j1;obtain kv|mv:=t0 u
  next=>
   let S:zFS V:=univ\{u,x1,x2};have hw:Fintype.card (S:Set V)<n:=q0g gz u
    (by simp[S]);obtain⟨hd',hc',h7⟩:=qF G S gn gp hk4;obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S:Set V))
    rfl hd' hc' h7
   have jt:zNB G u={x1,x2}:= by
    obtain⟨z,xv,vw,k3⟩:=q0l kv (zAY k5)
    have po:({x1,x2}:zFS V)⊆zNB G u:=fun q hq=> by
     simp only[zMI,zMS] at hq;obtain rfl|rfl:=hq<;>[exact(zNF G u q).2 k5.symm;
      exact(zNF G u q).2 ky.symm]
    exact(zEQ po (by rw[zCD,kv,zCR h8])).symm
   have jf:∀ a∈S,∀ b:V,G.Adj a b→b∈S:= by
    intro a ha b hj;refine zMD.2 ⟨zMU b,fun hb=>?_⟩;have tp:=(zMD.1 ha).2;simp only[zMI,
     zMS] at hb tp;obtain rfl|rfl|rfl:=hb
    · exact(zMI.1 (jt▸(zNF G b a).2 (zAY hj))).elim (fun e=>tp (by simp[e]))
       fun e=>tp (by simp[zMS.1 e])
    · exact(zMI.1 (mw▸(zNF G b a).2 (zAY hj))).elim (fun e=>tp (by simp[e]))
       fun e=>tp (by simp[zMS.1 e])
    · exact(zMI.1 (mm▸(zNF G b a).2 (zAY hj))).elim (fun e=>tp (by simp[e]))
       fun e=>tp (by simp[zMS.1 e])
   let fC:zS2 V→F8:=fun e=>if e=s(u,x1) then {0,1} else if e=s(u,x2) then {2,3} else {4,5}
   have ul:∀{e:zS2 V},e∈G.edgeSet→(∀ q∈e,q∉S)→e=s(u,x1)∨e=s(u,x2)∨e=s(x1,x2):= by
    intro e he ho;rcases zMK e with⟨⟨a,b⟩,rfl⟩
    have ha:a=u∨a=x1∨a=x2:= by
     have:=ho a (zSL a b);simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at this;exact this
    have hb:b=u∨b=x1∨b=x2:= by
     have:=ho b (zSR a b);simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at this;exact this
    have hj:a≠b:=(G.mem_edgeSet.1 he).ne
    rcases ha with rfl|rfl|rfl<;>rcases hb with rfl|rfl|rfl
    · exact(hj rfl).elim
    · exact zIL rfl
    · exact zIR (zIL rfl)
    · exact zIL zSW
    · exact(hj rfl).elim
    · exact zIR (zIR rfl)
    · exact zIR (zIL zSW)
    · exact zIR (zIR zSW)
    · exact(hj rfl).elim
   have mc:s(u,x1)≠s(u,x2):=fun h=>(by obtain⟨_,g⟩|⟨g,_⟩:=zSE.1 h<;>[exact h8 g;exact hr g])
   have pb:s(u,x1)≠s(x1,x2):=fun h=>(by obtain⟨g,_⟩|⟨g,_⟩:=zSE.1 h<;>[exact jq g;exact hr g])
   have pc:s(u,x2)≠s(x1,x2):=fun h=>(by obtain⟨g,_⟩|⟨g,_⟩:=zSE.1 h<;>[exact jq g;exact hr g])
   have mp:∀{g7 ga:zS2 V},g7∈G.edgeSet→ ga∈G.edgeSet→ g7≠ga→
    (∀ q∈g7,q∉S)→(∀ q∈ga,q∉S)→Disjoint (fC g7) (fC ga):= by
    intro g7 ga k j m o1 o2
    rcases ul k o1 with rfl|rfl|rfl<;>rcases ul j o2 with rfl|rfl|rfl <;>
     (first | exact(m rfl).elim |
      (simp only[fC,↓reduceIte,if_neg mc.symm,if_neg pb.symm,if_neg pc.symm]
       rw[zDL];intro z jw ji;simp only[zMI,zMS,zFX] at jw ji;omega))
   have pz:∀{e:zS2 V},e∈G.edgeSet→(∀ q∈e,q∉S)→(fC e).card=2:= by
    intro e he ho;dsimp only[fC];split_ifs<;>simp
   exact qT jf g9 fC (fun e he ho=>pz he ho) (fun g7 ga k j m o1 o2 _=>mp k j m o1 o2)
    (fun g7 ga k j m o1 o2 _ he=> by
     have hd:=mp k j m o1 o2;rw[he,disjoint_self] at hd
     have hc:=pz j o2;rw[show fC ga=∅ from hd,zCE2] at hc;omega)
  next=>
   rcases q0m mv h8 (zAY k5) (zAY ky) with
   ⟨u',vr,vy,huu',jt⟩
   let S:zFS V:=univ\{x1,x2};have vq:u∈S:=zMD.2 ⟨zMU
    u,by simp only[zMI,zMS];exact not_or.2 ⟨jq,hr⟩⟩
   have kb:u'∈S:=zMD.2 ⟨zMU u',by simp only[zMI,zMS];exact not_or.2 ⟨vr,vy⟩⟩
   have hw:Fintype.card (S:Set V)<n:=q0g gz x1 (by simp[S]);obtain⟨hd',hc',h7⟩:=qF G S gn gp hk4
   obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S:Set V)) rfl hd' hc' h7;let gc:zS2 (S:Set V):=s(⟨u,vq⟩,⟨u',
    kb⟩);have j6:gc∈(zID3 G (S:Set V)).edgeFinset:=mem_edgeFinset.2 huu';let eu:=f0 gc;have
    vp:eu.card=2:=g9.1 huu';let E':=((zID3 G (S:Set V)).edgeFinset.erase gc).filter fun d=>(⟨u',
    kb⟩:(S:Set V))∈d;let Mu:=E'.image f0;have vm:=q0k g9 ⟨u',kb⟩ gc
   have t6:Mu.card≤2:= by
    have hdu:(zID3 G (S:Set V)).degree ⟨u',kb⟩≤3:=hd' ⟨u',kb⟩
    have h2:=vm.2;rw[if_pos ⟨j6,zSR _ _⟩] at h2
    exact le_trans (by convert h2) (Nat.sub_le_sub_right hdu 1)
   let R1:F8:=univ\eu;have rm:R1.card=6:=(by rw[zCD2 (zSU _),zCU,zFF,vp])
   rcases qD (U:=R1) (by omega) (F:=Mu) (by omega) with
    ⟨p1,t3,r8,vx⟩;let R2:F8:=R1\p1;have r3:R2.card=4:=(by rw[zCD2 t3,rm,r8])
   rcases qD (U:=R2) (by omega) (F:=Mu) (by omega) with
    ⟨p2,pk,pg,ra⟩;let p3:F8:=R2\p2;have j9:p3.card=2:=(by rw[zCD2 pk,r3,pg]);have uq:Disjoint p1
    eu:=zDO t3 zSD2;have vu:Disjoint p2 eu:=zDO (pk.trans zSB2) zSD2;have vv:Disjoint p3 eu:=zDO
    (zSB2.trans zSB2) zSD2;have ta:Disjoint p2 p1:=zDO pk zSD2;have h9:Disjoint p3 p1:=zDO zSB2
    zSD2;have gx:Disjoint p3 p2:=zSD2;let K:zFS (zS2 V):={s(u,x1),s(u,x2),s(x1,x2)};have mc:s(u,
    x1)≠s(u,x2):=fun h=>(by obtain⟨_,g⟩|⟨g,_⟩:=zSE.1 h<;>[exact h8 g;exact hr g])
   have pb:s(u,x1)≠s(x1,x2):=fun h=>(by obtain⟨g,_⟩|⟨g,_⟩:=zSE.1 h<;>[exact jq g;exact hr g])
   have pc:s(u,x2)≠s(x1,x2):=fun h=>(by obtain⟨g,_⟩|⟨g,_⟩:=zSE.1 h<;>[exact jq g;exact hr g])
   let g:zS2 V→F8:=fun e=>if e=s(u,x1) then p1 else if e=s(u,x2) then p2 else p3
   have m6:∀ e∈G.edgeSet,¬(∀ q∈e,q∈S)→e∈K:= by
    intro e he j0;push Not at j0;rcases j0 with⟨q,jj,gw⟩;have pv:q=x1∨q=x2:=
     (by simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at gw;exact gw)
    have hl:=zOS jj;have hadj:G.Adj q (zMO2 jj):=G.mem_edgeSet.1 (hl.symm▸he);obtain rfl|rfl:=pv
    · have hm:=(zNF G q _).2 hadj;rw[mw] at hm;simp only[zMI,zMS] at hm
      rcases hm with h|h<;>rw[←hl,h] <;>simp[K,zSW]
    · have hm:=(zNF G q _).2 hadj;rw[mm] at hm;simp only[zMI,zMS] at hm
      rcases hm with h|h<;>rw[←hl,h] <;>simp[K,zSW]
   have t2:∀ g7∈K,∀ ga∈K,g7≠ga→Disjoint (g g7) (g ga):= by
    intro g7 m1 ga m2 m;simp only[K,zMI,zMS] at m1 m2
    rcases m1 with rfl|rfl|rfl<;>rcases m2 with rfl|rfl|rfl <;>
     (first | exact(m rfl).elim |
      simp only[g,↓reduceIte,if_neg mc.symm,if_neg pb.symm,if_neg pc.symm,
       ta,ta.symm,h9,h9.symm,gx,gx.symm])
   have vk:∀ e∈K,(g e).card=2:=(by intro e _;dsimp only[g];split_ifs<;>assumption)
   have jl:∀{a b:F8},a.card=2→Disjoint a b→ a≠b:=
    fun {s t} hc hd he=> by rw[←he,disjoint_self] at hd;rw[show s=∅ from hd,zCE2] at hc;omega
   exact qg huu' vq kb (fun z hz vw=> by
    have hm:=(zNF G u z).2 vw;rw[jt] at hm;have px:=(zMD.1 hz).2;obtain rfl|hm:=zMI.1 hm
    · exact(px (zI0 _ _)).elim
    · obtain rfl|hm:=zMI.1 hm
      · exact(px (zI1 (zS0 _))).elim
      · exact zMS.1 hm)
    (hd' ⟨u',kb⟩) g9 m6
    (fun e hk=> by
     simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl:=hk
     · exact⟨zAY k5,fun h=>(zMD.1 (h x1 (zSR u x1))).2 (zI0 x1 _)⟩
     · exact⟨zAY ky,fun h=>(zMD.1 (h x2 (zSR u x2))).2 (zI1 (zS0 x2))⟩
     · exact⟨p5,fun h=>(zMD.1 (h x1 (zSL x1 x2))).2 (zI0 x1 _)⟩)
    (fun e hk z wq wn=> by
     have px:=(zMD.1 wn).2;have n1:z≠x1:=fun h=>px (h▸zI0 _ _);have n2:z≠x2:=fun h=>px (h▸zI1
      (zS0 _));simp only[K,zMI,zMS] at hk
     rcases hk with rfl|rfl|rfl<;>rcases zSM.1 wq with h|h <;>
      (first | exact h | exact(n1 h).elim | exact(n2 h).elim))
    vk (fun g7 m1 ga m2 m _=>t2 g7 m1 ga m2 m)
    (fun g7 m1 ga m2 m=>jl (vk g7 m1) (t2 g7 m1 ga m2 m))
    (fun e hk _=> by dsimp only[g];split_ifs<;>assumption)
    (fun e hk=> by
     dsimp only[g];split_ifs
     · exact jl r8 uq
     · exact jl pg vu
     · exact jl j9 vv)
    (fun e hk wo es gb kn=> by
     simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl:=hk
     · rw[show g s(u,x1)=p1 by simp[g]] at kn;exact vx (kn▸zIG f0 gb)
     · rw[show g s(u,x2)=p2 by simp[g,mc.symm]] at kn;exact ra (kn▸zIG f0 gb)
     · obtain h|h:=zSM.1 wo
       · exact jq h
       · exact hr h)
 next=>
  let S0:zFS V:=univ\{x1,x2};have vg:u∈S0:=zMD.2 ⟨zMU
   u,by simp only[zMI,zMS];exact not_or.2 ⟨jq,hr⟩⟩
  have un:v∈S0:=zMD.2 ⟨zMU v,by simp only[zMI,zMS];exact not_or.2 ⟨pt,vf⟩⟩
  have hw:Fintype.card (S0:Set V)<n:=q0g gz x1 (by simp[S0]);obtain⟨hd',hc',h7⟩:=qF G S0 gn
   gp hk4;obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S0:Set V)) rfl hd' hc' h7;let G':zSG V:=zDE G {s(x1,
   x2)};have gy:∀ q:V,G'.degree q≤3:=fun q=>(SimpleGraph.degree_le_of_le (G.deleteEdges_le
   _)).trans (gn q)
  have rh:zID3 G' (S0:Set V)=zID3 G (S0:Set V):= by
   ext a b;simp only[induce_adj,G',zDA,zMS2,Sym2.eq,Sym2.rel_iff',zPX,and_iff_left_iff_imp]
   intro _ h;cases h with
   | inl p=>exact(zMD.1 a.2).2 (p.1▸zI0 _ _)
   | inr p=>exact(zMD.1 b.2).2 ((Prod.mk.inj p).2.symm▸zI0 _ _)
  obtain⟨fL,jp⟩:=q0f f0
  have pl:z2T (zID3 G' (S0:Set V)) 8 (fun e=>fL (e.map Subtype.val)):= by
   rw[rh];simpa only [jp] using g9
  have m7:G'.Adj x1 u:= by
   rw[zDA];refine⟨k5,fun h=>?_⟩;obtain⟨_,g⟩|⟨g,_⟩:=zSE.1 (zMS2.1 h)<;>[exact hr g;exact h8 g]
  have ma:G'.Adj x2 v:= by
   rw[zDA];refine⟨ky,fun h=>?_⟩;obtain⟨g,_⟩|⟨_,g⟩:=zSE.1 (zMS2.1 h)<;>[exact h8 g.symm;
    exact pt g]
  rcases qL (G:=G') gy pl (fun h=>(zMD.1 h).2 (zI0 x1 _)) vg m7 (fun w _ r2=> by
   obtain⟨ha,hn⟩:=zDA.1 r2;have hm:=(zNF G x1 w).2 ha;rw[mw] at hm;simp only[zMI,zMS] at hm
   exact hm.resolve_left fun h=>hn (h▸Set.mem_singleton _))
   (X:=∅) (by simp) with⟨p1,_,w7⟩;let f1:zS2 V→F8:=fun e=>if e=s(x1,u) then p1 else fL e;let
   S1:zFS V:=insert x1 S0
  rcases qL (G:=G') (S:=S1) (f:=f1) gy w7 (fun h=> by
   obtain h|h:=zMI.1 h
   · exact h8 h.symm
   · exact(zMD.1 h).2 (zI1 (zS0 x2)))
   (zI1 un) ma
   (fun w _ r2=> by
    obtain⟨ha,hn⟩:=zDA.1 r2;have hm:=(zNF G x2 w).2 ha;rw[mm] at hm;simp only[zMI,zMS] at hm
    exact hm.resolve_left fun h=>hn (h ▸ by rw[zSW];exact Set.mem_singleton _))
   (X:={p1}) (by simp) with⟨p2,ra,wp⟩
  have t4:p2≠p1:=zMS.not.1 ra
  have t1:∀ q:V,q∈insert x2 S1:=fun q=> by
   by_cases q2:q=x2
   · exact q2▸zI0 x2 S1
   · refine zI1 ?_
     by_cases q1:q=x1<;>[exact q1▸zI0 x1 S0;
      (exact zI1 (zMD.2 ⟨zMU q,by simp only[zMI,zMS];exact not_or.2 ⟨q1,q2⟩⟩))]
  have xg:=q06 t1 wp;let f2:zS2 V→F8:=fun e=>if e=s(x2,v) then p2 else if e=s(x1,u) then p1 else
   fL e
  have ju:z2T G' 8 f2:= by
   have wu:(fun e:zS2 V=>(if (e.map fun q=>(⟨q,t1 q⟩:((insert x2 S1:zFS V):Set V))).map
    Subtype.val=s(x2,v)
    then p2 else f1 ((e.map fun q=>(⟨q,t1 q⟩:((insert x2 S1:zFS V):Set V))).map
     Subtype.val)))=f2:= by
    funext e
    have wt:((e.map fun q=>(⟨q,t1 q⟩:((insert x2 S1:zFS V):Set V))).map Subtype.val)=e:= by
     induction e using Sym2.ind with|_ a b=>rfl
    simp only[wt,f1,f2]
   rwa[wu] at xg
  have pd:s(x1,u)≠s(x2,v):=fun h=> by
   obtain⟨g,_⟩|⟨g,g'⟩:=zSE.1 h<;>[exact h8 g;exact pt g.symm]
  have h5:f2 s(x1,u)=p1:=(by simp[f2,pd]);have h6:f2 s(x2,v)=p2:=(by simp[f2]);have
   r8:p1.card=2:=h5▸ju.1 m7;have pg:p2.card=2:=h6▸ju.1 ma;let Eu:=(G'.edgeFinset.erase s(x1,
   u)).filter fun d=>u∈d;let Ev:=(G'.edgeFinset.erase s(x2,v)).filter fun d=>v∈d;let B:=Eu.image
   f2∪Ev.image f2;have yi:B.card≤4:=(by
   have bu:=(q0k ju u s(x1,u)).2;rw[if_pos ⟨mem_edgeFinset.2 m7,zSR x1 u⟩] at bu;have bv:=(q0k ju
    v s(x2,v)).2;rw[if_pos ⟨mem_edgeFinset.2 ma,zSR x2 v⟩] at bv;have:=gy u;have:=gy v;
    have yh:(Eu.image f2).card≤2:=bu.trans (by omega);have y5:(Ev.image f2).card≤2:=
    bv.trans (by omega);exact(zKL (Eu.image f2) (Ev.image f2)).trans (by omega))
  let U:F8:=univ\(p1∪p2);have x4:4≤U.card:=(by rw[zCD2 (zSU _),zCU,zFF];have:=zKL p1 p2;omega)
  obtain⟨p3,tc,j9,tb⟩:=qD x4 (F:=B) (by omega);have h9:Disjoint p3 p1:=zDO tc (zDP zUL zSD2)
  have gx:Disjoint p3 p2:=zDO tc (zDP zUR zSD2);let f:zS2 V→F8:=fun e=>if e=s(x1,x2) then
   p3 else f2 e
  have gm:∀{e:zS2 V},e∈G.edgeSet→e≠s(x1,x2)→e∈G'.edgeSet:= by
   intro e he hn;rcases zMK e with⟨⟨a,b⟩,rfl⟩;exact(zDA.2 ⟨he,hn⟩)
  have gd:∀{e:zS2 V},e∈G'.edgeSet→(∃ q,q∈s(x1,x2)∧q∈e)→e=s(x1,u)∨e=s(x2,v):= by
   intro e he ⟨q,pv,jj⟩;have hl:=zOS jj;obtain⟨hadj,k6⟩:=zDA.1 (G'.mem_edgeSet.1 (hl.symm▸he))
   obtain rfl|rfl:=zSM.1 pv
   · have hm:=(zNF G q _).2 hadj;rw[mw] at hm;simp only[zMI,zMS] at hm;exact zIL
      (by rw[←hl,hm.resolve_left fun h=>k6 (h▸rfl)])
   · have hm:=(zNF G q _).2 hadj;rw[mm] at hm;simp only[zMI,zMS] at hm
     exact zIR (by
      rw[←hl,hm.resolve_left fun h=>
      k6 (by rw[h,zSW];rfl)])
  refine⟨f,fun e he=>?_,fun g7 ga k j m hv=>?_,fun g7 ga k j m ⟨e,ge,⟨a,kg,h4⟩,⟨b,kh,kf⟩⟩=>?_⟩
  · by_cases h:e=s(x1,x2)
    · simp[f,h,j9]
    · simp only[f,if_neg h];exact ju.1 (gm he h)
  next=>
   by_cases m1:g7=s(x1,x2)<;>by_cases m2:ga=s(x1,x2)
   · exact(m (m1.trans m2.symm)).elim
   · subst m1;simp only[f,↓reduceIte,if_neg m2];obtain rfl|rfl:=gd (gm j m2) hv<;>[
      (rw[h5];exact h9);(rw[h6];exact gx)]
   · subst m2;simp only[f,if_neg m1,↓reduceIte];obtain⟨q,q1,q2⟩:=hv;obtain rfl|rfl:=gd (gm k m1)
      ⟨q,q2,q1⟩<;>[(rw[h5];exact h9.symm);(rw[h6];exact gx.symm)]
   · simp only[f,if_neg m1,if_neg m2];exact ju.2.1 (gm k m1) (gm j m2) m hv
  next=>
   have my:∀{d:zS2 V},d∈G'.edgeSet→(∃ x,x∈s(x1,x2)∧x∈e)→(∃ y,y∈e∧y∈d)→p3≠f2 d:= by
    intro d hd ⟨x,hx12',tj⟩ ⟨y,p7,r4⟩
    by_cases p6:e=s(x1,x2)
    · obtain rfl|rfl:=gd hd ⟨y,p6▸p7,r4⟩
      · rw[h5];exact fun h=> by rw[←h,disjoint_self] at h9;rw[show p3=∅ from h9,zCE2] at j9;omega
      · rw[h6];exact fun h=> by rw[←h,disjoint_self] at gx;rw[show p3=∅ from gx,zCE2] at j9;omega
    next=>
     obtain rfl|rfl:=gd (gm ge p6) ⟨x,hx12',tj⟩
     next=>
      by_cases hd1':d=s(x1,u)
      · rw[hd1',h5];exact fun h=> by
         rw[←h,disjoint_self] at h9;rw[show p3=∅ from h9,zCE2] at j9;omega
      next=>
       obtain rfl|rfl:=zSM.1 p7
       · obtain rfl|rfl:=gd hd ⟨y,zSL _ _,r4⟩
         · exact(hd1' rfl).elim
         · rw[h6];exact fun h=> by
            rw[←h,disjoint_self] at gx;rw[show p3=∅ from gx,zCE2] at j9;omega
       · exact fun h=>tb (zUL2 _ (h▸zIG f2 (zMF.2 ⟨zME.2 ⟨hd1',mem_edgeFinset.2 hd⟩,r4⟩)))
     next=>
      by_cases hd2':d=s(x2,v)
      · rw[hd2',h6];exact fun h=> by
         rw[←h,disjoint_self] at gx;rw[show p3=∅ from gx,zCE2] at j9;omega
      next=>
       obtain rfl|rfl:=zSM.1 p7
       · obtain rfl|rfl:=gd hd ⟨y,zSR _ _,r4⟩
         · rw[h5];exact fun h=> by
            rw[←h,disjoint_self] at h9;rw[show p3=∅ from h9,zCE2] at j9;omega
         · exact(hd2' rfl).elim
       · exact fun h=>tb (zUR2 _ (h▸zIG f2 (zMF.2 ⟨zME.2 ⟨hd2',mem_edgeFinset.2 hd⟩,r4⟩)))
   by_cases m1:g7=s(x1,x2)<;>by_cases m2:ga=s(x1,x2)
   · exact(m (m1.trans m2.symm)).elim
   · subst m1;simp only[f,↓reduceIte,if_neg m2];exact my (gm j m2) ⟨a,kg,h4⟩ ⟨b,kh,kf⟩
   · subst m2;simp only[f,if_neg m1,↓reduceIte];exact(my (gm k m1) ⟨b,kf,kh⟩ ⟨a,h4,kg⟩).symm
   next=>
    simp only[f,if_neg m1,if_neg m2]
    by_cases p6:e=s(x1,x2)
    next=>
     rcases gd (gm k m1) ⟨a,p6▸h4,kg⟩ with rfl|rfl <;>obtain rfl|rfl:=gd (gm j m2) ⟨b,p6▸kh,kf⟩
     · exact(m rfl).elim
     · rw[h5,h6];exact t4.symm
     · rw[h6,h5];exact t4
     · exact(m rfl).elim
    · exact ju.2.2 (gm k m1) (gm j m2) m ⟨e,gm ge p6,⟨a,kg,h4⟩,⟨b,kh,kf⟩⟩
private lemma q7n {V : Type*} {a b c d : V} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
 s(a, b) ≠ s(c, d) := fun h=>
 (zSE.1 h).elim (fun p => h1.elim (fun n => n p.1) (fun n => n p.2))
  (fun p => h2.elim (fun n => n p.1) (fun n => n p.2))
private lemma q7p {V : Type*} {a w z b : V} (h1 : a ≠ w) (h2 : a ≠ z) (h3 : a ≠ b)
 (h4 : w ≠ z) (h5 : w ≠ b) (h6 : z ≠ b) :
 s(a, w) ≠ s(a, z) ∧ s(a, w) ≠ s(w, z) ∧ s(a, w) ≠ s(b, w) ∧ s(a, w) ≠ s(b, z) ∧
 s(a, z) ≠ s(w, z) ∧ s(a, z) ≠ s(b, w) ∧ s(a, z) ≠ s(b, z) ∧ s(w, z) ≠ s(b, w) ∧
 s(w, z) ≠ s(b, z) ∧ s(b, w) ≠ s(b, z) :=
 ⟨q7n (zIR h4) (zIL h2), q7n (zIL h1) (zIL h2), q7n (zIL h3) (zIL h1), q7n (zIL h3) (zIL h2),
  q7n (zIL h1) (zIL h2), q7n (zIL h3) (zIL h1), q7n (zIL h3) (zIL h2), q7n (zIL h5) (zIR h6),
  q7n (zIL h5) (zIL h4), q7n (zIR h4) (zIL h6.symm)⟩
open Finset SimpleGraph in
private lemma q7b1.{u1} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} [zFT W] [zDQ W] (H : zSG W)
 [zRL H.Adj], Fintype.card W = m → (∀ v : W, H.degree v ≤ 3) → zCW H → zKF H →
 ∃ f : zS2 W → F8, z2T H 8 f) {V : Type u1} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj]
 (gz : Fintype.card V = n) (gn : ∀ v : V, G.degree v ≤ 3) (gp : zCW G) (hk4 : zKF G)
 {w z : V} (rf : G.Adj w z) (a b : V) (hj : a ≠ b) (vd : ¬ G.Adj a b) (tl : G.Adj w a)
 (tx : G.Adj z a) (ts : G.Adj w b) (u4 : G.Adj z b) (w9 : zNB G w = {z, a, b})
 (w8 : zNB G z = {w, a, b}) (v3 : G.degree a = 3) (k3 : zNB G b = {w, z}) :
 ∃ f : zS2 V → F8, z2T G 8 f := by
 classical
 have jm:=rf.ne;have tq:=tl.ne;have wm:=ts.ne;have tn:=tx.ne;have x9:=
  u4.ne;obtain⟨a',us,w1,haa',wv⟩:=q0m v3 jm (zAY tl) (zAY
  tx);have v8:a'≠b:=fun h=>vd (h▸haa');let S:zFS V:=univ\{w,z,b};have uz:a∈S:=zMD.2 ⟨zMU
  a,by simp only[zMI,zMS];exact not_or.2 ⟨tq.symm,not_or.2 ⟨tn.symm,hj⟩⟩⟩
 have k9:a'∈S:=zMD.2 ⟨zMU a',by simp only[zMI,zMS];exact not_or.2 ⟨us,not_or.2 ⟨w1,v8⟩⟩⟩
 have hw:Fintype.card (S:Set V)<n:=q0g gz w (by simp[S]);obtain⟨hd',hc',h7⟩:=qF G S gn gp hk4
 obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S:Set V)) rfl hd' hc' h7;let qm:zS2 (S:Set V):=s(⟨a,uz⟩,⟨a',
  k9⟩);let ea:=f0 qm;have td:ea.card=2:=g9.1 haa';let E':=((zID3 G (S:Set V)).edgeFinset.erase
  qm).filter fun d=>(⟨a',k9⟩:(S:Set V))∈d;let Ma:=E'.image f0
 have xr:Ma.card≤2:= by
  have hda:(zID3 G (S:Set V)).degree ⟨a',k9⟩≤3:=hd' ⟨a',k9⟩
  have h2:=(q0k g9 ⟨a',k9⟩ qm).2;rw[if_pos ⟨mem_edgeFinset.2 haa',zSR _ _⟩] at h2
  exact(le_trans (by convert h2) (Nat.sub_le_sub_right hda 1))
 let R1:F8:=univ\ea;have rm:R1.card=6:=(by rw[zCD2 (zSU _),zCU,zFF,td])
 rcases qD (U:=R1) (by omega) (F:=Ma) (by omega) with
  ⟨jx,pw,m5,u3⟩;let R2:F8:=R1\jx;have r3:R2.card=4:=(by rw[zCD2 pw,rm,m5])
 rcases qD (U:=R2) (by omega) (F:=Ma) (by omega) with
  ⟨k0,mf,m9,tr⟩;let kp:F8:=R2\k0;have tu:kp.card=2:=(by rw[zCD2 mf,r3,m9]);obtain⟨c0,c1,xi,mn⟩:=
  zC2.1 td;obtain⟨c2,c3,h23',kq⟩:=zC2.1 m5;obtain⟨c4,c5,ww,ko⟩:=zC2.1 m9;have jr:Disjoint jx
  ea:=zDO pw zSD2;have jn:Disjoint k0 ea:=zDO (mf.trans zSB2) zSD2;have ps:Disjoint kp ea:=zDO
  (zSB2.trans zSB2) zSD2;have jo:Disjoint k0 jx:=zDO mf zSD2;have kw:Disjoint kp jx:=zDO zSB2
  zSD2;have ks:Disjoint kp k0:=zSD2;let kt:F8:={c0,c4};let jz:F8:={c1,c2};have kx:c0∈ea:=mn▸zI0
  c0 {c1};have kr:c1∈ea:=mn▸zI1 (zS0 c1);have ka:c2∈jx:=kq▸zI0 c2 {c3};have tg:c3∈jx:=kq▸zI1
  (zS0 c3);have k7:c4∈k0:=ko▸zI0 c4 {c5};have te:c5∈k0:=ko▸zI1 (zS0 c5);have r:∀{s t:F8} {x:Fin
  8},Disjoint s t→x∈s→x∉t:=fun hd hx=>zDL.1 hd hx;have w6:kt.card=2:=zCR fun h=>r jn k7
  (h▸kx);have wr:jz.card=2:=zCR fun h=>r jr ka (h▸kr)
 have gl:∀{x y:Fin 8} {s:F8},x∉s→y∉s→Disjoint ({x,y}:F8) s:=fun hx hy=>zDL.2 fun q hq hs=> by
  obtain rfl|hq:=zMI.1 hq<;>[exact hx hs;exact hy (zMS.1 hq▸hs)]
 have j7:Disjoint kt jx:=gl (r jr.symm kx) (r jo k7);have jc:Disjoint kt kp:=gl (r ps.symm kx)
  (r ks.symm k7);have jb:Disjoint jz k0:=gl (r jn.symm kr) (r jo.symm ka);have ja:Disjoint jz
  kp:=gl (r ps.symm kr) (r kw.symm ka)
 have j3:Disjoint kt jz:=gl (by simp[jz,xi,show c0≠c2 from fun h=>r jr ka (h▸kx)])
  (by
   simp[jz,show c4≠c1 from fun h=>r jn k7 (h▸kr),
   show c4≠c2 from fun h=>r jo k7 (h▸ka)]);have j2:∀{s t:F8} {x:Fin 8},x∈s→x∉t→s≠t:=fun hx hn
  he=>hn (he▸hx);let K:zFS (zS2 V):={s(a,w),s(a,z),s(w,z),s(b,w),s(b,z)};let g:zS2 V→F8:=fun e=>
  if e=s(a,w) then jx else if e=s(a,z) then k0 else if e=s(w,z) then kp
  else if e=s(b,w) then kt else jz
 obtain⟨r5,pq,r9,r0,r7,rl,pm,pr,ph,pn⟩:=q7p tq.symm tn.symm hj jm wm x9
 have gi:g s(a,w)=jx:=(by simp[g]);have gf:g s(a,z)=k0:=(by simp[g,r5.symm]);have gq:g s(w,
  z)=kp:=(by simp[g,pq.symm,r7.symm]);have gu:g s(b,w)=kt:=(by simp[g,r9.symm,rl.symm,pr.symm])
 have ht:g s(b,z)=jz:=(by simp[g,r0.symm,pm.symm,ph.symm,pn.symm])
 have m6:∀ e∈G.edgeSet,¬(∀ q∈e,q∈S)→e∈K:= by
  intro e he j0;push Not at j0;rcases j0 with⟨q,jj,gw⟩;have wc:q=w∨q=z∨q=b:=
   (by simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at gw;exact gw)
  have hl:=zOS jj;have hadj:G.Adj q (zMO2 jj):=G.mem_edgeSet.1 (hl.symm▸he);have wl:s(a,w)∈K:=
   zI0 _ _;have wk:s(a,z)∈K:=zI1 (zI0 _ _);have uw:s(w,z)∈K:=zI1 (zI1 (zI0 _ _));have ms:s(b,
   w)∈K:=zI1 (zI1 (zI1 (zI0 _ _)));have uy:s(b,z)∈K:=zI1 (zI1 (zI1 (zI1 (zS0 _))));obtain
   rfl|rfl|rfl:=wc
  · have hm:=(zNF G q _).2 hadj;rw[w9] at hm;simp only[zMI,zMS] at hm
    rcases hm with h|h|h<;>rw[←hl,h]
    · exact uw
    · exact zSW▸wl
    · exact zSW▸ms
  · have hm:=(zNF G q _).2 hadj;rw[w8] at hm;simp only[zMI,zMS] at hm
    rcases hm with h|h|h<;>rw[←hl,h]
    · exact zSW▸uw
    · exact zSW▸wk
    · exact zSW▸uy
  · have hm:=(zNF G q _).2 hadj;rw[k3] at hm;simp only[zMI,zMS] at hm
    rcases hm with h|h<;>rw[←hl,h]
    · exact ms
    · exact uy
 have mb:∀{p1 q1' p2 q2':V},p1≠p2→p1≠q2'→q1'≠p2→q1'≠q2'→¬∃ x,x∈s(p1,q1')∧x∈s(p2,q2'):= by
  rintro p1 q1' p2 q2' k j g3 g4 ⟨x,m1,m2⟩
  rcases zSM.1 m1 with rfl|rfl<;>rcases zSM.1 m2 with h|h<;>exact zAB h (by assumption)
 have jy:∀{s t:F8},s.card=2→Disjoint s t→s≠t:=
  fun {s t} hc hd he=> by rw[←he,disjoint_self] at hd;rw[show s=∅ from hd,zCE2] at hc;omega
 exact qg haa' uz k9 (fun q hq wd=> by
  have hm:=(zNF G a q).2 wd;rw[wv] at hm;have gw:=(zMD.1 hq).2;obtain rfl|hm:=zMI.1 hm
  · exact(gw (zI0 _ _)).elim
  · obtain rfl|hm:=zMI.1 hm
    · exact(gw (zI1 (zI0 _ _))).elim
    · exact zMS.1 hm)
  (hd' ⟨a',k9⟩) g9 m6
  (fun e hk=> by
   simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl|rfl|rfl:=hk
   · exact⟨zAY tl,fun h=>(zMD.1 (h w (zSR a w))).2 (by simp)⟩
   · exact⟨zAY tx,fun h=>(zMD.1 (h z (zSR a z))).2 (by simp)⟩
   · exact⟨rf,fun h=>(zMD.1 (h w (zSL w z))).2 (by simp)⟩
   · exact⟨zAY ts,fun h=>(zMD.1 (h w (zSR b w))).2 (by simp)⟩
   · exact⟨zAY u4,fun h=>(zMD.1 (h z (zSR b z))).2 (by simp)⟩)
  (fun e hk q jj ti=> by
   have gw:=(zMD.1 ti).2;have nw:q≠w:=fun h=>gw (h▸zI0 _ _);have nz:q≠z:=fun h=>gw (h▸zI1 (zI0
    _ _));have nb:q≠b:=fun h=>gw (h▸zI1 (zI1 (zS0 _)));simp only[K,zMI,zMS] at hk
   rcases hk with rfl|rfl|rfl|rfl|rfl<;>rcases zSM.1 jj with h|h <;>
    (first | exact h | exact(nw h).elim | exact(nz h).elim | exact(nb h).elim))
  (g:=g) (fun e _=> by dsimp only[g];split_ifs<;>assumption)
  (fun g7 m1 ga m2 m hv=> by
   simp only[K,zMI,zMS] at m1 m2
   rcases m1 with rfl|rfl|rfl|rfl|rfl <;>rcases m2 with rfl|rfl|rfl|rfl|rfl <;>
    (first
     | exact(m rfl).elim
     | (rw[gi,gf];exact jo.symm) | (rw[gf,gi];exact jo)
     | (rw[gi,gq];exact kw.symm) | (rw[gq,gi];exact kw)
     | (rw[gi,gu];exact j7.symm) | (rw[gu,gi];exact j7)
     | (rw[gf,gq];exact ks.symm) | (rw[gq,gf];exact ks)
     | (rw[gf,ht];exact jb.symm) | (rw[ht,gf];exact jb)
     | (rw[gq,gu];exact jc.symm) | (rw[gu,gq];exact jc)
     | (rw[gq,ht];exact ja.symm) | (rw[ht,gq];exact ja)
     | (rw[gu,ht];exact j3) | (rw[ht,gu];exact j3.symm)
     | exact(mb hj tn.symm wm jm hv).elim
     | exact(mb hj.symm wm.symm tn jm.symm hv).elim
     | exact(mb hj tq.symm x9 jm.symm hv).elim
     | exact(mb hj.symm x9.symm tq jm hv).elim))
  (fun g7 m1 ga m2 m=> by
   have vh:k0≠kt:=j2 te (by simp[kt,ww.symm,show c5≠c0 from fun h=>r jn te (h▸kx)]);have
    vb:jx≠jz:=j2 tg (by simp[jz,h23'.symm,show c3≠c1 from fun h=>r jr tg (h▸kr)]);simp only[K,
    zMI,zMS] at m1 m2
   rcases m1 with rfl|rfl|rfl|rfl|rfl <;>rcases m2 with rfl|rfl|rfl|rfl|rfl <;>
    (first
     | exact(m rfl).elim
     | (rw[gf,gu];exact vh) | (rw[gu,gf];exact vh.symm)
     | (rw[gi,ht];exact vb) | (rw[ht,gi];exact vb.symm)
     | (simp only[gi,gf,gq,gu,ht]
        exact jy (by assumption) (by
         first
         | exact jo | exact jo.symm | exact kw | exact kw.symm
         | exact ks | exact ks.symm | exact j7 | exact j7.symm
         | exact jc | exact jc.symm | exact jb | exact jb.symm
         | exact ja | exact ja.symm | exact j3 | exact j3.symm))))
  (fun e hk h4=> by
   simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl|rfl|rfl:=hk
   · rw[gi];exact jr
   · rw[gf];exact jn
   · exact((@Sym2.mem_iff V a _ _).1 h4).elim (fun h=>(tq h.symm).elim) (fun h=>(tn h.symm).elim)
   · exact((@Sym2.mem_iff V a _ _).1 h4).elim (fun h=>(hj h).elim) (fun h=>(tq h.symm).elim)
   · exact((@Sym2.mem_iff V a _ _).1 h4).elim (fun h=>(hj h).elim) (fun h=>(tn h.symm).elim))
  (fun e hk=> by
   simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl|rfl|rfl:=hk
   · rw[gi];exact jy m5 jr
   · rw[gf];exact jy m9 jn
   · rw[gq];exact jy tu ps
   · rw[gu];exact j2 (zI1 (zS0 c4)) (r jn k7)
   · rw[ht];exact j2 (zI1 (zS0 c2)) (r jr ka))
  (fun e hk h4 es gb kn=> by
   simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl|rfl|rfl:=hk
   · rw[gi] at kn;exact u3 (kn▸zIG f0 gb)
   · rw[gf] at kn;exact tr (kn▸zIG f0 gb)
   · exact((@Sym2.mem_iff V a _ _).1 h4).elim (fun h=>(tq h.symm).elim) (fun h=>(tn h.symm).elim)
   · exact((@Sym2.mem_iff V a _ _).1 h4).elim (fun h=>(hj h).elim) (fun h=>(tq h.symm).elim)
   · exact((@Sym2.mem_iff V a _ _).1 h4).elim (fun h=>(hj h).elim) (fun h=>(tn h.symm).elim))
private lemma qU {A : Type*} [zDQ A] {a b c d : A} (l : a ≠ c) (j : a ≠ d) (h : b ≠ c)
 (k : b ≠ d) : Disjoint ({a, b} : zFS A) {c, d} := by
 rw[zDL];intro x f g;rcases zMI.1 f with rfl|f<;>rcases zMI.1 g with rfl|g<;>(first
  | exact l rfl | exact j (zMS.1 g) | exact h (zMS.1 f).symm
  | exact k ((zMS.1 f).symm.trans (zMS.1 g)))
open Finset SimpleGraph in
private lemma q7b.{u1} {n : ℕ} (ih : ∀ m < n, ∀ {W : Type u1} [zFT W] [zDQ W] (H : zSG W) [zRL
 H.Adj], Fintype.card W = m → (∀ v : W, H.degree v ≤ 3) → zCW H → zKF H → ∃ f : zS2 W → F8, z2T H 8
 f) {V : Type u1} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj] (gz : Fintype.card V = n) (gn :
 ∀ v : V, G.degree v ≤ 3) (gp
 : zCW G) (hk4 : zKF G) (_ : ¬∃ x : V, G.degree x = 0) (t0 : ∀ v : V, G.degree v = 2 ∨ G.degree v
 = 3) (kj : ¬IsDiamondFree G) : ∃ f : zS2 V → F8, z2T G 8 f := by
 classical
 have vn:∃ w z u v:V,u≠v∧G.Adj w z∧G.Adj w u∧G.Adj z u∧G.Adj w v∧G.Adj z v:= by
  unfold IsDiamondFree at kj;push Not at kj;exact kj
 obtain⟨w,z,u,v,j1,rf,me,j5,mg,j8⟩:=vn;have jh:¬G.Adj u v:=fun h=>hk4 ⟨w,z,u,v,rf,me,mg,j5,j8,h⟩
 have jm:w≠z:=rf.ne;have mu:w≠u:=me.ne;have ml:w≠v:=mg.ne;have p4:z≠u:=j5.ne;have mo:z≠v:=j8.ne
 have mq:zNB G w={z,u,v}:=(zEQ
  (fun q hq=> by
   simp only[zMI,zMS] at hq;obtain rfl|rfl|rfl:=hq
   · exact(zNF G w q).2 rf
   · exact(zNF G w q).2 me
   · exact(zNF G w q).2 mg)
  (by
   have:=gn w;rw[zCD]
   rw[zCI (by simp[p4,mo]),zCR j1];omega)).symm
 have mr:zNB G z={w,u,v}:=(zEQ
  (fun q hq=> by
   simp only[zMI,zMS] at hq;obtain rfl|rfl|rfl:=hq
   · exact(zNF G z q).2 rf.symm
   · exact(zNF G z q).2 j5
   · exact(zNF G z q).2 j8)
  (by
   have:=gn z;rw[zCD]
   rw[zCI (by simp[mu,ml]),zCR j1];omega)).symm
 have jg:∀{a:V},G.degree a=2→G.Adj a w→G.Adj a z→zNB G a={w,z}:=fun hd wf wx=>(zEQ (fun q hq=> by
   simp only[zMI,zMS] at hq;obtain rfl|rfl:=hq
   · exact(zNF G _ q).2 wf
   · exact(zNF G _ q).2 wx)
   (by rw[zCD,hd,zCR jm])).symm
 rcases t0 u with kv|mv<;>rcases t0 v with t9|t7
 next=>
  have jt:=jg kv (zAY me) (zAY j5);have py:=jg t9 (zAY mg) (zAY j8);let S:zFS V:=univ\{w,z,u,v}
  have hw:Fintype.card (S:Set V)<n:=q0g gz w (by simp[S]);obtain⟨hd',hc',h7⟩:=qF G S gn gp hk4
  obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S:Set V)) rfl hd' hc' h7
  have jf:∀ a∈S,∀ b:V,G.Adj a b→b∈S:= by
   intro a ha b hj;refine zMD.2 ⟨zMU b,fun hb=>?_⟩;have tp:=(zMD.1 ha).2;simp only[zMI,
    zMS] at hb tp;obtain rfl|rfl|rfl|rfl:=hb
   · have:=(zNF G b a).2 (zAY hj);rw[mq,zMI,zMI,zMS] at this
     rcases this with rfl|rfl|rfl<;>exact tp (by simp)
   · have:=(zNF G b a).2 (zAY hj);rw[mr,zMI,zMI,zMS] at this
     rcases this with rfl|rfl|rfl<;>exact tp (by simp)
   · have:=(zNF G b a).2 (zAY hj);rw[jt,zMI,zMS] at this
     rcases this with rfl|rfl<;>exact tp (by simp)
   · have:=(zNF G b a).2 (zAY hj);rw[py,zMI,zMS] at this
     rcases this with rfl|rfl<;>exact tp (by simp)
  let fC:zS2 V→F8:=fun e=>if e=s(u,w) then {0,1} else if e=s(u,z) then {2,3}
   else if e=s(w,z) then {4,5} else if e=s(v,w) then {2,6} else {0,7}
  have rs:∀{e:zS2 V},e∈G.edgeSet→(∀ q∈e,q∉S)→e=s(u,w)∨e=s(u,z)∨e=s(w,z)∨e=s(v,w)∨e=s(v,z):= by
   intro e he ho;rcases zMK e with⟨⟨a,b⟩,rfl⟩
   have ha:a=w∨a=z∨a=u∨a=v:= by
    have:=ho a (zSL a b);simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at this;exact this
   have hb:b=w∨b=z∨b=u∨b=v:= by
    have:=ho b (zSR a b);simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at this;exact this
   have hadj:G.Adj a b:=he
   rcases ha with rfl|rfl|rfl|rfl<;>rcases hb with rfl|rfl|rfl|rfl <;>
    (first
     | exact(hadj.ne rfl).elim | exact(jh hadj).elim
     | exact(jh hadj.symm).elim | simp[zSW])
  obtain⟨r5,pq,r9,r0,r7,rl,pm,pr,ph,pn⟩:=q7p mu.symm p4.symm j1 jm ml mo
  have w0:fC s(u,w)={0,1}:=(by simp[fC]);have vs:fC s(u,z)={2,3}:=(by simp[fC,r5.symm]);have
   pa:fC s(w,z)={4,5}:=(by simp[fC,pq.symm,r7.symm]);have vz:fC s(v,w)={2,6}:=
   (by simp[fC,r9.symm,rl.symm,pr.symm]);have ux:fC s(v,z)={0,7}:=
   (by simp[fC,r0.symm,pm.symm,ph.symm,pn.symm])
  have m0:∀{p1 q1' p2 q2':V},p1≠p2→p1≠q2'→q1'≠p2→q1'≠q2'→¬∃ x,x∈s(p1,q1')∧x∈s(p2,q2'):= by
   rintro p1 q1' p2 q2' k j g3 g4 ⟨x,m1,m2⟩
   rcases zSM.1 m1 with rfl|rfl<;>rcases zSM.1 m2 with h|h<;>exact zAB h (by assumption)
  exact qT jf g9 fC (fun e _ _=> by dsimp only[fC];split_ifs<;>simp)
   (fun _ _ k j m o1 o2 hv=> by
    rcases rs k o1 with rfl|rfl|rfl|rfl|rfl<;>rcases rs j o2 with rfl|rfl|rfl|rfl|rfl<;>(first
     | exact(m rfl).elim
     | exact(m0 j1 p4.symm ml jm hv).elim | exact(m0 j1.symm ml.symm p4 jm.symm hv).elim
     | exact(m0 j1 mu.symm mo jm.symm hv).elim | exact(m0 j1.symm mo.symm mu jm hv).elim
     | (simp only[w0,vs,pa,vz,ux];exact qU nofun nofun nofun nofun)))
   (fun _ _ k j m o1 o2 _ he=> by
    have ne:∀{a b:F8} (c:Fin 8),c∈a→c∉b→a≠b:=fun _ ha hb h=>hb (h▸ha)
    rcases rs k o1 with rfl|rfl|rfl|rfl|rfl<;>rcases rs j o2 with rfl|rfl|rfl|rfl|rfl<;>(first
     | exact(m rfl).elim
     | (simp only[w0,vs,pa,vz,ux] at he;first
         | exact ne 1 (zI1 (zS0 1)) (by simp) he
         | exact ne 1 (zI1 (zS0 1)) (by simp) he.symm
         | exact ne 3 (zI1 (zS0 3)) (by simp) he
         | exact ne 3 (zI1 (zS0 3)) (by simp) he.symm
         | exact ne 4 (zI0 4 {5}) (by simp) he
         | exact ne 4 (zI0 4 {5}) (by simp) he.symm
         | exact ne 6 (zI1 (zS0 6)) (by simp) he
         | exact ne 6 (zI1 (zS0 6)) (by simp) he.symm)))
 · exact q7b1 ih G gz gn gp hk4 rf v u j1.symm (fun h=>jh (zAY h)) mg j8 me j5
    (by rw[mq];ext q;simp only[zMI,zMS];exact or_congr_right or_comm)
    (by rw[mr];ext q;simp only[zMI,zMS];exact or_congr_right or_comm) t7 (jg kv (zAY me) (zAY j5))
 · exact q7b1 ih G gz gn gp hk4 rf u v j1 jh me j5 mg j8 mq mr mv (jg t9 (zAY mg) (zAY j8))
 next=>
  obtain⟨u',vl,um,huu',jt⟩:=q0m mv jm (zAY me) (zAY j5);obtain⟨v',v5,uv,hvv',py⟩:=q0m t7 jm (zAY
   mg) (zAY j8);have ur:u'≠v:=fun h=>jh (h▸huu');have t8:v'≠u:=fun h=>jh (zAY (h▸hvv'));let
   S:zFS V:=univ\{w,z};have kd:∀{q:V},q≠w→q≠z→q∈S:=fun a b=>zMD.2 ⟨zMU _,by simp[a,b]⟩;let
   uS:(S:Set V):=⟨u,kd mu.symm p4.symm⟩;let vS:(S:Set V):=⟨v,kd ml.symm mo.symm⟩;let rb:(S:Set
   V):=⟨u',kd vl um⟩;let pj:(S:Set V):=⟨v',kd v5 uv⟩;let G':zSG (S:Set V):={
   Adj:=fun a b=>G.Adj a.1 b.1∨(a=uS∧b=vS)∨(a=vS∧b=uS)
   symm:=⟨fun _ _ h=>h.elim (zIL ∘ zAY) fun h=>h.elim (fun ⟨k,j⟩=>zIR (zIR ⟨j,k⟩)) (fun ⟨k,j⟩=>zIR
    (zIL ⟨j,k⟩))⟩
   loopless:=⟨fun a h=>h.elim (G.loopless.irrefl a.1) fun h=>h.elim (fun ⟨k,j⟩=>j1 (zCA Subtype.val
    (k.symm.trans j))) (fun ⟨k,j⟩=>j1 (zCA Subtype.val (j.symm.trans k)))⟩}
  have mz:zNB G' uS={rb,vS}:= by
   ext a;simp only[zNF,G',zMI,zMS];refine⟨fun h=>?_,fun h=>h.elim (fun g=>g▸zIL huu') (fun g=>
    g▸zIR (zIL ⟨trivial,rfl⟩))⟩;obtain ha|⟨_,rfl⟩|⟨hc,_⟩:=h
   · have hm:=(zNF G u a.1).2 ha;rw[jt] at hm;have tw:=(zMD.1 a.2).2;simp only[zMI,zMS] at hm tw
     exact zIL (zSX (hm.elim (fun e=>(tw (zIL e)).elim)
      fun h=>h.elim (fun e=>(tw (zIR e)).elim) id))
   · exact zIR rfl
   · exact(j1 (zCA Subtype.val hc)).elim
  have mx:zNB G' vS={pj,uS}:= by
   ext a;simp only[zNF,G',zMI,zMS];refine⟨fun h=>?_,fun h=>h.elim (fun g=>g▸zIL hvv') (fun g=>
    g▸zIR (zIR ⟨trivial,rfl⟩))⟩;obtain ha|⟨hc,_⟩|⟨_,rfl⟩:=h
   · have hm:=(zNF G v a.1).2 ha;rw[py] at hm;have tw:=(zMD.1 a.2).2;simp only[zMI,zMS] at hm tw
     exact zIL (zSX (hm.elim (fun e=>(tw (zIL e)).elim)
      fun h=>h.elim (fun e=>(tw (zIR e)).elim) id))
   · exact(j1 (zCA Subtype.val hc.symm)).elim
   · exact zIR rfl
  have rg:G'.degree uS=2:=(by rw[←zCD,mz];exact zCR fun h=>ur (zCA Subtype.val h))
  have rc:G'.degree vS=2:=(by rw[←zCD,mx];exact zCR fun h=>t8 (zCA Subtype.val h))
  have gy:∀ a:(S:Set V),G'.degree a≤3:=fun a=> by
   by_cases v0:a=uS
   · rw[v0,rg];omega
   next=>
    by_cases uj:a=vS
    · rw[uj,rc];omega
    · have po:(zNB G' a).image Subtype.val⊆zNB G a.1:= by
       intro q hq;rcases zMG.1 hq with⟨b,hb,rfl⟩;obtain h|⟨hc,_⟩|⟨hc,_⟩:=(zNF G' a b).1 hb<;>[
        exact(zNF G a.1 b.1).2 h;exact(v0 hc).elim;exact(uj hc).elim]
      rw[←zCD,← zCG _ zSV];exact(zCC po).trans (gn a.1)
  have rp:zCW G':= by
   rintro⟨c,a1',a2',a3',mc,pb,pc,k,j,g3,wb,we,wj⟩
   have p0:3≤G'.degree c:= by
    rw[←zCD]
    have hs:({a1',a2',a3'}:zFS (S:Set V))⊆zNB G' c:=fun q hq=> by
     simp only[zMI,zMS] at hq
     rcases hq with rfl|rfl|rfl<;>exact(zNF G' c _).2 (by assumption)
    have pa:({a1',a2',a3'}:zFS (S:Set V)).card=3:=(by rw[zCI (by simp[mc,pb]),zCR pc]);exact
     pa▸zCC hs
   have xe:c≠uS:=fun h=> by rw[h,rg] at p0;omega
   have xc:c≠vS:=fun h=> by rw[h,rc] at p0;omega
   have tv:∀{b:(S:Set V)},G'.Adj c b→G.Adj c.1 b.1:=fun h=>h.resolve_right fun h'=>h'.elim (fun
    g=>xe g.1) (fun g=>xc g.1);exact gp ⟨c.1,a1'.1,a2'.1,a3'.1,zSV.ne mc,zSV.ne pb,zSV.ne pc,tv
    k,tv j,tv g3,fun h=>wb (zIL h),fun h=>we (zIL h),fun h=>wj (zIL h)⟩
  have ms:zKF G':= by
   rintro⟨a0,a1',a2',a3',rv,ro,rx,rz,rt,ry⟩
   have mj:∀{x y1 y2 y3:(S:Set V)},G'.Adj x y1→G'.Adj x y2→G'.Adj x y3→
    G'.Adj y1 y2→G'.Adj y1 y3→G'.Adj y2 y3→x≠uS∧x≠vS:= by
    intro x y1 y2 y3 b1 b2 b3 xb x3 x0
    have h3:3≤G'.degree x:= by
     rw[←zCD]
     have hs:({y1,y2,y3}:zFS (S:Set V))⊆zNB G' x:=fun q hq=> by
      simp only[zMI,zMS] at hq
      rcases hq with rfl|rfl|rfl <;>exact(zNF G' x _).2 (by assumption)
     have pa:({y1,y2,y3}:zFS (S:Set V)).card=3:=(by rw[zCI (by simp[xb.ne,x3.ne]),zCR x0.ne])
     exact pa▸zCC hs
    exact⟨fun h=> by rw[h,rg] at h3;omega,fun h=> by rw[h,rc] at h3;omega⟩
   have h0:=mj rv ro rx rz rt ry;have v4:=mj (zAY rv) rz rt ro rx ry;have xh:=mj (zAY ro) (zAY
    rz) ry rv rx rt;have hg:∀{x y:(S:Set V)},x≠uS∧x≠vS→G'.Adj x y→G.Adj x.1 y.1:=fun hx h=>
    h.resolve_right fun h'=>h'.elim (fun g=>hx.1 g.1) (fun g=>hx.2 g.1);exact hk4 ⟨a0.1,a1'.1,
    a2'.1,a3'.1,hg h0 rv,hg h0 ro,hg h0 rx,hg v4 rz,hg v4 rt,hg xh ry⟩
  have hw:Fintype.card (S:Set V)<n:=q0g gz w (by simp[S]);obtain⟨f0,g9⟩:=ih _ hw G' rfl gy rp ms
  let gc:zS2 (S:Set V):=s(uS,rb);let j4:zS2 (S:Set V):=s(vS,pj);have j6:gc∈G'.edgeSet:=zIL huu'
  have kk:j4∈G'.edgeSet:=zIL hvv';have rj:s(uS,vS)∈G'.edgeSet:=zIR (zIL ⟨rfl,rfl⟩)
  have mi:gc≠j4:=fun h=> by
   obtain⟨g,_⟩|⟨g,_⟩:=zSE.1 h<;>[exact j1 (zCA Subtype.val g);exact t8 (zCA Subtype.val g.symm)]
  have x6:(f0 gc).card=2:=g9.1 j6;have w5:(f0 j4).card=2:=g9.1 kk;have jv:f0 gc≠f0 j4:=g9.2.2 j6
   kk mi ⟨s(uS,vS),rj,⟨uS,zSL _ _,zSL _ _⟩,⟨vS,zSR _ _,zSL _ _⟩⟩;let Eu:=(G'.edgeFinset.erase
   gc).filter fun d=>rb∈d;let Ev:=(G'.edgeFinset.erase j4).filter fun d=>pj∈d;have uu:=q0k g9
   rb gc;have v7:=q0k g9 pj j4
  rcases qx x6 w5 jv uu.1 v7.1 with
   ⟨fuw,fuz,fvw,fvz,fwz,c_uw,c_uz,c_vw,c_vz,c_wz,de1,de2,de3,de4,dd1,dd2,
    dd3,dd4,dd5,dd6,dd7,dd8,nm1,nm2,nm3,nm4,
    nn1,nn2,nn3,nn4,nn5,nn6,
    nn7,nn8⟩;obtain⟨fL,jp⟩:=q0f f0;let K:zFS (zS2 V):={s(u,w),s(u,z),s(v,
   w),s(v,z),s(w,z)};let g:zS2 V→F8:=fun e=>if e=s(u,w) then fuw else if e=s(u,z) then fuz else
   if e=s(v,w) then fvw else if e=s(v,z) then fvz else fwz;let f:zS2 V→F8:=fun e=>if e∈K then g
   e else fL e
  obtain⟨r5,r0,pq,r9,pm,r7,rl,ph',pn',pr⟩:=q7p mu.symm p4.symm j1 jm ml mo
  have ph:=ph'.symm;have pn:=pn'.symm
  have gi:g s(u,w)=fuw:=(by simp[g]);have gf:g s(u,z)=fuz:=(by simp[g,r5.symm]);have gq:g s(v,
   w)=fvw:=(by simp[g,pq.symm,r7.symm]);have gu:g s(v,z)=fvz:=
   (by simp[g,r9.symm,rl.symm,pr.symm]);have ht:g s(w,z)=fwz:=
   (by simp[g,r0.symm,pm.symm,ph.symm,pn.symm])
  have jf:∀{e:zS2 V},e∈G.edgeSet→e∈K∨∃ es∈G'.edgeSet,es≠s(uS,vS)∧es.map Subtype.val=e:= by
   intro e he;by_cases hs:∀ q∈e,q∈S
   · obtain⟨⟨a,b⟩,rfl⟩:=zMK e;let as:(S:Set V):=⟨a,hs a (zSL a b)⟩;let bs:(S:Set V):=⟨b,hs b
      (zSR a b)⟩;refine zIR ⟨s(as,bs),zIL he,fun h=>?_,rfl⟩;obtain⟨k,j⟩|⟨k,j⟩:=zSE.1 h<;>[exact
      jh (by have k':a=u:=zCA Subtype.val k;have j':b=v:=zCA Subtype.val j;exact k'▸j'▸he);
      exact jh (zAY (by
       have k':a=v:=zCA Subtype.val k;have j':b=u:=zCA Subtype.val j;exact k'▸j'▸he))]
   next=>
    push Not at hs;rcases hs with⟨q,jj,gw⟩;have ut:q=w∨q=z:=
     (by simp only[S,zMD,zMU,zTA,not_not,zMI,zMS] at gw;exact gw)
    have hl:=zOS jj;have hadj:G.Adj q (zMO2 jj):=G.mem_edgeSet.1 (hl.symm▸he);refine zIL ?_
    obtain rfl|rfl:=ut
    · have hm:=(zNF G q _).2 hadj;rw[mq] at hm;simp only[zMI,zMS] at hm
      rcases hm with h|h|h<;>rw[←hl,h]<;>simp[K,zSW]
    · have hm:=(zNF G q _).2 hadj;rw[mr] at hm;simp only[zMI,zMS] at hm
      rcases hm with h|h|h<;>rw[←hl,h]<;>simp[K,zSW]
  have ke:∀ es:zS2 (S:Set V),es.map Subtype.val∉K:= by
   intro es hk;rcases zMK es with⟨⟨a,b⟩,rfl⟩;have ha:=(zMD.1 a.2).2;have hb:=(zMD.1 b.2).2;have
    aw:a.1≠w:=fun g=>ha (zMI.2 (zIL g));have az:a.1≠z:=fun g=>ha (zMI.2 (zIR (zMS.2 g)));have
    bw:b.1≠w:=fun g=>hb (zMI.2 (zIL g));have bz:b.1≠z:=fun g=>hb (zMI.2 (zIR (zMS.2 g)));simp
    only[K,zMI,zMS] at hk;change s(a.1,b.1)=_∨_ at hk
   rcases hk with h|h|h|h|h<;>rcases zSE.1 h with⟨k,j⟩|⟨k,j⟩ <;>
    (first
     | exact aw k | exact az k | exact bw k | exact bz k
     | exact aw j | exact az j | exact bw j | exact bz j)
  have gr:∀{es:zS2 (S:Set V)},es∈G'.edgeSet→es≠s(uS,vS)→uS∈es→es=gc:= by
   intro es gb k6 hm;have m4:=zOS hm;have k3:=(zNF G' uS _).2 (G'.mem_edgeSet.1 (m4.symm▸gb))
   rw[mz] at k3;simp only[zMI,zMS] at k3;obtain h|h:=k3
   · rw[←m4,h]
   · exact(k6 (by rw[←m4,h])).elim
  have gs:∀{es:zS2 (S:Set V)},es∈G'.edgeSet→es≠s(uS,vS)→vS∈es→es=j4:= by
   intro es gb k6 hm;have m4:=zOS hm;have k3:=(zNF G' vS _).2 (G'.mem_edgeSet.1 (m4.symm▸gb))
   rw[mx] at k3;simp only[zMI,zMS] at k3;obtain h|h:=k3
   · rw[←m4,h]
   · exact(k6 (by rw[←m4,h,zSW])).elim
  have pu:∀{ek:zS2 V} {q:V},ek∈K→q∈ek→q∈S→(q=u∧(ek=s(u,w)∨ek=s(u,z)))∨
   (q=v∧(ek=s(v,w)∨ek=s(v,z))):= by
   intro ek q hk xd ti;have gw:=(zMD.1 ti).2;simp only[K,zMI,zMS] at hk;have nw:q≠w:=fun g=>gw
    (zMI.2 (zIL g));have nz:q≠z:=fun g=>gw (zMI.2 (zIR (zMS.2 g)))
   rcases hk with rfl|rfl|rfl|rfl|rfl<;>rcases zSM.1 xd with g|g <;>
    (first
     | exact(nw g).elim | exact(nz g).elim
     | exact zIL ⟨g,zIL rfl⟩ | exact zIL ⟨g,zIR rfl⟩
     | exact zIR ⟨g,zIL rfl⟩ | exact zIR ⟨g,zIR rfl⟩)
  have m0:∀{p1 q1' p2 q2':V},p1≠p2→p1≠q2'→q1'≠p2→q1'≠q2'→¬∃ x,x∈s(p1,q1')∧x∈s(p2,q2'):= by
   rintro p1 q1' p2 q2' k j g3 g4 ⟨x,m1,m2⟩
   rcases zSM.1 m1 with rfl|rfl<;>rcases zSM.1 m2 with h|h<;>exact zAB h (by assumption)
  have jy:∀{s t:F8},s.card=2→Disjoint s t→s≠t:=
   fun {s t} hc hd he=> by rw[←he,disjoint_self] at hd;rw[show s=∅ from hd,zCE2] at hc;omega
  refine⟨f,fun e he=>?_,fun g7 ga k j m ⟨q,rq,ru⟩=>?_,fun g7 ga k j m
   ⟨e,ge,⟨a,kg,h4⟩,⟨b,kh,kf⟩⟩=>?_⟩
  · obtain hk|⟨es,gb,_,rfl⟩:=jf he
    · simp only[f,if_pos hk];dsimp only[g];split_ifs<;>assumption
    · simp only[f,if_neg (ke es),jp];exact g9.1 gb
  · have t5:∀{ek:zS2 V} {es:zS2 (S:Set V)} {x:V},ek∈K→es∈G'.edgeSet→es≠s(uS,vS)→
     x∈ek→x∈es.map Subtype.val→Disjoint (g ek) (f0 es):= by
     intro ek es x hk gb j0 ty x8;obtain⟨z,hz,rfl⟩:=zMP.1 x8;obtain⟨j5,rfl|rfl⟩|⟨j8,rfl|rfl⟩:=pu
      hk ty z.2
     · rw[gr gb j0 ((show z=uS from zSX j5)▸hz),gi];exact de1
     · rw[gr gb j0 ((show z=uS from zSX j5)▸hz),gf];exact de2
     · rw[gs gb j0 ((show z=vS from zSX j8)▸hz),gq];exact de3
     · rw[gs gb j0 ((show z=vS from zSX j8)▸hz),gu];exact de4
    rcases jf k with k1|⟨a1',ha1',m3,rfl⟩ <;>rcases jf j with k2|⟨a2',ki,mh,rfl⟩
    next=>
     simp only[f,if_pos k1,if_pos k2];simp only[K,zMI,zMS] at k1 k2
     rcases k1 with rfl|rfl|rfl|rfl|rfl<;>rcases k2 with rfl|rfl|rfl|rfl|rfl<;>(first
      | exact(m rfl).elim
      | exact(m0 j1 p4.symm ml jm ⟨q,rq,ru⟩).elim
      | exact(m0 j1.symm ml.symm p4 jm.symm ⟨q,rq,ru⟩).elim
      | exact(m0 j1 mu.symm mo jm.symm ⟨q,rq,ru⟩).elim
      | exact(m0 j1.symm mo.symm mu jm ⟨q,rq,ru⟩).elim
      | exact gi.symm▸gf.symm▸dd1 | exact gf.symm▸gi.symm▸dd1.symm
      | exact gq.symm▸gu.symm▸dd2 | exact gu.symm▸gq.symm▸dd2.symm
      | exact gi.symm▸gq.symm▸dd3 | exact gq.symm▸gi.symm▸dd3.symm
      | exact gf.symm▸gu.symm▸dd4 | exact gu.symm▸gf.symm▸dd4.symm
      | exact gi.symm▸ht.symm▸dd5 | exact ht.symm▸gi.symm▸dd5.symm
      | exact gf.symm▸ht.symm▸dd6 | exact ht.symm▸gf.symm▸dd6.symm
      | exact gq.symm▸ht.symm▸dd7 | exact ht.symm▸gq.symm▸dd7.symm
      | exact gu.symm▸ht.symm▸dd8 | exact ht.symm▸gu.symm▸dd8.symm)
    · simp only[f,if_pos k1,if_neg (ke a2'),jp];exact t5 k1 ki mh rq ru
    · simp only[f,if_neg (ke a1'),if_pos k2,jp];exact(t5 k2 ha1' m3 ru rq).symm
    · simp only[f,if_neg (ke a1'),if_neg (ke a2'),jp];obtain⟨z1,jw,rfl⟩:=zMP.1 rq;obtain⟨z2,ji,
       xa⟩:=zMP.1 ru;rw[show z2=z1 from zSX xa] at ji;exact g9.2.1 ha1' ki (fun h=>m (zCA _ h))
       ⟨z1,jw,ji⟩
  · have th:∀{ek:zS2 V} {es:zS2 (S:Set V)},ek∈K→es∈G'.edgeSet→es≠s(uS,vS)→
     (∃ x,x∈ek∧x∈e)→(∃ y,y∈e∧y∈es.map Subtype.val)→ g ek≠f0 es:= by
     intro ek es hk gb j0 ⟨x,ty,tj⟩ ⟨y,p7,vc⟩
     have ve:g ek≠f0 gc:= by
      simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl|rfl|rfl:=hk<;>[
       (rw[gi];exact jy c_uw de1);(rw[gf];exact jy c_uz de2);(rw[gq];exact nn5);
       (rw[gu];exact nn6);(rw[ht];exact nn7)]
     have va:g ek≠f0 j4:= by
      simp only[K,zMI,zMS] at hk;obtain rfl|rfl|rfl|rfl|rfl:=hk<;>[(rw[gi];exact nn3);
       (rw[gf];exact nn4);(rw[gq];exact jy c_vw de3);(rw[gu];exact jy c_vz de4);
       (rw[ht];exact nn8)]
     by_cases heu':es=gc
     · rw[heu'];exact ve
     next=>
      by_cases hev':es=j4
      · rw[hev'];exact va
      next=>
       obtain km|⟨am,rr,v6,rfl⟩:=jf ge
       · obtain⟨zy,md,rfl⟩:=zMP.1 vc;obtain⟨j5,_⟩|⟨j8,_⟩:=pu km p7 zy.2
         · exact(heu' (gr gb j0 ((show zy=uS from zSX j5)▸md))).elim
         · exact(hev' (gs gb j0 ((show zy=vS from zSX j8)▸md))).elim
       next=>
        obtain⟨zx,vj,rfl⟩:=zMP.1 tj;obtain⟨zy,md,rfl⟩:=zMP.1 p7;obtain⟨zy',hzy',xf⟩:=zMP.1 vc
        rw[show zy'=zy from zSX xf] at hzy';obtain⟨j5,h7⟩|⟨j8,h7⟩:=pu hk ty zx.2
        next=>
         have kc:=gr rr v6 ((show zx=uS from zSX j5)▸vj);rw[kc] at md;obtain rfl|rfl:=zSM.1 md
         · exact(heu' (gr gb j0 hzy')).elim
         · have js:f0 es∈Eu.image f0:=zIG f0 (zMF.2 ⟨zME.2 ⟨heu',mem_edgeFinset.2 gb⟩,hzy'⟩)
           obtain rfl|rfl:=h7<;>[(rw[gi];exact fun h=>nm1 (h▸js));
            (rw[gf];exact fun h=>nm2 (h▸js))]
        next=>
         have kc:=gs rr v6 ((show zx=vS from zSX j8)▸vj);rw[kc] at md;obtain rfl|rfl:=zSM.1 md
         · exact(hev' (gs gb j0 hzy')).elim
         · have js:f0 es∈Ev.image f0:=zIG f0 (zMF.2 ⟨zME.2 ⟨hev',mem_edgeFinset.2 gb⟩,hzy'⟩)
           obtain rfl|rfl:=h7<;>[(rw[gq];exact fun h=>nm3 (h▸js));
            (rw[gu];exact fun h=>nm4 (h▸js))]
    rcases jf k with k1|⟨a1',ha1',m3,rfl⟩ <;>rcases jf j with k2|⟨a2',ki,mh,rfl⟩
    next=>
     simp only[f,if_pos k1,if_pos k2];simp only[K,zMI,zMS] at k1 k2
     rcases k1 with rfl|rfl|rfl|rfl|rfl <;>rcases k2 with rfl|rfl|rfl|rfl|rfl <;>
      (first
       | exact(m rfl).elim
       | (rw[gi,gu];exact nn1) | (rw[gu,gi];exact nn1.symm)
       | (rw[gf,gq];exact nn2) | (rw[gq,gf];exact nn2.symm)
       | (simp only[gi,gf,gq,gu,ht]
          exact jy (by assumption) (by
           first
           | exact dd1 | exact dd1.symm | exact dd2
           | exact dd2.symm | exact dd3 | exact dd3.symm | exact dd4
           | exact dd4.symm | exact dd5 | exact dd5.symm | exact dd6
           | exact dd6.symm | exact dd7 | exact dd7.symm | exact dd8
           | exact dd8.symm)))
    · simp only[f,if_pos k1,if_neg (ke a2'),jp];exact th k1 ki mh ⟨a,kg,h4⟩ ⟨b,kh,kf⟩
    · simp only[f,if_neg (ke a1'),if_pos k2,jp];exact(th k2 ha1' m3 ⟨b,kf,kh⟩ ⟨a,h4,kg⟩).symm
    next=>
     simp only[f,if_neg (ke a1'),if_neg (ke a2'),jp];obtain km|⟨am,rr,_,rfl⟩:=jf ge
     next=>
      obtain⟨z1,jw,rfl⟩:=zMP.1 kg;obtain⟨z2,ji,rfl⟩:=zMP.1 kf
      rcases pu km h4 z1.2 with⟨u1,_⟩|⟨v1,_⟩ <;>rcases pu km kh z2.2 with⟨u2,_⟩|⟨v2,_⟩
      · rw[gr ha1' m3 ((show z1=uS from zSX u1)▸jw),gr ki mh ((show z2=uS from zSX u2)▸ji)] at m
        exact(m rfl).elim
      · rw[gr ha1' m3 ((show z1=uS from zSX u1)▸jw),gs ki mh ((show z2=vS from zSX v2)▸ji)];exact
         jv
      · rw[gs ha1' m3 ((show z1=vS from zSX v1)▸jw),gr ki mh ((show z2=uS from zSX u2)▸ji)];exact
         jv.symm
      · rw[gs ha1' m3 ((show z1=vS from zSX v1)▸jw),gs ki mh ((show z2=vS from zSX v2)▸ji)] at m
        exact(m rfl).elim
     · obtain⟨z1,jw,rfl⟩:=zMP.1 kg;obtain⟨z1',hz1',e1⟩:=zMP.1 h4;obtain⟨z2',hz2',rfl⟩:=zMP.1 kh
       obtain⟨z2,ji,e2⟩:=zMP.1 kf;rw[show z1'=z1 from zSX e1] at hz1';rw[show z2=z2' from zSX
        e2] at ji;exact g9.2.2 ha1' ki (fun h=>m (zCA _ h)) ⟨am,rr,⟨z1,jw,hz1'⟩,⟨z2',hz2',ji⟩⟩
open Finset SimpleGraph in
private lemma q7.{u1} : ∀ (n : ℕ) {V : Type u1} [zFT V] [zDQ V] (G : zSG V) [zRL G.Adj],
 Fintype.card V = n → (∀ v : V, G.degree v ≤ 3) → zCW G → zKF G → ∃ f : zS2 V → F8, z2T G 8 f := by
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih=>
   intro V _ _ G _ gz gn gp hk4
   classical
   by_cases h0:∃ x:V,G.degree x=0
   next=>
    obtain⟨x,ya⟩:=h0;let S:zFS V:=zUE x;have hw:Fintype.card (S:Set V)<n:=q0g gz x (by simp[S])
    obtain⟨hd',hc',h7⟩:=qF G S gn gp hk4;obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S:Set V)) rfl hd' hc' h7
    have jf:∀ u∈S,∀ v:V,G.Adj u v→v∈S:=fun u _ v j1=>zME.2 ⟨fun h=> by
     subst h;exact zAB ((zNF G v u).2 (zAY j1))
      (by rw[card_eq_zero.1 (show (zNB G v).card=0 by rwa[zCD])];exact zNE u),
     zMU v⟩
    have u0:∀{e:zS2 V},e∈G.edgeSet→¬(∀ v∈e,v∉S):= by
     intro e he ho;rcases zMK e with⟨⟨a,b⟩,rfl⟩;have ha:a=x:=zNN.1 fun h=>ho a (zSL a b) (zME.2 ⟨h,
      zMU a⟩);subst ha;exact zAB ((zNF G a b).2 he)
      (by rw[card_eq_zero.1 (show (zNB G a).card=0 by rwa[zCD])];exact zNE b)
    exact qT jf g9 (fun _=>∅) (fun e he ho=>(u0 he ho).elim) (fun g7 _ h1 _ _ o1 _=>(u0 h1 o1).elim)
     (fun g7 _ h1 _ _ o1 _=>(u0 h1 o1).elim)
   by_cases h1:∃ x:V,G.degree x=1
   next=>
    obtain⟨x,vt⟩:=h1;rw[←zCD] at vt;obtain⟨u,hu⟩:=zM1.1 vt;have vi:G.Adj x u:=(zNF G x u).1 (hu▸zS0
     u);let S:zFS V:=zUE x;have hw:Fintype.card (S:Set V)<n:=q0g gz x (by simp[S]);obtain⟨hd',hc',
     h7⟩:=qF G S gn gp hk4;obtain⟨f0,g9⟩:=ih _ hw (zID3 G (S:Set V)) rfl hd' hc' h7;obtain⟨fL,jp⟩:=
     q0f f0;have pl:z2T (zID3 G (S:Set V)) 8 (fun e=>fL (e.map Subtype.val)):=(by simpa only [jp]
      using g9)
    rcases qL gn pl (zNE2 x univ) (zME.2 ⟨vi.ne.symm,zMU u⟩) vi (fun w _ r2=>zMS.1 (hu▸(zNF G x
     w).2 r2))
     (X:=∅) (by simp) with⟨p,_,hp⟩;exact⟨_,q06 (fun v=> by rw[zIE2 (zMU x)];exact zMU v) hp⟩
   have t0:∀ v:V,G.degree v=2∨G.degree v=3:=fun v=> by
    have:=gn v;have n0:G.degree v≠0:=fun h=>h0 ⟨v,h⟩;have n1:G.degree v≠1:=fun h=>h1 ⟨v,h⟩;omega
   by_cases rd:∃ x1 x2:V,G.Adj x1 x2∧G.degree x1=2∧G.degree x2=2
   next=>
    exact q7a ih G gz gn gp hk4 t0 rd
   by_cases kj:IsDiamondFree G
   · exact q9 G t0 (fun a b hj ⟨k,j⟩=>rd ⟨a,b,hj,k,j⟩) gp hk4 (fun w z u v j1 ⟨a1,a2,a3,a4,a5⟩=>kj
      ⟨w,z,u,v,j1,a1,a2.symm,a3.symm,a4.symm,a5.symm⟩)
   next=>
   · exact q7b ih G gz gn gp hk4 h0 t0 kj

/-- Al Bazzal (2026), Conjecture 2.2 for all claw-free `K_4`-free subcubic graphs: every claw-free
`K_4`-free subcubic simple graph `G` (finite or infinite) satisfies `twoToneChromaticIndex G <= 8`.
-/
theorem conjecture_2_2_clawFree_k4Free_subcubic_le_eight {V : Type*}
    (G : SimpleGraph V) (hsub : IsSubcubic G) (hclaw : IsClawFree G) (hk4 : IsK4Free G) :
    twoToneChromaticIndex G ≤ 8 := by
 classical
 refine Nat.sInf_le (qb G 8 fun S=>q7 (Fintype.card (S:Set V)) (zID3 G (S:Set V)) rfl (qp hsub S) ?_
  ?_)
 · rintro⟨v,a,b,c,h,g,f,t,m,k,l,r,j⟩;exact hclaw ⟨v.1,a.1,b.1,c.1,zSV.ne h,zSV.ne g,zSV.ne f,t,m,k,
    l,r,j⟩
 · rintro⟨a,b,c,d,h,g,f,p,q,n⟩;exact hk4 ⟨a.1,b.1,c.1,d.1,h,g,f,p,q,n⟩
private lemma qh {A : Type*} [zDQ A] {a b c d : A} (g : a ≠ c) (j : a ≠ d) : ({a, b} : zFS A) ≠ {c,
 d} := by
 intro h;have f:a∈({c,d}:zFS A):=h▸zI0 a {b};simp only[zMI,zMS] at f;exact f.elim g j
private lemma qM {V : Type*} {G : zSG V} {k : ℕ} (g : V → V → zFS (Fin k)) (l : ∀ u v, G.Adj u v →
 g u v = g v u) (d : ∀ u v, G.Adj u v → (g u v).card = 2) (n : ∀ v z r, G.Adj v z → G.Adj v r → z ≠
 r → Disjoint (g v z) (g v r)) (ga : ∀ u v x y, G.Adj u x → G.Adj u v → G.Adj v y → x ≠ v → y ≠ u →
 s(u, x) ≠ s(v, y) → g u x ≠ g v y) : ∃ f : zS2 V → zFS (Fin k), z2T G k f := by
 classical
 let g':V→V→zFS (Fin k):=fun u v=>if G.Adj u v then g u v else ∅
 have g9:∀ u v,g' u v=g' v u:=fun u v=> by
  by_cases h:G.Adj u v
  · simp only[g',if_pos h,if_pos h.symm,l u v h]
  · have h':¬G.Adj v u:=fun hv=>h hv.symm;simp only[g',if_neg h,if_neg h']
 let f':zS2 V→zFS (Fin k):=Sym2.lift ⟨g',g9⟩;have c:∀ u v,G.Adj u v→f' s(u,v)=g u v:=fun u v h=>
  if_pos h;refine⟨f',?_,?_,?_⟩
 · intro e he;obtain⟨u,v⟩:=e;rw[c u v he];exact d u v he
 · intro e1 e2 h1 h2 hne ⟨v,gc,gb⟩;obtain⟨z,rfl⟩:=Sym2.mem_iff_exists.1 gc;obtain⟨r,rfl⟩:=
    Sym2.mem_iff_exists.1 gb;have hu:z≠r:=fun h=>hne (by rw[h]);rw[c v z h1,c v r h2];exact n v z r
    h1 h2 hu
 next=>
  intro e1 e2 h1 h2 hne ⟨e,he,⟨u,g2,g4⟩,⟨w,g1,g7⟩⟩
  by_cases t:u=w
  · subst t;obtain⟨x,rfl⟩:=Sym2.mem_iff_exists.1 g2;obtain⟨y,rfl⟩:=Sym2.mem_iff_exists.1 g7;have
     g8:x≠y:=fun h=>hne (by rw[h]);have p:=n u x y h1 h2 g8;rw[c u x h1,c u y h2];intro j;rw[j,
     Finset.disjoint_self_iff_empty] at p;have hc:=d u y h2;rw[p,zCE2] at hc;omega
  next=>
   have g6:e=s(u,w):= by
    obtain⟨a,b⟩:=e;simp only[zSM] at g4 g1;rw[zSE]
    rcases g4 with rfl|rfl<;>rcases g1 with rfl|rfl
    · exact False.elim (t rfl)
    · exact zIL ⟨rfl,rfl⟩
    · exact zIR ⟨rfl,rfl⟩
    · exact False.elim (t rfl)
   subst g6;obtain⟨x,rfl⟩:=Sym2.mem_iff_exists.1 g2;obtain⟨y,rfl⟩:=Sym2.mem_iff_exists.1 g7
   by_cases q:x=w
   · subst q;have m:y≠u:=fun h=>hne (by rw[h,zSW]);have p:=n x u y he.symm h2 m.symm;rw[c u x h1,l
      u x h1,c x y h2];intro j;rw[j,Finset.disjoint_self_iff_empty] at p;have hc:=d x y h2;rw[p,
      zCE2] at hc;omega
   · by_cases m:y=u
     · subst m;have p:=n y x w h1 he q;rw[c y x h1,c w y h2,l w y h2];intro j;rw[←j,
        Finset.disjoint_self_iff_empty] at p;have hc:=d y x h1;rw[p,zCE2] at hc;omega
     · rw[c u x h1,c w y h2];exact ga u w x y h1 he h2 q m hne

/-- Exact `2`-tone chromatic index of `K_4`: `K_4` is cubic and has `twoToneChromaticIndex K_4 = 9`,
establishing sharpness of Conjecture 2.1. -/
theorem completeGraph_four_twoToneChromaticIndex :
    IsCubic (⊤ : SimpleGraph (Fin 4)) ∧
    twoToneChromaticIndex (⊤ : SimpleGraph (Fin 4)) = 9 := by
 have y:zCU3 (⊤:zSG (Fin 4)):=fun v=> by
  have g3:((⊤:zSG (Fin 4)).neighborSet v) =((zUE v:zFS (Fin 4)):Set (Fin 4)):= by
   ext u;simp only[SimpleGraph.mem_neighborSet,SimpleGraph.top_adj,zMC,zME,zMU,zAT,ne_comm]
  rw[g3,zSC,zCE (zMU v),zCU,zFF]
 refine⟨y,zLA (conjecture_2_1_cubic_twoToneChromaticIndex_le_nine _ y).1 (qu (qa _).2 fun k f
  hf=> by
  have j:∀ a b c d:Fin 4,a≠b→c≠d→ a≠c→ a≠d→b≠c→b≠d→
   3≤(f s(a,b)∪f s(c,d)).card:=fun a b c d z gd t gf _ _=> by
   have h1:s(a,b)∈(⊤:zSG (Fin 4)).edgeSet:=z;have h2:s(c,d)∈(⊤:zSG (Fin 4)).edgeSet:=gd;have gb:s(a,
    b)≠s(c,d):=fun h=>(by rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>[exact t e;exact gf e])
   have g0:=hf.2.2 h1 h2 gb ⟨s(a,c),t,⟨a,zSL a b,zSL a c⟩,⟨c,zSR a c,zSL c d⟩⟩;have gg:¬f s(c,d)⊆f
    s(a,b):=fun hs=>g0 (zEQ hs (by rw[hf.1 h1,hf.1 h2])).symm;obtain⟨x,ga,gh⟩:=
    Finset.not_subset.1 gg;have:=zCC (show insert x (f s(a,b))⊆f s(a,b)∪f s(c,d) from
    Finset.insert_subset (zUR2 _ ga) zUL);rw[zCI gh,hf.1 h1] at this;exact this
  have g:∀ a b c:Fin 4,a≠b→ a≠c→b≠c→Disjoint (f s(a,b)) (f s(a,c)):=fun a b c z t gi=>
   hf.2.1 z t (fun h=> by
    rcases zSE.1 h with⟨_,e⟩|⟨e,_⟩<;>[exact gi e;exact t e])
    ⟨a,zSL a b,zSL a c⟩
  let U1:=f s(0,1)∪f s(2,3);let U2:=f s(0,2)∪f s(1,3);let U3:=f s(0,3)∪f s(1,2);have q:(0:Fin
   4)≠1:=(by intro h;cases h);have p:(0:Fin 4)≠2:=(by intro h;cases h);have l:(0:Fin 4)≠3:=
   (by intro h;cases h);have m:(1:Fin 4)≠2:=(by intro h;cases h);have n:(1:Fin 4)≠3:=
   (by intro h;cases h);have r:(2:Fin 4)≠3:=(by intro h;cases h)
  have g2:Disjoint U1 U2:=zDU.2 ⟨zDV.2 ⟨g 0 1 2 q p m,
   by rw[zSW (a:=(0:Fin 4))];exact g 1 0 3 q.symm n l⟩,
   zDV.2 ⟨by
    rw[zSW (a:=(0:Fin 4))];exact g 2 3 0 r p.symm l.symm,
    by
     rw[zSW (a:=(2:Fin 4)),zSW (a:=(1:Fin 4))]
     exact g 3 2 1 r.symm n.symm m.symm⟩⟩
  have g4:Disjoint U1 U3:=zDU.2 ⟨zDV.2 ⟨g 0 1 3 q l n,
   by rw[zSW (a:=(0:Fin 4))];exact g 1 0 2 q.symm m p⟩,
   zDV.2 ⟨by
    rw[zSW (a:=(2:Fin 4)),zSW (a:=(0:Fin 4))]
    exact g 3 2 0 r.symm l.symm p.symm,by rw[zSW (a:=(1:Fin 4))];exact g 2 3 1 r m.symm n.symm⟩⟩
  have g6:Disjoint U2 U3:=zDU.2 ⟨zDV.2 ⟨g 0 2 3 p l r,
   by
    rw[zSW (a:=(0:Fin 4)),zSW (a:=(1:Fin 4))]
    exact g 2 0 1 p.symm m.symm q⟩,
   zDV.2 ⟨by
    rw[zSW (a:=(1:Fin 4)),zSW (a:=(0:Fin 4))]
    exact g 3 1 0 n.symm l.symm q.symm,g 1 3 2 n m r.symm⟩⟩;have c1:=j 0 1 2 3 q r p l m n;have
   c2:=j 0 2 1 3 p n q l m.symm r;have c3:=j 0 3 1 2 l m q p n.symm r.symm;have g5:=
   Finset.card_le_univ (U1∪U2∪U3);have w:(U1∪U2∪U3).card≤k:=(by simpa using g5);rw[zCU2 (zDU.2 ⟨g4,
   g6⟩),zCU2 g2] at w;dsimp only[U1,U2,U3] at w;omega)⟩

/-- Exact `2`-tone chromatic index of the diamond graph `K_4 - e`: `diamondGraph` is subcubic,
claw-free, and `K_4`-free, with `twoToneChromaticIndex diamondGraph = 8`. -/
theorem diamondGraph_twoToneChromaticIndex :
    IsSubcubic diamondGraph ∧ IsClawFree diamondGraph ∧ IsK4Free diamondGraph ∧
    twoToneChromaticIndex diamondGraph = 8 := by
 have b:zSB zDM∧zCW zDM∧zKF zDM:= by
  refine⟨fun v=>⟨Set.toFinite _,?_⟩,?_,?_⟩
  · have y:(zDM.neighborSet v).ncard≤((zUE v:zFS (Fin 4)) : Set (Fin 4)).ncard:=zSN2 (fun u
     hu=>zMC.2
     (zME.2 ⟨hu.1.symm,zMU u⟩)) (Set.toFinite _);rw[zSC,zCE (zMU v),zCU,zFF] at y;exact y
  · rintro⟨_,u1,u2,u3,n,p,m,_,_,_,g9,g7,_⟩
    have ok:∀ a b:Fin 4,a≠b→a.1<2→zDM.Adj a b:=fun a b h ha=>⟨h,by omega,by omega⟩
    have:u1.1<2∨u2.1<2∨u3.1<2:= by
     have:=u1.2;have:=u2.2;have:=u3.2;have:=zFN n;have:=zFN p;have:=zFN m;omega
    rcases this with h|h|h<;>[exact g9 (ok _ _ n h);exact g9 (ok _ _ n.symm h).symm;
     exact g7 (ok _ _ p.symm h).symm]
  · rintro⟨v0,v1,v2,v3,z,g5,g0,n,p,m⟩
    let g:Fin 4→Fin 4:=fun i=>if i=0 then v0 else if i=1 then v1 else if i=2 then v2 else v3
    have ig:zIN g:=fun a b h=> by
     fin_cases a<;>fin_cases b<;>dsimp[g] at h<;>(first
      | rfl
      | exact(z.1 h).elim | exact(g5.1 h).elim | exact(g0.1 h).elim | exact(n.1 h).elim
      | exact(p.1 h).elim | exact(m.1 h).elim | exact(z.1 h.symm).elim | exact(g5.1 h.symm).elim
      | exact(g0.1 h.symm).elim | exact(n.1 h.symm).elim | exact(p.1 h.symm).elim
      | exact(m.1 h.symm).elim)
    obtain⟨a,ha⟩:=(Finite.injective_iff_surjective.1 ig) 2
    obtain⟨b,hb⟩:=(Finite.injective_iff_surjective.1 ig) 3
    have ga:∀ i j:Fin 4,i≠j→zDM.Adj (g i) (g j):=fun i j h=> by
     fin_cases i<;>fin_cases j<;>(first
      | exact(h rfl).elim | exact z | exact g5 | exact g0
      | exact n | exact p | exact m | exact z.symm | exact g5.symm | exact g0.symm
      | exact n.symm | exact p.symm | exact m.symm)
    have hadj:=ga a b (fun e=>by cases ha.symm.trans (e▸hb));rw[ha,hb] at hadj
    exact hadj.2.1 ⟨rfl,rfl⟩
 refine⟨b.1,b.2.1,b.2.2,zLA (conjecture_2_2_clawFree_k4Free_subcubic_le_eight _ b.1 b.2.1 b.2.2)
  (qu (qa _).2 fun k f x=>?_)⟩
 next=>
  have c:zDM.Adj 0 1:=⟨by simp,by simp⟩;have l:zDM.Adj 0 2:=⟨by simp,by simp⟩;have j:zDM.Adj 2 1:=
   ⟨by simp,by simp⟩;have d:zDM.Adj 1 3:=⟨by simp,by simp⟩;have g:zDM.Adj 3 0:=⟨by simp,by simp⟩
  have r:∀{e1 e2:zS2 (Fin 4)},e1∈zDM.edgeSet→e2∈zDM.edgeSet→
   f e1≠f e2→3≤(f e1∪f e2).card:=fun {e1 e2} h1 h2 hne=> by
   by_contra gp;have gn:f e1=f e1∪f e2:=zEQ zUL (by have:=x.1 h1;omega);have gm:f e2=f e1∪f e2:=zEQ
    zUR (by have:=x.1 h2;omega);exact hne (gn.trans gm.symm)
  have t:f s(0,2)≠f s(1,3):=x.2.2 l d (by simp)
   ⟨s(0,1),c,⟨0,zSL 0 2,zSL 0 1⟩,⟨1,zSR 0 1,zSL 1 3⟩⟩;have w:f s(2,1)≠f s(3,0):=x.2.2 j g (by simp)
   ⟨s(0,1),c,⟨1,zSR 2 1,zSR 0 1⟩,⟨0,zSL 0 1,zSR 3 0⟩⟩;have c0:(f s(0,1)).card=2:=x.1 c;have c1:3≤(f
   s(0,2)∪f s(1,3)).card:=r l d t;have c2:3≤(f s(2,1)∪f s(3,0)).card:=r j g w;have q:∀{e1 e2:zS2
   (Fin 4)} (v:Fin 4),e1∈zDM.edgeSet→e2∈zDM.edgeSet→e1≠e2→v∈e1→v∈e2→Disjoint (f e1) (f e2):=fun v h1
   h2 hn m1 m2=>x.2.1 h1 h2 hn ⟨v,m1,m2⟩;have gb:Disjoint (f s(0,1)) (f s(0,2)∪f s(1,3)):=zDV.2
   ⟨q 0 c l (by simp) (by simp) (by simp),q 1 c d (by simp) (by simp) (by simp)⟩
  have g1:Disjoint (f s(0,1)) (f s(2,1)∪f s(3,0)):=zDV.2
   ⟨q 1 c j (by simp) (by simp) (by simp),q 0 c g (by simp) (by simp) (by simp)⟩
  have g2:Disjoint (f s(0,2)∪f s(1,3)) (f s(2,1)∪f s(3,0)):=zDU.2 ⟨zDV.2
   ⟨q 2 l j (by simp) (by simp) (by simp),q 0 l g (by simp) (by simp) (by simp)⟩,
   zDV.2 ⟨q 1 d j (by simp) (by simp) (by simp),q 3 d g (by simp) (by simp) (by simp)⟩⟩
  have g3:(f s(0,1)∪(f s(0,2)∪f s(1,3))∪(f s(2,1)∪f s(3,0))).card≤k:= by
   simpa using Finset.card_le_univ (f s(0,1)∪(f s(0,2)∪f s(1,3))∪(f s(2,1)∪f s(3,0)))
  rw[zCU2 (zDU.2 ⟨g1,g2⟩),zCU2 gb] at g3;omega

private lemma q0p {u v : Fin 10} (h : zF2.Adj u v) : (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) ∨
 (min u.1 v.1 = 1 ∧ max u.1 v.1 = 2) ∨ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 2) ∨ (min u.1 v.1 = 7 ∧
 max u.1 v.1 = 8) ∨ (min u.1 v.1 = 8 ∧ max u.1 v.1 = 9) ∨ (min u.1 v.1 = 7 ∧ max u.1 v.1 = 9) ∨
 (min u.1 v.1 = 3 ∧ max u.1 v.1 = 6) ∨ (min u.1 v.1 = 4 ∧ max u.1 v.1 = 6) ∨ (min u.1 v.1 = 5 ∧
 max u.1 v.1 = 6) ∨ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 3) ∨ (min u.1 v.1 = 3 ∧ max u.1 v.1 = 7) ∨
 (min u.1 v.1 = 1 ∧ max u.1 v.1 = 4) ∨ (min u.1 v.1 = 4 ∧ max u.1 v.1 = 8) ∨ (min u.1 v.1 = 2 ∧
 max u.1 v.1 = 5) ∨ (min u.1 v.1 = 5 ∧ max u.1 v.1 = 9) := by
 rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>(rcases h with⟨b,c⟩|⟨b,c⟩<;>(rw[b,c];simp))
private lemma q0w (a b : Fin 10) (h : (a.1 = 0 ∧ (b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3)) ∨ (a.1 = 1 ∧ (b.1 =
 0 ∨ b.1 = 2 ∨ b.1 = 4)) ∨ (a.1 = 2 ∧ (b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 5)) ∨ (a.1 = 3 ∧ (b.1 = 0 ∨ b.1 =
 6 ∨ b.1 = 7)) ∨ (a.1 = 4 ∧ (b.1 = 1 ∨ b.1 = 6 ∨ b.1 = 8)) ∨ (a.1 = 5 ∧ (b.1 = 2 ∨ b.1 = 6 ∨ b.1 =
 9)) ∨ (a.1 = 6 ∧ (b.1 = 3 ∨ b.1 = 4 ∨ b.1 = 5)) ∨ (a.1 = 7 ∧ (b.1 = 3 ∨ b.1 = 8 ∨ b.1 = 9)) ∨
 (a.1 = 8 ∧ (b.1 = 4 ∨ b.1 = 7 ∨ b.1 = 9)) ∨ (a.1 = 9 ∧ (b.1 = 5 ∨ b.1 = 7 ∨ b.1 =
 8))) : zF2.Adj a b := by
 dsimp only[zF2,alBazzalFig2Graph,alBazzalFig2Graph]
 rcases h with⟨p,q | q | q⟩ | ⟨p,q | q | q⟩ | ⟨p,q | q | q⟩ | ⟨p,q | q | q⟩ | ⟨p,q | q | q⟩ | ⟨p,q |
  q | q⟩ | ⟨p,q | q | q⟩ | ⟨p,q | q | q⟩ |
  ⟨p,q|q|q⟩|⟨p,q|q|q⟩<;>(rw[p,q];simp only[Nat.reduceEqDiff,zTA,zFA,true_or,or_true])
private def q0t (k : ℕ) : Finset (Fin 8):=if k = 0 then {1, 3} else if k = 1 then {2,
 5} else if k = 2 then {6, 7} else if k = 3 then {0, 2} else if k = 4 then {3, 4} else if k =
 5 then {6, 7} else if k = 6 then {0, 1} else if k = 7 then {2, 3} else if k = 8 then {4,
 5} else if k = 9 then {2, 4} else if k = 10 then {3, 5} else if k = 11 then {0, 4} else if k =
 12 then {1, 5} else if k = 13 then {0, 3} else {1, 2}
private lemma q0h (i j : ℕ) (h : (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 9 ∨ j = 11)) ∨ (i = 1 ∧ (j = 0 ∨ j =
 2 ∨ j = 11 ∨ j = 13)) ∨ (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 9 ∨ j = 13)) ∨ (i = 3 ∧ (j = 4 ∨ j = 5 ∨ j =
 10 ∨ j = 12)) ∨ (i = 4 ∧ (j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 14)) ∨ (i = 5 ∧ (j = 3 ∨ j = 4 ∨ j = 10 ∨
 j = 14)) ∨ (i = 6 ∧ (j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10)) ∨ (i = 7 ∧ (j = 6 ∨ j = 8 ∨ j = 11 ∨ j =
 12)) ∨ (i = 8 ∧ (j = 6 ∨ j = 7 ∨ j = 13 ∨ j = 14)) ∨ (i = 9 ∧ (j = 0 ∨ j = 2 ∨ j = 6 ∨ j = 10)) ∨
 (i = 10 ∧ (j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 9)) ∨ (i = 11 ∧ (j = 0 ∨ j = 1 ∨ j = 7 ∨ j = 12)) ∨ (i =
 12 ∧ (j = 3 ∨ j = 4 ∨ j = 7 ∨ j = 11)) ∨ (i = 13 ∧ (j = 1 ∨ j = 2 ∨ j = 8 ∨ j = 14)) ∨ (i = 14 ∧
 (j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 13))) : Disjoint (q0t i) (q0t j) := by
 rcases h with⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩ <;>
  exact qU nofun nofun nofun nofun
private lemma q0i (i j : ℕ) (q : i < 15) (f : j < 15) (n : i ≠ j) (g : q0t i = q0t j) :
 (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) := by
 let m:F8→ℕ:=fun s=>(if (0:Fin 8)∈s then 1 else 0)+(if (1:Fin 8)∈s then 2 else 0)+
  (if (2:Fin 8)∈s then 4 else 0)+(if (3:Fin 8)∈s then 8 else 0)+(if (4:Fin 8)∈s then 16 else 0)+
  (if (5:Fin 8)∈s then 32 else 0)+(if (6:Fin 8)∈s then 64 else 0)+(if (7:Fin 8)∈s then 128 else 0)
 let iv:ℕ→ℕ:=fun x=>if x=10 then 0 else if x=36 then 1 else if x=192 then 2
  else if x=5 then 3 else if x=24 then 4 else if x=3 then 6 else if x=12 then 7
  else if x=48 then 8 else if x=20 then 9 else if x=40 then 10 else if x=17 then 11
  else if x=34 then 12 else if x=9 then 13 else 14
 have c:∀ k<15,iv (m (q0t k))=if k=5 then 2 else k:=fun k _=> by
  rcases(by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14) with
   rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rfl
 have hm:iv (m (q0t i))=iv (m (q0t j)):=zCA (fun s=>iv (m s)) g
 rw[c i q,c j f] at hm;split_ifs at hm<;>omega
private def q0x (a b : ℕ) : ℕ:=if a = 0 ∧ b = 1 then 0 else if a = 1 ∧ b = 2 then 1 else if a =
 0 ∧ b = 2 then 2 else if a = 7 ∧ b = 8 then 3 else if a = 8 ∧ b = 9 then 4 else if a = 7 ∧ b =
 9 then 5 else if a = 3 ∧ b = 6 then 6 else if a = 4 ∧ b = 6 then 7 else if a = 5 ∧ b =
 6 then 8 else if a = 0 ∧ b = 3 then 9 else if a = 3 ∧ b = 7 then 10 else if a = 1 ∧ b =
 4 then 11 else if a = 4 ∧ b = 8 then 12 else if a = 2 ∧ b = 5 then 13 else 14
private lemma q0y {u v : Fin 10} (h : zF2.Adj u v) : ∃ k : ℕ, q0x (min u.1 v.1) (max u.1 v.1) = k ∧
 ((min u.1 v.1 = 0 ∧ max u.1 v.1 = 1 ∧ k = 0) ∨ (min u.1 v.1 = 1 ∧ max u.1 v.1 = 2 ∧ k = 1) ∨
 (min u.1 v.1 = 0 ∧ max u.1 v.1 = 2 ∧ k = 2) ∨ (min u.1 v.1 = 7 ∧ max u.1 v.1 = 8 ∧ k = 3) ∨
 (min u.1 v.1 = 8 ∧ max u.1 v.1 = 9 ∧ k = 4) ∨ (min u.1 v.1 = 7 ∧ max u.1 v.1 = 9 ∧ k = 5) ∨
 (min u.1 v.1 = 3 ∧ max u.1 v.1 = 6 ∧ k = 6) ∨ (min u.1 v.1 = 4 ∧ max u.1 v.1 = 6 ∧ k = 7) ∨
 (min u.1 v.1 = 5 ∧ max u.1 v.1 = 6 ∧ k = 8) ∨ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 3 ∧ k = 9) ∨
 (min u.1 v.1 = 3 ∧ max u.1 v.1 = 7 ∧ k = 10) ∨ (min u.1 v.1 = 1 ∧ max u.1 v.1 = 4 ∧ k = 11) ∨
 (min u.1 v.1 = 4 ∧ max u.1 v.1 = 8 ∧ k = 12) ∨ (min u.1 v.1 = 2 ∧ max u.1 v.1 = 5 ∧ k = 13) ∨
 (min u.1 v.1 = 5 ∧ max u.1 v.1 = 9 ∧ k = 14)) := by
 rcases q0p h with⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|
  ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩<;>(refine⟨_,rfl,?_⟩;dsimp only[q0x];rw[b,c];first
   | (simp only[zTA,↓reduceIte,true_or];done)
   | (simp only[Nat.reduceEqDiff,zTA,zFA,↓reduceIte,or_true];done)
   | simp only[Nat.reduceEqDiff,zTA,zFA,↓reduceIte,true_or,or_true])
private lemma q0xM {a b k : ℕ} (h : (a = 0 ∧ b = 1 ∧ k = 0) ∨ (a = 1 ∧ b = 2 ∧ k = 1) ∨
 (a = 0 ∧ b = 2 ∧ k = 2) ∨ (a = 7 ∧ b = 8 ∧ k = 3) ∨ (a = 8 ∧ b = 9 ∧ k = 4) ∨
 (a = 7 ∧ b = 9 ∧ k = 5) ∨ (a = 3 ∧ b = 6 ∧ k = 6) ∨ (a = 4 ∧ b = 6 ∧ k = 7) ∨
 (a = 5 ∧ b = 6 ∧ k = 8) ∨ (a = 0 ∧ b = 3 ∧ k = 9) ∨ (a = 3 ∧ b = 7 ∧ k = 10) ∨
 (a = 1 ∧ b = 4 ∧ k = 11) ∨ (a = 4 ∧ b = 8 ∧ k = 12) ∨ (a = 2 ∧ b = 5 ∧ k = 13) ∨
 (a = 5 ∧ b = 9 ∧ k = 14)) :
 a = (if k = 0 ∨ k = 2 ∨ k = 9 then 0 else if k = 1 ∨ k = 11 then 1 else if k = 13 then 2
  else if k = 6 ∨ k = 10 then 3 else if k = 7 ∨ k = 12 then 4 else if k = 8 ∨ k = 14 then 5
  else if k = 3 ∨ k = 5 then 7 else 8) ∧
 b = (if k = 0 then 1 else if k = 1 ∨ k = 2 then 2 else if k = 9 then 3 else if k = 11 then 4
  else if k = 13 then 5 else if k = 6 ∨ k = 7 ∨ k = 8 then 6 else if k = 10 then 7
  else if k = 3 ∨ k = 12 then 8 else 9) := by
 rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
  ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
  ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>simp
private lemma q0Fg {x y : Fin 10} (h : zF2.Adj x y) : (x.1 ≤ 2 → y.1 ≤ 2 ∨ y.1 = x.1 + 3) ∧
 (7 ≤ x.1 → 7 ≤ y.1 ∨ x.1 = y.1 + 4) ∧ (x.1 = 6 → 3 ≤ y.1 ∧ y.1 ≤ 5) ∧
 (3 ≤ x.1 → x.1 ≤ 5 → y.1 + 3 = x.1 ∨ y.1 = 6 ∨ y.1 = x.1 + 4) := by
 rcases q0p h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h<;>omega
private lemma qt : zTI zF2 ≤ 8 := by
 rcases qM (G:=zF2) (fun u v=>q0t (q0x (min u.1 v.1) (max u.1 v.1)))
  (fun _ _ _=> by simp only[Nat.min_comm,Nat.max_comm])
  (fun _ _ h=> by
   rcases q0y h with⟨_,w,gk⟩;rw[w]
   rcases gk with⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|
    ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩<;>
    exact zCR nofun)
  (fun w x y n m c=> by
   have vi:∀ a:Fin 10,∀ k:ℕ,((min w.1 a.1=0∧max w.1 a.1=1∧k=0)∨
    (min w.1 a.1=1∧max w.1 a.1=2∧k=1)∨(min w.1 a.1=0∧max w.1 a.1=2∧k=2)∨
    (min w.1 a.1=7∧max w.1 a.1=8∧k=3)∨(min w.1 a.1=8∧max w.1 a.1=9∧k=4)∨
    (min w.1 a.1=7∧max w.1 a.1=9∧k=5)∨(min w.1 a.1=3∧max w.1 a.1=6∧k=6)∨
    (min w.1 a.1=4∧max w.1 a.1=6∧k=7)∨(min w.1 a.1=5∧max w.1 a.1=6∧k=8)∨
    (min w.1 a.1=0∧max w.1 a.1=3∧k=9)∨(min w.1 a.1=3∧max w.1 a.1=7∧k=10)∨
    (min w.1 a.1=1∧max w.1 a.1=4∧k=11)∨(min w.1 a.1=4∧max w.1 a.1=8∧k=12)∨
    (min w.1 a.1=2∧max w.1 a.1=5∧k=13)∨(min w.1 a.1=5∧max w.1 a.1=9∧k=14))→
    (w.1=0∧(k=0∨k=2∨k=9))∨(w.1=1∧(k=0∨k=1∨k=11))∨(w.1=2∧(k=1∨k=2∨k=13))∨
    (w.1=3∧(k=6∨k=9∨k=10))∨(w.1=4∧(k=7∨k=11∨k=12))∨(w.1=5∧(k=8∨k=13∨k=14))∨
    (w.1=6∧(k=6∨k=7∨k=8))∨(w.1=7∧(k=3∨k=5∨k=10))∨(w.1=8∧(k=3∨k=4∨k=12))∨
    (w.1=9∧(k=4∨k=5∨k=14)):=fun a k hk=> by
    rcases hk with⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|
     ⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩|⟨p,q,rfl⟩<;>
     (rcases le_total w.1 a.1 with h|h<;>
      [rw[(min_eq_left h).symm.trans p];rw[(max_eq_left h).symm.trans q]]<;>
      simp only[Nat.reduceEqDiff,zTA,zFA,true_or,or_true])
   rcases q0y n with⟨i,g,d⟩;rcases q0y m with⟨j,l,t⟩
   have ne:i≠j:=fun e=>c (zFE (by
    subst e;have hx:min w.1 x.1=min w.1 y.1∧max w.1 x.1=max w.1 y.1:=
     ⟨(q0xM d).1.trans (q0xM t).1.symm,(q0xM d).2.trans (q0xM t).2.symm⟩
    have:=hx.1;have:=hx.2;omega))
   have v1:=vi x i d;have v2:=vi y j t;rw[g,l];refine q0h i j ?_
   rcases v1 with⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩|⟨e,hi⟩<;>
    (rw[e] at v2;simp only[Nat.reduceEqDiff,zFA,zFO,zOF,zTA] at v2
     rcases hi with rfl|rfl|rfl<;>rcases v2 with rfl|rfl|rfl<;>
      first | exact(ne rfl).elim | simp only[Nat.reduceEqDiff,zTA,zFA,true_or,or_true]))
  (fun u v x y n m h3 _ _ c z=> by
   have mm:∀ a b p q:ℕ,min a b=p→max a b=q→(a=p∧b=q)∨(a=q∧b=p):=fun a b p q h1 h2=>
    (le_total a b).imp (fun h=>⟨(min_eq_left h).symm.trans h1,(max_eq_right h).symm.trans h2⟩)
     (fun h=>⟨(max_eq_left h).symm.trans h2,(min_eq_right h).symm.trans h1⟩)
   rcases q0y n with⟨i,g,d⟩;rcases q0y h3 with⟨j,l,t⟩
   have hi:i<15:=by clear * - d;rcases d with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h<;>exact h.2.2▸by omega
   have hj:j<15:=by clear * - t;rcases t with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h<;>exact h.2.2▸by omega
   have r:i≠j:=fun e=>c (zSE.2 (by
    subst e;have p1:=(q0xM d).1.trans (q0xM t).1.symm;have p2:=(q0xM d).2.trans (q0xM t).2.symm
    have:(u.1=v.1∧x.1=y.1)∨(u.1=y.1∧x.1=v.1):=by clear * - p1 p2;omega
    exact this.imp (fun p=>⟨zFE p.1,zFE p.2⟩) (fun p=>⟨zFE p.1,zFE p.2⟩)))
   have g6:(u.1≤2∧7≤v.1)∨(7≤u.1∧v.1≤2):= by
    rcases q0i i j hi hj r (g▸l▸z) with⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have u2:=mm _ _ 0 2 (q0xM d).1 (q0xM d).2;have v7:=mm _ _ 7 9 (q0xM t).1 (q0xM t).2
      clear * - u2 v7;exact zIL ⟨by omega,by omega⟩
    · have u7:=mm _ _ 7 9 (q0xM d).1 (q0xM d).2;have v2:=mm _ _ 0 2 (q0xM t).1 (q0xM t).2
      clear * - u7 v2;exact zIR ⟨by omega,by omega⟩
   have gm:=q0Fg m;clear * - g6 gm;omega)
  with⟨f,hf⟩;exact qn hf
private lemma q0z : IsDiamondFree zF2 := by
 have g:=@q0Fg
 have n:∀{x y z:Fin 10},zF2.Adj x y→zF2.Adj x z→zF2.Adj y z→
  (x.1≤2∧y.1≤2∧z.1≤2)∨(7≤x.1∧7≤y.1∧7≤z.1):=fun {x y z} r u t=> by
  have:=g r;have:=g u;have:=g t;have:=zFN (zNA r);have:=zFN (zNA u);have:=zFN (zNA t);omega
 have q:IsDiamondFree zF2:= by
  rintro⟨a,b,c,d,p,f,m,l,k,j⟩;have:a.1≠b.1:=fun e=>(zNA f) (zFE e);have:a.1≠c.1:=fun e=>(zNA
   m) (zFE e);have:a.1≠d.1:=fun e=>(zNA k) (zFE e);have:b.1≠c.1:=fun e=>(zNA l) (zFE
   e);have:b.1≠d.1:=fun e=>(zNA j) (zFE e);have:c.1≠d.1:=fun e=>p (zFE e);have:=n f m l;have:=
   n f k j;omega
 exact q
private lemma q0n : zCU3 zF2 ∧ IsDiamondFree zF2 ∧ zKF zF2 := by
 have f:∀ u v:Fin 10,zF2.Adj u v↔(u.1=0∧(v.1=1∨v.1=2∨v.1=3))∨(u.1=1∧(v.1=0∨v.1=2∨v.1=4))∨
  (u.1=2∧(v.1=0∨v.1=1∨v.1=5))∨(u.1=3∧(v.1=0∨v.1=6∨v.1=7))∨(u.1=4∧(v.1=1∨v.1=6∨v.1=8))∨
  (u.1=5∧(v.1=2∨v.1=6∨v.1=9))∨(u.1=6∧(v.1=3∨v.1=4∨v.1=5))∨(u.1=7∧(v.1=3∨v.1=8∨v.1=9))∨
  (u.1=8∧(v.1=4∨v.1=7∨v.1=9))∨(u.1=9∧(v.1=5∨v.1=7∨v.1=8)):=fun u v=>
  ⟨fun h=> by
   rcases q0p h with⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|
    ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩<;>
    (rcases le_total u.1 v.1 with l|l<;>
     [(have e1:=(min_eq_left l).symm.trans p;have e2:=(max_eq_right l).symm.trans q);
      (have e1:=(min_eq_right l).symm.trans p;have e2:=(max_eq_left l).symm.trans q)]<;>
     simp[e1,e2]),q0w u v⟩
 have g:∀(v a b c:Fin 10),a.1<b.1→b.1<c.1→(∀ u:Fin 10,zF2.Adj v u↔u.1=a.1∨u.1=b.1∨u.1=c.1)→
  (zF2.neighborSet v).ncard=3:=fun v a b c k r h=> by
  have n:zF2.neighborSet v=({a,b,c}:zFS (Fin 10)):= by
   ext u;simp only[SimpleGraph.mem_neighborSet,zMC,zMI,zMS,zFX];exact h u
  rw[n,zSC,zCI (by simp only[zMI,zMS,zFX];omega),
   zCR (Fin.ne_of_val_ne (by omega))]
 have lt:∀{a b:Fin 10},b.1-a.1=b.1-a.1-1+1→ a.1<b.1:=fun h=>Nat.lt_of_sub_eq_succ h
 have j:zCU3 zF2:=fun v=> by
  have:=v.2
  rcases(show v=0∨v=1∨v=2∨v=3∨v=4∨v=5∨v=6∨v=7∨v=8∨v=9 by simp only[zFX];omega)
   with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact g 0 1 2 3 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 1 0 2 4 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 2 0 1 5 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 3 0 6 7 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 4 1 6 8 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 5 2 6 9 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 6 3 4 5 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 7 3 8 9 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 8 4 7 9 (lt rfl) (lt rfl) fun u=> by rw[f];simp
  · exact g 9 5 7 8 (lt rfl) (lt rfl) fun u=> by rw[f];simp
 exact⟨j,q0z,fun ⟨a,b,c,d,y,t,l,w,x,m⟩=>q0z ⟨a,b,c,d,zNA m,y,t,w,l,x⟩⟩

/-- Verification and computer-free sharpness proof for the `10`-vertex, `15`-edge graph of Al Bazzal
(2026), Figure 2 (communicated by Olivier Togni): `alBazzalFig2Graph` is cubic, `(K_4 - e)`-free
(diamond-free), and `K_4`-free, and has exact `2`-tone chromatic index `8`. -/
theorem alBazzalFig2Graph_twoToneChromaticIndex :
    IsCubic alBazzalFig2Graph ∧ IsDiamondFree alBazzalFig2Graph ∧ IsK4Free alBazzalFig2Graph ∧
    twoToneChromaticIndex alBazzalFig2Graph = 8 := by
 obtain⟨gh,hk,ht⟩:=q0n;refine⟨gh,hk,ht,zLA qt (qu (qa _).2 fun k f hf=>?_)⟩;by_contra hw
 rcases q07 (show k≤7 by omega) hf with hf7;let g:zS2 (Fin 10)→zFS (Fin 7):=fun e=>(f e).map
  (Fin.castLEEmb (by omega));have j:z2T zF2 7 g:=hf7;have hy:∀ a b:Fin 10,a.1≠b.1→zF2.Adj a b→s(a,
  b)∈zF2.edgeSet:=fun _ _ _ h=>h
 have l:∀ a b c x y z:Fin 10,a≠b→b≠c→ a≠c→x≠b→x≠c→y≠a→y≠c→z≠a→z≠b→zF2.Adj a b→zF2.Adj b c→zF2.Adj a
  c→zF2.Adj a x→zF2.Adj b y→zF2.Adj c z→∃ m:Fin 7,m∈g s(a,x)∧m∈g s(b,y)∧m∈g s(c,z):= by
  intro a b c x y z g4 g6 g2 h6 hh hl hs he hi r n g0 ho h5 hr;have gz:Disjoint (g s(a,b)) (g s(b,
   c)):=j.2.1 r n (fun h=>(zSE.1 h).elim (fun p=>g4 p.1) (fun p=>g2 p.1)) ⟨b,zSR a b,zSL b c⟩;have
   hc:Disjoint (g s(a,b)) (g s(a,c)):=j.2.1 r g0 (fun h=>(zSE.1 h).elim (fun p=>g6 p.2) (fun p=>g2
   p.1)) ⟨a,zSL a b,zSL a c⟩;have hj:Disjoint (g s(b,c)) (g s(a,c)):=j.2.1 n g0 (fun h=>(zSE.1
   h).elim (fun p=>g4 p.1.symm) (fun p=>g6 p.1)) ⟨c,zSR b c,zSR a c⟩
  have ha:((g s(a,b)∪g s(b,c)∪g s(a,c))ᶜ).card=1:= by
   rw[Finset.card_compl,zFF,zCU2 (zDU.2 ⟨hc,hj⟩),zCU2 gz,j.1 r,j.1 n,j.1 g0]
  obtain⟨m,g5⟩:=zM1.1 ha
  have d:∀ u v w t:Fin 10,u≠v→v≠w→u≠w→t≠v→t≠w→zF2.Adj u v→zF2.Adj v w→zF2.Adj u w→zF2.Adj u t→
   (g s(u,v)∪g s(v,w)∪g s(u,w))ᶜ = {m}→m∈g s(u,t):= by
   intro u v w t gq hx gn h3 h0 gg gl gy g8 h1;have d1:Disjoint (g s(u,t)) (g s(u,v)):=j.2.1 g8 gg
    (fun h=>(zSE.1 h).elim (fun p=>h3 p.2) (fun p=>gq p.1)) ⟨u,zSL u t,zSL u v⟩;have d2:Disjoint (g
    s(u,t)) (g s(u,w)):=j.2.1 g8 gy (fun h=>(zSE.1 h).elim (fun p=>h0 p.2) (fun p=>gn p.1)) ⟨u,zSL u
    t,zSL u w⟩;have gd:g s(u,t)≠g s(v,w):=j.2.2 g8 gl
    (fun h=> by rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>[exact gq e;exact gn e])
    ⟨s(u,v),gg,⟨u,zSL u t,zSL u v⟩,⟨v,zSR u v,zSL v w⟩⟩
   by_contra gp
   have gk:g s(u,t)⊆g s(v,w):=fun q hq=> by
    by_contra gj
    have hb:q∈(g s(u,v)∪g s(v,w)∪g s(u,w))ᶜ:= by
     rw[Finset.mem_compl,zMU2,zMU2,not_or,not_or];exact⟨⟨zDL.1 d1 hq,gj⟩,zDL.1 d2 hq⟩
    exact gp ((zMS.1 (h1▸hb))▸hq)
   exact gd (zEQ gk
    (by
    have:=j.1 (show s(u,t)∈zF2.edgeSet from g8);have:=j.1 (show s(v,w)∈zF2.edgeSet from gl);omega))
  refine⟨m,d a b c x g4 g6 g2 h6 hh r n g0 ho g5,d b c a y g6 g2.symm g4.symm hs hl n g0.symm r.symm
   h5 (by
    rw[←g5];congr 1
    rw[show s(c,a)=s(a,c) from zSW,show s(b,a)=s(a,b) from zSW]
    ac_rfl),
   d c a b z g2.symm g4 g6.symm he hi g0.symm r n.symm hr (by
    rw[←g5];congr 1
    rw[show s(c,a)=s(a,c) from zSW,show s(c,b)=s(b,c) from zSW]
    ac_rfl)⟩
 rcases l 0 1 2 3 4 5 (by rintro⟨⟩) (by rintro⟨⟩) (by rintro⟨⟩)
  (by rintro⟨⟩) (by rintro⟨⟩) (by rintro⟨⟩)
  (by rintro⟨⟩) (by rintro⟨⟩) (by rintro⟨⟩)
  (q0w _ _ (by simp)) (q0w _ _ (by simp)) (q0w _ _ (by simp))
  (q0w _ _ (by simp)) (q0w _ _ (by simp)) (q0w _ _ (by simp))
  with⟨m1,g9,gm,gx⟩;rcases l 7 8 9 3 4 5 (by rintro⟨⟩) (by rintro⟨⟩) (by rintro⟨⟩)
  (by rintro⟨⟩) (by rintro⟨⟩) (by rintro⟨⟩)
  (by rintro⟨⟩) (by rintro⟨⟩) (by rintro⟨⟩)
  (q0w _ _ (by simp)) (q0w _ _ (by simp)) (q0w _ _ (by simp))
  (q0w _ _ (by simp)) (q0w _ _ (by simp)) (q0w _ _ (by simp))
  with⟨m2,ga,gr,gu⟩;have g7:zF2.Adj 6 3:=q0w _ _ (by simp);have g3:zF2.Adj 6 4:=q0w _ _ (by simp)
 have g1:zF2.Adj 6 5:=q0w _ _ (by simp);have gw:zF2.Adj 0 3:=q0w _ _ (by simp);have h2:zF2.Adj 1 4:=
  q0w _ _ (by simp);have hm:zF2.Adj 2 5:=q0w _ _ (by simp);have gs:zF2.Adj 7 3:=q0w _ _
  (by simp);have h7:zF2.Adj 8 4:=q0w _ _ (by simp);have hn:zF2.Adj 9 5:=q0w _ _ (by simp);let H6:=g
  s(6,3)∪g s(6,4)∪g s(6,5)
 have gi:H6ᶜ.card=1:= by
  have h9:=j.2.1 g7 g3 (by intro h;rcases zSE.1 h with⟨_,e⟩|⟨e,_⟩<;>cases e)
   ⟨6,zSL 6 3,zSL 6 4⟩;have hd:=j.2.1 g7 g1 (by intro h;rcases zSE.1 h with⟨_,e⟩|⟨e,_⟩<;>cases e)
   ⟨6,zSL 6 3,zSL 6 5⟩;have h8:=j.2.1 g3 g1 (by intro h;rcases zSE.1 h with⟨_,e⟩|⟨e,_⟩<;>cases e)
   ⟨6,zSL 6 4,zSL 6 5⟩;rw[Finset.card_compl,zFF,zCU2 (zDU.2 ⟨hd,h8⟩),zCU2 h9,j.1 g7,j.1 g3,j.1 g1]
 have gv:m1∈H6ᶜ:= by
  rw[Finset.mem_compl,zMU2,zMU2,not_or,not_or]
  exact⟨⟨zDL.1 (j.2.1 gw g7 (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
   ⟨3,zSR 0 3,zSR 6 3⟩) g9,zDL.1 (j.2.1 h2 g3 (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
    ⟨4,zSR 1 4,zSR 6 4⟩) gm⟩,
   zDL.1 (j.2.1 hm g1 (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
    ⟨5,zSR 2 5,zSR 6 5⟩) gx⟩
 have gc:m2∈H6ᶜ:= by
  rw[Finset.mem_compl,zMU2,zMU2,not_or,not_or]
  exact⟨⟨zDL.1 (j.2.1 gs g7 (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
   ⟨3,zSR 7 3,zSR 6 3⟩) ga,zDL.1 (j.2.1 h7 g3 (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
    ⟨4,zSR 8 4,zSR 6 4⟩) gr⟩,
   zDL.1 (j.2.1 hn g1 (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
    ⟨5,zSR 9 5,zSR 6 5⟩) gu⟩
 obtain⟨m0,gf⟩:=zM1.1 gi;have gb:m1=m2:=(zMS.1 (gf▸gv)).trans (zMS.1 (gf▸gc)).symm;subst gb
 exact zDL.1 (j.2.1 gw gs (by intro h;rcases zSE.1 h with⟨e,_⟩|⟨e,_⟩<;>cases e)
  ⟨3,zSR 0 3,zSR 7 3⟩) g9 ga

/-- Exact extremal dichotomy for all claw-free subcubic simple graphs: `twoToneChromaticIndex(G) =
9` if and only if `G` is not `K_4`-free (equivalently, contains a `K_4` connected component). -/
theorem clawFree_subcubic_eq_nine_iff_not_isK4Free {V : Type*}
    (G : SimpleGraph V) (hsub : IsSubcubic G) (hclaw : IsClawFree G) :
    twoToneChromaticIndex G = 9 ↔ ¬ IsK4Free G := by
 refine⟨fun h9 z=>?_,fun p=>?_⟩
 · have h8:=conjecture_2_2_clawFree_k4Free_subcubic_le_eight G hsub hclaw z;omega
 next=>
  have b:∃ f,z2T G 9 f:=qf G hsub;refine zLA (Nat.sInf_le b) ?_;have y:∃ l n u q:V,G.Adj l n∧G.Adj
   l u∧G.Adj l q∧G.Adj n u∧G.Adj n q∧G.Adj u q:=zNN.1 p;obtain⟨l,n,u,q,d,r,k,t,w,m⟩:=y;let g:Fin 4→
   V:=fun i=>if i=0 then l else if i=1 then n else if i=2 then u else q
  have hg:∀⦃i j:Fin 4⦄,i≠j→G.Adj (g i) (g j):= by
   intro i j c
   rcases(show i=0∨i=1∨i=2∨i=3 by have:=i.2;simp only[zFX];omega)
    with rfl|rfl|rfl|rfl <;>
    rcases(show j=0∨j=1∨j=2∨j=3 by have:=j.2;simp only[zFX];omega)
     with rfl|rfl|rfl|rfl <;>
    (dsimp only[g];first
     | exact(c rfl).elim
     | exact d | exact r | exact k | exact t | exact w | exact m
     | exact d.symm | exact r.symm | exact k.symm
     | exact t.symm | exact w.symm | exact m.symm)
  have v:zIN g:=fun i j he=>zNN.1 fun c=>G.loopless.irrefl (g j) (by have h:=hg c;rwa[he] at h)
  have x:=twoToneChromaticIndex_mono (H:=(⊤:zSG (Fin 4))) (G:=G) ⟨⟨⟨g,fun h=>hg h⟩,v⟩⟩ ⟨9,b⟩
  rwa[completeGraph_four_twoToneChromaticIndex.2] at x

/-- Exact two-tone chromatic index of every cubic diamond necklace `D_m` (`m >= 2`):
`twoToneChromaticIndex(D_m) = 8`, demonstrating sharpness of Conjecture 2.2 on infinitely many
connected claw-free, `K_4`-free cubic graphs. -/
theorem diamondNecklace_twoToneChromaticIndex (m : ℕ) (hm : 2 ≤ m) :
    twoToneChromaticIndex (diamondNecklace m) = 8 := by
 refine zLA ?_ ?_
 next=>
  refine conjecture_2_2_clawFree_k4Free_subcubic_le_eight (zDN m) ?_ ?_ ?_
  next=>
   classical
   rintro⟨i,r⟩;have:=i.2;have:=r.2
   let nb:zFS (Fin m × Fin 4):=if r.1=0 then {(i,1),(i,2),(⟨(i.1+m-1)%m,zMT _ (by omega)⟩,3)}
    else if r.1=3 then {(i,1),(i,2),(⟨(i.1+1)%m,zMT _ (by omega)⟩,0)}
    else {(i,0),(i,3),(i,if r.1=1 then 2 else 1)}
   have gy:(zDN m).neighborFinset (i,r)⊆nb:= by
    rintro⟨j,s⟩ h;rw[zNF] at h;have:=j.2;have:=s.2;obtain⟨hi,d,p,g7⟩|⟨d,⟨h3,h0,z⟩|⟨h3,h0,z⟩⟩:=h
    · dsimp only at hi d p g7;subst hi;have hu:=zFN d;have hn:¬(r.1=0∧s.1=3):=p;have hp:¬(r.1=3∧
       s.1=0):=g7
      dsimp only[nb];split_ifs with g0 g3 g1 <;>simp only[zMI,zMS,zPX,zFX,zTA]<;>omega
    · dsimp only at h3 h0 z;simp only[nb,h3,show ¬(3=0) by
       omega,if_false,if_true,zMI,
       zMS,zPX,zFX];exact zIR (zIR ⟨z.symm,h0⟩)
    · dsimp only at h3 h0 z;simp only[nb,h0,if_true,zMI,zMS,zPX,zFX];refine zIR (zIR ⟨?_,h3⟩)
      by_cases hj:j.1+1<m
      · rw[zML hj] at z;rw[show i.1+m-1=m+j.1 by omega,Nat.add_mod_left,zML (by omega)]
      · rw[show j.1+1=m by omega,zMS3] at z;rw[←z,zero_add,zML (by omega)];omega
   classical
   refine⟨Set.toFinite _,?_⟩;rw[←SimpleGraph.coe_neighborFinset,zSC]
   refine(zCC gy).trans ?_
   dsimp only[nb];split_ifs <;>exact(zCL _ _).trans (add_le_add_left
    ((zCL _ _).trans (by rw[zCS1])) _)
  next=>
   rintro⟨⟨i,r⟩,a,b,c,k,hac,hbc,ha,hb,hc,nab,nac,nbc⟩
   have gl:∀ x,(zDN m).Adj (i,r) x→(r.1=0∧(x=(i,1)∨x=(i,2)∨x.1≠i))∨(r.1=3∧(x=(i,1)∨x=(i,2)∨x.1≠i))∨
    (r.1=1∧(x=(i,0)∨x=(i,2)∨x=(i,3)))∨(r.1=2∧(x=(i,0)∨x=(i,1)∨x=(i,3))):= by
    rintro⟨j,s⟩ h;have:=r.2;have:=s.2;obtain⟨hi,d,p,g7⟩|⟨d,⟨h3,_,_⟩|⟨_,h0,_⟩⟩:=h
    · dsimp only at hi d p g7;subst hi;have:=zFN d
      rcases(by omega:r.1=0∨r.1=1∨r.1=2∨r.1=3) with hr|hr|hr|hr <;>
       rcases(by omega:s.1=0∨s.1=1∨s.1=2∨s.1=3) with hs|hs|hs|hs <;>
       simp only[hr,zPX,zFX,hs,zTA]<;>omega
    · exact zIR (zIL ⟨h3,zIR (zIR d.symm)⟩)
    · exact zIL ⟨h0,zIR (zIR d.symm)⟩
   have f:(zDN m).Adj (i,1) (i,2):=zIL ⟨rfl,by rintro⟨⟩,by dsimp;omega,by dsimp;omega⟩
   have q:∀ s:Fin 4,s=1∨s=2→(zDN m).Adj (i,0) (i,s):= by
    rintro _ (rfl|rfl)<;>exact zIL ⟨rfl,by rintro⟨⟩,by dsimp;omega,by dsimp;omega⟩
   have w:∀ s:Fin 4,s=1∨s=2→(zDN m).Adj (i,3) (i,s):= by
    rintro _ (rfl|rfl)<;>exact zIL ⟨rfl,by rintro⟨⟩,by dsimp;omega,by dsimp;omega⟩
   have l:∀ x y,(zDN m).Adj (i,r) x→(zDN m).Adj (i,r) y→x.1≠i→y.1≠i→x=y:= by
    rintro⟨jx,sx⟩ ⟨jy,sy⟩ hx hy hnx hny;obtain⟨h,_⟩|⟨_,⟨gq,gr,gc⟩|⟨gq,gr,gc⟩⟩:=hx
    · exact(hnx h.symm).elim
    · obtain⟨h,_⟩|⟨_,⟨_,gv,g9⟩|⟨_,gv,_⟩⟩:=hy<;>[exact(hny h.symm).elim;
       exact zPE (zFE (gc.symm.trans g9)) (zFE (gr.trans gv.symm));(dsimp only at gq gv;omega)]
    next=>
     obtain⟨h,_⟩|⟨_,⟨gn,_,_⟩|⟨gn,_,g9⟩⟩:=hy
     · exact(hny h.symm).elim
     · dsimp only at gr gn;omega
     next=>
      have:jx.1=jy.1:= by
       have:=jx.2;have:=jy.2
       by_cases bx:jx.1+1<m<;>by_cases h9:jy.1+1<m
       · rw[zML bx] at gc;rw[zML h9] at g9;omega
       · rw[zML bx] at gc;rw[show jy.1+1=m by omega,zMS3] at g9;omega
       · rw[show jx.1+1=m by omega,zMS3] at gc;rw[zML h9] at g9;omega
       · omega
      exact zPE (zFE this) (zFE (gq.trans gn.symm))
   have v:(a=(i,1)∨a=(i,2)∨a.1≠i)→(b=(i,1)∨b=(i,2)∨b.1≠i)→(c=(i,1)∨c=(i,2)∨c.1≠i)→
    (zDN m).Adj a b∨(zDN m).Adj a c∨(zDN m).Adj b c:= by
    rintro(rfl|rfl|na) (rfl|rfl|nb) (rfl|rfl|nc)
    all_goals (first
     | exact(k rfl).elim | exact(hac rfl).elim | exact(hbc rfl).elim
     | exact zIL f | exact zIL f.symm | exact zIR (zIL f) | exact zIR (zIL f.symm)
     | exact zIR (zIR f) | exact zIR (zIR f.symm) | exact(k (l _ _ ha hb na nb)).elim
     | exact(hac (l _ _ ha hc na nc)).elim | exact(hbc (l _ _ hb hc nb nc)).elim)
   have t:∀(s:Fin 4),(s=1∨s=2)→(a=(i,0)∨a=(i,s)∨a=(i,3))→(b=(i,0)∨b=(i,s)∨b=(i,3))→
    (c=(i,0)∨c=(i,s)∨c=(i,3))→(zDN m).Adj a b∨(zDN m).Adj a c∨(zDN m).Adj b c:= by
    rintro s hs (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl)
    all_goals (first
     | exact(k rfl).elim | exact(hac rfl).elim | exact(hbc rfl).elim
     | exact zIL (q s hs) | exact zIL (q s hs).symm | exact zIL (w s hs) | exact zIL (w s hs).symm
     | exact zIR (zIL (q s hs)) | exact zIR (zIL (q s hs).symm)
     | exact zIR (zIL (w s hs)))
   have:=r.2;obtain hr|hr|hr|hr:=(by omega:r.1=0∨r.1=3∨r.1=1∨r.1=2)
   · have ex:∀{x},(zDN m).Adj (i,r) x→x=(i,1)∨x=(i,2)∨x.1≠i:=fun h=> by
      rcases gl _ h with⟨_,g⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩<;>[exact g;omega;omega;omega]
     exact(v (ex ha) (ex hb) (ex hc)).elim nab (fun h=>h.elim nac nbc)
   · have ex:∀{x},(zDN m).Adj (i,r) x→x=(i,1)∨x=(i,2)∨x.1≠i:=fun h=> by
      rcases gl _ h with⟨e,_⟩|⟨_,g⟩|⟨e,_⟩|⟨e,_⟩<;>[omega;exact g;omega;omega]
     exact(v (ex ha) (ex hb) (ex hc)).elim nab (fun h=>h.elim nac nbc)
   · have ex:∀{x},(zDN m).Adj (i,r) x→x=(i,0)∨x=(i,2)∨x=(i,3):=fun h=> by
      rcases gl _ h with⟨e,_⟩|⟨e,_⟩|⟨_,g⟩|⟨e,_⟩<;>[omega;omega;exact g;omega]
     exact(t 2 (zIR rfl) (ex ha) (ex hb) (ex hc)).elim nab (fun h=>h.elim nac nbc)
   · have ex:∀{x},(zDN m).Adj (i,r) x→x=(i,0)∨x=(i,1)∨x=(i,3):=fun h=> by
      rcases gl _ h with⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,g⟩<;>[omega;omega;omega;exact g]
     exact(t 1 (zIL rfl) (ex ha) (ex hb) (ex hc)).elim nab (fun h=>h.elim nac nbc)
  next=>
   rintro⟨v0,v1,v2,v3,gw,h5,p,h7,h8,gx⟩;let g:Fin 4→Fin m × Fin 4:=fun i=>if i=0 then v0 else if
    i=1 then v1 else if i=2 then v2 else v3
   have hg:∀ a b:Fin 4,a≠b→(zDN m).Adj (g a) (g b):=fun a b k=> by
    rcases(show a=0∨a=1∨a=2∨a=3 by have:=a.2;simp only[zFX];omega)
     with rfl|rfl|rfl|rfl <;>
     rcases(show b=0∨b=1∨b=2∨b=3 by have:=b.2;simp only[zFX];omega)
      with rfl|rfl|rfl|rfl <;>
     (dsimp only[g];first
      | exact(k rfl).elim | exact gw | exact h5 | exact p | exact h7 | exact h8
      | exact gx | exact gw.symm | exact h5.symm | exact p.symm
      | exact h7.symm | exact h8.symm | exact gx.symm)
   have u:zIN g:=fun a b e=>(by by_contra h;exact(zDN m).loopless.irrefl _ (e▸hg a b h))
   have g5:∀ a b:Fin 4,(g a).1=(g b).1:=fun a b=> by
    by_contra d;have k:a≠b:=fun e=>d (e▸rfl);rcases zCP.1 (show 0<((zUE a).erase b).card by
     rw[zCE (zME.2 ⟨k.symm,zMU b⟩),zCE (zMU a),zCU,zFF]
     omega) with⟨c,hc⟩;have gd:c≠a:=Finset.ne_of_mem_erase (zOE hc);have gj:c≠b:=
     Finset.ne_of_mem_erase hc;obtain⟨h,_⟩|⟨_,⟨h3,h0,_⟩|⟨h3,h0,_⟩⟩:=hg a b k
    · exact d h
    next=>
     obtain⟨g6,_,_,g7⟩|⟨_,⟨_,gf,gu⟩|⟨hv,_,_⟩⟩:=hg a c gd.symm
     · obtain⟨g4,_⟩|⟨_,⟨h6,_,_⟩|⟨h6,j0,_⟩⟩:=hg b c gj.symm<;>[exact d (g6.trans g4.symm);omega;
        exact gd (u (zPE g6.symm (zFE (h6.trans h3.symm))))]
     · obtain⟨h,_⟩|⟨_,⟨_,_,gp⟩|⟨_,j1,_⟩⟩:=hg a b k<;>[exact d h;
        exact gj (u (zPE (zFE (gu.symm.trans gp)) (zFE (gf.trans h0.symm))));omega]
     · omega
    next=>
     obtain⟨g4,_,_,g7⟩|⟨_,⟨_,gf,gu⟩|⟨_,gf,_⟩⟩:=hg b c gj.symm
     · obtain⟨g6,_⟩|⟨_,⟨gs,_,_⟩|⟨gs,_,_⟩⟩:=hg a c gd.symm<;>[exact d (g6.trans g4.symm);omega;
        exact gj (u (zPE g4.symm (zFE (gs.trans h3.symm))))]
     · obtain⟨h,_⟩|⟨_,⟨gs,_,_⟩|⟨_,_,gp⟩⟩:=hg a b k<;>[exact d h;omega;
        exact gd (u (zPE (zFE (gu.symm.trans gp)) (zFE (gf.trans h0.symm))))]
     · omega
   let f2:Fin 4→Fin 4:=fun a=>(g a).2;have ga:zIN f2:=fun a b e=>u (zPE (g5 a b) e);have
    n:Function.Surjective f2:=Finite.injective_iff_surjective.1 ga;rcases n 0 with⟨a,
    ha⟩;rcases n 3 with⟨b,hb⟩
   have k:a≠b:=fun e=> by have:=ha.symm.trans (e▸hb);cases this
   obtain⟨_,_,p,_⟩|⟨d,_⟩:=hg a b k<;>[exact p ⟨zCA Fin.val ha,zCA Fin.val hb⟩;exact d (g5 a b)]
 next=>
  have hh:=twoToneChromaticIndex_mono (H:=zDM) (G:=zDN m) (by
   let sw:Fin 4→Fin 4:=fun r=>if r=0 then 1 else if r=1 then 2 else if r=2 then 0 else 3
   have h4:zIN sw:=fun a b h=> by
    have:=a.2;have:=b.2
    rcases(show a=0∨a=1∨a=2∨a=3 by simp only[zFX];omega)
     with rfl|rfl|rfl|rfl <;>
     rcases(show b=0∨b=1∨b=2∨b=3 by simp only[zFX];omega)
      with rfl|rfl|rfl|rfl<;>first | rfl | cases h
   have hsw:∀{r s:Fin 4},zDM.Adj r s→¬((sw r).1=0∧(sw s).1=3)∧¬((sw r).1=3∧(sw s).1=0):= by
    intro r s ⟨d,h1,h2⟩;fin_cases r<;>fin_cases s<;>first | exact(d rfl).elim | simp[sw] at h1 h2 ⊢
   exact⟨⟨⟨fun r=>(⟨0,by omega⟩,sw r),fun h=>zIL ⟨rfl,h4.ne h.1,(hsw h).1,(hsw h).2⟩⟩,
    fun _ _ h=>h4 (Prod.mk.inj h).2⟩⟩)
   (qa _).2
  rwa[diamondGraph_twoToneChromaticIndex.2.2.2] at hh

/-- Exact `2`-tone chromatic index of the triangular prism `Y_3 = prismGraph 3`: `Y_3` is cubic and
satisfies `twoToneChromaticIndex (prismGraph 3) = 7`. -/
theorem prismGraph_three_twoToneChromaticIndex :
    IsCubic (prismGraph 3) ∧ twoToneChromaticIndex (prismGraph 3) = 7 := by
 have gw:zCU3 (zPR 3):=fun ⟨b,i⟩=> by
  have hi:=i.2;let i1:Fin 3:=⟨(i.1+1)%3,zMT _ (by omega)⟩;let i2:Fin 3:=⟨(i.1+2)%3,zMT _ (by omega)⟩
  have gz:(zPR 3).neighborSet (b,i)={(b,i1),(b,i2),(!b,i)}:= by
   ext ⟨b',j⟩;have hj:=j.2;simp only[SimpleGraph.mem_neighborSet,zPR,prismGraph,zMI2,zMS2,zPX,zFX,
    i1,i2]
   cases b<;>cases b'<;>simp<;>omega
  rw[gz,show ({(b,i1),(b,i2),(!b,i)}:Set (Bool × Fin 3)) =
   (({(b,i1),(b,i2),(!b,i)}:zFS (Bool × Fin 3)):Set (Bool × Fin 3)) by
    simp only[zCI2,zCS2],zSC,
   zCI (by
    cases b<;>simp only[zMI,zMS,zPX,
    zFX,i1,i2]<;>omega),
   zCR (by cases b<;>simp[i2])]
 refine⟨gw,zLA ?_ (qu (qa _).2 fun k f hf=>?_)⟩
 next=>
  let m:Bool × Fin 3→Bool × Fin 3→ℕ:=fun x y=>if x.1≠y.1 then x.2.1 else if x.1=false then
   (if x.2.1+y.2.1=1 then 3 else if x.2.1+y.2.1=3 then 4 else 5)
   else (if x.2.1+y.2.1=1 then 6 else if x.2.1+y.2.1=3 then 7 else 8);let r:ℕ→zFS (Fin 7):=fun t=>
   if t=0 then {2,6} else if t=1 then {4,6} else if t=2 then {0,6} else if t=3 then {0,1} else if
   t=4 then {2,3} else if t=5 then {4,5} else if t=6 then {0,3} else if t=7 then {2,5} else {1,4}
  let gp:zFS (Fin 7)→ℕ:=fun s=>(if (0:Fin 7)∈s then 1 else 0)+(if (1:Fin 7)∈s then 2 else 0) +
   (if (2:Fin 7)∈s then 4 else 0)+(if (3:Fin 7)∈s then 8 else 0) +(if (4:Fin 7)∈s then 16 else
   0)+(if (5:Fin 7)∈s then 32 else 0) +(if (6:Fin 7)∈s then 64 else 0)
  let iv:ℕ→ℕ:=fun x=>if x=68 then 0 else if x=80 then 1 else if x=65 then 2
   else if x=3 then 3 else if x=12 then 4 else if x=48 then 5 else if x=9 then 6
   else if x=36 then 7 else 8
  have gl:∀ t<9,iv (gp (r t))=t:=fun t _=> by
   rcases(by omega:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rfl
  have g6:∀ a<9,∀ b<9,a≠b→ r a≠r b:=fun a ha b hb g4 h=>
   g4 ((gl a ha).symm.trans ((zCA (fun s=>iv (gp s)) h).trans (gl b hb)))
  have ga:∀ t<9,(r t).card=2:=fun t _=> by
   rcases(by omega:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>exact zCR nofun
  have n:∀ x y,m x y<9:=fun ⟨_,i⟩ _=> by
   dsimp only[m];split_ifs<;>first | exact Nat.lt_trans i.2 (by simp) | simp
  have gy:∀ x y,(zPR 3).Adj x y→ r (m x y)=r (m y x):=fun ⟨b1,i⟩ ⟨b2,j⟩ h=> by
   obtain⟨h1,_,_⟩|⟨_,h2⟩:=h
   · dsimp only at h1;rw[h1];simp only[m,ne_eq,zNT,↓reduceIte,Nat.add_comm]
   · dsimp only at h2;rw[h2];cases b1<;>cases b2<;>simp[m]
  have d:∀{x y:Bool × Fin 3},(zPR 3).Adj x y→(x.1=y.1∧x.2.1≠y.2.1)∨(x.1≠y.1∧x.2.1=y.2.1):=fun h=>
   h.imp (fun p=>⟨p.1,zFN p.2.1⟩) (fun p=>⟨p.1,zCA Fin.val p.2⟩)
  have g0:∀ x y u v,(zPR 3).Adj x y→(zPR 3).Adj u v→
   m x y=m u v→s(x,y)=s(u,v):=fun ⟨b1,i⟩ ⟨b2,j⟩ ⟨c1,p⟩ ⟨c2,q⟩ h1 h2 he=> by
   have:=i.2;have:=j.2;have:=p.2;have:=q.2;have g1:=d h1;have g2:=d h2;rw[zSE];simp only[zPX,zFX]
   cases b1<;>cases b2<;>cases c1<;>cases c2 <;>(
    dsimp only[m] at he
    simp only[ne_eq,zNT,reduceCtorEq,zNU,↓reduceIte,zTA,zFA,zFO,zOF] at g1 g2 he ⊢
    (first | omega | (split_ifs at he<;>omega)))
  rcases qM (fun x y=>r (m x y)) gy (fun x y _=>ga _ (n x y)) (fun ⟨b,i⟩ ⟨b1,j⟩ ⟨b2,l⟩ h1 h2 g4=> by
    have:=i.2;have:=j.2;have:=l.2;have g1:=d h1;have g2:=d h2;have h6:b1≠b2∨j.1≠l.1:=
     (by by_contra g;push Not at g;exact g4 (zPE g.1 (zFE g.2)))
    have gm:∃ a c:ℕ,m (b,i) (b1,j)=a∧m (b,i) (b2,l)=c∧((a=0∧(c=3∨c=5∨c=6∨c=8))∨
     (a=1∧(c=3∨c=4∨c=6∨c=7))∨(a=2∧(c=4∨c=5∨c=7∨c=8))∨(a=3∧(c=0∨c=1∨c=4∨c=5))∨
     (a=4∧(c=1∨c=2∨c=3∨c=5))∨(a=5∧(c=0∨c=2∨c=3∨c=4))∨(a=6∧(c=0∨c=1∨c=7∨c=8))∨
     (a=7∧(c=1∨c=2∨c=6∨c=8))∨(a=8∧(c=0∨c=2∨c=6∨c=7))):=
     ⟨_,_,rfl,rfl,by
      cases b<;>cases b1<;>cases b2<;>
       simp only[reduceCtorEq,ne_eq,zNT,zNU,zTA,zFA,zFO,zOF] at g1 g2 h6<;>
       (first | exact False.elim g1 | exact False.elim g2 |
        (rcases(by omega:i.1=0∨i.1=1∨i.1=2) with hi|hi|hi<;>
         rcases(by omega:j.1=0∨j.1=1∨j.1=2) with hj|hj|hj<;>
         rcases(by omega:l.1=0∨l.1=1∨l.1=2) with hl|hl|hl<;>
         simp only[hi,hj,hl,zNT,zOF] at g1 g2 h6<;>
         (first | omega | (dsimp only[m];simp only[↓reduceIte,reduceCtorEq,ne_eq,zNT,zNU,hi,hj,
          hl,Nat.reduceAdd,Nat.reduceEqDiff,zTA,zFA,true_or,or_true]))))⟩
    obtain⟨a,c,ha,hc,gj⟩:=gm;rw[ha,hc]
    rcases gj with⟨rfl,rfl|rfl | rfl|rfl⟩ | ⟨rfl,rfl|rfl | rfl|rfl⟩ | ⟨rfl,rfl|rfl | rfl |
     rfl⟩ | ⟨rfl,rfl|rfl | rfl|rfl⟩ |
     ⟨rfl,rfl|rfl | rfl|rfl⟩ | ⟨rfl,rfl|rfl | rfl|rfl⟩ |
     ⟨rfl,rfl|rfl | rfl|rfl⟩ | ⟨rfl,rfl|rfl | rfl|rfl⟩ |
     ⟨rfl,rfl|rfl|rfl|rfl⟩ <;>
     exact qU nofun nofun nofun nofun)
   (fun u v x y h1 _ h2 _ _ g4=>g6 _ (n u x) _ (n v y) (fun h=>g4 (g0 u x v y h1 h2 h)))
   with⟨f,hf⟩
  exact qn hf
 next=>
  by_contra hh;have g7:(zPR 3).Adj (false,0) (false,1):=zIL ⟨rfl,by simp,zIL rfl⟩;have gc:(zPR
   3).Adj (false,1) (false,2):=zIL ⟨rfl,by simp,zIL rfl⟩;have gi:(zPR 3).Adj (false,0) (false,2):=
   zIL ⟨rfl,by simp,zIR rfl⟩;have gd:(zPR 3).Adj (false,0) (true,0):=zIR ⟨by simp,rfl⟩
  have g5:∀{x y z w:Bool × Fin 3},(x.1≠z.1∨x.2.1≠z.2.1)→
   (x.1≠w.1∨x.2.1≠w.2.1)→s(x,y)≠s(z,w):=fun h1 h2 e=> by
   obtain⟨p,_⟩|⟨p,_⟩:=zSE.1 e
   · exact h1.elim (fun g=>g (zCA Prod.fst p)) (fun g=>g (zCA (fun t=>t.2.1) p))
   · exact h2.elim (fun g=>g (zCA Prod.fst p)) (fun g=>g (zCA (fun t=>t.2.1) p))
  have gk:=hf.2.1 (show s((false,0),(false,1))∈(zPR 3).edgeSet from g7) (show
   s((false,1),(false,2))∈(zPR 3).edgeSet from gc)
   (g5 (zIR (by simp)) (zIR (by simp)))
   ⟨(false,1),zSR _ _,zSL _ _⟩
  have gb:=hf.2.1 (show s((false,0),(false,1))∈(zPR 3).edgeSet from g7) (show
   s((false,0),(false,2))∈(zPR 3).edgeSet from gi)
   (by rw[zSW];exact g5 (zIR (by simp)) (zIR (by simp)))
   ⟨(false,0),zSL _ _,zSL _ _⟩
  have gg:=hf.2.1 (show s((false,1),(false,2))∈(zPR 3).edgeSet from gc) (show
   s((false,0),(false,2))∈(zPR 3).edgeSet from gi)
   (g5 (zIR (by simp)) (zIR (by simp)))
   ⟨(false,2),zSR _ _,zSR _ _⟩
  have gh:=hf.2.1 (show s((false,0),(false,1))∈(zPR 3).edgeSet from g7) (show
   s((false,0),(true,0))∈(zPR 3).edgeSet from gd)
   (by rw[zSW];exact g5 (zIR (by simp)) (zIL (by simp)))
   ⟨(false,0),zSL _ _,zSL _ _⟩
  have gf:=hf.2.1 (show s((false,0),(false,2))∈(zPR 3).edgeSet from gi) (show
   s((false,0),(true,0))∈(zPR 3).edgeSet from gd)
   (by rw[zSW];exact g5 (zIR (by simp)) (zIL (by simp)))
   ⟨(false,0),zSL _ _,zSL _ _⟩
  let U:=f s((false,0),(false,1))∪f s((false,0),(false,2));have h3:U.card=4:=
   (by rw[zCU2 gb,hf.1 g7,hf.1 gi]);have gn:f s((false,1),(false,2))⊆zFU\U:=fun c hc=>zMD.2 ⟨zMU c,
   fun h=>(zMU2.1 h).elim (fun g=>zDL.1 gk g hc) (fun g=>zDL.1 gg hc g)⟩;have gu:f s((false,0),
   (true,0))⊆zFU\U:=fun c hc=>zMD.2 ⟨zMU c,fun h=>(zMU2.1 h).elim (fun g=>zDL.1 gh g hc) (fun
   g=>zDL.1 gf g hc)⟩;have h0:(zFU\U).card≤2:=(by rw[zCD2 (zSU U),zCU,zFF,h3];omega);have h9:=zEQ
   gn (by rw[hf.1 gc];exact h0)
  have h8:=zEQ gu (by rw[hf.1 gd];exact h0)
  exact hf.2.2 gd gc (by simp)
   ⟨s((false,0),(false,1)),g7,⟨(false,0),by simp,by simp⟩,⟨(false,1),by simp,by simp⟩⟩ (h8.trans
    h9.symm)

private lemma qG : zTI zK3 = 6 := by
 have c:zCU3 zK3:=fun ⟨b,i⟩=> by
  have l:zK3.neighborSet (b,i)={(!b,0),(!b,1),(!b,2)}:= by
   ext ⟨b',j⟩;have:=j.2;simp only[SimpleGraph.mem_neighborSet,zK3,completeBipartite33,zMI2,zMS2,zPX,
    zFX]
   cases b<;>cases b'<;>simp<;>omega
  rw[l,show ({(!b,(0:Fin 3)),(!b,1),(!b,2)}:Set (Bool × Fin 3)) =
   (({(!b,0),(!b,1),(!b,2)}:zFS (Bool × Fin 3)):Set (Bool × Fin 3)) by
    simp only[zCI2,zCS2],zSC,
   zCI (by simp),zCR (by simp)]
 refine zLA ?_ ?_
 next=>
  let g:Bool × Fin 3→Bool × Fin 3→zFS (Fin 6):=fun x y=>let i:=if x.1=false then x.2.1 else y.2.1
  let j:=if x.1=false then y.2.1 else x.2.1
  {⟨(i+j)%3,by omega⟩,⟨3+(i+2*j)%3,by omega⟩}
  rcases qM (G:=zK3) g (fun ⟨m,i1⟩ ⟨n,i2⟩ h=> by
   dsimp[zK3,completeBipartite33,completeBipartite33] at h
   cases m<;>cases n<;>[exact False.elim (h rfl);rfl;rfl;exact False.elim (h rfl)])
   (fun _ _ _=>zCR (by intro h;have:=zCA Fin.val h;dsimp at this;omega))
   (fun ⟨b,i⟩ ⟨m,z⟩ ⟨n,v⟩ h1 h2 hne=> by
    dsimp[zK3,completeBipartite33,completeBipartite33] at h1 h2
    have d:m=n:= by cases b<;>cases m<;>cases n <;>
     first | rfl | exact False.elim (h1 rfl) | exact False.elim (h2 rfl)
    subst d;have hj:z.1≠v.1:=fun h=>hne (zPE rfl (zFE h));have:=i.2;have:=z.2;have:=v.2
    cases b<;>cases m<;>(first
     | exact False.elim (h1 rfl)
     | (dsimp only[g]
        exact qU (fun h=>by have:=zCA Fin.val h;dsimp at this;omega)
         (fun h=>by have:=zCA Fin.val h;dsimp at this;omega)
         (fun h=>by have:=zCA Fin.val h;dsimp at this;omega)
         (fun h=>by have:=zCA Fin.val h;dsimp at this;omega))))
   (fun ⟨bu,u⟩ ⟨bv,t⟩ ⟨bx,w⟩ ⟨r,iy⟩ h1 h2 h3 hxv hyu _=> by
    dsimp[zK3,completeBipartite33,completeBipartite33] at h1 h2 h3;have:=u.2;have:=t.2;have:=
     w.2;have:=iy.2
    cases bu<;>cases bv<;>cases bx<;>cases r <;>
     first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) |
      exact False.elim (h3 rfl) |
     (have g6:w.1≠t.1:=fun h=>hxv (zPE rfl (zFE h));have g2:iy.1≠u.1:=fun h=>hyu (zPE rfl (zFE h))
      dsimp[g];intro k;have p:=k▸zI0 _ _;have q:=k▸zI1 (zS0 _);simp only[zMI,zMS,zFX] at p q
      omega))
   with⟨f,hf⟩
  exact qn hf
 · exact(conjecture_2_1_cubic_twoToneChromaticIndex_le_nine zK3 c).2 ⟨(false,0)⟩
private lemma q0u : zCU3 zQ3:=fun ⟨a, b, c⟩=> by
 have d : zQ3.neighborSet (a, b, c) = {(!a, b, c), (a, !b, c), (a, b, !c)} := by
  ext ⟨x,y,z⟩;simp only[SimpleGraph.mem_neighborSet,zQ3,hypercube3Graph,zMI2,zMS2,zPX]
  cases a<;>cases x<;>cases b<;>cases y<;>cases c<;>cases z<;>
   simp only[ne_eq,zNT,zNU,reduceCtorEq,Bool.not_true,Bool.not_false,zTA,zFA,zOF,or_true]
 rw[d,show ({(!a,b,c),(a,!b,c),(a,b,!c)}:Set (Bool × Bool × Bool)) =
  (({(!a,b,c),(a,!b,c),(a,b,!c)}:zFS (Bool × Bool × Bool)) :
   Set (Bool × Bool × Bool)) by
    simp only[zCI2,zCS2],
  zSC,zCI (by cases a<;>cases b<;>cases c<;>simp),
  zCR (by cases a<;>cases b<;>cases c<;>simp)]
private def q0A (t : ℕ) : Finset (Fin 6) :=
  if t = 0 then {0, 1} else if t = 1 then {2, 3} else if t = 2 then {4, 5}
    else if t = 3 then {2, 4} else if t = 4 then {3, 5} else if t = 5 then {0, 5}
    else if t = 6 then {1, 4} else if t = 7 then {1, 3} else if t = 8 then {1, 2}
    else if t = 9 then {0, 3} else if t = 10 then {0, 4} else {2, 5}
private lemma q0q (p q : ℕ) (h : (p = 0 ∧ (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4)) ∨ (p = 1 ∧ (q = 0 ∨ q =
 2 ∨ q = 5 ∨ q = 6)) ∨ (p = 2 ∧ (q = 0 ∨ q = 1 ∨ q = 8 ∨ q = 9)) ∨ (p = 3 ∧ (q = 0 ∨ q = 4 ∨ q = 5 ∨
 q = 7)) ∨ (p = 4 ∧ (q = 0 ∨ q = 3 ∨ q = 8 ∨ q = 10)) ∨ (p = 5 ∧ (q = 1 ∨ q = 3 ∨ q = 6 ∨ q = 7)) ∨
 (p = 6 ∧ (q = 1 ∨ q = 5 ∨ q = 9 ∨ q = 11)) ∨ (p = 7 ∧ (q = 3 ∨ q = 5 ∨ q = 10 ∨ q = 11)) ∨ (p = 8 ∧
 (q = 2 ∨ q = 4 ∨ q = 9 ∨ q = 10)) ∨ (p = 9 ∧ (q = 2 ∨ q = 6 ∨ q = 8 ∨ q = 11)) ∨ (p = 10 ∧ (q = 4 ∨
 q = 7 ∨ q = 8 ∨ q = 11)) ∨ (p = 11 ∧ (q = 6 ∨ q = 7 ∨ q = 9 ∨ q =
 10))) : Disjoint (q0A p) (q0A q) := by
 rcases h with⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl|rfl⟩ |
  ⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩ <;>
  exact qU nofun nofun nofun nofun
private def q0F : Bool × Bool × Bool → ℕ:=fun ⟨a, b, c⟩=>
    (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)
private def q0B : ℕ → ℕ → ℕ:=fun p q=>
    let u := min p q; let v := max p q
    if u = 0 ∧ v = 1 then 0 else if u = 0 ∧ v = 2 then 1 else if u = 0 ∧ v = 4 then 2
    else if u = 1 ∧ v = 3 then 3 else if u = 1 ∧ v = 5 then 4 else if u = 2 ∧ v = 3 then 5
    else if u = 2 ∧ v = 6 then 6 else if u = 3 ∧ v = 7 then 7 else if u = 4 ∧ v = 5 then 8
    else if u = 4 ∧ v = 6 then 9 else if u = 5 ∧ v = 7 then 10 else 11
private lemma q0G {s t : Bool × Bool × Bool} (h : zQ3.Adj s t) : ∃ a : ℕ, q0B (q0F s) (q0F t) = a ∧
 ((min (q0F s) (q0F t) = 0 ∧ max (q0F s) (q0F t) = 1 ∧ a = 0) ∨ (min (q0F s) (q0F t) = 0 ∧
 max (q0F s) (q0F t) = 2 ∧ a = 1) ∨ (min (q0F s) (q0F t) = 0 ∧ max (q0F s) (q0F t) = 4 ∧ a = 2) ∨
 (min (q0F s) (q0F t) = 1 ∧ max (q0F s) (q0F t) = 3 ∧ a = 3) ∨ (min (q0F s) (q0F t) = 1 ∧
 max (q0F s) (q0F t) = 5 ∧ a = 4) ∨ (min (q0F s) (q0F t) = 2 ∧ max (q0F s) (q0F t) = 3 ∧ a = 5) ∨
 (min (q0F s) (q0F t) = 2 ∧ max (q0F s) (q0F t) = 6 ∧ a = 6) ∨ (min (q0F s) (q0F t) = 3 ∧
 max (q0F s) (q0F t) = 7 ∧ a = 7) ∨ (min (q0F s) (q0F t) = 4 ∧ max (q0F s) (q0F t) = 5 ∧ a = 8) ∨
 (min (q0F s) (q0F t) = 4 ∧ max (q0F s) (q0F t) = 6 ∧ a = 9) ∨ (min (q0F s) (q0F t) = 5 ∧
 max (q0F s) (q0F t) = 7 ∧ a = 10) ∨ (min (q0F s) (q0F t) = 6 ∧ max (q0F s) (q0F t) = 7 ∧ a =
 11)) := by
 have d:∀{x y},zQ3.Adj x y→(min (q0F x) (q0F y)=0∧max (q0F x) (q0F y)=1)∨(min (q0F x) (q0F y)=0∧max
  (q0F x) (q0F y)=2)∨(min (q0F x) (q0F y)=0∧max (q0F x) (q0F y)=4)∨(min (q0F x) (q0F y)=1∧max (q0F
  x) (q0F y)=3)∨(min (q0F x) (q0F y)=1∧max (q0F x) (q0F y)=5)∨(min (q0F x) (q0F y)=2∧max (q0F x)
  (q0F y)=3)∨(min (q0F x) (q0F y)=2∧max (q0F x) (q0F y)=6)∨(min (q0F x) (q0F y)=3∧max (q0F x) (q0F
  y)=7)∨(min (q0F x) (q0F y)=4∧max (q0F x) (q0F y)=5)∨(min (q0F x) (q0F y)=4∧max (q0F x) (q0F y)=6)∨
  (min (q0F x) (q0F y)=5∧max (q0F x) (q0F y)=7)∨(min (q0F x) (q0F y)=6∧max (q0F x) (q0F y)=7):= by
  rintro⟨a,b,c⟩ ⟨x,y,z⟩ h;dsimp only[zQ3,hypercube3Graph,q0F] at h ⊢;obtain⟨j,rfl,rfl⟩|⟨rfl,f,
   rfl⟩|⟨rfl,rfl,g⟩:=h
  · cases a<;>cases x<;>first | exact(j rfl).elim | (cases b<;>cases c<;>simp)
  · cases b<;>cases y<;>first | exact(f rfl).elim | (cases a<;>cases c<;>simp)
  · cases c<;>cases z<;>first | exact(g rfl).elim | (cases a<;>cases b<;>simp)
 obtain⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩:=d h<;>
  (refine⟨_,rfl,?_⟩;dsimp only[q0B];rw[p,q];first
   | (simp only[zTA,↓reduceIte,true_or];done)
   | (simp only[Nat.reduceEqDiff,zTA,zFA,↓reduceIte,or_true];done)
   | simp only[Nat.reduceEqDiff,zTA,zFA,↓reduceIte,true_or,or_true])
private lemma q0BM {a b k : ℕ} (h : (a = 0 ∧ b = 1 ∧ k = 0) ∨ (a = 0 ∧ b = 2 ∧ k = 1) ∨
 (a = 0 ∧ b = 4 ∧ k = 2) ∨ (a = 1 ∧ b = 3 ∧ k = 3) ∨ (a = 1 ∧ b = 5 ∧ k = 4) ∨
 (a = 2 ∧ b = 3 ∧ k = 5) ∨ (a = 2 ∧ b = 6 ∧ k = 6) ∨ (a = 3 ∧ b = 7 ∧ k = 7) ∨
 (a = 4 ∧ b = 5 ∧ k = 8) ∨ (a = 4 ∧ b = 6 ∧ k = 9) ∨ (a = 5 ∧ b = 7 ∧ k = 10) ∨
 (a = 6 ∧ b = 7 ∧ k = 11)) :
 a = (if k ≤ 2 then 0 else if k ≤ 4 then 1 else if k ≤ 6 then 2 else if k = 7 then 3
  else if k ≤ 9 then 4 else if k = 10 then 5 else 6) ∧
 b = (if k = 0 then 1 else if k = 1 then 2 else if k = 3 ∨ k = 5 then 3 else if k = 2 then 4
  else if k = 4 ∨ k = 8 then 5 else if k = 6 ∨ k = 9 then 6 else 7) := by
 rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
  ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
  ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩<;>simp
private lemma q0Ai {a b : ℕ} (ha : a < 12) (hb : b < 12) (n : a ≠ b) : q0A a ≠ q0A b:=fun h=> by
 let r : zFS (Fin 6) → ℕ := fun s => (if (0 : Fin 6) ∈ s then 1 else 0) +
  (if (1 : Fin 6) ∈ s then 2 else 0) + (if (2 : Fin 6) ∈ s then 4 else 0) +
  (if (3 : Fin 6) ∈ s then 8 else 0) + (if (4 : Fin 6) ∈ s then 16 else 0) +
  (if (5 : Fin 6) ∈ s then 32 else 0)
 let iv : ℕ → ℕ := fun x => if x = 3 then 0 else if x = 12 then 1 else if x = 48 then 2
  else if x = 20 then 3 else if x = 40 then 4 else if x = 33 then 5 else if x = 18 then 6
  else if x = 10 then 7 else if x = 6 then 8 else if x = 9 then 9 else if x = 17 then 10 else 11
 have g6 : ∀ t < 12, iv (r (q0A t)) = t := fun t _ => by
  rcases (by omega : t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11) with
   rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rfl
 exact n ((g6 a ha).symm.trans ((zCA (fun s => iv (r s)) h).trans (g6 b hb)))
private lemma q0Av (p q b : ℕ) (hb : (min p q = 0 ∧ max p q = 1 ∧ b = 0) ∨
 (min p q = 0 ∧ max p q = 2 ∧ b = 1) ∨ (min p q = 0 ∧ max p q = 4 ∧ b = 2) ∨
 (min p q = 1 ∧ max p q = 3 ∧ b = 3) ∨ (min p q = 1 ∧ max p q = 5 ∧ b = 4) ∨
 (min p q = 2 ∧ max p q = 3 ∧ b = 5) ∨ (min p q = 2 ∧ max p q = 6 ∧ b = 6) ∨
 (min p q = 3 ∧ max p q = 7 ∧ b = 7) ∨ (min p q = 4 ∧ max p q = 5 ∧ b = 8) ∨
 (min p q = 4 ∧ max p q = 6 ∧ b = 9) ∨ (min p q = 5 ∧ max p q = 7 ∧ b = 10) ∨
 (min p q = 6 ∧ max p q = 7 ∧ b = 11)) :
 (p = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 2)) ∨ (p = 1 ∧ (b = 0 ∨ b = 3 ∨ b = 4)) ∨
 (p = 2 ∧ (b = 1 ∨ b = 5 ∨ b = 6)) ∨ (p = 3 ∧ (b = 3 ∨ b = 5 ∨ b = 7)) ∨
 (p = 4 ∧ (b = 2 ∨ b = 8 ∨ b = 9)) ∨ (p = 5 ∧ (b = 4 ∨ b = 8 ∨ b = 10)) ∨
 (p = 6 ∧ (b = 6 ∨ b = 9 ∨ b = 11)) ∨ (p = 7 ∧ (b = 7 ∨ b = 10 ∨ b = 11)) := by
 rcases hb with ⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|
  ⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩|⟨r,s,rfl⟩<;>
  (rcases le_total p q with h|h<;>[rw[(min_eq_left h).symm.trans r];
   rw[(max_eq_left h).symm.trans s]]<;>simp only[Nat.reduceEqDiff,zTA,zFA,true_or,or_true])
private lemma q0Ad {p a c : ℕ} (ne : a ≠ c)
 (v1 : (p = 0 ∧ (a = 0 ∨ a = 1 ∨ a = 2)) ∨ (p = 1 ∧ (a = 0 ∨ a = 3 ∨ a = 4)) ∨
  (p = 2 ∧ (a = 1 ∨ a = 5 ∨ a = 6)) ∨ (p = 3 ∧ (a = 3 ∨ a = 5 ∨ a = 7)) ∨
  (p = 4 ∧ (a = 2 ∨ a = 8 ∨ a = 9)) ∨ (p = 5 ∧ (a = 4 ∨ a = 8 ∨ a = 10)) ∨
  (p = 6 ∧ (a = 6 ∨ a = 9 ∨ a = 11)) ∨ (p = 7 ∧ (a = 7 ∨ a = 10 ∨ a = 11)))
 (v2 : (p = 0 ∧ (c = 0 ∨ c = 1 ∨ c = 2)) ∨ (p = 1 ∧ (c = 0 ∨ c = 3 ∨ c = 4)) ∨
  (p = 2 ∧ (c = 1 ∨ c = 5 ∨ c = 6)) ∨ (p = 3 ∧ (c = 3 ∨ c = 5 ∨ c = 7)) ∨
  (p = 4 ∧ (c = 2 ∨ c = 8 ∨ c = 9)) ∨ (p = 5 ∧ (c = 4 ∨ c = 8 ∨ c = 10)) ∨
  (p = 6 ∧ (c = 6 ∨ c = 9 ∨ c = 11)) ∨ (p = 7 ∧ (c = 7 ∨ c = 10 ∨ c = 11))) :
 Disjoint (q0A a) (q0A c) := q0q a c (by
 rcases v1 with⟨e,ha⟩|⟨e,ha⟩|⟨e,ha⟩|⟨e,ha⟩|⟨e,ha⟩|⟨e,ha⟩|⟨e,ha⟩|⟨e,ha⟩<;>
  (rw[e] at v2;simp only[Nat.reduceEqDiff,zFA,zFO,zOF,zTA] at v2
   rcases ha with rfl|rfl|rfl<;>rcases v2 with rfl|rfl|rfl<;>(first
    | exact(ne rfl).elim | simp only[Nat.reduceEqDiff,zTA,zFA,true_or,or_true])))
private lemma q0Fi : zIN q0F := by
 rintro⟨a,b,c⟩ ⟨x,y,z⟩ h;cases a<;>cases x<;>cases b<;>cases y<;>cases c<;>cases z<;>
  first | rfl | cases h
private lemma q0Ac {t : ℕ} (h : t < 12) : (q0A t).card = 2 := by
 rcases(by omega:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11) with
  rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>exact zCR nofun
private lemma qN : zTI zQ3 = 6 := by
 refine zLA ?_ ((conjecture_2_1_cubic_twoToneChromaticIndex_le_nine _ q0u).2 ⟨(false,false,false)⟩)
 have m:∀{P}[Decidable P]{a b},a<12→b<12→ite P a b<12:=fun r s=>by split_ifs<;>[exact r;exact s]
 have l:∀ p q,q0B p q<12:=fun _ _=>m (by simp) (m (by simp) (m (by simp) (m (by simp) (m (by simp)
  (m (by simp) (m (by simp) (m (by simp) (m (by simp) (m (by simp) (m (by simp) (by simp)))))))))))
 have j:∀{x y u v},zQ3.Adj x y→zQ3.Adj u v→
  q0B (q0F x) (q0F y)=q0B (q0F u) (q0F v)→s(x,y)=s(u,v):=fun h1 h2 he=> by
  rcases q0G h1 with⟨a1,e1,g⟩;rcases q0G h2 with⟨_,e2,g2⟩;rw[e1,e2] at he;subst he
  have mm:∀{a b c d:ℕ},min a b=min c d→max a b=max c d→(a=c∧b=d)∨(a=d∧b=c):=by intros;omega
  have:=mm ((q0BM g).1.trans (q0BM g2).1.symm) ((q0BM g).2.trans (q0BM g2).2.symm)
  exact zSE.2 (this.imp (fun ⟨p,q⟩=>⟨q0Fi p,q0Fi q⟩) (fun ⟨p,q⟩=>⟨q0Fi p,q0Fi q⟩))
 rcases qM (G:=zQ3) (fun x y=>q0A (q0B (q0F x) (q0F y)))
  (fun _ _ _=> by simp only[q0B,Nat.min_comm,Nat.max_comm])
  (fun x y _=>q0Ac (l (q0F x) (q0F y)))
  (fun u v w h1 h2 n=> by
    rcases q0G h1 with⟨a,ea,k⟩;rcases q0G h2 with⟨c,ec,gc⟩
    have ne:a≠c:=fun e=>n ((zSE.1 (j h1 h2 (ea.trans (e.trans ec.symm)))).elim And.right
     fun p=>(zNA h1 p.2.symm).elim)
    rw[ea,ec];exact q0Ad ne (q0Av _ _ a k) (q0Av _ _ c gc))
  (fun u v x y h1 _ h2 _ _ n=>q0Ai (l _ _) (l _ _) (fun h=>n (j h1 h2 h)))
  with⟨f,hf⟩;exact qn hf
private lemma q04 : zCU3 zPG:=fun ⟨b, i⟩=> by
 have g:=i.2;cases b
 · let a:Bool × Fin 5:=(false,⟨(i.1+1)%5,by omega⟩)
   let c:Bool × Fin 5:=(false,⟨(i.1+4)%5,by omega⟩)
   let d:Bool × Fin 5:=(true,i);have f:zPG.neighborSet (false,i)={a,c,d}:= by
    ext ⟨b',j⟩;have:=j.2
    cases b'<;>simp only[SimpleGraph.mem_neighborSet,zPG,petersenGraph,a,c,d,zMI2,zMS2,zPX,zFX,
     reduceCtorEq,ne_eq,zNT,zNU,zTA,zFA,zFO,zOF]<;>omega
   rw[f,show ({a,c,d}:Set (Bool × Fin 5)) =
    (({a,c,d}:zFS (Bool × Fin 5)):Set (Bool × Fin 5)) by
     simp only[zCI2,zCS2],zSC,
    zCI (by simp only[zMI,zMS,a,c,d,zPX,zFX,reduceCtorEq,zFA,zOF,zTA];omega),
    zCR (by simp[c,d])]
 next=>
  let a:Bool × Fin 5:=(true,⟨(i.1+2)%5,by omega⟩);let c:Bool × Fin 5:=(true,⟨(i.1+3)%5,by omega⟩)
  let d:Bool × Fin 5:=(false,i);have f:zPG.neighborSet (true,i)={a,c,d}:=(by
   ext ⟨b',j⟩;have:=j.2;cases b'<;>simp only[SimpleGraph.mem_neighborSet,zPG,petersenGraph,a,c,d,
    zMI2,zMS2,zPX,zFX, reduceCtorEq,ne_eq,zNT,zNU,zTA,zFA,zFO,zOF]<;>omega)
  rw[f,show ({a,c,d}:Set (Bool × Fin 5)) =
   (({a,c,d}:zFS (Bool × Fin 5)):Set (Bool × Fin 5)) by
    simp only[zCI2,zCS2],zSC,
   zCI (by
    simp only[zMI,zMS,a,c,d,zPX,
    zFX,reduceCtorEq,zFA,zOF,zTA];omega),
   zCR (by simp[c,d])]
private lemma ql : zCU3 zPG ∧ zTI zPG = 6 := by
 have g0:=q04;refine⟨g0,zLA ?_ ((conjecture_2_1_cubic_twoToneChromaticIndex_le_nine zPG g0).2
  ⟨(false,0)⟩)⟩;let j:Bool × Fin 5→Bool × Fin 5→zFS (Fin 6):=fun x y=>if x.1≠y.1 then
  {⟨x.2.1,by omega⟩,5} else if x.1=false then let k:=if (x.2.1+1)%5=y.2.1 then x.2.1 else y.2.1
  {⟨(k+2)%5,by omega⟩,⟨(k+4)%5,by omega⟩} else let k:=if (x.2.1+2)%5=y.2.1 then x.2.1 else y.2.1
  {⟨(k+3)%5,by omega⟩,⟨(k+4)%5,by omega⟩};have r:∀{p q:Fin 6},p.1≠q.1→p≠q:=fun h e=>h (zCA
  Fin.val e)
 have l:∀ x y:Bool × Fin 5,zPG.Adj x y→(x.1≠y.1∧y.2.1=x.2.1∧j x y={⟨x.2.1,by omega⟩,5})∨
  (∃ k<5,x.1=false∧y.1=false∧((x.2.1=k∧y.2.1=(k+1)%5)∨(y.2.1=k∧x.2.1=(k+1)%5))∧j x y={⟨(k+2)%5,by
   omega⟩,⟨(k+4)%5,by omega⟩})∨
  (∃ k<5,x.1=true∧y.1=true∧((x.2.1=k∧y.2.1=(k+2)%5)∨(y.2.1=k∧x.2.1=(k+2)%5))∧
   j x y={⟨(k+3)%5,by omega⟩,⟨(k+4)%5,by omega⟩}):= by
  rintro⟨b,i⟩ ⟨bx,jx⟩ hx;have:=i.2;have:=jx.2;obtain⟨rfl,rfl,_,h|h⟩|⟨rfl,rfl,_,h|h⟩|⟨hb,hj⟩:=hx
  · exact zIR (zIL ⟨i.1,i.2,rfl,rfl,zIL ⟨rfl,h.symm⟩,by simp[j,h]⟩)
  · have h':¬(i.1+1)%5=jx.1:=(by dsimp at h;omega);exact zIR (zIL ⟨jx.1,jx.2,rfl,rfl,zIR ⟨rfl,
     h.symm⟩,by simp[j,h']⟩)
  · exact zIR (zIR ⟨i.1,i.2,rfl,rfl,zIL ⟨rfl,h.symm⟩,by simp[j,h]⟩)
  · have h':¬(i.1+2)%5=jx.1:=(by dsimp at h;omega);exact zIR (zIR ⟨jx.1,jx.2,rfl,rfl,zIR ⟨rfl,
     h.symm⟩,by simp[j,h']⟩)
  · dsimp at hb hj;subst hj;exact zIL ⟨hb,rfl,by simp[j,hb]⟩
 have gg:∀{a b c d:Fin 6},({a,b}:zFS (Fin 6))={c,d}→
  (a.1=c.1∨a.1=d.1)∧(b.1=c.1∨b.1=d.1):=fun {a b c d} h=> by
  have m1:a∈({c,d}:zFS (Fin 6)):=h▸zI0 a {b};have m2:b∈({c,d}:zFS (Fin 6)):=h▸zI1 (zS0 b);simp
   only[zMI,zMS,zFX] at m1 m2;exact⟨m1,m2⟩
 rcases qM (G:=zPG) j (fun x y h=> by
  have:=x.2.2;have:=y.2.2;obtain⟨hb,hj,e⟩|⟨k,hk,p,q,g,e⟩|⟨k,hk,p,q,g,e⟩:=l x y h
  · rw[e];simp[j,hb.symm,hj]
  · rw[e];rcases x with⟨_,ix⟩;rcases y with⟨_,iy⟩;dsimp at p q g;subst p;subst q;obtain⟨rfl,w⟩|⟨rfl,
     w⟩:=g
    · have h':¬(iy.1+1)%5=ix.1:=(by omega);simp[j,h']
    · simp[j,w.symm]
  · rw[e];rcases x with⟨_,ix⟩;rcases y with⟨_,iy⟩;dsimp at p q g;subst p;subst q;obtain⟨rfl,w⟩|⟨rfl,
     w⟩:=g
    · have h':¬(iy.1+2)%5=ix.1:=(by omega);simp[j,h']
    · simp[j,w.symm])
  (fun x y h=> by
   have:=x.2.2
   rcases l x y h with⟨_,_,e⟩|⟨k,hk,_,_,_,e⟩|⟨k,hk,_,_,_,e⟩ <;>
    (rw[e];exact zCR (r (by dsimp;omega))))
  (fun v x y w h2 t=> by
   have:=v.2.2;have:=x.2.2;have:=y.2.2;have z:¬(x.1=y.1∧x.2.1=y.2.1):=fun ⟨a,c⟩=>t (zPE a (zFE c))
   rcases l v x w with⟨m,q1,e1⟩|⟨k1,g5,m,q1,g1,e1⟩|⟨k1,g5,m,q1,g1,e1⟩ <;>
    rcases l v y h2 with⟨n,q2,e2⟩|⟨k2,g4,n,q2,g2,e2⟩|⟨k2,g4,n,q2,g2,e2⟩ <;>
     (first
      | (cases m.symm.trans n;done)
      | (exfalso;have hxy:x.2.1=y.2.1:=by omega
         exact z ⟨by cases pv:v.1<;>cases px:x.1<;>cases py:y.1<;>
          first | rfl | exact(m (pv.trans px.symm)).elim | exact(n (pv.trans py.symm)).elim,hxy⟩)
      | (rw[e1,e2];refine qU (r ?_) (r ?_) (r ?_) (r ?_)<;>
         (dsimp;first | omega | (have:x.2.1≠y.2.1:=fun h=>z ⟨q1.trans q2.symm,h⟩;omega)))))
  (fun u v x y w _ h3 _ _ t ga=> by
   have:=u.2.2;have:=v.2.2;have:=x.2.2;have:=y.2.2
   have gb:¬((u.1=v.1∧u.2.1=v.2.1∧x.1=y.1∧x.2.1=y.2.1)∨
    (u.1=y.1∧u.2.1=y.2.1∧x.1=v.1∧x.2.1=v.2.1)):= by
    rintro(⟨a,b,c,d⟩|⟨a,b,c,d⟩)
    · exact t (by rw[zPE a (zFE b),zPE c (zFE d)])
    · exact t (by rw[zPE a (zFE b),zPE c (zFE d),zSW])
   rcases l u x w with⟨m,q1,e1⟩|⟨k1,g5,m,q1,g1,e1⟩|⟨k1,g5,m,q1,g1,e1⟩ <;>
    rcases l v y h3 with⟨n,q2,e2⟩|⟨k2,g4,n,q2,g2,e2⟩|⟨k2,g4,n,q2,g2,e2⟩ <;>
     (rw[e1,e2] at ga;have ⟨m1,m2⟩:=gg ga;dsimp at m1 m2
      first
       | omega
       | (have he:u.1=v.1∧x.1=y.1:=⟨m.trans n.symm,q1.trans q2.symm⟩
          have:¬((u.2.1=v.2.1∧x.2.1=y.2.1)∨(u.2.1=y.2.1∧x.2.1=v.2.1)):=fun c=>gb (c.imp
           (fun ⟨a,b⟩=>⟨he.1,a,he.2,b⟩) (fun ⟨a,b⟩=>⟨m.trans q2.symm,a,q1.trans n.symm,b⟩))
          omega)
       | (have hb:(u.1=v.1∧x.1=y.1)∨(u.1=y.1∧x.1=v.1):= by
           clear * - m n;rcases u with⟨bu,_⟩;rcases v with⟨bv,_⟩;rcases x with⟨bx,_⟩
           rcases y with⟨gq,_⟩;dsimp at m n ⊢
           cases bu<;>cases bv<;>cases bx<;>cases gq<;>(first
            | exact(m rfl).elim | exact(n rfl).elim | exact zIL ⟨rfl,rfl⟩ | exact zIR ⟨rfl,rfl⟩)
          have hi:u.2.1=v.2.1:=by omega
          exact gb (hb.imp (fun ⟨a,b⟩=>⟨a,hi,b,by omega⟩) (fun ⟨a,b⟩=>⟨a,by omega,b,by omega⟩)))))
  with⟨f,hf⟩
 exact qn hf

/-- Benchmarks `K_{3, 3}`, `Q_3`, and Petersen (`6`), and exact connected cubic spectrum `{6, 7, 8,
9}`. -/
theorem cubic_benchmarks_and_spectrum :
    twoToneChromaticIndex completeBipartite33 = 6 ∧
    twoToneChromaticIndex hypercube3Graph = 6 ∧
    (IsCubic petersenGraph ∧ twoToneChromaticIndex petersenGraph = 6) ∧
    (∀ k : ℕ,
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        0 < n ∧ G.Connected ∧ IsCubic G ∧ twoToneChromaticIndex G = k) ↔
      k ∈ ({6, 7, 8, 9} : Set ℕ)) := by
 have t:=qG;have g7:=qN;have g1:=ql
 have f:∀{W:Type} [zFT W] (H:zSG W) (e:W ≃ Fin (Fintype.card W)),zCN2 H→zCU3 H→
  ∃(n:ℕ) (G:zSG (Fin n)),0<n∧zCN2 G∧zCU3 G∧zTI G=zTI H:= by
  intro W _ H e d l;let G:zSG (Fin (Fintype.card W)):=SimpleGraph.comap e.symm H;have y:H ≃g G:=
   {toEquiv:=e,map_rel_iff':= by intro a b;simp[G]};have g2:0<Fintype.card W:=
   Fintype.card_pos_iff.2 d.nonempty
  have p:zCN2 G:=
   {preconnected:=fun u v=> by
     have r:=(d.preconnected (e.symm u) (e.symm v)).map
      ({toFun:=e,map_rel':=fun h=> by simpa [G] using h}:H →g G)
     simpa using r
    nonempty:=⟨e d.nonempty.some⟩}
  have z:zCU3 G:=fun u=> by
   have m:G.neighborSet u=e ''H.neighborSet (e.symm u):= by
    ext v;constructor
    · intro hv;exact⟨e.symm v,hv,e.apply_symm_apply v⟩
    · rintro⟨w,hw,rfl⟩;simpa [G] using hw
   rw[m,zSG2 _ e.injective,l (e.symm u)]
  have g9:zTI G=zTI H:=zLA (twoToneChromaticIndex_mono ⟨y.symm.toCopy⟩ (qa H).2)
   (twoToneChromaticIndex_mono ⟨y.toCopy⟩ (qa G).2);exact⟨Fintype.card W,G,g2,p,z,g9⟩
 have g0:∀ k:ℕ,(∃(n:ℕ) (G:zSG (Fin n)),0<n∧zCN2 G∧zCU3 G∧zTI G=k)↔k∈({6,7,8,9}:Set ℕ):=fun k=> by
  refine⟨?_,?_⟩
  · rintro⟨n,G,hn,_,l,rfl⟩;have hb:=conjecture_2_1_cubic_twoToneChromaticIndex_le_nine G l;have h6:=
     hb.2 ⟨⟨0,hn⟩⟩;simp only[zMI2,zMS2];dsimp only[zTI];omega
  next=>
   simp only[zMI2,zMS2]
   rintro(rfl|rfl|rfl|rfl)
   next=>
    have gc:Bool × Fin 3 ≃ Fin (Fintype.card (Bool × Fin 3)):=Fintype.equivFin _
    have g8:zCN2 zK3:=
     {nonempty:=⟨(false,0)⟩
      preconnected:=fun ⟨b1,i⟩ ⟨b2,j⟩=> by
       have ha:∀ x:Fin 3,zRC2 zK3 (false,0) (true,x):=
        fun _=>zAR2 (by simp[zK3,completeBipartite33])
       have hb:∀ x:Fin 3,zRC2 zK3 (false,0) (false,x):=
        fun _=>(ha 0).trans (zAR2 (by simp[zK3,completeBipartite33]))
       exact(show zRC2 zK3 _ _ by cases b1<;>[exact(hb i).symm;exact(ha i).symm]).trans
        (by cases b2<;>[exact hb j;exact ha j])}
    have g3:zCU3 zK3:=fun ⟨b,i⟩=> by
     have m:zK3.neighborSet (b,i)={(!b,0),(!b,1),(!b,2)}:=(by
      ext ⟨b',j⟩;have:=j.2;simp only[SimpleGraph.mem_neighborSet,zK3,completeBipartite33,zMI2,
       zMS2,zPX,zFX];cases b<;>cases b'<;>simp<;>omega)
     rw[m,show ({(!b,(0:Fin 3)),(!b,1),(!b,2)}:Set (Bool × Fin 3)) =
      (({(!b,0),(!b,1),(!b,2)}:zFS (Bool × Fin 3)):Set (Bool × Fin 3)) by
       simp only[zCI2,zCS2],zSC,
      zCI (by simp),zCR (by simp)]
    simpa only [t] using f zK3 gc g8 g3
   next=>
    have gf:Bool × Fin 3 ≃ Fin (Fintype.card (Bool × Fin 3)):=Fintype.equivFin _
    have gd:(zPR 3).Connected:=
     {nonempty:=⟨(false,0)⟩
      preconnected:=fun u v=> by
       have hr:∀ x:Bool × Fin 3,(zPR 3).Reachable (false,0) x:=fun ⟨b,i⟩=> by
        have hf:(zPR 3).Reachable (false,0) (false,i):= by
         have:=i.2;rcases(show i=0∨i=1∨i=2 by simp only[zFX];omega) with
          rfl|rfl|rfl<;>[exact zRR _;exact zAR2 (zIL ⟨rfl,by simp,zIL rfl⟩);
          exact zAR2 (zIL ⟨rfl,by simp,zIR rfl⟩)]
        cases b
        · exact hf
        · exact hf.trans (zAR2 (zIR ⟨by simp,rfl⟩))
       exact(hr u).symm.trans (hr v)}
    simpa only [prismGraph_three_twoToneChromaticIndex.2] using f (zPR 3) gf gd
     prismGraph_three_twoToneChromaticIndex.1
   next=>
    have q:=alBazzalFig2Graph_twoToneChromaticIndex;refine⟨10,zF2,
     by omega,{nonempty:=⟨0⟩,preconnected:=fun u v=>?_},q.1,q.2.2.2⟩
    have hr:∀ x:Fin 10,zRC2 zF2 0 x:=fun x=> by
     have c:∀ a b:Fin 10,zF2.Adj a b→zRC2 zF2 a b:=fun _ _ h=>h.reachable;have r1:zRC2 zF2 0 1:=c 0
      1 (q0w _ _ (by simp));have r2:zRC2 zF2 0 2:=c 0 2 (q0w _ _ (by simp));have r3:zRC2 zF2 0 3:=c
      0 3 (q0w _ _ (by simp));have r4:zRC2 zF2 0 4:=r1.trans (c 1 4 (q0w _ _ (by simp)));have
      r5:zRC2 zF2 0 5:=r2.trans (c 2 5 (q0w _ _ (by simp)));have r6:zRC2 zF2 0 6:=r3.trans (c 3 6
      (q0w _ _ (by simp)));have r7:zRC2 zF2 0 7:=r3.trans (c 3 7 (q0w _ _ (by simp)));have r8:zRC2
      zF2 0 8:=r4.trans (c 4 8 (q0w _ _ (by simp)));have r9:zRC2 zF2 0 9:=r5.trans (c 5 9 (q0w _ _
      (by simp)));have:=x.2
     rcases(show x=0∨x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9 by simp only[zFX];omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[zRR 0,r1,r2,r3,r4,r5,r6,r7,r8,r9]
    exact(hr u).symm.trans (hr v)
   · have g5:=completeGraph_four_twoToneChromaticIndex;refine⟨4,
      ⊤,by omega,{nonempty:=⟨0⟩,preconnected:=fun u v=>?_},g5.1,g5.2⟩
     by_cases h:u=v<;>[exact h▸zRR u;exact zAR2 h]
 exact⟨t,g7,g1,g0⟩

end Arxiv260524571

end
