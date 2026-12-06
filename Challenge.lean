module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Arxiv260524571

def IsTToneVertexColoring {V : Type*} (G : SimpleGraph V) (t k : ℕ)
    (f : V → Finset (Fin k)) : Prop :=
  (∀ v : V, (f v).card = t) ∧
  ∀ ⦃u v : V⦄, ∀ d : ℕ, 1 ≤ d → d ≤ t → G.edist u v = (d : ℕ∞) → (f u ∩ f v).card < d

noncomputable def tToneChromaticNumber {V : Type*} (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : V → Finset (Fin k), IsTToneVertexColoring G t k f}

def IsTToneEdgeColoring {V : Type*} (G : SimpleGraph V) (t k : ℕ)
    (f : Sym2 V → Finset (Fin k)) : Prop :=
  (∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → (f e).card = t) ∧
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, ∀ d : ℕ, 1 ≤ d → d ≤ t →
    G.lineGraph.edist e₁ e₂ = (d : ℕ∞) → (f e₁.1 ∩ f e₂.1).card < d

noncomputable def tToneChromaticIndex {V : Type*} (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → Finset (Fin k), IsTToneEdgeColoring G t k f}

def IsTwoToneEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : Sym2 V → Finset (Fin k)) : Prop :=
  (∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → (f e).card = 2) ∧
  (∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → Disjoint (f e₁) (f e₂)) ∧
  (∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ e : Sym2 V, e ∈ G.edgeSet ∧ (∃ u : V, u ∈ e₁ ∧ u ∈ e) ∧ (∃ w : V, w ∈ e ∧ w ∈ e₂)) →
    f e₁ ≠ f e₂)

noncomputable def twoToneChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → Finset (Fin k), IsTwoToneEdgeColoring G k f}

def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (p : ℕ) (c : Sym2 V → Fin p) : Prop :=
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

def IsStrongEdgeColoring {V : Type*} (G : SimpleGraph V) (q : ℕ) (c : Sym2 V → Fin q) : Prop :=
  (∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂) ∧
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    (∃ e : Sym2 V, e ∈ G.edgeSet ∧ (∃ u : V, u ∈ e₁ ∧ u ∈ e) ∧ (∃ w : V, w ∈ e ∧ w ∈ e₂)) →
    c e₁ ≠ c e₂

def IsSubcubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ 3

def IsCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard = 3

def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v u₁ u₂ u₃ : V), u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
    G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v u₃ ∧
    ¬ G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃

def IsK4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v₀ v₁ v₂ v₃ : V), G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧
    G.Adj v₁ v₂ ∧ G.Adj v₁ v₃ ∧ G.Adj v₂ v₃

def IsDiamondFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v₀ v₁ v₂ v₃ : V), v₂ ≠ v₃ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₁ v₂ ∧ G.Adj v₀ v₃ ∧ G.Adj v₁ v₃

structure LooplessMultigraph (V E : Type*) where
  /-- Unordered pair of endpoints of an edge. -/
  inc : E → Sym2 V
  /-- Every edge joins two distinct vertices. -/
  loopless : ∀ e : E, ¬ (inc e).IsDiag

def multigraphDegree {V E : Type*} [Fintype E] [DecidableEq V]
    (M : LooplessMultigraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E => v ∈ M.inc e).card

def IsMultigraphTwoToneColoring {V E : Type*} (M : LooplessMultigraph V E) (k : ℕ)
    (f : E → Finset (Fin k)) : Prop :=
  (∀ e : E, (f e).card = 2) ∧
  (∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → (∃ v : V, v ∈ M.inc e₁ ∧ v ∈ M.inc e₂) → Disjoint (f e₁) (f e₂)) ∧
  (∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
    (∃ e : E, (∃ u : V, u ∈ M.inc e₁ ∧ u ∈ M.inc e) ∧ (∃ w : V, w ∈ M.inc e ∧ w ∈ M.inc e₂)) →
    f e₁ ≠ f e₂)

noncomputable def multigraphTwoToneIndex {V E : Type*} (M : LooplessMultigraph V E) : ℕ :=
  sInf {k : ℕ | ∃ f : E → Finset (Fin k), IsMultigraphTwoToneColoring M k f}

def toLooplessMultigraph {V : Type*} (G : SimpleGraph V) : LooplessMultigraph V G.edgeSet where
  inc e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet e.2

def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u.1 = 2 ∧ v.1 = 3) ∧ ¬ (u.1 = 3 ∧ v.1 = 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨a, b⟩ => h.2.2 ⟨b, a⟩, fun ⟨a, b⟩ => h.2.1 ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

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

def prismGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ ((x.2.1 + 1) % m = y.2.1 ∨ (y.2.1 + 1) % m = x.2.1)) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2)
  symm := ⟨fun _ _ h => h.elim
    (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => h1.2.1 rfl) (fun h2 => h2.1 rfl)⟩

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

def completeBipartite33 : SimpleGraph (Bool × Fin 3) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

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

theorem tToneChromaticIndex_eq_lineGraph {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    tToneChromaticIndex G t = tToneChromaticNumber G.lineGraph t := by sorry

theorem isTwoToneEdgeColoring_iff_lineGraph {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : Sym2 V → Finset (Fin k)) :
    IsTwoToneEdgeColoring G k f ↔ IsTToneEdgeColoring G 2 k f := by sorry

theorem twoToneChromaticIndex_eq_lineGraph {V : Type*} (G : SimpleGraph V) :
    twoToneChromaticIndex G = tToneChromaticIndex G 2 ∧
    twoToneChromaticIndex G = tToneChromaticNumber G.lineGraph 2 := by sorry

theorem twoToneChromaticIndex_mono {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} (h : SimpleGraph.IsContained H G)
    (hG : ∃ (k : ℕ) (f : Sym2 W → Finset (Fin k)), IsTwoToneEdgeColoring G k f) :
    twoToneChromaticIndex H ≤ twoToneChromaticIndex G := by sorry

theorem twoToneChromaticIndex_disjointUnion {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ∃ (k : ℕ) (f : Sym2 V → Finset (Fin k)), IsTwoToneEdgeColoring G k f)
    (hH : ∃ (k : ℕ) (f : Sym2 W → Finset (Fin k)), IsTwoToneEdgeColoring H k f) :
    twoToneChromaticIndex (SimpleGraph.fromRel fun x y : V ⊕ W =>
      match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr u, Sum.inr v => H.Adj u v
      | _, _ => False) = max (twoToneChromaticIndex G) (twoToneChromaticIndex H) := by sorry

theorem two_mul_maxDegree_le_twoToneChromaticIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.maxDegree ≤ twoToneChromaticIndex G := by sorry

theorem matching_multiplicity_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k μ : ℕ}
    {f : Sym2 V → Finset (Fin k)} (hf : IsTwoToneEdgeColoring G k f)
    (hmatch : ∀ M : Finset (Sym2 V), (M : Set (Sym2 V)) ⊆ G.edgeSet →
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) → M.card ≤ μ) :
    2 * G.edgeFinset.card ≤ k * μ ∧ 2 * G.edgeFinset.card ≤ k * (Fintype.card V / 2) := by sorry

theorem twoToneChromaticIndex_le_add_of_proper_strong {V : Type*} (G : SimpleGraph V)
    {p q : ℕ} {c₁ : Sym2 V → Fin p} {c₂ : Sym2 V → Fin q}
    (h₁ : IsProperEdgeColoring G p c₁) (h₂ : IsStrongEdgeColoring G q c₂) :
    twoToneChromaticIndex G ≤ p + q := by sorry

theorem multigraph_subcubic_twoToneIndex_le_nine {V E : Type*}
    [DecidableEq V] [Fintype E]
    (M : LooplessMultigraph V E) (hdeg : ∀ v : V, multigraphDegree M v ≤ 3) :
    multigraphTwoToneIndex M ≤ 9 := by sorry

theorem subcubic_twoToneChromaticIndex_le_nine {V : Type*} (G : SimpleGraph V)
    (hsub : IsSubcubic G) :
    twoToneChromaticIndex G ≤ 9 := by sorry

theorem conjecture_2_1_cubic_twoToneChromaticIndex_le_nine {V : Type*}
    (G : SimpleGraph V) (hcub : IsCubic G) :
    twoToneChromaticIndex G ≤ 9 ∧ (Nonempty V → 6 ≤ twoToneChromaticIndex G) := by sorry

theorem conjecture_2_2_clawFree_k4Free_subcubic_le_eight {V : Type*}
    (G : SimpleGraph V) (hsub : IsSubcubic G) (hclaw : IsClawFree G) (hk4 : IsK4Free G) :
    twoToneChromaticIndex G ≤ 8 := by sorry

theorem completeGraph_four_twoToneChromaticIndex :
    IsCubic (⊤ : SimpleGraph (Fin 4)) ∧
    twoToneChromaticIndex (⊤ : SimpleGraph (Fin 4)) = 9 := by sorry

theorem diamondGraph_twoToneChromaticIndex :
    IsSubcubic diamondGraph ∧ IsClawFree diamondGraph ∧ IsK4Free diamondGraph ∧
    twoToneChromaticIndex diamondGraph = 8 := by sorry

theorem alBazzalFig2Graph_twoToneChromaticIndex :
    IsCubic alBazzalFig2Graph ∧ IsDiamondFree alBazzalFig2Graph ∧ IsK4Free alBazzalFig2Graph ∧
    twoToneChromaticIndex alBazzalFig2Graph = 8 := by sorry

theorem clawFree_subcubic_eq_nine_iff_not_isK4Free {V : Type*}
    (G : SimpleGraph V) (hsub : IsSubcubic G) (hclaw : IsClawFree G) :
    twoToneChromaticIndex G = 9 ↔ ¬ IsK4Free G := by sorry

theorem diamondNecklace_twoToneChromaticIndex (m : ℕ) (hm : 2 ≤ m) :
    twoToneChromaticIndex (diamondNecklace m) = 8 := by sorry

theorem prismGraph_three_twoToneChromaticIndex :
    IsCubic (prismGraph 3) ∧ twoToneChromaticIndex (prismGraph 3) = 7 := by sorry

theorem cubic_benchmarks_and_spectrum :
    twoToneChromaticIndex completeBipartite33 = 6 ∧
    twoToneChromaticIndex hypercube3Graph = 6 ∧
    (IsCubic petersenGraph ∧ twoToneChromaticIndex petersenGraph = 6) ∧
    (∀ k : ℕ,
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        0 < n ∧ G.Connected ∧ IsCubic G ∧ twoToneChromaticIndex G = k) ↔
      k ∈ ({6, 7, 8, 9} : Set ℕ)) := by sorry

end Arxiv260524571

end
