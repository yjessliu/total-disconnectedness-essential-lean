# Total disconnectedness is essential in the Meyerovitch–Salo theorem (Lean 4 + Mathlib)

Author: Jessica Liu, CUNY Graduate Center. License: Apache 2.0.

This repository is a Lean 4 formalisation of the main result of the AI-generated note "Total disconnectedness is
essential in the Meyerovitch–Salo theorem on pointwise periodic automorphism groups". The note answers a question
of T. Meyerovitch and V. Salo, *On pointwise periodicity in tilings, cellular automata and subshifts*, Groups
Geom. Dyn. 13 (2019), arXiv:1703.10013, Section 5. They ask whether the assumption of total disconnectedness is
essential in the following theorem of theirs, or an artifact of their proof:

> Let G ↷ X ↶ M be commuting actions on a totally disconnected compact metric space, where M is a semigroup and
> G is a finitely generated group. If X ↶ M is expansive, and G ↷ X is pointwise periodic and faithful, then G is
> finite.

A version of the question is also on V. Salo's list of open problems (Q84253285).

## The theorem in plain words

**Main theorem.** There are
- a compact metric space X that is not totally disconnected,
- an action of the infinite cyclic group ℤ on X, and
- a continuous map q : X → X,

with these properties:
- ℤ acts by continuous maps, faithfully, and every orbit is finite.
- q commutes with the ℤ-action.
- The monoid {qⁿ : n ≥ 0} acts expansively.

So all the hypotheses of the theorem hold except total disconnectedness, but the group is infinite. Total
disconnectedness therefore cannot be removed.

**Corollary.** The theorem above, with "totally disconnected" deleted, is false.

**The example.** X is the unit circle in ℂ together with rings of 1, 2, 4, 8, … points. Ring k consists of the
2^k-th roots of unity scaled to radius r_k. Here r_0 = 0, so ring 0 is the single point 0, and r_k = 1 − 2^{−(k+1)}
for k ≥ 1. The rings accumulate on the circle. The generator T of ℤ rotates ring k by one step (multiplication by
exp(2πi/2^k)) and fixes the circle. The map q squares: it sends ring k+1 to ring k, sends 0 to 0, and maps z to z²
on the circle. This is the example of the source note.

## Definitions

These follow Meyerovitch–Salo as restated and quoted in Sections 1 and 2 of the source note. In this
formalisation they were not compared against the paper itself.

- **Group action.** G acts on the left (Mathlib's `MulAction`), and each element acts continuously. Since g⁻¹
  also acts continuously, G acts by homeomorphisms.
- **Semigroup action.** M acts on the right by continuous maps. It is given as a function `act : M → X → X`
  with x(mm') = (xm)m', that is `act (m * m') x = act m' (act m x)`. In the example M = ℕ (written
  `Multiplicative ℕ`) and n acts by the n-th iterate of q. The identity n = 0 acts as the identity map. The
  source notes that monoids are allowed: "the monoid ℤ₊ = {0, 1, 2, …} acts expansively on every one-sided
  subshift".
- **Pointwise periodic.** Every G-orbit is finite.
- **Faithful.** Mathlib's `FaithfulSMul G X`: if g₁ and g₂ act in the same way then g₁ = g₂.
- **Commuting.** (g·x)m = g·(xm) for all g, m, x.
- **Expansive.** There is ε > 0 such that any two distinct points x ≠ y are moved more than ε apart by some
  m ∈ M: d(xm, ym) > ε. The example uses ε = 1/2.
- **Finitely generated, compact, totally disconnected, metric space.** These are Mathlib's `Group.FG`,
  `CompactSpace`, `TotallyDisconnectedSpace` and `MetricSpace`.

## Statement code (`TDEssential/Statement.lean`, frozen)

```lean
def IsRightAction {X M : Type} [Semigroup M] (act : M → X → X) : Prop :=
  ∀ (m m' : M) (x : X), act (m * m') x = act m' (act m x)

def IsExpansive {X M : Type} [MetricSpace X] (act : M → X → X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y : X, x ≠ y → ∃ m : M, ε < dist (act m x) (act m y)

def IsPointwisePeriodic (G X : Type) [Group G] [MulAction G X] : Prop :=
  ∀ x : X, (MulAction.orbit G x).Finite

def MSHypotheses (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X]
    (M : Type) [Semigroup M] (act : M → X → X) : Prop :=
  Group.FG G ∧
  (∀ g : G, Continuous fun x : X => g • x) ∧
  FaithfulSMul G X ∧
  IsPointwisePeriodic G X ∧
  IsRightAction act ∧
  (∀ m : M, Continuous (act m)) ∧
  (∀ (g : G) (m : M) (x : X), act m (g • x) = g • act m x) ∧
  IsExpansive act

def MSTheorem : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    (G : Type) [Group G] [MulAction G X] (M : Type) [Semigroup M] (act : M → X → X),
    MSHypotheses X G M act → Finite G

def MSTheoremWithoutTD : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X]
    (G : Type) [Group G] [MulAction G X] (M : Type) [Semigroup M] (act : M → X → X),
    MSHypotheses X G M act → Finite G

def TotalDisconnectednessEssential : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MulAction (Multiplicative ℤ) X)
    (q : X → X),
    ¬ TotallyDisconnectedSpace X ∧ Infinite (Multiplicative ℤ) ∧
    MSHypotheses X (Multiplicative ℤ) (Multiplicative ℕ) (fun n x => q^[n.toAdd] x)

def MSTheoremWithoutTDFails : Prop := ¬ MSTheoremWithoutTD
```

The proved theorems are `TDEssential.totalDisconnectednessEssential : TotalDisconnectednessEssential` and
`TDEssential.msTheoremWithoutTDFails : MSTheoremWithoutTDFails`. `Axioms.lean` checks them against the frozen
statements by type.

`MSTheorem` (the published theorem) appears only so that it can be compared with `MSTheoremWithoutTD`. It is
neither proved nor assumed anywhere in this project. The conjunct `Infinite (Multiplicative ℤ)` is trivially
true. It is included so that the claim reads as a complete counterexample.

## Hypotheses

None. Nothing is assumed: there are no extra hypotheses and no `axiom` declarations.

## How to check

Use Lean `v4.37.0-rc1` and Mathlib `v4.37.0-rc1` (pinned in `lean-toolchain` and `lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

The last command prints the axioms each main theorem depends on: `propext`, `Classical.choice` and `Quot.sound`
only. No `sorry`, no `native_decide`.

## Proof structure

| File | Contents |
|---|---|
| `TDEssential/Statement.lean` | Frozen definitions and claims. |
| `TDEssential/Space.lean` | The radii r_k. Ring points as 2^k-th roots of unity. The type `Pt` and its embedding into ℂ, with the induced metric. Points inside the open unit disc have a neighbourhood with no other point of the space, so ring points are isolated. Compactness: the image is closed and bounded. Not totally disconnected: the space contains the whole unit circle, which is connected. |
| `TDEssential/Maps.lean` | The action of ℤ by powers of the rotation T. A general continuity lemma: a map that multiplies ring k by c_k and fixes the circle is continuous when c_k → 1. Faithfulness: T^m fixes ring \|m\| only if 2^\|m\| divides m. Finite orbits. The doubling map q, its continuity at circle points, and qT = Tq. |
| `TDEssential/Expansive.lean` | Expansivity with ε = 1/2, in the note's four cases. (1) Two circle points: while the distance is ≤ 1/2, squaring multiplies it by at least 3/2. (2) Rings k < l: q^k sends the first point to 0 and the second to radius ≥ 3/4. (3) A ring point and a circle point: q^k gives distance 1. (4) Two points of one ring: take the last n before their 2^n-th powers agree; there they are antipodal at radius ≥ 3/4. |
| `TDEssential/Main.lean` | Assembly of the main theorem and the corollary. |
| `Axioms.lean` | `#print axioms` and type checks against the frozen statements. |

## Deviations from the source note

- **Representation.** The note defines X as a subset of ℂ. Here X is an abstract type (a ring point (k, ω) with
  ω a 2^k-th root of unity, or a point of the circle), with the metric pulled back from ℂ along its embedding.
  The metric spaces are isometric.
- **The action of ℤ.** The note's group G is the cyclic group of homeomorphisms generated by T. Here ℤ acts
  directly, n acting as Tⁿ. Faithfulness of this action is the same as G ≅ ℤ.
- **The four expansivity cases** are proved as in the note. The circle case uses the inequality
  |a² − b²| ≥ |a − b|(2 − |a − b|) instead of angles.
- **Universes.** The claims quantify over `X : Type`, `G : Type` and `M : Type`.

## Not formalised here (proved in the note)

The following side results are proved in the note and were checked there by AI referees; they are not part of
the Lean development, which covers the main counterexample.

- The monoid action is faithful (the maps qⁿ are distinct). Meyerovitch–Salo do not assume this.
- A variant without an identity element (Remark 2): the semigroup {q^a T^b : (a, b) ≠ (0, 0)}, which contains no
  identity, is also expansive. Checked by two AI referees.
- Remarks on the source (Remarks 3 and 4): the wording of the question on Salo's page, and the case where M is a
  group.
- How the example escapes the theorem (G is not equicontinuous; q is not injective).

## The paper

The accompanying note is in `paper/` (`total-disconnectedness-essential.pdf`, LaTeX source `.tex`); it is the version posted as aiXiv:2612.02576 v1 (https://aixiv.online/abs/2612.02576).

## Use of generative AI

The source note and this formalisation were produced by Claude (Anthropic) AI agents. The Lean statement was
written by an AI agent to match the note and the Meyerovitch–Salo definitions. Lean checks the proofs against
the frozen statement. Whether that statement faithfully captures the question is a human judgement: read
`TDEssential/Statement.lean` and the Definitions section above. The mathematics of the note has not been
checked by a human expert.
