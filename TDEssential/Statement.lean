import Mathlib

/-!
# Statement (frozen)

Meyerovitch and Salo (*On pointwise periodicity in tilings, cellular automata and subshifts*,
Groups Geom. Dyn. 13 (2019); arXiv:1703.10013, Section 5) prove:

> Let `G ↷ X ↶ M` be commuting actions on a totally disconnected compact metric space, where `M` is a
> semigroup and `G` is a finitely generated group. If `X ↶ M` is expansive, and `G ↷ X` is pointwise
> periodic and faithful, then `G` is finite.

They remark that they do not know whether total disconnectedness is essential. The claim below says it
is: there is a counterexample on a compact metric space that is not totally disconnected.

Conventions (following Meyerovitch–Salo):

* `G` acts on the left (Mathlib's `MulAction`), by homeomorphisms.
* The semigroup `M` acts on the right by continuous maps, given as `act : M → X → X` with
  `act (m * m') x = act m' (act m x)`, i.e. `x(mm') = (xm)m'`.
* *Pointwise periodic*: every `G`-orbit is finite.
* *Faithful*: Mathlib's `FaithfulSMul G X` (only the identity of `G` acts as the identity map).
* *Commuting*: `(g • x) m = g • (x m)`.
* *Expansive*: there is `ε > 0` such that any two distinct points are moved more than `ε` apart by
  some element of `M`.
-/

namespace TDEssential

/-- `act : M → X → X` is a right action of the semigroup `M`: `x(mm') = (xm)m'`. -/
def IsRightAction {X M : Type} [Semigroup M] (act : M → X → X) : Prop :=
  ∀ (m m' : M) (x : X), act (m * m') x = act m' (act m x)

/-- Expansivity of a semigroup action on a metric space. -/
def IsExpansive {X M : Type} [MetricSpace X] (act : M → X → X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y : X, x ≠ y → ∃ m : M, ε < dist (act m x) (act m y)

/-- Every `G`-orbit is finite. -/
def IsPointwisePeriodic (G X : Type) [Group G] [MulAction G X] : Prop :=
  ∀ x : X, (MulAction.orbit G x).Finite

/-- The hypotheses of the Meyerovitch–Salo theorem, apart from compactness and total
disconnectedness of `X`. -/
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

/-- The Meyerovitch–Salo theorem (published; stated here only for comparison, neither proved nor
assumed in this project). -/
def MSTheorem : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    (G : Type) [Group G] [MulAction G X] (M : Type) [Semigroup M] (act : M → X → X),
    MSHypotheses X G M act → Finite G

/-- The same statement with total disconnectedness removed. -/
def MSTheoremWithoutTD : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X]
    (G : Type) [Group G] [MulAction G X] (M : Type) [Semigroup M] (act : M → X → X),
    MSHypotheses X G M act → Finite G

/-- **Main claim.** There is a compact metric space `X` that is *not* totally disconnected, with
commuting actions of a group `G` and a semigroup `M` satisfying all the other hypotheses of the
Meyerovitch–Salo theorem, but with `G` infinite. Moreover `G` is the infinite cyclic group
`Multiplicative ℤ` and `M` is the monoid `Multiplicative ℕ` acting by the powers of one continuous
map `q` (`act n = q^[n]`). -/
def TotalDisconnectednessEssential : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MulAction (Multiplicative ℤ) X)
    (q : X → X),
    ¬ TotallyDisconnectedSpace X ∧ Infinite (Multiplicative ℤ) ∧
    MSHypotheses X (Multiplicative ℤ) (Multiplicative ℕ) (fun n x => q^[n.toAdd] x)

/-- **Corollary.** The theorem fails without total disconnectedness. -/
def MSTheoremWithoutTDFails : Prop := ¬ MSTheoremWithoutTD

end TDEssential
