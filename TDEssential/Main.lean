import TDEssential.Expansive

/-!
# Main theorem

The circle-plus-rings space `Pt`, with `ℤ` acting by powers of the rotation `T` and the monoid `ℕ`
acting by powers of the angle-doubling map `q`, satisfies every hypothesis of the
Meyerovitch–Salo theorem except total disconnectedness, and the acting group `ℤ` is infinite.
-/

namespace TDEssential

lemma iterate_q_commute (g : Multiplicative ℤ) (n : ℕ) (x : Pt) : q^[n] (g • x) = g • q^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, q_commute]

theorem msHypotheses_pt :
    MSHypotheses Pt (Multiplicative ℤ) (Multiplicative ℕ) (fun n x => q^[n.toAdd] x) := by
  refine ⟨inferInstance, continuous_smul_pt, faithful, pointwisePeriodic, ?_, ?_, ?_, expansive⟩
  · intro m m' x
    simp only [toAdd_mul]
    rw [add_comm, Function.iterate_add_apply]
  · intro m
    exact continuous_q.iterate _
  · intro g m x
    exact iterate_q_commute g _ x

/-- **Main theorem.** Total disconnectedness is essential in the Meyerovitch–Salo theorem. -/
theorem totalDisconnectednessEssential : TotalDisconnectednessEssential :=
  ⟨Pt, inferInstance, inferInstance, inferInstance, q, not_totallyDisconnected,
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective, msHypotheses_pt⟩

/-- **Corollary.** The Meyerovitch–Salo statement without total disconnectedness is false. -/
theorem msTheoremWithoutTDFails : MSTheoremWithoutTDFails := by
  intro h
  have hfin := h Pt (Multiplicative ℤ) (Multiplicative ℕ) _ msHypotheses_pt
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_finite (Multiplicative ℤ)

end TDEssential
