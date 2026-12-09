import CannasHarness.CodexAIGCUnnumbered26CEH1

/-! §26.2, PDF173 b009, second bullet: the literal degree-two CE signs
and characterization of actual boundaries. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch26CEH1

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

private theorem sole_index {s : Finset (Fin 3)} {j : Fin 3} (h : s.card = 1)
    (i : Fin 1) (hs : s = {j}) : s.orderEmbOfFin h i = j := by
  exact Finset.mem_singleton.mp (hs ▸ Finset.orderEmbOfFin_mem s h i)

/-- For a degree-two cochain the signed differential has exactly the three
literal bracket terms in the source. -/
theorem ceTwo_apply (δ : Ch26ChevalleyDifferential (D := D) G)
    (a : Ch26ChevalleyCochain D 2) (v : Fin 3 → D) :
    δ.d 2 a v =
      -a ![lieBracketAtUnit (G := G) (v 0) (v 1), v 2] +
        a ![lieBracketAtUnit (G := G) (v 0) (v 2), v 1] -
        a ![lieBracketAtUnit (G := G) (v 1) (v 2), v 0] := by
  rw [δ.formula_succ 1]
  simp [ch26ChevalleyEvalSucc, Fin.sum_univ_three]
  norm_num
  congr 4 <;> funext i <;> fin_cases i
  all_goals first | rfl | (change v _ = v _; congr 1; apply sole_index; decide)

/-- The actual boundaries in degree two are precisely the cochains whose
value is minus a continuous covector applied to the bracket. -/
theorem ceTwo_boundary_iff (δ : Ch26ChevalleyDifferential (D := D) G)
    (a : Ch26ChevalleyCochain D 2) :
    a ∈ δ.boundary 2 ↔
      ∃ c : D →L[ℝ] ℝ, ∀ X Y : D, a ![X,Y] = -c (lieBracketAtUnit (G := G) X Y) := by
  change a ∈ LinearMap.range (δ.d 1) ↔ _
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨covectorEquiv.symm b, ?_⟩
    intro X Y
    have h := ceOne_apply δ (covectorEquiv.symm b) (![X,Y] : Fin 2 → D)
    simpa using h
  · rintro ⟨c,h⟩
    refine ⟨covectorEquiv c, ?_⟩
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ceOne_apply]
    have hv : v = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    exact (h (v 0) (v 1)).symm.trans (congrArg a hv).symm

#print axioms ceTwo_apply
#print axioms ceTwo_boundary_iff

end CannasHarness.Smooth.Ch26CEH1
