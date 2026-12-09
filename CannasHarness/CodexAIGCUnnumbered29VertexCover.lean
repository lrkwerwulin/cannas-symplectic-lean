import CannasHarness.CodexAIGCUnnumbered29QuotientChart

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Set
variable {d n : ℕ}

/-- Every orbit in the actual Delzant quotient belongs to a vertex patch
whose selected normals are an integral basis. -/
theorem ch29EveryOrbit_mem_vertexQuotientPatch
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (u : ch29KernelOrbitQuotient v bounds) :
    ∃ p ∈ (halfspacePolytope v bounds).extremePoints ℝ,
      ∃ (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
        (∀ i, v (face i) = b i) ∧
        (∀ i, dualProjection v p i = bounds i ↔ i ∈ range face) ∧
        u ∈ ch29VertexQuotientPatch v bounds face := by
  refine Quotient.inductionOn u ?_
  intro z
  obtain ⟨x,hx⟩ := z.2
  have hxD : x ∈ halfspacePolytope v bounds := by
    intro i
    rw [congrFun hx i]
    change bounds i - Real.pi * ‖z.1 i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)
  obtain ⟨p,hp,hR⟩ := ch29Exists_vertex_with_active_superset v bounds x hD.1 hxD
  obtain ⟨face,b,hb,hI⟩ := ch29ActiveFacets_eq_range_of_delzant v bounds hD hF p hp
  refine ⟨p,hp,face,b,hb,hI,z,?_,rfl⟩
  intro i hi hz
  exact hi ((hI i).mp (hR i ((ch29Active_iff_zero_of_moment v bounds x z.1 hx.symm i).mpr hz)))

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29EveryOrbit_mem_vertexQuotientPatch
