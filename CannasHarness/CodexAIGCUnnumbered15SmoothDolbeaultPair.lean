import CannasHarness.CodexAIGCUnnumbered15ChartNaturality
import CannasHarness.CodexAIGCUnnumbered15ComponentSmooth

/-! The actual Dolbeault components of a smooth pure form are smooth. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch15GlobalPointwise
open Ch15CoordinateExtDeriv

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

/-- Under same-atlas compatibility the actual exterior derivative has a
unique pair of smooth components with the specified Dolbeault relations. -/
theorem existsUnique_smoothDolbeaultPair_of_sameAtlasCompatible
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J)
    (p q : ℕ) (A : FormsOfBidegree J p q) :
    ∃! U : ComplexForm (Ch15Chart n) M (p + (q + 1)) ×
        ComplexForm (Ch15Chart n) M (p + (q + 1)),
      (IsDel J A.1 U.1 ∧ IsDelBar J A.1 U.2 ∧ ComplexForm.exteriorDerivative A.1 = U.1 + U.2) ∧
      ComplexForm.IsSmooth U.1 ∧ ComplexForm.IsSmooth U.2 := by
  obtain ⟨U, hU, huniq⟩ := existsUnique_dolbeaultPair_of_sameAtlasCompatible J hJ p q A
  have hd := Ch15ChartNaturality.exteriorDerivative_isSmooth A.1 A.2.1
  refine ⟨U, ⟨hU, ?_, ?_⟩, fun V hV => huniq V hV.1⟩
  · exact complexForm_isComponent_isSmooth J hJ hd hU.1
  · exact complexForm_isComponent_isSmooth J hJ hd hU.2.1

#print axioms existsUnique_smoothDolbeaultPair_of_sameAtlasCompatible

end CannasHarness.Smooth.Ch15GlobalPointwise
