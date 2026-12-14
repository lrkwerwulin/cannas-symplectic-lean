import CannasHarness.Chapter17ActualHopfComplexAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000

open Set Function Topology
open scoped Manifold ContDiff
open CannasHarness.Ch17ActualHopf

theorem rawActualHopfOrbitIsExactlyPrintedComplexDilation (x y : HopfPuncture) :
    hopfProjection x = hopfProjection y ↔
      ∃ n : ℤ, (2 : ℂ)^n • (x : EuclideanSpace ℂ (Fin 2)) = y.1 := by
  rw [hopfProjection_eq_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,(hopfDilation_original_complex_scalar n x).symm.trans
      (congrArg Subtype.val h)⟩
  · rintro ⟨n,h⟩
    exact ⟨n,Subtype.ext ((hopfDilation_original_complex_scalar n x).trans h)⟩

theorem rawActualHopfProductReadsTrueLogRadiusAndRoundDirection (x : HopfPuncture) :
    (hopfSurfaceHomeomorph (hopfProjection x)).1 =
      ((Real.log ‖x.1‖ / Real.log 2 : ℝ) : AddCircle (1:ℝ)) ∧
    ((hopfSurfaceHomeomorph (hopfProjection x)).2 : EuclideanSpace ℂ (Fin 2)) =
      ((‖x.1‖⁻¹ : ℝ) : ℂ) • x.1 := ⟨rfl,rfl⟩

theorem rawActualHopfLiteralComplexTransition (a b : ℝ)
    (w : EuclideanSpace ℂ (Fin 2)) (hw : w ∈ (hopfComplexTransition a b).source) :
    ∃ n : ℤ, ∃ U : Set (EuclideanSpace ℂ (Fin 2)), IsOpen U ∧ w ∈ U ∧
      U ⊆ (hopfComplexTransition a b).source ∧
      EqOn (hopfComplexTransition a b) (fun z => (2 : ℂ)^n • z) U :=
  hopfComplexTransition_locally_originalDilation a b w hw

theorem rawActualHopfCompactComplexQuotient :
    CompactSpace ActualHopfSurface ∧ T2Space ActualHopfSurface ∧
      SecondCountableTopology ActualHopfSurface ∧
      IsManifold (𝓘(ℂ, EuclideanSpace ℂ (Fin 2))) ω ActualHopfSurface :=
  ⟨hopfSurface_compactSpace,hopfSurface_t2Space,hopfSurface_secondCountableTopology,hopfActualComplexManifold⟩

#print axioms rawActualHopfOrbitIsExactlyPrintedComplexDilation
#print axioms rawActualHopfProductReadsTrueLogRadiusAndRoundDirection
#print axioms rawActualHopfLiteralComplexTransition
#print axioms rawActualHopfCompactComplexQuotient
