import CannasHarness.Chapter16ActualRegularProjectiveHypersurfaceInclusionJet

/-! The original fixed globally affine-regular equation, original zero
subtype and charted structure, and actual native tangent map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology ChartedSpace
open scoped Manifold Topology ContDiff
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instRawActualRegularProjectiveInclusionJetAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_regular_projective_preferred_parameter_jet
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
    (h : ActualProjectiveZeroEverywhereAffineRegular P) (x : ↥(actualHomogeneousProjectiveZero P)) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let A := actualRegularProjectiveZeroWindowAt P h x
    let y := actualRegularProjectiveZeroPreferredParam P h x
    y.val = chartAt (V n) x x ∧ A.localParamOnOpens y = x.val ∧
      (mfderiv (𝓘(ℂ,V n)) (𝓘(ℂ,V (n+1)))
        (Subtype.val : ↥(actualHomogeneousProjectiveZero P) → Q (n+1)) x : V n →L[ℂ] V (n+1)) =
      mfderiv (𝓘(ℂ,V n)) (𝓘(ℂ,V (n+1))) A.localParamOnOpens y :=
  ⟨rfl,actualRegularProjectiveZeroPreferredParam_hits P h x,
    actualRegularProjectiveZero_inclusion_mfderiv_preferred P h x⟩

theorem raw_actual_regular_projective_inclusion_immersion_same_native_kernel
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
    (h : ActualProjectiveZeroEverywhereAffineRegular P) (x : ↥(actualHomogeneousProjectiveZero P))
    (l : Fin (n+2)) (hl : x.val ∈ (C l).source) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let D : V n →L[ℂ] V (n+1) := mfderiv (𝓘(ℂ,V n)) (𝓘(ℂ,V (n+1)))
      (Subtype.val : ↥(actualHomogeneousProjectiveZero P) → Q (n+1)) x
    Injective D ∧ LinearMap.range D.toLinearMap =
      LinearMap.ker (mfderiv (𝓘(ℂ,V (n+1))) 𝓘(ℂ,ℂ)
        (actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1))) x.val).toLinearMap :=
  ⟨actualRegularProjectiveZero_inclusion_mfderiv_injective P h x,
    actualRegularProjectiveZero_inclusion_mfderiv_common_kernel P h x l hl⟩

#print axioms raw_actual_regular_projective_preferred_parameter_jet
#print axioms raw_actual_regular_projective_inclusion_immersion_same_native_kernel
