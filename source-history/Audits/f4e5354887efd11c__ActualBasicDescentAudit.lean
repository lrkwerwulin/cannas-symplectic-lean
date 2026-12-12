import CannasHarness.Chapter28ActualClosedBasicReduction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualBasicFormDescent
open CannasHarness.Chapter28BasicDescentRegularity
open CannasHarness.Chapter28ActualClosedBasicReduction
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T)
local instance sourceCharts : ChartedSpace (D×N) (G×normalOpen T) := associatedSourceChartedSpace T

--1. Equality in the actual quotient gives an element of FULL native H, not an asserted bundle equivalence.
omit [LieGroup 𝓘(ℝ,D) ∞ G] in
example (z w : G×normalOpen T) (he : tubeProjection T z = tubeProjection T w) :
    ∃ h : ↥(ψ.stabilizer p), w = nativeAssociatedMap T h z := equal_projection_full_H T z w he

--2. Basicness iff unique literal native tensor descent, no downstairs tensor input.
example (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ) :
    NativeBasicTwo T omega ↔ letI := tubeChartedSpace T
      ∃! beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ,
        Form.pullback (E := D×N) (F := E) (tubeProjection T) beta = omega := native_basic_iff_unique_descent T R omega

--3. Exact pullback of the actual constructed coefficients, not an existential form.
example (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega) :
    letI := tubeChartedSpace T
    Form.pullback (E := D×N) (F := E) (tubeProjection T) (descendedTensor T R omega) = omega :=
  descendedTensor_pullback T R omega hBasic

--5. Exact radical=actual native kernel criterion, not a designated abstract vertical subspace.
example (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega) :
    (letI := tubeChartedSpace T; Form.IsNondegenerate (descendedTensor T R omega)) ↔
      ∀ z u, (∀ v, omega z ![u,v] = 0) → projectionDifferential T z u = 0 :=
  descendedTensor_nondegenerate_iff T R omega hBasic

--7. Whole ambient fibre comparison along the ACTUAL zero orbit, with the exact source comparison explicit.
example (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (gamma : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hCompare : ∀ g : G, omega (g,⟨0,T.normal_zero⟩) =
      (gamma (tubeProjection T (g,⟨0,T.normal_zero⟩))).compContinuousLinearMap
        (projectionDifferential T (g,⟨0,T.normal_zero⟩)))
    (q : TubeQuotient T) (hq : q∈zeroOrbit T) : descendedTensor T R omega q = gamma q :=
  descendedTensor_zero_orbit_comparison T R omega hBasic gamma hCompare q hq

--8. Conversely every actual projection pullback has FULL-H invariance and true kernel horizontality.
example (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ) :
    letI := tubeChartedSpace T
    NativeBasicTwo T (Form.pullback (E := D×N) (F := E) (tubeProjection T) beta) := actual_projection_pullback_basic T beta

--10. Choice of native uniform local products/right inverses does not change the resulting form.
example (R' : UniformOrbitProduct T) (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ)
    (hBasic : NativeBasicTwo T omega) : descendedTensor T R omega = descendedTensor T R' omega :=
  descendedTensor_unique T R' omega hBasic _ (descendedTensor_pullback T R omega hBasic)

section NativeRegularity
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
--4. True all-chart C∞ and chartwise closedness on the unchanged actual quotient; no section regularity supplied.
example (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) (hClosed : Form.IsClosed omega) :
    letI := tubeChartedSpace T
    Form.IsSmooth (descendedTensor T R omega) ∧ Form.IsClosed (descendedTensor T R omega) :=
  ⟨descendedTensor_smooth T R omega hBasic hOmega,descendedTensor_closed T R omega hBasic hOmega hClosed⟩
--6. Actual constructed native SymplecticForm and literal pullback, retaining all source conditions explicitly.
example (omega : (G×normalOpen T) → (D×N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) (hClosed : Form.IsClosed omega)
    (hRad : ∀ z u, (∀ v, omega z ![u,v] = 0) → projectionDifferential T z u = 0) :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    Form.pullback (E := D×N) (F := E) (tubeProjection T)
      (actualReducedSymplecticForm T R omega hBasic hOmega hClosed hRad).form = omega :=
  actualReducedSymplecticForm_pullback T R omega hBasic hOmega hClosed hRad
end NativeRegularity

section RawOriginalGeometry
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
--9. RAW original input constructs T,R with no quotient atlas/sections/equivalence witness.
--For EACH source candidate satisfying explicit achieved data, native symplectic descent is then constructed.
example (ψ₀ : SmoothAction D₀ G₀ E₀ M₀) (p₀ : M₀)
    (omega₀ : M₀ → LinearMap.BilinForm ℝ E₀) (ha₀ : (omega₀ p₀).IsAlt) (hn₀ : (omega₀ p₀).Nondegenerate)
    (homega₀ : ∀ (g : G₀) (u v : E₀), omega₀ (ψ₀.action g p₀)
      (mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) (ψ₀.action g) p₀ u) (mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) (ψ₀.action g) p₀ v) = omega₀ p₀ u v)
    (Hμ₀ : D₀ → M₀ → ℝ) (hdμ₀ : ∀ a, MDifferentiableAt 𝓘(ℝ,E₀) 𝓘(ℝ,ℝ) (Hμ₀ a) p₀)
    (hinv₀ : ∀ a (g : G₀), Hμ₀ a (ψ₀.action g p₀) = Hμ₀ a p₀)
    (hHam₀ : ∀ (a : D₀) (v : E₀), omega₀ p₀ (mfderiv 𝓘(ℝ,D₀) 𝓘(ℝ,E₀) (fun g : G₀ ↦ ψ₀.action g p₀) 1 a) v =
      mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,ℝ) (Hμ₀ a) p₀ v) :
    let L₀ := (mfderiv 𝓘(ℝ,D₀) 𝓘(ℝ,E₀) (fun g : G₀ ↦ ψ₀.action g p₀) 1).range
    ∃ (N₀ : Submodule ℝ E₀) (C₀ : ActualStabilizerTransverseChart ψ₀ p₀ L₀ N₀)
      (T₀ : ActualTopologicalAssociatedTube ψ₀ p₀ C₀) (_R₀ : UniformOrbitProduct T₀),
      letI := tubeChartedSpace T₀
      letI := tube_isManifold T₀
      letI := associatedSourceChartedSpace T₀
      ∀ (A : (G₀×normalOpen T₀) → (D₀×N₀) [⋀^Fin 2]→L[ℝ] ℝ), NativeBasicTwo T₀ A →
        Form.IsSmoothOn A univ → Form.IsClosed A →
        (∀ z u, (∀ v, A z ![u,v] = 0) → projectionDifferential T₀ z u = 0) →
        ∃ B : SymplecticForm E₀ (TubeQuotient T₀),
          Form.pullback (E := D₀×N₀) (F := E₀) (tubeProjection T₀) B.form = A := by
  obtain ⟨N₀,C₀,T₀,R₀,_⟩ := exists_raw_hamiltonian_smooth_orbit_tube ψ₀ p₀ omega₀ ha₀ hn₀ homega₀ Hμ₀ hdμ₀ hinv₀ hHam₀
  refine ⟨N₀,C₀,T₀,R₀,?_⟩
  intro A hBasic hA hClosed hRad
  exact ⟨actualReducedSymplecticForm T₀ R₀ A hBasic hA hClosed hRad,
    actualReducedSymplecticForm_pullback T₀ R₀ A hBasic hA hClosed hRad⟩
end RawOriginalGeometry

#print axioms CannasHarness.Chapter28ActualBasicFormDescent.native_projection_smooth
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.projectionDifferential_self
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.selectedRepresentative_projection
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.selectedHorizontalLift_projection
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.selectedHorizontalLift_projection_apply
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.descendedTensor_eval
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.descendedTensor_pullback_eval
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.descendedTensor_pullback
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.actual_projection_tensor_injective
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.descendedTensor_unique
#print axioms CannasHarness.Chapter28ActualBasicFormDescent.descendedTensor_nondegenerate
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.tensorTwo_precomp_injective
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.actual_projection_pullback_basic
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.native_basic_iff_unique_descent
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.descendedTensor_nondegenerate_iff
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.descendedTensor_pointwise_comparison
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.descendedTensor_zero_orbit_comparison
#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.actualReducedSymplecticForm_pullback
#print axioms CannasHarness.Chapter28BasicDescentRegularity.tensor_pullback_comp_at
#print axioms CannasHarness.Chapter28BasicDescentRegularity.exists_actual_section_window
#print axioms CannasHarness.Chapter28BasicDescentRegularity.descendedTensor_section_value
#print axioms CannasHarness.Chapter28BasicDescentRegularity.descendedTensor_smooth
#print axioms CannasHarness.Chapter28BasicDescentRegularity.descendedTensor_exterior_zero
#print axioms CannasHarness.Chapter28BasicDescentRegularity.descendedTensor_closed
#print axioms CannasHarness.Chapter28NativeBasicTwoTensors.tensorTwo_skew
#print axioms CannasHarness.Chapter28NativeBasicTwoTensors.tensorTwo_sub_first
#print axioms CannasHarness.Chapter28NativeBasicTwoTensors.tensorTwo_same_projection
#print axioms CannasHarness.Chapter28NativeBasicTwoTensors.equal_projection_full_H
#print axioms CannasHarness.Chapter28NativeBasicTwoTensors.native_basic_fiber_values

#print axioms CannasHarness.Chapter28ActualClosedBasicReduction.actualReducedSymplecticForm
