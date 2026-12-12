import CannasHarness.Chapter28BasicDescentRegularity

/-! Exact closed basic-form reduction on the actual associated tube.
Source basicness/closedness/radical are EXPLICIT hypotheses, not a claim
that the missing canonical connection/minimal-coupling source exists. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedBasicReduction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualBasicFormDescent
open CannasHarness.Chapter28BasicDescentRegularity

section TensorInjectivity
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- Surjective native differential detects equality of entire tensors. -/
theorem tensorTwo_precomp_injective (A : V →L[ℝ] W) (hA : Surjective A)
    (B C : W [⋀^Fin 2]→L[ℝ] ℝ)
    (h : B.compContinuousLinearMap A = C.compContinuousLinearMap A) : B = C := by
  classical
  apply ContinuousAlternatingMap.ext
  intro vs
  let us : Fin 2 → V := fun i ↦ Classical.choose (hA (vs i))
  have hus : A ∘ us = vs := funext (fun i ↦ Classical.choose_spec (hA (vs i)))
  have he := congrArg (fun F : V [⋀^Fin 2]→L[ℝ] ℝ ↦ F us) h
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,hus] using he
end TensorInjectivity

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T)
local instance associatedSourceCharts : ChartedSpace (D×N) (G×normalOpen T) := associatedSourceChartedSpace T

/-- Necessary basicness: every ACTUAL native projection pullback is
full-H invariant and annihilates ker(dπ), without any downstairs regularity premise. -/
theorem actual_projection_pullback_basic
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ) :
    letI := tubeChartedSpace T
    NativeBasicTwo T (Form.pullback (E := D×N) (F := E) (tubeProjection T) beta) := by
  letI := tubeChartedSpace T
  constructor
  · intro z u v hu
    change (beta (tubeProjection T z)) ((projectionDifferential T z) ∘ ![u,v]) = 0
    apply (beta (tubeProjection T z)).map_coord_zero (0 : Fin 2)
    exact hu
  · intro h z u v
    change beta (tubeProjection T (CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedMap T h z))
        (fun i : Fin 2 ↦ projectionDifferential T (CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedMap T h z)
          (![CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedDifferential T h z u,
            CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedDifferential T h z v] i)) =
      beta (tubeProjection T z) (fun i : Fin 2 ↦ projectionDifferential T z (![u,v] i))
    rw [CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedMap_projection]
    apply congrArg (beta (tubeProjection T z))
    funext i
    fin_cases i
    · exact CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedDifferential_projection T h z u
    · exact CannasHarness.Chapter28ActualRelativeLiftBasic.nativeAssociatedDifferential_projection T h z v

include R in
/-- Exact necessary-and-sufficient basic descent on this unchanged
native quotient, including UNIQUENESS, rather than a supplied descent witness. -/
theorem native_basic_iff_unique_descent
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) :
    NativeBasicTwo T omega ↔
      letI := tubeChartedSpace T
      ∃! beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ,
        Form.pullback (E := D×N) (F := E) (tubeProjection T) beta = omega := by
  letI := tubeChartedSpace T
  constructor
  · intro hBasic
    exact ⟨descendedTensor T R omega,descendedTensor_pullback T R omega hBasic,
      fun beta h ↦ descendedTensor_unique T R omega hBasic beta h⟩
  · rintro ⟨beta,h,_⟩
    exact h ▸ actual_projection_pullback_basic T beta

/-- EXACT condition: downstairs nondegeneracy iff the native source
radical has no vectors beyond the actual kernel of dπ. Horizontality
already gives the reverse containment in NativeBasicTwo. -/
theorem descendedTensor_nondegenerate_iff
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega) :
    (letI := tubeChartedSpace T; Form.IsNondegenerate (descendedTensor T R omega)) ↔
      ∀ (z : G × normalOpen T) (u : D × N),
        (∀ v, omega z ![u,v] = 0) → projectionDifferential T z u = 0 := by
  letI := tubeChartedSpace T
  constructor
  · intro h z u hu
    apply h (tubeProjection T z) (projectionDifferential T z u)
    intro w
    obtain ⟨v,hv⟩ := tubeProjection_native_surjective T R z w
    have h0 := (descendedTensor_pullback_eval T R omega hBasic z u v).trans (hu v)
    change descendedTensor T R omega (tubeProjection T z) ![projectionDifferential T z u,w] = 0
    have hv' : projectionDifferential T z v = w := hv
    exact (congrArg (fun a : E ↦ descendedTensor T R omega (tubeProjection T z) ![projectionDifferential T z u,a]) hv').symm.trans h0
  · exact descendedTensor_nondegenerate T R omega hBasic

/-- Pointwise ORIGINAL-value comparison is detected through the actual
native surjective projection differential, on full tangent fibres. -/
theorem descendedTensor_pointwise_comparison
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (gamma : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ) (z : G × normalOpen T)
    (hCompare : omega z = (gamma (tubeProjection T z)).compContinuousLinearMap (projectionDifferential T z)) :
    descendedTensor T R omega (tubeProjection T z) = gamma (tubeProjection T z) := by
  letI := tubeChartedSpace T
  have hB := congrFun (descendedTensor_pullback T R omega hBasic) z
  simp only [Form.pullback,← projectionDifferential_self] at hB
  exact tensorTwo_precomp_injective (projectionDifferential T z)
    (tubeProjection_native_surjective T R z) _ _ (hB.trans hCompare)

/-- Exact whole-ambient-fibre agreement along the ACTUAL original zero
orbit from native source agreement there. No tangential-only agreement
is misreported as the stronger relative Moser hypothesis. -/
theorem descendedTensor_zero_orbit_comparison
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (gamma : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hCompare : ∀ g : G, omega (g,⟨0,T.normal_zero⟩) =
      (gamma (tubeProjection T (g,⟨0,T.normal_zero⟩))).compContinuousLinearMap
        (projectionDifferential T (g,⟨0,T.normal_zero⟩)))
    (q : TubeQuotient T) (hq : q∈zeroOrbit T) : descendedTensor T R omega q = gamma q := by
  obtain ⟨g,rfl⟩ := hq
  exact descendedTensor_pointwise_comparison T R omega hBasic gamma _ (hCompare g)

section NativeSymplectic
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- An ACTUAL native symplectic form downstairs from achieved source
basicness, smooth closedness and exact radical=ker(dπ). All these source
inputs remain explicit; this does not assert the missing model source. -/
def actualReducedSymplecticForm
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) (hClosed : Form.IsClosed omega)
    (hRad : ∀ (z : G × normalOpen T) (u : D × N),
      (∀ v, omega z ![u,v] = 0) → projectionDifferential T z u = 0) :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    SymplecticForm E (TubeQuotient T) := by
  letI := tubeChartedSpace T
  haveI := tube_isManifold T
  exact {
    form := descendedTensor T R omega
    isSymplectic := ⟨descendedTensor_smooth T R omega hBasic hOmega,
      descendedTensor_closed T R omega hBasic hOmega hClosed,
      descendedTensor_nondegenerate T R omega hBasic hRad⟩ }

/-- Literal native source pullback of the CONSTRUCTED symplectic form,
not a merely existential symplectic structure on an unrelated quotient. -/
theorem actualReducedSymplecticForm_pullback
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) (hClosed : Form.IsClosed omega)
    (hRad : ∀ (z : G × normalOpen T) (u : D × N),
      (∀ v, omega z ![u,v] = 0) → projectionDifferential T z u = 0) :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    Form.pullback (E := D×N) (F := E) (tubeProjection T)
      (actualReducedSymplecticForm T R omega hBasic hOmega hClosed hRad).form = omega :=
  descendedTensor_pullback T R omega hBasic
end NativeSymplectic
end CannasHarness.Chapter28ActualClosedBasicReduction
