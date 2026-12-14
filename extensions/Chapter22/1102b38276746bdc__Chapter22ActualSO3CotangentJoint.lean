import CannasHarness.Chapter22ActualSO3GramIdentityChart
import CannasHarness.Chapter22ActualSO3CotangentLift

/-! Cannas da Silva §22.4. The original real SO(3) cotangent
lift is jointly smooth in the entire actual Gram identity chart.
The infinitesimal identification uses that same chart's derivative;
it does not use an independently supplied exponential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3CotangentJoint

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3GramIdentityChart

local notation "IB" => (𝓘(ℝ,Position))
local notation "ID" => (𝓘(ℝ,Cov))
local notation "IT" => (ModelWithCorners.prod IB ID)
local notation "IC" => (𝓘(ℝ,Position × Cov))
local notation "IP" => (𝓘(ℝ,Phase))
local notation "IS" => (𝓘(ℝ,Skew))

/-- Real ambient matrix evaluation in the actual Euclidean vector norm. -/
def ambientMatrixOperator : Mat →L[ℝ] (Position →L[ℝ] Position) :=
  ((Matrix.toEuclideanLin : Mat ≃ₗ[ℝ] Position →ₗ[ℝ] Position).trans
    LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

theorem ambientMatrixOperator_rotation (g : Chapter22ActualSO3CotangentLift.SO3) :
    ambientMatrixOperator g.val = rotationCLM g := rfl

/-- The literal metric identification from the original Riesz lift. -/
private def rieszToCovCLM : Position →L[ℝ] Cov := innerSL ℝ

private def rieszToVectorCLM : Cov →L[ℝ] Position :=
  ({ toFun := rieszVector
     map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (funext fun _ ↦ rfl)
     map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (funext fun _ ↦ rfl) } :
    Cov →ₗ[ℝ] Position).toContinuousLinearMap

theorem phaseRieszPack_isSmooth : ContMDiff IP IT ∞ phaseRieszPack := by
  have h : ContDiff ℝ ∞ (fun p : Phase ↦ (p.1,rieszCovector p.2)) :=
    contDiff_fst.prodMk (rieszToCovCLM.contDiff.comp contDiff_snd)
  exact cotPack_smooth.comp h.contMDiff

theorem phaseRieszUnpack_isSmooth : ContMDiff IT IP ∞ phaseRieszUnpack := by
  have h : ContDiff ℝ ∞ (fun p : Position × Cov ↦ (p.1,rieszVector p.2)) :=
    contDiff_fst.prodMk (rieszToVectorCLM.contDiff.comp contDiff_snd)
  exact h.contMDiff.comp cotCoords_smooth

/-- The actual original total-space map in the literal native group chart. -/
def gramJointRotation (p : Skew × NativeCotangent) : NativeCotangent :=
  nativeCotangentRotation (actualSO3IdentityGramChart.symm p.1) p.2

def gramJointWindow : Set (Skew × NativeCotangent) :=
  actualSO3IdentityGramChart.target ×ˢ univ

theorem gramJointWindow_open : IsOpen gramJointWindow :=
  actualSO3IdentityGramChart.open_target.prod isOpen_univ

private def gramRotationInMetricCoordinates (p : Skew × Phase) : Phase :=
  (ambientMatrixOperator (actualSO3IdentityGramChart.symm p.1).val p.2.1,
    ambientMatrixOperator (actualSO3IdentityGramChart.symm p.1).val p.2.2)

private theorem gramRotationInMetricCoordinates_smooth :
    ContMDiffOn (ModelWithCorners.prod IS IP) IP ∞ gramRotationInMetricCoordinates
      (actualSO3IdentityGramChart.target ×ˢ (univ : Set Phase)) := by
  have h₀ : ContDiffOn ℝ ∞ (fun X : Skew ↦
      ambientMatrixOperator (actualSO3IdentityGramChart.symm X).val)
      actualSO3IdentityGramChart.target :=
    ambientMatrixOperator.contDiff.comp_contDiffOn actualSO3IdentityGramChart_inverse_smooth
  have hA := h₀.contMDiffOn.comp
    (contMDiffOn_fst : ContMDiffOn (ModelWithCorners.prod IS IP) IS ∞ Prod.fst
      (actualSO3IdentityGramChart.target ×ˢ (univ : Set Phase))) mapsTo_fst_prod
  have hx : ContMDiff (ModelWithCorners.prod IS IP) IB ∞ (fun p : Skew × Phase ↦ p.2.1) :=
    contDiff_fst.contMDiff.comp contMDiff_snd
  have hy : ContMDiff (ModelWithCorners.prod IS IP) IB ∞ (fun p : Skew × Phase ↦ p.2.2) :=
    contDiff_snd.contMDiff.comp contMDiff_snd
  exact (hA.clm_apply hx.contMDiffOn).prodMk_space (hA.clm_apply hy.contMDiffOn)

theorem gramJointRotation_exact_coordinates (X : Skew) (q : NativeCotangent) :
    gramJointRotation (X,q) = phaseRieszPack
      (gramRotationInMetricCoordinates (X,phaseRieszUnpack q)) := by
  let g := actualSO3IdentityGramChart.symm X
  have hq : phaseRieszPack (phaseRieszUnpack q) = q := phaseRieszEquiv.right_inv q
  exact (congrArg (nativeCotangentRotation g) hq).symm.trans
    (nativeCotangentRotation_Riesz_square g (phaseRieszUnpack q))

/-- Genuine joint C∞, not the fixed-action theorem for each matrix. -/
theorem gramJointRotation_smooth :
    ContMDiffOn (ModelWithCorners.prod IS IT) IT ∞ gramJointRotation gramJointWindow := by
  have hu : ContMDiff (ModelWithCorners.prod IS IT) (ModelWithCorners.prod IS IP) ∞
      (Prod.map (@id Skew) phaseRieszUnpack) :=
    (contMDiff_id : ContMDiff IS IS ∞ (@id Skew)).prodMap phaseRieszUnpack_isSmooth
  have hm : MapsTo (Prod.map (@id Skew) phaseRieszUnpack) gramJointWindow
      (actualSO3IdentityGramChart.target ×ˢ (univ : Set Phase)) :=
    fun _ hp ↦ ⟨hp.1,mem_univ _⟩
  exact (phaseRieszPack_isSmooth.comp_contMDiffOn
    (gramRotationInMetricCoordinates_smooth.comp hu.contMDiffOn hm)).congr
      (fun p _ ↦ gramJointRotation_exact_coordinates p.1 p.2)

/-- This expression really is the original action on its entire source
window, and includes all original cotangent fibers above that group window. -/
theorem gramJointRotation_on_original_source (g : Chapter22ActualSO3CotangentLift.SO3)
    (hg : g ∈ actualSO3IdentityGramChart.source) (q : NativeCotangent) :
    (actualSO3IdentityGramChart g,q) ∈ gramJointWindow ∧
      gramJointRotation (actualSO3IdentityGramChart g,q) = nativeCotangentRotation g q := by
  refine ⟨⟨actualSO3IdentityGramChart.map_source hg,mem_univ _⟩,?_⟩
  exact congrArg (fun h ↦ nativeCotangentRotation h q) (actualSO3IdentityGramChart.left_inv hg)

/-- Actual identity-chart skew evaluation at a fixed phase vector. -/
def gramSkewAt (x : Position) : Skew →L[ℝ] Position :=
  (ContinuousLinearMap.apply ℝ Position x).comp
    (ambientMatrixOperator.comp skewModel.subtypeL)

theorem gramSkewAt_coordinates (x : Position) (B : Skew) :
    gramSkewAt x B = WithLp.toLp 2 (B.val *ᵥ x.ofLp) := rfl

/-- The actual derivative into the native cotangent chart (including
the nonzero momentum-fiber component with the correct sign). -/
def gramCotangentVelocity (q : NativeCotangent) : Skew →L[ℝ] (Position × Cov) :=
  (gramSkewAt q.proj).prod
    (rieszToCovCLM.comp (gramSkewAt (rieszVector q.snd)))

theorem gramCotangentVelocity_coordinates (q : NativeCotangent) (B : Skew) :
    gramCotangentVelocity q B = (gramSkewAt q.proj B,
      rieszCovector (gramSkewAt (rieszVector q.snd) B)) := rfl

private theorem gramVectorOrbit_hasFDerivAt (x : Position) :
    HasFDerivAt (fun X : Skew ↦ ambientMatrixOperator
      (actualSO3IdentityGramChart.symm X).val x) (gramSkewAt x) 0 := by
  let e := (ContinuousLinearMap.apply ℝ Position x).comp ambientMatrixOperator
  have h := (e.hasFDerivAt (x := (actualSO3IdentityGramChart.symm (0:Skew)).val)).comp
    (0:Skew) actualSO3IdentityGramChart_inverse_hasFDerivAt_zero
  exact h.congr_fderiv (by ext B; rfl)

def gramCotangentOrbit (q : NativeCotangent) (X : Skew) : NativeCotangent :=
  gramJointRotation (X,q)

theorem gramCotangentOrbit_identity (q : NativeCotangent) : gramCotangentOrbit q 0 = q := by
  unfold gramCotangentOrbit gramJointRotation
  rw [actualSO3IdentityGramChart_inverse_at_zero.2,nativeCotangentRotation_one]

theorem gramCotangentOrbit_hasFDerivAt_in_native_chart (q : NativeCotangent) :
    HasFDerivAt (cotCoords ∘ gramCotangentOrbit q) (gramCotangentVelocity q) (0:Skew) := by
  have hx := gramVectorOrbit_hasFDerivAt q.proj
  have hy := gramVectorOrbit_hasFDerivAt (rieszVector q.snd)
  have h := hx.prodMk (rieszToCovCLM.hasFDerivAt.comp (0:Skew) hy)
  have hc (X : Skew) : (cotCoords ∘ gramCotangentOrbit q) X =
      (ambientMatrixOperator (actualSO3IdentityGramChart.symm X).val q.proj,
       rieszCovector (ambientMatrixOperator (actualSO3IdentityGramChart.symm X).val
         (rieszVector q.snd))) := by
    change cotCoords (gramJointRotation (X,q)) = _
    rw [gramJointRotation_exact_coordinates]
    rfl
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hc)

theorem gramCotangentOrbit_hasMFDerivAt (q : NativeCotangent) :
    HasMFDerivAt IS IT (gramCotangentOrbit q) (0:Skew) (gramCotangentVelocity q) := by
  have hd := gramCotangentOrbit_hasFDerivAt_in_native_chart q
  have hrep : gramCotangentOrbit q = cotPack ∘ (cotCoords ∘ gramCotangentOrbit q) :=
    funext fun X ↦ (cotPack_coords (gramCotangentOrbit q X)).symm
  refine ⟨?_,?_⟩
  · rw [hrep]
    exact cotPack_smooth.continuous.continuousAt.comp hd.continuousAt
  · rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,extChartAt_model_space_eq_id]
    have hc : writtenInExtChartAt IS IT (0:Skew) (gramCotangentOrbit q) =
        cotCoords ∘ gramCotangentOrbit q := by
      funext X
      simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_symm,
        PartialEquiv.refl_coe,Function.comp_id,Function.comp_apply,cotangent_extChart_coordinates]
    rw [hc]
    exact hd

/-- The oriented axial matrix used in the source: B(a)v = a × v. -/
private def bookAxialMatrix (a : Position) : Mat :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

def bookAxialSkew (a : Position) : Skew :=
  ⟨bookAxialMatrix a,(skewModel_mem_iff _).mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bookAxialMatrix])⟩

theorem gramSkewAt_bookAxial (a x : Position) :
    gramSkewAt x (bookAxialSkew a) = bookCross a x := by
  rw [gramSkewAt_coordinates]
  ext i
  fin_cases i <;> simp [bookAxialSkew,bookAxialMatrix,bookCross,Matrix.mulVec,
    dotProduct,Fin.sum_univ_three] <;> ring

/-- The native derivative in the actual skew chart is the author's
signed angular field on both original phase coordinates. -/
theorem native_gram_book_angular_field (a x y : Position) :
    mfderiv IS IT (gramCotangentOrbit (phaseRieszPack (x,y))) (0:Skew) (bookAxialSkew a) =
      (bookCross a x,rieszCovector (bookCross a y)) := by
  rw [(gramCotangentOrbit_hasMFDerivAt _).mfderiv]
  change (gramSkewAt x (bookAxialSkew a),
    rieszCovector (gramSkewAt (rieszVector (rieszCovector y)) (bookAxialSkew a))) = _
  rw [rieszVector_covector,gramSkewAt_bookAxial,gramSkewAt_bookAxial]

#print axioms phaseRieszPack_isSmooth
#print axioms phaseRieszUnpack_isSmooth
#print axioms gramJointWindow_open
#print axioms gramJointRotation_smooth
#print axioms gramJointRotation_on_original_source
#print axioms gramCotangentOrbit_hasFDerivAt_in_native_chart
#print axioms gramCotangentOrbit_hasMFDerivAt
#print axioms gramSkewAt_bookAxial
#print axioms native_gram_book_angular_field
end CannasHarness.Chapter22ActualSO3CotangentJoint
