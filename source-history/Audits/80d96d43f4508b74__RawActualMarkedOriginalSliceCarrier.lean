import CannasHarness.Chapter28ActualMarkedOriginalSliceDimension
import CannasHarness.Chapter28ActualMarkedHaarSliceForm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.MarkedOriginalSliceCarrierRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Smooth.Ch27MetricCopy
open CannasHarness.Chapter28ActualMarkedOriginalSliceDimension
open CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Chapter28ActualMarkedHaarSliceForm
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev L := Unit→Circle
abbrev D := CircleProductModel Unit
local notation "IL" => 𝓘(ℝ,D)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace Unit
local instance stockLie : LieGroup IL ∞ L := standardCircleProductLieGroup Unit

def coeff (g : L) : ℂ := g ()
theorem coeff_smooth : ContMDiff IL IC ∞ coeff :=
  (contDiff_apply ℝ ℂ ()).contMDiff.comp (standardCircleProduct_complex_coe_contMDiff Unit)

def ψ : SmoothAction D L ℂ ℂ where
  action g x := coeff g*x
  one x := by simp [coeff]
  mul g h x := by simp [coeff,mul_assoc]
  smooth := (contDiff_fst.mul contDiff_snd).contMDiff.comp
    ((coeff_smooth.comp contMDiff_fst).prodMk_space contMDiff_snd)

theorem fixed (g : L) : ψ.action g (0:ℂ)=0 := mul_zero _

def W₀ : Submodule ℝ ℂ := ⊤
theorem hW (g : L) (w : W₀) :
    fixedTangentRepresentation ψ (0:ℂ) fixed g w.val∈W₀ := by trivial

local notation "Rep" => actualMarkedOriginalSliceRepresentation ψ (0:ℂ) fixed W₀ hW

def rawMinus : L := fun _↦-(1:Circle)
def rawOne : W₀ := ⟨(1:ℂ),trivial⟩
def rawI : W₀ := ⟨Complex.I,trivial⟩

/-- Rotation in the true original plane at the true fixed
origin: the derived native tangent representation is nontrivial. -/
theorem raw_original_half_turn : (Rep rawMinus rawOne).val=(-1:ℂ) := by
  rw [actualMarkedOriginalSliceRepresentation_val]
  let A := (ContinuousLinearMap.mul ℝ ℂ) (coeff rawMinus)
  have h : (mfderiv IC IC (ψ.action rawMinus) (0:ℂ) : ℂ→L[ℝ]ℂ)=A :=
    A.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [h]
  change (((-(1:Circle)):Circle):ℂ)*1=-1
  simp

theorem raw_original_operator_smooth : ContMDiff IL 𝓘(ℝ,W₀→L[ℝ]W₀) ∞
    (fun g : L↦(Rep g).toContinuousLinearMap) :=
  actualMarkedOriginalSliceOperator_contMDiff ψ (0:ℂ) fixed W₀ hW

def planeArea : BilinForm ℝ ℂ where
  toFun u := u.re • Complex.imCLM.toLinearMap-u.im • Complex.reCLM.toLinearMap
  map_add' u v := by
    ext w
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
      Complex.reCLM_apply,Complex.imCLM_apply,Complex.add_re,Complex.add_im,LinearMap.add_apply,smul_eq_mul]
    ring
  map_smul' t u := by
    ext w
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
      Complex.reCLM_apply,Complex.imCLM_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul,RingHom.id_apply]
    ring

theorem planeArea_nd : planeArea.Nondegenerate := by
  constructor
  · intro x hx
    have hI := hx Complex.I
    have h1 := hx 1
    apply Complex.ext
    · simpa [planeArea] using hI
    · simpa [planeArea] using h1
  · intro x hx
    have hI := hx Complex.I
    have h1 := hx 1
    apply Complex.ext
    · simpa [planeArea] using hI
    · simpa [planeArea] using h1

def rawHaar := actualHaarNormalCoord Rep raw_original_operator_smooth.continuous

theorem raw_Haar_original_nonzero_area :
    actualMarkedHaarSliceForm Rep raw_original_operator_smooth.continuous (planeArea.restrict W₀)
      (rawHaar rawOne) (rawHaar rawI)=1 := by
  have h := actualMarkedHaarSliceForm_apply Rep raw_original_operator_smooth.continuous
    (planeArea.restrict W₀) (rawHaar rawOne) (rawHaar rawI)
  rw [h]
  change (planeArea.restrict W₀) (rawHaar.symm (rawHaar rawOne)) (rawHaar.symm (rawHaar rawI))=_
  rw [rawHaar.symm_apply_apply,rawHaar.symm_apply_apply]
  norm_num [planeArea,rawOne,rawI,Complex.I_re,Complex.I_im]

/-- At the genuine fully collapsed one-complex-dimensional
model, the actual dimension balance includes the empty free torus. -/
theorem raw_zero_free_full_active_dimension : finrank ℝ W₀=2 := by
  let O : CircleProductModel Empty→L[ℝ]ℂ := 0
  let T : Submodule ℝ ℂ := ⊥
  have hO : Injective O := fun _ _ _↦Subsingleton.elim _ _
  have hU : O.toLinearMap.range=(⊥:Submodule ℝ ℂ) := LinearMap.range_zero
  have hP : planeArea.orthogonal O.toLinearMap.range=⊤ := by rw [hU]; exact LinearMap.BilinForm.orthogonal_bot
  have h := actualMarkedOriginalSlice_dimension_balance O hO planeArea planeArea_nd W₀ T (by rw [hP,hU]; simp [W₀])
    (by rw [hU]; simp) (by rw [hP]; exact isCompl_bot_top) (by simp [T])
  simpa [Complex.finrank_real_complex] using h

end CannasHarness.MarkedOriginalSliceCarrierRAW

#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceDimension.actualStockPeriodTangent_finrank
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceDimension.actualMarkedOriginalSlice_dimension_balance
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceDimension.actualMarkedOriginalSlice_dimension_of_split
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedOriginalSliceRepresentation
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedOriginalSliceRepresentation_val
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedSliceOperatorRead
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedSliceOperatorRead_eq
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedOriginalSliceOperator_contMDiff
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedOriginalSlice_preserves_form
#print axioms CannasHarness.Chapter28ActualMarkedOriginalSliceAction.actualMarkedOriginalSlice_trivial_implies_ambient
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceRep
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceRep_val
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceRep_inner
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceRep_orbitContinuous
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceForm
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceForm_apply
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceForm_nondegenerate
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceForm_alternating
#print axioms CannasHarness.Chapter28ActualMarkedHaarSliceForm.actualMarkedHaarSliceForm_invariant
#print axioms CannasHarness.MarkedOriginalSliceCarrierRAW.raw_original_half_turn
#print axioms CannasHarness.MarkedOriginalSliceCarrierRAW.raw_original_operator_smooth
#print axioms CannasHarness.MarkedOriginalSliceCarrierRAW.raw_Haar_original_nonzero_area
#print axioms CannasHarness.MarkedOriginalSliceCarrierRAW.raw_zero_free_full_active_dimension
