import CannasHarness.Chapter17ActualHopfCorrectedClockDescent
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! The descended covector is a genuine smooth section of the native
continuous-linear-Hom cotangent bundle of the actual Hopf product.
The signed exterior in each actual chart is the original two-form.
No comparison with singular cohomology or Stokes theorem is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 100000

noncomputable section
open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3NativeTangent
open Smooth.Chapter23NativeAddCircleAtlas
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

abbrev HopfNativeTangent (q : HopfRealProduct) := TangentSpace Iₚ q
abbrev HopfNativeCotangentFiber (q : HopfRealProduct) :=
  HopfNativeTangent q →L[ℝ] (Bundle.Trivial HopfRealProduct ℝ) q
abbrev HopfNativeCotangentTotal := Bundle.TotalSpace HopfClockCovector HopfNativeCotangentFiber
abbrev hopfNativeCotangentModel := hopfRealProductModel.prod (𝓘(ℝ,HopfClockCovector))

def hopfNativeCotangentSection (A : HopfNativeCotangentField) (q : HopfRealProduct) :
    HopfNativeCotangentTotal := ⟨q,A q⟩

theorem hopfActual_preferred_chart_is_clock (q : HopfRealProduct) :
    ∃ (a s : ℝ) (hs : s^2=1),
      chartAt (ModelProd ℝ X3) q = hopfRealProductChart a s hs := by
  classical
  let a : ℝ := Quotient.out q.1
  by_cases hn : q.2 = actualPole 1 actualNorthSign
  · refine ⟨a,-1,actualSouthSign,?_⟩
    change ((actualCircleWindow 1 zero_lt_one (a-1/2)).symm.prod
      (if q.2 = actualPole 1 actualNorthSign then actualSouth else actualNorth)) = _
    rw [if_pos hn]
    rfl
  · refine ⟨a,1,actualNorthSign,?_⟩
    change ((actualCircleWindow 1 zero_lt_one (a-1/2)).symm.prod
      (if q.2 = actualPole 1 actualNorthSign then actualSouth else actualNorth)) = _
    rw [if_neg hn]
    rfl

theorem hopfActual_ext_preferred_chart_inverse (a s : ℝ) (hs : s^2=1) (p : HopfRealProduct)
    (hc : chartAt (ModelProd ℝ X3) p = hopfRealProductChart a s hs) :
    ((extChartAt Iₚ p).symm : HopfClockPlane → HopfRealProduct) = hopfClockSheet s hs := by
  have hmod : (hopfRealProductModel.symm : HopfClockPlane → ModelProd ℝ X3) = (id : HopfClockPlane → HopfClockPlane) := rfl
  rw [extChartAt_coe_symm, hc, hmod, Function.comp_id]
  rfl

theorem hopfActual_native_hom_coordinate_formula (A : HopfNativeCotangentField)
    (a s : ℝ) (hs : s^2=1) (p y : HopfRealProduct)
    (hc : chartAt (ModelProd ℝ X3) p = hopfRealProductChart a s hs)
    (hy : y ∈ (hopfRealProductChart a s hs).source) :
    ContinuousLinearMap.inCoordinates HopfClockPlane HopfNativeTangent ℝ
        (Bundle.Trivial HopfRealProduct ℝ) p y p y (A y) =
      hopfClockNativeCovectorPullback A s hs (hopfClockChartReadout a s hs y) := by
  have hy' : y ∈ (chartAt (ModelProd ℝ X3) p).source := by rwa [hc]
  let z := hopfClockChartReadout a s hs y
  have hpoint : hopfClockSheet s hs z = y := (hopfRealProductChart a s hs).left_inv hy
  have hread : (extChartAt Iₚ p : HopfRealProduct → HopfClockPlane) =
      hopfClockChartReadout a s hs := by
    change ((chartAt (ModelProd ℝ X3) p).extend Iₚ : HopfRealProduct → HopfClockPlane) = _
    rw [hc]
    rfl
  have hT : (trivializationAt HopfClockPlane HopfNativeTangent p).symmL ℝ y =
      hopfClockTangent s hs z := by
    rw [TangentBundle.symmL_trivializationAt (I := Iₚ) hy',
      hopfRealProductModel.range_eq_univ,mfderivWithin_univ,hread,hopfActual_ext_preferred_chart_inverse a s hs p hc]
    rfl
  let readA (q : HopfRealProduct) : HopfClockCovector := A q
  have hA := congrArg readA hpoint
  simp only [ContinuousLinearMap.inCoordinates,Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,hT,ContinuousLinearMap.id_comp]
  change (readA y).comp (hopfClockTangent s hs z) =
    (readA (hopfClockSheet s hs z)).comp (hopfClockTangent s hs z)
  rw [hA]

/-- The genuine native bundle smoothness follows from the proven equality
in the preferred real chart; the topology is not assigned from the
chosen quotient representatives. -/
theorem hopfActual_native_covector_smooth_of_clock_pullbacks
    (A : HopfNativeCotangentField)
    (hA : ∀ (s : ℝ) (hs : s^2=1), ContDiff ℝ ∞ (hopfClockNativeCovectorPullback A s hs)) :
    ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A) := by
  intro p
  obtain ⟨a,s,hs,hc⟩ := hopfActual_preferred_chart_is_clock p
  have hp : p ∈ (hopfRealProductChart a s hs).source := hc ▸ mem_chart_source _ p
  refine (contMDiffAt_hom_bundle (F₁ := HopfClockPlane) (E₁ := HopfNativeTangent)
    (F₂ := ℝ) (E₂ := Bundle.Trivial HopfRealProduct ℝ) (IB := Iₚ) (IM := Iₚ) (n := ∞)
    (hopfNativeCotangentSection A)).2 ⟨contMDiffAt_id,?_⟩
  have hlocal : ContMDiffAt Iₚ (𝓘(ℝ,HopfClockCovector)) ∞
      (fun y => hopfClockNativeCovectorPullback A s hs (hopfClockChartReadout a s hs y)) p :=
    (hA s hs).contDiffAt.contMDiffAt.comp p (hopfClockChartReadout_contMDiffAt a s hs hp)
  change ContMDiffAt Iₚ (𝓘(ℝ,HopfClockCovector)) ∞
    (fun y => ContinuousLinearMap.inCoordinates HopfClockPlane HopfNativeTangent ℝ
      (Bundle.Trivial HopfRealProduct ℝ) p y p y (A y)) p
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(hopfRealProductChart a s hs).open_source.mem_nhds hp] with y hy
  exact hopfActual_native_hom_coordinate_formula A a s hs p y hc hy

theorem hopfActual_closed_twoTensor_has_native_smooth_primitive
    (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ A : HopfNativeCotangentField,
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A) ∧
      ∀ (s : ℝ) (hs : s^2=1),
        hopfClockSignedExteriorOne (hopfClockNativeCovectorPullback A s hs) =
          hopfClockPullback Ω s hs := by
  obtain ⟨P,f,_,hf,hExt⟩ := hopfActual_has_compatible_corrected_chart_inputs Ω hN hS hk hcN hcS
  have hF : ∀ (s : ℝ) (hs : s^2=1), ContDiff ℝ ∞ (hopfClockPullback Ω s hs) := by
    intro s hs
    rcases sq_eq_one_iff.mp hs with h|h
    · subst s; exact hN
    · subst s; exact hS
  let F := hopfActualCorrectedCovectorFamily Ω P f
  let A := hopfClockNativeCovectorOfFamily F
  have hPull : ∀ (s : ℝ) (hs : s^2=1), hopfClockNativeCovectorPullback A s hs = F s hs :=
    hopfClockNativeCovectorOfFamily_true_pullback F (hopfActualCorrectedCovectorFamily_cocycle Ω P f hF)
  refine ⟨A,hopfActual_native_covector_smooth_of_clock_pullbacks A ?_,?_⟩
  · intro s hs
    rw [hPull s hs]
    exact hopfClockCorrectedOne_contDiff (hF s hs) (P.chart_smooth s hs) (hf s hs).1
  · intro s hs
    rw [hPull s hs]
    exact hExt s hs

#print axioms hopfActual_preferred_chart_is_clock
#print axioms hopfActual_ext_preferred_chart_inverse
#print axioms hopfActual_native_hom_coordinate_formula
#print axioms hopfActual_native_covector_smooth_of_clock_pullbacks
#print axioms hopfActual_closed_twoTensor_has_native_smooth_primitive

end CannasHarness.Ch17ActualHopf
