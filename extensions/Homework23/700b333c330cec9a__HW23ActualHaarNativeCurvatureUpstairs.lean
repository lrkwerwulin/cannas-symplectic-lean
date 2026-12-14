import CannasHarness.HW23ActualHaarNativeConnectionForm
import CannasHarness.HW23NativeCartanComponentsSquare
import CannasHarness.HW23ActualBasicExteriorOrbitFibres

/-! The true differential of the actual Haar connection is basic.
The only Cartan identities used are the already verified identities for
this identical native action and its literal exterior differentiation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

omit [T2Space M] in
theorem hw23ActualCartanOrdinary_one
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) :
    actualCartanOrdinary M h 1 = 0 := by
  let d := actualCartanOrdinary M h
  have hOne : (1 : Forms) ∈ Pure 0 := by
    intro p
    change (1 : EA (Module.Dual ℝ (TangentSpace IM p))) ∈ ⋀[ℝ]^0 _
    unfold exteriorPower
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  have hm := nativeOrdinaryD_super M (circleRotation_C2_of_nativeTime M h) hOne hOne
  change d (1*1) = d 1 * 1 + (-1:ℝ)^0 • (1 * d 1) at hm
  have hf : d 1 = d 1 + d 1 := by
    simpa only [one_mul,mul_one,pow_zero,one_smul] using hm
  change d 1 = 0
  exact (add_left_cancel ((add_zero (d 1)).trans hf)).symm

def hw23ActualHaarCurvatureUpstairs
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Pure 2 :=
  ⟨actualCartanOrdinary M (hw23StockCircle_time_smooth act) (hw23ActualHaarNativeOne act G free).val,
    nativeOrdinaryD_degree M (circleRotation_C2_of_nativeTime M (hw23StockCircle_time_smooth act))
      (hw23ActualHaarNativeOne act G free).property⟩

theorem hw23ActualHaarCurvatureUpstairs_eq_d
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    (hw23ActualHaarCurvatureUpstairs act G free).val.val =
      nativeExteriorDerivative M 1 (hw23ActualHaarNativeOne act G free).val.val := by
  let a := hw23ActualHaarNativeOne act G free
  let hR := circleRotation_C2_of_nativeTime M (hw23StockCircle_time_smooth act)
  exact congrArg Subtype.val (nativeOrdinaryD_eq_sameDegree M hR 1 a.val a.property)

theorem hw23ActualHaarCurvatureUpstairs_horizontal
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    hw23OriginalHorizontal (hw23ActualHaarCurvatureUpstairs act G free) := by
  let h := hw23StockCircle_time_smooth act
  let a := hw23ActualHaarNativeOne act G free
  let b := hw23ActualHaarCurvatureUpstairs act G free
  have hi : actualCartanContraction M h a.val = 1 := hw23ActualHaarNativeOne_insert act G free
  have hM := actualCartanMixed_anticommute M h a.val
  rw [hi,hw23ActualCartanOrdinary_one h] at hM
  have hz : actualCartanContraction M h b.val = 0 := neg_eq_zero.mp hM.symm
  apply (hw23OriginalHorizontal_iff_insert b).mpr
  intro p
  exact congrArg (fun c : Forms => c.val p) hz

theorem hw23ActualHaarCurvatureUpstairs_closed
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    nativeExteriorDerivative M 2 (hw23ActualHaarCurvatureUpstairs act G free).val.val = 0 := by
  let h := hw23StockCircle_time_smooth act
  let r := circleRotation_C2_of_nativeTime M h
  let a := hw23ActualHaarNativeOne act G free
  let b := hw23ActualHaarCurvatureUpstairs act G free
  have hs := actualCartanOrdinary_square_full M h a.val
  change nativeOrdinaryD M r b.val = 0 at hs
  rw [nativeOrdinaryD_eq_sameDegree M r 2 b.val b.property] at hs
  exact congrArg Subtype.val hs

#print axioms hw23ActualCartanOrdinary_one
#print axioms hw23ActualHaarCurvatureUpstairs_eq_d
#print axioms hw23ActualHaarCurvatureUpstairs_horizontal
#print axioms hw23ActualHaarCurvatureUpstairs_closed

end CannasHarness.HW23
