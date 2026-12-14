import CannasHarness.Chapter16ActualRegularProjectiveHypersurfaceGlobalFS

/-! The global native Fubini–Study pullback agrees, on each whole genuine
original Opens window, with the exact already verified local tensor.
No identification of distinct atlases or scalar renormalization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1900000
noncomputable section
open Set Function TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
  Ch16HW12Log Ch17ActualKahlerProduct Ch17ActualAnalyticPullback
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
@[reducible] local instance instActualRegularProjectiveGlobalFSLocalCompareAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

variable {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
local notation "Z" => Subtype (fun q : Q (n+1) => q ∈ actualHomogeneousProjectiveZero P)
local notation "HC" => 𝓘(ℂ,V n)
local notation "IC" => 𝓘(ℂ,V (n+1))
local notation "HR" => 𝓘(ℝ,V n)
local notation "IR" => 𝓘(ℝ,V (n+1))
variable (h : ActualProjectiveZeroEverywhereAffineRegular P)

/-- Every actual original relative chart for this same equation (not
just the preferred representatives chosen for the atlas) is compatible
with the very same global analytic atlas. -/
theorem actualRegularProjectiveZero_relativeChart_mem_maximalAtlas
    (x : Z) (A : NativeRegularProjectiveZeroWindow P x.val) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    A.localZeroSubtypeChart x.property ∈ IsManifold.maximalAtlas HC ω Z := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  rw [IsManifold.mem_maximalAtlas_iff]
  apply mem_maximalAtlas_iff.mpr
  intro e he
  change e ∈ Set.range (actualRegularProjectiveZeroChartAt P h) at he
  obtain ⟨z,rfl⟩ := he
  let B := actualRegularProjectiveZeroWindowAt P h z
  exact ⟨A.localZeroSubtypeStockTransition_mem_analyticGroupoid B x.property z.property,
    B.localZeroSubtypeStockTransition_mem_analyticGroupoid A z.property x.property⟩

/-- This is the literal previously lifted graph, now proved analytic into
the actual global zero-subtype atlas, on the whole genuine Opens slice. -/
theorem actualRegularProjectiveZero_openParamIntoZero_analytic
    (x : Z) (A : NativeRegularProjectiveZeroWindow P x.val) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    ContMDiff HC HC ω A.localParamIntoZero := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  letI : IsManifold HC ω Z := actualRegularProjectiveZero_isManifold P h
  let e := A.localZeroSubtypeChart x.property
  have he : e ∈ IsManifold.maximalAtlas HC ω Z :=
    actualRegularProjectiveZero_relativeChart_mem_maximalAtlas P h x A
  have heA : ContMDiffOn HC HC ω (e.symm : V n → Z) e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he
  have hs : ContMDiff HC HC ω (fun y : A.localParamOpens => e.symm y.val) := by
    intro y
    apply contMDiffAt_subtype_iff.mpr
    have hy : y.val ∈ e.target := y.property
    exact (heA y.val hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hEq : (fun y : A.localParamOpens => e.symm y.val) = A.localParamIntoZero :=
    funext (fun y => A.localZeroSubtypeChart_inverse_original_param x.property y)
  rw [hEq] at hs
  exact hs

theorem actualRegularProjectiveZero_openParam_real_chain
    (x : Z) (A : NativeRegularProjectiveZeroWindow P x.val) (y : A.localParamOpens) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let U : V n →L[ℝ] V n := mfderiv HR HR A.localParamIntoZero y
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) (A.localParamIntoZero y)
    (mfderiv HR IR A.localParamOnOpens y : V n →L[ℝ] V (n+1)) = D.comp U := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  have hA : ContMDiff HC HC ω A.localParamIntoZero :=
    actualRegularProjectiveZero_openParamIntoZero_analytic P h x A
  have hI : ContMDiff HC IC ω (Subtype.val : Z → Q (n+1)) :=
    actualRegularProjectiveZero_inclusion_analytic P h
  have hAR := ((analyticMap_native_real_smooth hA) y).mdifferentiableAt (by simp)
  have hIR := ((analyticMap_native_real_smooth hI) (A.localParamIntoZero y)).mdifferentiableAt (by simp)
  exact mfderiv_comp y hIR hAR

theorem actualRegularProjectiveZeroNormalizedFSTensor_local_compare
    (x : Z) (A : NativeRegularProjectiveZeroWindow P x.val) (y : A.localParamOpens) (u v : V n) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let U : V n →L[ℝ] V n := mfderiv HR HR A.localParamIntoZero y
    (actualRegularProjectiveZeroNormalizedFSTensor P h).omega (A.localParamIntoZero y) (U u) (U v) =
        (A.localParamNormalizedFSTensor).omega y u v ∧
    (actualRegularProjectiveZeroNormalizedFSTensor P h).hermitian (A.localParamIntoZero y) (U u) (U v) =
        (A.localParamNormalizedFSTensor).hermitian y u v := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  let U : V n →L[ℝ] V n := mfderiv HR HR A.localParamIntoZero y
  let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) (A.localParamIntoZero y)
  let L : V n →L[ℝ] V (n+1) := mfderiv HR IR A.localParamOnOpens y
  have hD : L = D.comp U := actualRegularProjectiveZero_openParam_real_chain P h x A y
  constructor
  · calc
      _ = (hw12ActualNativeProjectiveFSTensor n).omega (A.localParamOnOpens y)
          (D (U u)) (D (U v)) :=
            actualRegularProjectiveZeroNormalizedFSTensor_omega_ambient P h (A.localParamIntoZero y) (U u) (U v)
      _ = (hw12ActualNativeProjectiveFSTensor n).omega (A.localParamOnOpens y) (L u) (L v) := by
        simp only [hD,ContinuousLinearMap.comp_apply]
      _ = _ := (A.localParamNormalizedFSTensor_omega y u v).symm
  · calc
      _ = (hw12ActualNativeProjectiveFSTensor n).hermitian (A.localParamOnOpens y)
          (D (U u)) (D (U v)) :=
            actualRegularProjectiveZeroNormalizedFSTensor_hermitian_ambient P h (A.localParamIntoZero y) (U u) (U v)
      _ = (hw12ActualNativeProjectiveFSTensor n).hermitian (A.localParamOnOpens y) (L u) (L v) := by
        simp only [hD,ContinuousLinearMap.comp_apply]
      _ = _ := (A.localParamNormalizedFSTensor_hermitian y u v).symm

#print axioms actualRegularProjectiveZero_relativeChart_mem_maximalAtlas
#print axioms actualRegularProjectiveZero_openParamIntoZero_analytic
#print axioms actualRegularProjectiveZero_openParam_real_chain
#print axioms actualRegularProjectiveZeroNormalizedFSTensor_local_compare
end CannasHarness.Ch16RegularProjectiveHypersurface
