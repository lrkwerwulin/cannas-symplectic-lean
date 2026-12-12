import CannasHarness.Chapter28ActualMarkedOriginalMoserFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.Structures
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric Manifold Bundle
open scoped Manifold ContDiff
namespace RawActualMarkedNativeSupportedFlow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27NativeCompactFlow
open CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff
open CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension
open CannasHarness.Chapter28ActualNativeMarkedCompactFlow
open CannasHarness.Chapter28ActualNativeMarkedFlowPlateau

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ((IR).prod (IR))
local notation "IE" => 𝓘(ℝ,ℝ×ℝ)
local instance rawCharts : ChartedSpace (ℝ×ℝ) (ℝ×ℝ) := prodChartedSpace ℝ ℝ ℝ ℝ
local instance rawSmooth : IsManifold IE ∞ (ℝ×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IR) (I':=IR) (n:=∞) ℝ ℝ

def velocity (_s _x : ℝ) : ℝ := 1
def spaceBump : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
def weight (q : ℝ×ℝ) : ℝ := spaceBump q.1*actualMarkedClockBump q.2

theorem weightSmooth : ContMDiff IP IR ∞ weight :=
  (spaceBump.contDiff.contMDiff.comp contMDiff_fst).mul
    (actualMarkedClockBump.contDiff.contMDiff.comp contMDiff_snd)

theorem weightCompact : IsCompact (tsupport weight) := by
  let K := closedBall (0:ℝ) spaceBump.rOut ×ˢ closedBall (1/2:ℝ) actualMarkedClockBump.rOut
  apply ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _) : IsCompact K).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
  intro q hq
  have h0 : q.1∈tsupport spaceBump := subset_closure (show spaceBump q.1≠0 from
    fun h↦hq (by simp [weight,h]))
  have h1 : q.2∈tsupport actualMarkedClockBump := subset_closure (show actualMarkedClockBump q.2≠0 from
    fun h↦hq (by simp [weight,h]))
  rw [spaceBump.tsupport_eq] at h0
  rw [actualMarkedClockBump.tsupport_eq] at h1
  exact ⟨h0,h1⟩

theorem velocitySmooth :
    ContMDiffOn IP (IR).tangent ∞
      (fun q : ℝ×ℝ↦(⟨q.1,velocity q.2 q.1⟩ : TangentBundle IR ℝ)) univ := by
  let g : ℝ→ModelProd ℝ ℝ := fun x↦(x,1)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR ((IR).prod (IR)) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  have he : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have h : ContMDiff IP IR ∞ (Prod.fst : ℝ×ℝ→ℝ) := contMDiff_fst
  exact ((he.comp hg).comp h).contMDiffOn

def V : SmoothVectorField (ℝ×ℝ) (ℝ×ℝ) :=
  actualNativeMarkedSupportedSuspension velocity univ isOpen_univ velocitySmooth weight weightSmooth
    (subset_univ _)

theorem weightOneOnStrip (x t : ℝ) (hx : |x|<2) (ht : t∈Ioo (-1/4:ℝ) (5/4)) :
    weight (x,t)=1 := by
  have hs : x∈closedBall (0:ℝ) spaceBump.rIn := by
    change dist x (0:ℝ)≤2
    rw [Real.dist_eq,sub_zero]
    exact hx.le
  rw [weight,spaceBump.one_of_mem_closedBall hs,actualMarkedClockBump_one t (Ioo_subset_Icc_self ht),one_mul]

theorem raw_flow_moves_in_both_coordinates (F : ActualNativeCompleteFlow V) :
    ∀ t∈Ioo (-1/4:ℝ) (5/4), F.eval (((0:ℝ),(0:ℝ)),t)=(t,t) := by
  let line : ℝ→ℝ×ℝ := fun t↦(t,t)
  have hl : IsMIntegralCurveOn (I:=IE) line V.atPoint (Ioo (-1/4:ℝ) (5/4)) := by
    intro t ht
    have hφ : HasMFDerivAt IR IR (id : ℝ→ℝ) t (1:ℝ→L[ℝ]ℝ) :=
      (hasFDerivAt_id (𝕜:=ℝ) t).hasMFDerivAt
    have he : HasMFDerivAt IR IP line t ((1:ℝ→L[ℝ]ℝ).prod 1) := hφ.prodMk hφ
    have hw : weight (line t)=1 := weightOneOnStrip t t (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) ht
    have hh : (show ℝ×ℝ from V.atPoint (line t))=(1,1) := by
      change weight (line t) • (velocity t t,(1:ℝ))=(1,1)
      rw [hw,one_smul]
      rfl
    have hD : ((1:ℝ→L[ℝ]ℝ).prod 1)=
        (1:ℝ→L[ℝ]ℝ).smulRight (show ℝ×ℝ from V.atPoint (line t)) := by
      rw [hh]
      apply ContinuousLinearMap.ext
      intro w
      change (w,w)=w • ((1:ℝ),(1:ℝ))
      simp
    rw [modelWithCornersSelf_prod]
    exact (hD ▸ he).hasMFDerivWithinAt
  have hF := (F.derivative ((0:ℝ),(0:ℝ))).isMIntegralCurveOn (Ioo (-1/4:ℝ) (5/4))
  exact actual_native_flow_eq_on_interval V _ line (-1/4) (5/4) 0 ⟨by norm_num,by norm_num⟩
    hF hl (F.zero _)

/-- Actual positive flow time solves the genuinely nonzero field
and reaches (1,1) in the original space-time coordinates. -/
theorem raw_nonzero_complete_flow :
    ∃ F : ActualNativeCompleteFlow V, ContMDiff ((IE).prod IR) IE ∞ F.eval ∧
      F.eval (((0:ℝ),(0:ℝ)),1)=((1:ℝ),(1:ℝ)) := by
  obtain ⟨F,hF⟩ := exists_actualNativeMarkedCompactFlow velocity univ isOpen_univ velocitySmooth
    weight weightSmooth (subset_univ _) weightCompact
  exact ⟨F,hF,raw_flow_moves_in_both_coordinates F 1 ⟨by norm_num,by norm_num⟩⟩

/-- An actual common open set of initial points stays in the same
true spacetime plateau all the way through the closed time strip. -/
theorem raw_common_open_actual_trajectory :
    ∃ F : ActualNativeCompleteFlow V,
      let D : Set ℝ := {x | ∀ s∈Icc (0:ℝ) 1,
        F.eval ((x,0),s)∈Ioo (-2:ℝ) 2 ×ˢ Ioo (-1/4:ℝ) (5/4)}
      IsOpen D ∧ (0:ℝ)∈D := by
  obtain ⟨F,_,_⟩ := raw_nonzero_complete_flow
  let f : ℝ×ℝ→ℝ×ℝ := fun q↦F.eval ((q.1,0),q.2)
  have hf : Continuous f :=
    F.joint.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  refine ⟨F,isOpen_actualNativeMarkedFlowCommonDomain f hf _ (isOpen_Ioo.prod isOpen_Ioo)
    _ isCompact_Icc,?_⟩
  intro s hs
  have hst : s∈Ioo (-1/4:ℝ) (5/4) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  change F.eval (((0:ℝ),(0:ℝ)),s)∈Ioo (-2:ℝ) 2 ×ˢ Ioo (-1/4:ℝ) (5/4)
  rw [raw_flow_moves_in_both_coordinates F s hst]
  exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hst⟩

end RawActualMarkedNativeSupportedFlow

#print axioms CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension.actualNativeMarkedClockLift_jet
#print axioms CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension.actualNativeMarkedSupportedSuspension
#print axioms CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension.actualNativeMarkedSupportedSuspension_compact
#print axioms CannasHarness.Chapter28ActualNativeMarkedSupportedSuspension.actualNativeMarkedSupportedSuspension_covariant
#print axioms CannasHarness.Chapter28ActualNativeMarkedCompactFlow.actualNativeCompleteFlow_commutes_smooth_map
#print axioms CannasHarness.Chapter28ActualNativeMarkedCompactFlow.exists_actualNativeMarkedCompactFlow
#print axioms CannasHarness.Chapter28ActualNativeMarkedCompactFlow.actualNativeMarkedCompactFlow_covariant
#print axioms CannasHarness.Chapter28ActualNativeMarkedCompactFlow.actualNativeMarkedCompactFlow_fixed_clock_line
#print axioms CannasHarness.Chapter28ActualNativeMarkedFlowPlateau.isOpen_actualNativeMarkedFlowCommonDomain
#print axioms CannasHarness.Chapter28ActualNativeMarkedFlowPlateau.actualNativeMarkedFlowCommonDomain_covariant
#print axioms CannasHarness.Chapter28ActualNativeMarkedFlowPlateau.actualNativeMarkedCompactFlow_clock_deriv
#print axioms CannasHarness.Chapter28ActualNativeMarkedFlowPlateau.actualNativeMarkedCompactFlow_spatial_jet
#print axioms CannasHarness.Chapter28ActualNativeMarkedFlowPlateau.actualNativeMarkedCompactFlow_onPlateau
#print axioms CannasHarness.Chapter28ActualMarkedOriginalMoserFlow.actualMarkedRho_symm_mapsTo
#print axioms CannasHarness.Chapter28ActualMarkedOriginalMoserFlow.actualMarkedRhoDiffeomorph
#print axioms CannasHarness.Chapter28ActualMarkedOriginalMoserFlow.actualMarkedRhoDiffeomorph_apply
#print axioms CannasHarness.Chapter28ActualMarkedOriginalMoserFlow.exists_actualMarkedOriginalMoserLocalFlow
#print axioms RawActualMarkedNativeSupportedFlow.raw_flow_moves_in_both_coordinates
#print axioms RawActualMarkedNativeSupportedFlow.raw_nonzero_complete_flow
#print axioms RawActualMarkedNativeSupportedFlow.raw_common_open_actual_trajectory
