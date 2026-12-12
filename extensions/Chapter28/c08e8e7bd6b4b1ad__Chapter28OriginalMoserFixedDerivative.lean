import CannasHarness.Chapter28OriginalMoserPullbackConstancy

/-! The actual fixed-point derivative: the original primitive has zero
first jet, so the actual Moser field has zero spatial first jet; the
actual flow therefore has identity spatial derivative at the fixed point. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalMoserFixedDerivative
open CannasHarness.Smooth
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28InvariantRadialPrimitive
open CannasHarness.Chapter28NativeInvariantMoserField
open CannasHarness.Chapter28OriginalInvariantMoserPackage
open CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Chapter28OriginalEquivariantMoserFlow
open CannasHarness.Chapter28ActualFlowTwoFormVariation
open CannasHarness.Smooth.Ch10GrayCoordinateVariationRepair
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual original Moser field has ZERO spatial first derivative
at the fixed origin; no field-jet premise is assumed. -/
theorem actualMoserVector_spatial_first_jet
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (P : ActualInvariantMoserPackage ψ η p hp) (t : ℝ) (ht : t ∈ clockWindow) :
    HasFDerivAt (fun x : E ↦ nativeMoserVector (modelCoefficient P.model) (t,x)) (0 : E →L[ℝ] E) 0 := by
  let W := modelCoefficient P.model
  let X := nativeMoserVector W
  have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hTime : t ∈ Icc (-1 : ℝ) 2 := ⟨ht'.1.le,ht'.2.le⟩
  have hIn : HasFDerivAt (fun z : E ↦ (t,z)) (ContinuousLinearMap.inr ℝ ℝ E) 0 := hasFDerivAt_prodMk_right t 0
  have hW := P.model.coefficient_smooth.mono P.subset_chart
  have hBJoint := (((pencilFlat_smooth W hW) (t,0) ⟨mem_univ _,P.origin_mem⟩).contDiffAt
    ((isOpen_univ.prod P.domain_open).mem_nhds ⟨mem_univ _,P.origin_mem⟩)).differentiableAt (by simp)
  have hXJoint := ((P.vector_smooth (t,0) ⟨ht',P.origin_mem⟩).contDiffAt
    ((isOpen_Ioo.prod P.domain_open).mem_nhds ⟨ht',P.origin_mem⟩)).differentiableAt (by simp)
  have hBS : DifferentiableAt ℝ (fun z : E ↦ pencilFlat W (t,z)) 0 :=
    (HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := ℝ × E) (G := BilinearForm E) 0 hBJoint.hasFDerivAt hIn).differentiableAt
  have hXS : DifferentiableAt ℝ (fun z : E ↦ X (t,z)) 0 := (hXJoint.hasFDerivAt.comp 0 hIn).differentiableAt
  have hEq : (fun z : E ↦ -invariantPrimitive W z) =ᶠ[𝓝 (0 : E)]
      fun z ↦ pencilFlat W (t,z) (X (t,z)) := by
    filter_upwards [P.domain_open.mem_nhds P.origin_mem] with z hz
    exact (nativeMoserVector_equation W (t,z) (P.regular (t,z) ⟨hTime,hz⟩)).symm
  have hDer := ((hBS.hasFDerivAt.clm_apply hXS.hasFDerivAt).congr_of_eventuallyEq hEq).unique
    P.primitive_first_jet.neg
  have hX0 : X (t,0) = 0 := P.vector_center t
  have hComp : (pencilFlat W (t,0)).comp (fderiv ℝ (fun z : E ↦ X (t,z)) 0) = 0 := by
    simpa only [hX0,map_zero,add_zero,neg_zero] using hDer
  have hZero : fderiv ℝ (fun z : E ↦ X (t,z)) 0 = 0 := by
    ext v
    apply (P.regular (t,0) ⟨hTime,P.origin_mem⟩).1
    have hh := congrArg (fun L : E →L[ℝ] Dual E ↦ L v) hComp
    simpa only [comp_apply,zero_apply,map_zero] using hh
  rw [← hZero]
  exact hXS.hasFDerivAt

/-- Zero joint spatial directional derivative is derived from the
actual slice first jet and the actual time-space smooth field. -/
theorem actualMoserVector_joint_spatial_zero
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (P : ActualInvariantMoserPackage ψ η p hp) (t : ℝ) (ht : t ∈ clockWindow) (v : E) :
    fderiv ℝ (nativeMoserVector (modelCoefficient P.model)) (t,0) (0,v) = 0 := by
  have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hX := ((P.vector_smooth (t,0) ⟨ht',P.origin_mem⟩).contDiffAt
    ((isOpen_Ioo.prod P.domain_open).mem_nhds ⟨ht',P.origin_mem⟩)).differentiableAt (by simp)
  have H := (hX.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right t (0 : E))).unique
    (actualMoserVector_spatial_first_jet P t ht)
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) H

/-- ACTUAL identity derivative at the fixed point for every time in the
common open window, proved from the true spatial variational equation. -/
theorem actualTimeMap_fixed_derivative_identity
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (C : ActualOriginalEquivariantMoserFlow ψ η p hp) (t : ℝ) (ht : t ∈ openWindow) :
    HasFDerivAt (fun x : E ↦ actualTimeMap C.localFlow (t,x)) (ContinuousLinearMap.id ℝ E) 0 := by
  have hVar (v : E) (s : ℝ) (hs : s ∈ openWindow) :
      HasDerivAt (fun u : ℝ ↦ dx (actualTimeMap C.localFlow) (u,0) v) 0 s := by
    have hsClock := closedWindow_subset_clockWindow (Ioo_subset_Icc_self hs)
    have hs' : s ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hX := ((C.package.vector_smooth (s,0) ⟨hs',C.package.origin_mem⟩).contDiffAt
      ((isOpen_Ioo.prod C.package.domain_open).mem_nhds ⟨hs',C.package.origin_mem⟩)).differentiableAt (by simp)
    have hF0 := actualTimeMap_center C.localFlow s hs
    have hX' : DifferentiableAt ℝ (nativeMoserVector (modelCoefficient C.package.model))
        (s,actualTimeMap C.localFlow (s,0)) := by
      rw [hF0]
      exact hX
    have H := actualTimeMap_spatialVariation C.localFlow hs C.localFlow.domain_zero hX' v
    apply H.congr_deriv
    rw [hF0]
    exact actualMoserVector_joint_spatial_zero C.package s hsClock _
  have hDX (v : E) : dx (actualTimeMap C.localFlow) (t,0) v = v := by
    have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1/4 : ℝ) (5/4)).isPreconnected
      (fun s hs ↦ (hVar v s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hVar v s hs).deriv) ht (show (0 : ℝ) ∈ openWindow from ⟨by norm_num,by norm_num⟩)
    change dx (actualTimeMap C.localFlow) (t,0) v = dx (actualTimeMap C.localFlow) (0,0) v at he
    rw [he,dx_eq_slice (actualTimeMap C.localFlow) (actualTimeMap_smooth C.localFlow)]
    have hi : (fun x : E ↦ actualTimeMap C.localFlow (0,x)) = id :=
      funext (actualTimeMap_initial C.localFlow)
    rw [hi,fderiv_id]
    rfl
  have hF : DifferentiableAt ℝ (fun x : E ↦ actualTimeMap C.localFlow (t,x)) 0 :=
    (((actualTimeMap_smooth C.localFlow).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) 0
  have hD : fderiv ℝ (fun x : E ↦ actualTimeMap C.localFlow (t,x)) 0 = ContinuousLinearMap.id ℝ E := by
    ext v
    exact (dx_eq_slice (actualTimeMap C.localFlow) (actualTimeMap_smooth C.localFlow) t 0 v).symm.trans (hDX v)
  rw [← hD]
  exact hF.hasFDerivAt

end CannasHarness.Chapter28OriginalMoserFixedDerivative
