import CannasHarness.Chapter28ActualBalancedKernelTangent
import CannasHarness.Chapter06LocalFormTransport

/-! A genuine open-window cylinder in original balanced geometry,
with joint C∞ and exact time/spatial native differentials. Restricted
continuity is not substituted for spatial or joint smoothness; H is
still only the actual topological stabilizer, with no assumed atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBalancedChartCylinder
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualCouplingTwoFormSymmetry
open CannasHarness.Chapter28ActualKernelSliceCurve
open CannasHarness.Chapter28ActualBalancedKernelTangent
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "ID" => 𝓘(ℝ,D)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "IS" => 𝓘(ℝ,Fiber)
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,ℝ×X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((ID).prod IS) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual parameter part of the unchanged native product chart. -/
theorem actualInverseChart_parameter (z₀ : G×Fiber) (y : X) :
    ((chartAt X z₀).symm y).2 = y.2 := by
  change (chartAt Fiber z₀.2).symm y.2 = y.2
  rw [chartAt_self_eq]
  rfl

/-- Actual balanced full-H source curve, composed with the genuine
inverse source chart, not a separately supplied cylinder map. -/
def actualBalancedChartCylinder (b : K) (z₀ : G×Fiber) (q : ℝ×X) : G×Fiber :=
  actualBalancedKernelCurve F W hW b ((chartAt X z₀).symm q.2) q.1

/-- Genuine open time/chart domain; only this window is used. -/
def actualBalancedChartCylinderDomain (b : K) (z₀ : G×Fiber) : Set (ℝ×X) :=
  actualKernelCurveTimeWindow F b ×ˢ (chartAt X z₀).target

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Constructed open source region for actual joint smoothness. -/
theorem actualBalancedChartCylinderDomain_open (b : K) (z₀ : G×Fiber) :
    IsOpen (actualBalancedChartCylinderDomain F W b z₀) :=
  (actualKernelCurveTimeWindow_open F b).prod (chartAt X z₀).open_target

/-- True C∞ of the actual cylinder, jointly in time and every native
source coordinate. No smoothness across the fallback seam is claimed. -/
theorem actualBalancedChartCylinder_smoothOn (b : K) (z₀ : G×Fiber) :
    ContMDiffOn J IX ∞ (actualBalancedChartCylinder F W hW b z₀)
      (actualBalancedChartCylinderDomain F W b z₀) := by
  let c := chartAt X z₀
  let U := actualKernelCurveTimeWindow F b
  let S : Set (ℝ×X) := U ×ˢ c.target
  have hProjection : ContMDiff IX ID ∞ (Prod.fst : G×Fiber → G) := by
    convert! (contMDiff_fst : ContMDiff ((ID).prod IS) ID ∞ (Prod.fst : G×Fiber → G)) using 1
    exact modelWithCornersSelf_prod
  have hC : ContMDiffOn IX IX ∞ c.symm c.target := contMDiffOn_chart_symm
  have hChartGroup : ContMDiffOn IX ID ∞ (fun y : X ↦ (c.symm y).1) c.target :=
    hProjection.comp_contMDiffOn hC
  have hSnd : ContMDiffOn J IX ∞ (Prod.snd : ℝ×X → X) S := contDiff_snd.contMDiff.contMDiffOn
  have hFst : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ×X → ℝ) S := contDiff_fst.contMDiff.contMDiffOn
  have hGChart : ContMDiffOn J ID ∞ (fun q : ℝ×X ↦ (c.symm q.2).1) S :=
    hChartGroup.comp hSnd (fun _ hq ↦ hq.2)
  have hGamma : ContMDiffOn J ID ∞ (fun q : ℝ×X ↦ (actualKernelStabilizerCurve F b q.1).val) S :=
    (actualKernelCurve_smoothOn_window F b).comp hFst (fun _ hq ↦ hq.1)
  have hInv : ContMDiffOn J ID ∞ (fun q : ℝ×X ↦ (actualKernelStabilizerCurve F b q.1).val⁻¹) S :=
    (contMDiff_inv ID ∞).comp_contMDiffOn hGamma
  have hGroup : ContMDiffOn J ID ∞ (fun q : ℝ×X ↦
      (c.symm q.2).1*(actualKernelStabilizerCurve F b q.1).val⁻¹) S := hGChart.mul hInv
  have hR : ContDiffOn ℝ ∞ (fun q : ℝ×X ↦ actualSliceIsotropy W hW (actualKernelStabilizerCurve F b q.1)) S :=
    (actualSliceFamily_smoothOn W hW _ U (actualKernelCurve_smoothOn_window F b)).comp
      contDiffOn_fst (fun _ hq ↦ hq.1)
  have hEll : ContDiff ℝ ∞ (fun q : ℝ×X ↦ q.2.2.1) := by fun_prop
  have hWCoord : ContDiff ℝ ∞ (fun q : ℝ×X ↦ q.2.2.2) := by fun_prop
  have hParam : ContDiffOn ℝ ∞ (fun q : ℝ×X ↦
      (q.2.2.1,actualSliceIsotropy W hW (actualKernelStabilizerCurve F b q.1) q.2.2.2)) S :=
    hEll.contDiffOn.prodMk (hR.clm_apply hWCoord.contDiffOn)
  have hBoth := hGroup.prodMk hParam.contMDiffOn
  have hFun : actualBalancedChartCylinder F W hW b z₀ = (fun q : ℝ×X ↦
      ((c.symm q.2).1*(actualKernelStabilizerCurve F b q.1).val⁻¹,
       (q.2.2.1,actualSliceIsotropy W hW (actualKernelStabilizerCurve F b q.1) q.2.2.2))) := by
    funext q
    change ((c.symm q.2).1*(actualKernelStabilizerCurve F b q.1).val⁻¹,
      actualBalancedFiberMap W hW (actualKernelStabilizerCurve F b q.1) (c.symm q.2).2) = _
    rw [actualInverseChart_parameter (ψ := ψ) (p := p) W z₀ q.2]
    rfl
  rw [hFun]
  convert! hBoth using 1
  exact modelWithCornersSelf_prod

/-- The cylinder's actual time jet is the actual full-H balanced native
tangent tuple, proved by native chain rule along a real embedding. -/
theorem actualBalancedChartCylinder_time (b : K) (z₀ : G×Fiber) (y : X)
    (hy : y ∈ (chartAt X z₀).target) :
    (mfderiv J IX (actualBalancedChartCylinder F W hW b z₀) (0,y) : (ℝ×X) →L[ℝ] X) (1,0) =
      actualBalancedKernelTangent F W hW b ((chartAt X z₀).symm y) := by
  let S := actualBalancedChartCylinderDomain F W b z₀
  have hz : ((0 : ℝ),y) ∈ S := ⟨actualKernelCurveTimeWindow_zero F b,hy⟩
  have hF := ((actualBalancedChartCylinder_smoothOn F W hW b z₀) (0,y) hz).contMDiffAt
    ((actualBalancedChartCylinderDomain_open F W b z₀).mem_nhds hz)
  let j : ℝ → ℝ×X := fun t ↦ (t,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ X) (0 : ℝ) := hasFDerivAt_prodMk_left 0 y
  have hjN : DifferentiableAt ℝ j (0 : ℝ) := by
    convert! hj.differentiableAt using 1
  have hjM : MDifferentiableAt 𝓘(ℝ,ℝ) J j 0 := hjN.mdifferentiableAt
  have hJJet : (mfderiv 𝓘(ℝ,ℝ) J j 0 : ℝ →L[ℝ] (ℝ×X)) = ContinuousLinearMap.inl ℝ ℝ X := by
    rw [mfderiv_eq_fderiv]
    convert! hj.fderiv using 1
  have hC := mfderiv_comp (0 : ℝ) (hF.mdifferentiableAt (by simp)) hjM
  change (mfderiv 𝓘(ℝ,ℝ) IX (actualBalancedKernelCurve F W hW b ((chartAt X z₀).symm y)) 0 : ℝ →L[ℝ] X) =
    (mfderiv J IX (actualBalancedChartCylinder F W hW b z₀) (0,y)).comp (mfderiv 𝓘(ℝ,ℝ) J j 0) at hC
  rw [hJJet] at hC
  have hValue := congrArg (fun L : ℝ →L[ℝ] X ↦ L (1 : ℝ)) hC
  exact hValue.symm.trans (actualBalancedKernelCurve_native_jet F W hW b ((chartAt X z₀).symm y))

/-- Exact actual native spatial chain rule on the true open window,
not an assumed derivative matching between two supplied maps. -/
theorem actualBalancedChartCylinder_spatial (b : K) (z₀ : G×Fiber) (t : ℝ)
    (ht : t ∈ actualKernelCurveTimeWindow F b) (y : X) (hy : y ∈ (chartAt X z₀).target) (v : X) :
    (mfderiv J IX (actualBalancedChartCylinder F W hW b z₀) (t,y) : (ℝ×X) →L[ℝ] X) (0,v) =
      (mfderiv IX IX (actualBalancedSourceMap W hW (actualKernelStabilizerCurve F b t))
        ((chartAt X z₀).symm y)) (mfderiv IX IX (chartAt X z₀).symm y v) := by
  let c := chartAt X z₀
  let S := actualBalancedChartCylinderDomain F W b z₀
  have hz : (t,y) ∈ S := ⟨ht,hy⟩
  have hF := ((actualBalancedChartCylinder_smoothOn F W hW b z₀) (t,y) hz).contMDiffAt
    ((actualBalancedChartCylinderDomain_open F W b z₀).mem_nhds hz)
  let j : X → ℝ×X := fun x ↦ (t,x)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ X) y := hasFDerivAt_prodMk_right t y
  have hjN : DifferentiableAt ℝ j y := by
    convert! hj.differentiableAt using 1
  have hjM : MDifferentiableAt IX J j y := hjN.mdifferentiableAt
  have hJJet : (mfderiv IX J j y : X →L[ℝ] (ℝ×X)) = ContinuousLinearMap.inr ℝ ℝ X := by
    rw [mfderiv_eq_fderiv]
    convert! hj.fderiv using 1
  have hFirst := mfderiv_comp y (hF.mdifferentiableAt (by simp)) hjM
  have hChart : MDifferentiableAt IX IX c.symm y :=
    ((contMDiffOn_chart_symm (I := IX) (n := ∞) y hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hSecond := mfderiv_comp y
    ((actualBalancedSourceMap_smooth W hW (actualKernelStabilizerCurve F b t)).contMDiffAt.mdifferentiableAt (by simp)) hChart
  change (mfderiv IX IX ((actualBalancedSourceMap W hW (actualKernelStabilizerCurve F b t)) ∘ c.symm) y : X →L[ℝ] X) =
    (mfderiv J IX (actualBalancedChartCylinder F W hW b z₀) (t,y)).comp (mfderiv IX J j y) at hFirst
  rw [hJJet] at hFirst
  have hValue := congrArg (fun L : X →L[ℝ] X ↦ L v) (hFirst.symm.trans hSecond)
  exact hValue

end CannasHarness.Chapter28ActualBalancedChartCylinder
