import CannasHarness.Chapter29OriginalKernelJointLevelAction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29NativeHomeomorphicAtlas
open CannasHarness.Chapter29NativeKernelGroupTransport
open CannasHarness.Chapter29NativePivotPhaseSmoothness
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelJointLevelAction
namespace CannasHarness.KernelLieRaw.Standard
variable (C : Type*) [Fintype C]
example (z : C→Circle) : letI := standardCircleProductChartedSpace C
    chartAt (CircleProductModel C) z=OpenPartialHomeomorph.pi (fun c↦chartAt (EuclideanSpace ℝ (Fin 1)) (z c)) := rfl
example : letI := standardCircleProductChartedSpace C
    IsManifold 𝓘(ℝ,CircleProductModel C) ∞ (C→Circle) := standardCircleProductIsManifold C
example : letI := standardCircleProductChartedSpace C
    LieGroup 𝓘(ℝ,CircleProductModel C) ∞ (C→Circle) := standardCircleProductLieGroup C
example (c : C) : letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun z : C→Circle↦z c) := standardCircleProduct_eval_contMDiff C c
example : letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) 𝓘(ℝ,C→ℂ) ∞ (fun z : C→Circle↦fun c↦(z c : ℂ)) :=
  standardCircleProduct_complex_coe_contMDiff C
example (a : C→ℤ) : letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun u : C→Circle↦∏c,u c^(a c)) :=
  nativeCircleProduct_monomial_contMDiff C a
end CannasHarness.KernelLieRaw.Standard
namespace CannasHarness.KernelLieRaw.Homeomorphic
variable {H X Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y] (F : X≃ₜY)
example (x y : X) : letI := nativeHomeomorphicChartedSpace (H := H) F
    chartAt H x y=chartAt H (F x) (F y) := rfl
example (x : X) (y : H) : letI := nativeHomeomorphicChartedSpace (H := H) F
    (chartAt H x).symm y=F.symm ((chartAt H (F x)).symm y) := rfl
example [IsManifold 𝓘(ℝ,H) ∞ Y] : letI := nativeHomeomorphicChartedSpace (H := H) F
    IsManifold 𝓘(ℝ,H) ∞ X := nativeHomeomorphicIsManifold F
example : letI := nativeHomeomorphicChartedSpace (H := H) F
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ F := nativeHomeomorphic_forward_contMDiff F
example : letI := nativeHomeomorphicChartedSpace (H := H) F
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ F.symm := nativeHomeomorphic_inverse_contMDiff F
example : letI := nativeHomeomorphicChartedSpace (H := H) F
    Nonempty (X≃ₘ⟮𝓘(ℝ,H),𝓘(ℝ,H)⟯Y) := ⟨nativeHomeomorphicDiffeomorph F⟩
end CannasHarness.KernelLieRaw.Homeomorphic
namespace CannasHarness.KernelLieRaw.Original
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "HN" => CircleProductModel C0
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "F0" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
example : letI := CSN
    IsManifold 𝓘(ℝ,HN) ∞ (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  actualOriginalKernelIsManifold Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
example : letI := CSN
    LieGroup 𝓘(ℝ,HN) ∞ (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
example : letI := CSN
    ContMDiff (𝓘(ℝ,HN).prod 𝓘(ℝ,HN)) 𝓘(ℝ,HN) ∞
      (fun p : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker×
        (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦p.1*p.2) := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  exact contMDiff_mul 𝓘(ℝ,HN) ∞
example : letI := CSN
    ContMDiff 𝓘(ℝ,HN) 𝓘(ℝ,HN) ∞
      (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦g⁻¹) := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  exact contMDiff_inv 𝓘(ℝ,HN) ∞
example : letI := standardCircleProductChartedSpace C0
    letI := CSN
    Nonempty ((literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker≃ₘ⟮𝓘(ℝ,HN),𝓘(ℝ,HN)⟯(C0→Circle)) :=
  ⟨actualOriginalKernelCoordinatesDiffeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts⟩
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) :
    letI := standardCircleProductChartedSpace C0
    letI := CSN
    actualOriginalKernelCoordinatesDiffeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts g=F0 g := rfl
example (u : C0→Circle) : letI := standardCircleProductChartedSpace C0
    letI := CSN
    (actualOriginalKernelCoordinatesDiffeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts).symm u=(F0).symm u := rfl
example (j : S.indices) : letI := CSN
    ContMDiff 𝓘(ℝ,HN) (𝓡 1) ∞
      (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦g.val j) :=
  actualOriginalKernel_phase_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts j
example : letI := standardCircleProductChartedSpace S.indices
    letI := CSN
    ContMDiff 𝓘(ℝ,HN) 𝓘(ℝ,CircleProductModel S.indices) ∞
      (Subtype.val : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker→S.indices→Circle) :=
  actualOriginalKernel_inclusion_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
example : letI := CSN
    ContMDiff 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) ∞
      (fun g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker↦fun j↦(g.val j : ℂ)) :=
  actualOriginalKernel_complex_inclusion_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,HN).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,HZ) ∞
      (fun p : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker×Z↦
        actualKernelZeroRotation Gamma normal bounds S.indices p.1.val p.2) :=
  actualOriginalKernelJointAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
    ContMDiffSMul 𝓘(ℝ,HN) 𝓘(ℝ,HZ) ∞
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker Z :=
  actualOriginalKernelContMDiffSMul Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) :
    letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
    (g•z).val=g.val•z.val := rfl
example (z : Z) : letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
    (1 : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker)•z=z := by
  letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
  exact one_smul _ _
example (g h : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (z : Z) :
    letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
    (g*h)•z=g•(h•z) := by
  letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
  exact mul_smul g h z
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q0 hq0 hPrim hCharts
    letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts)).prod 𝓘(ℝ,HZ))
      𝓘(ℝ,HZ) ∞ (fun p : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker×Z↦
        actualKernelZeroRotation Gamma normal bounds S.indices p.1.val p.2) :=
  actualOriginalKernelJointAction_from_level Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z0
end CannasHarness.KernelLieRaw.Original
namespace CannasHarness.KernelLieRaw.Calibration
/-- Empty finite Circle product still gives its actual native group,
not an extra positive-rank or Nonempty-index assumption. -/
theorem empty_product_native : letI := standardCircleProductChartedSpace (Fin 0)
    LieGroup 𝓘(ℝ,CircleProductModel (Fin 0)) ∞ (Fin 0→Circle) := standardCircleProductLieGroup (Fin 0)
/-- Actual negative original phase character, not a positive-only test. -/
theorem negative_phase_native : letI := standardCircleProductChartedSpace (Fin 1)
    ContMDiff 𝓘(ℝ,CircleProductModel (Fin 1)) (𝓡 1) ∞ (fun u : Fin 1→Circle↦u 0^(-2 : ℤ)) :=
  nativeCircleProduct_zpow_contMDiff (Fin 1) 0 (-2)
example : letI := standardCircleProductChartedSpace (Fin 0)
    IsManifold 𝓘(ℝ,CircleProductModel (Fin 0)) ∞ (Fin 0→Circle) := standardCircleProductIsManifold (Fin 0)
example : letI := standardCircleProductChartedSpace (Fin 1)
    ContMDiff 𝓘(ℝ,CircleProductModel (Fin 1)) (𝓡 1) ∞ (fun u : Fin 1→Circle↦u 0^(-2 : ℤ)) := negative_phase_native
end CannasHarness.KernelLieRaw.Calibration

#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphicChartedSpace
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphicChartAt_value
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphicChartAt_inverse
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphic_transition
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphicIsManifold
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphic_forward_contMDiff
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphic_inverse_contMDiff
#print axioms CannasHarness.Chapter29NativeHomeomorphicAtlas.nativeHomeomorphicDiffeomorph
#print axioms CannasHarness.Chapter29NativeKernelGroupTransport.nativeKernelGroupChartedSpace
#print axioms CannasHarness.Chapter29NativeKernelGroupTransport.nativeKernelGroupIsManifold
#print axioms CannasHarness.Chapter29NativeKernelGroupTransport.nativeKernelGroupDiffeomorph
#print axioms CannasHarness.Chapter29NativeKernelGroupTransport.nativeKernelGroupLieGroup
#print axioms CannasHarness.Chapter29NativePivotPhaseSmoothness.nativeCircleProduct_zpow_contMDiff
#print axioms CannasHarness.Chapter29NativePivotPhaseSmoothness.nativeCircleProduct_monomial_contMDiff
#print axioms CannasHarness.Chapter29NativePivotPhaseSmoothness.nativePivotTorusFill_phase_contMDiff
#print axioms CannasHarness.Chapter29OriginalKernelJointLevelAction.actualOriginalKernelZeroMulAction
#print axioms CannasHarness.Chapter29OriginalKernelJointLevelAction.actualOriginalKernelJointAction_contMDiff
#print axioms CannasHarness.Chapter29OriginalKernelJointLevelAction.actualOriginalKernelContMDiffSMul
#print axioms CannasHarness.Chapter29OriginalKernelJointLevelAction.actualOriginalKernelJointAction_from_level
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernelFreePhaseFintype
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernelChartedSpace
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernelIsManifold
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernelLieGroup
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernelCoordinatesDiffeomorph
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernel_phase_contMDiff
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernel_inclusion_contMDiff
#print axioms CannasHarness.Chapter29OriginalKernelLieGroup.actualOriginalKernel_complex_inclusion_contMDiff
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProductChartedSpace
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProductChartAt
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProductIsManifold
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProduct_eval_contMDiff
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProduct_contMDiff_of_coords
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProductLieGroup
#print axioms CannasHarness.Chapter29StandardCircleProductManifold.standardCircleProduct_complex_coe_contMDiff
#print axioms CannasHarness.KernelLieRaw.Calibration.empty_product_native
#print axioms CannasHarness.KernelLieRaw.Calibration.negative_phase_native
