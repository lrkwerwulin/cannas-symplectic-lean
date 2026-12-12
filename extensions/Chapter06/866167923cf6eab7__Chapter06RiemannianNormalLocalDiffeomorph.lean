import CannasHarness.Chapter06RiemannianCompactExpOwnBranch
import CannasHarness.Chapter06RiemannianNormalLiftCoordinates
import CannasHarness.Chapter06RiemannianSmoothLocalIFT

/-! The actual normal shooting map, using the single glued ambient
exponential and the original quotient atlas, is a local smooth
diffeomorphism along the true compact zero section. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
local notation "Q" => QuotientModel E F
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "TM" => TangentBundle IE M
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

theorem actual_normal_shooting_local_diffeomorph_at_zero {K : Set X}
    (g : CompactNativeExponential G (i '' K)) {p : X} (hp : p ∈ K) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    IsLocalDiffeomorphAt IN IE ∞ (g.toFun ∘ normalMetricToTangent h G)
      (literalNormalZero (F := F) (E := E) p) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  letI : CompleteSpace (F × Q) := FiniteDimensional.complete ℝ (F × Q)
  have hIN : IsManifold IN ∞ NB :=
    Bundle.TotalSpace.isManifold (IB := IF) (n := ∞) (F := Q)
      (E := ActualNormalFiber (F := F) (E := E) i)
  letI : ChartedSpace (F × Q) NB := by
    change ChartedSpace (ModelProd F Q) (Bundle.TotalSpace Q (ActualNormalFiber i))
    infer_instance
  letI : IsManifold 𝓘(ℝ,F × Q) ∞ NB := by
    simpa only [modelWithCornersSelf_prod] using hIN
  let z0 : NB := literalNormalZero p
  let L : NB → TM := normalMetricToTangent h G
  let f := g.toFun ∘ L
  let D := L ⁻¹' g.domain
  have hL : ContMDiff IN IT ∞ L := normalMetricToTangent_smooth h G
  have hDo : IsOpen D := g.domain_open.preimage hL.continuous
  have hF : ContMDiffOn IN IE ∞ f D := g.smooth.comp hL.contMDiffOn (fun _ hz => hz)
  have hpK : i p ∈ i '' K := mem_image_of_mem i hp
  have hL0 : L z0 = tangentZero (i p) := normalMetricToTangent_zero h G p
  have hD0 : z0 ∈ D := by
    change L z0 ∈ g.domain
    rw [hL0]
    exact g.includes_zero hpK
  have hF0 : f z0 = i p := by
    change g.toFun (L z0) = _
    rw [hL0,g.zero_identity _ hpK]
  obtain ⟨A⟩ := exists_actualChartSprayGerm G (i p)
  let c := literalNormalPhaseChart h p
  let d := extChartAt IE (i p)
  let b := c z0
  let S : F × Q → TM := L ∘ c.symm
  have hCS : z0 ∈ c.source := ((literalNormalPhaseChart_source_apply h p).1 z0).2
    (normalQuotientPatch_center h p)
  have hCT : b ∈ c.target := c.map_source hCS
  have hC : ContinuousAt c.symm b := continuousAt_extChartAt_symm'' (I := IN) hCT
  have hS : ContinuousAt S b := hL.continuous.continuousAt.comp_of_eq hC (c.left_inv hCS)
  have hS0 : S b = tangentZero (i p) := by
    change L (c.symm (c z0)) = _
    rw [c.left_inv hCS,hL0]
  have hT : Tendsto S (𝓝 b) (𝓝 (tangentZero (i p) : TM)) := hS0 ▸ hS
  have hPatch : ∀ᶠ y in 𝓝 b, S y ∈ nativeExpPatchDomain A :=
    hT.eventually ((nativeExpPatchDomain_open A).mem_nhds (nativeExpPatchDomain_zero_center A))
  have hEq : d ∘ f ∘ c.symm =ᶠ[𝓝 b] A.exp ∘ normalPhaseModel h G p := by
    filter_upwards [hT.eventually (g.agrees_with_centered_branch hpK A),hPatch,
      (isOpen_extChartAt_target (I := IN) z0).mem_nhds hCT] with w hw hwD hwT
    have hP := actual_normalLift_ambient_phase h G p (c.symm w) (c.map_target hwT)
    change nativePhaseChart (E := E) (i p) (S w) = normalPhaseModel h G p (c (c.symm w)) at hP
    rw [c.right_inv hwT] at hP
    have hz : nativePhaseChart (E := E) (i p) (S w) ∈ A.unitDomain := hwD.2
    have he := A.unitPhase_stays hz (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
    have he' : A.exp (nativePhaseChart (E := E) (i p) (S w)) ∈ d.target := he
    change d (g.toFun (S w)) = A.exp (normalPhaseModel h G p w)
    change g.toFun (S w) = d.symm (A.exp (nativePhaseChart (i p) (S w))) at hw
    rw [hw,d.right_inv he',hP]
  have hInv : (fderiv ℝ (d ∘ f ∘ c.symm) b).IsInvertible := by
    rw [hEq.fderiv_eq,show b = (extChartAt IF p p,0) from literalNormalPhaseChart_zero h p]
    exact normalExpModel_at_zero_invertible h G p A
  have hF' : ContMDiffOn 𝓘(ℝ,F × Q) IE ∞ f D := by
    simpa only [modelWithCornersSelf_prod] using hF
  have hInv' : (fderiv ℝ ((extChartAt IE (f z0)) ∘ f ∘ (extChartAt 𝓘(ℝ,F × Q) z0).symm)
      (extChartAt 𝓘(ℝ,F × Q) z0 z0)).IsInvertible := by
    rw [hF0]
    simpa only [d,c,b,literalNormalPhaseChart,modelWithCornersSelf_prod] using hInv
  simpa only [modelWithCornersSelf_prod] using real_manifold_localDiffeomorph_from_chart f hDo hF' hD0 hInv'

#print axioms actual_normal_shooting_local_diffeomorph_at_zero
end CannasHarness.Smooth.Ch06RiemannianCoordinates
