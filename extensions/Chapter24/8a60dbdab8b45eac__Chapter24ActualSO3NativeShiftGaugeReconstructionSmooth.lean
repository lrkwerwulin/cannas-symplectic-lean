import CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrameSmooth

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
Actual inverse gauge reconstruction in the original shifted level slices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftGaugeLocalSmooth
  Chapter24ActualSO3NativeShiftGaugeProduct Chapter24ActualSO3NativeShiftGaugeFrameSmooth

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0} {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
local notation "Kl" => (ActualAngularRadiusKernel q)
local notation "Nl" => (ActualShiftedNormalChartModel q x)
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IK" => (𝓘(ℝ,ActualAngularRadiusKernel q))
local notation "IN" => (𝓘(ℝ,ActualShiftedNormalChartModel q x))
local notation "IRP" => (𝓘(ℝ,ℝ × ℝ))
local notation "IGP" => (ModelWithCorners.prod IG IRP)

local instance levelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance levelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker
local instance levelRadiusModelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel r) := Prod.normedSpace
local instance levelNormalModelSpace (r : NativeCotangent) (a : Position) :
    NormedSpace ℝ (ActualShiftedNormalChartModel r a) := Prod.normedSpace

abbrev ActualShiftGaugeAmbientParams := G × (ℝ × ℝ)

def actualShiftGaugeProductPositiveDomain : Set ActualShiftGaugeAmbientParams :=
  Prod.snd ⁻¹' actualShiftGaugePositivePlane

theorem actualShiftGaugeProductPositiveDomain_open : IsOpen actualShiftGaugeProductPositiveDomain :=
  actualShiftGaugePositivePlane_open.preimage continuous_snd

/-- The absolute frame inverse as two literal original rotations. This
is the same (g·F₀⁻¹)·S(r,s), with native smoothness proved by composition. -/
def actualShiftGaugeProductReconstructionFormula (hx : x ≠ 0) (t : ActualShiftGaugeAmbientParams) :
    ActualShiftSpace x :=
  actualNativeShiftAction t.1
    (actualNativeShiftAction (actualShiftGaugeFixedFrame hx)⁻¹ (actualShiftGaugeSectionFormula hx t.2))

theorem actualShiftGaugeProductReconstructionFormula_exact (hx : x ≠ 0)
    (t : ActualShiftGaugeAmbientParams) (ht : t ∈ actualShiftGaugeProductPositiveDomain) :
    actualShiftGaugeProductReconstructionFormula hx t =
      (actualShiftGaugeProductReconstruct hx (t.1,⟨t.2.1,ht⟩,t.2.2)).val := by
  letI := actualShiftedZeroMulAction x
  let u := actualShiftGaugeSection hx ⟨t.2.1,ht⟩ t.2.2
  let f := actualShiftGaugeFixedFrame hx
  change (t.1 • (f⁻¹ • u)).val = ((t.1 * f⁻¹) • u).val
  rw [mul_smul]

theorem actualShiftGaugeProductReconstructionFormula_zero (hx : x ≠ 0)
    (t : ActualShiftGaugeAmbientParams) (ht : t ∈ actualShiftGaugeProductPositiveDomain) :
    actualNativeShiftMoment (actualShiftGaugeProductReconstructionFormula hx t) = 0 := by
  rw [actualShiftGaugeProductReconstructionFormula_exact hx t ht]
  exact (actualShiftGaugeProductReconstruct hx (t.1,⟨t.2.1,ht⟩,t.2.2)).property

private theorem smoothNestedActionOnRadialParams
    {EG HG GV EM HM MV : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HG] [TopologicalSpace HM] [TopologicalSpace GV] [TopologicalSpace MV]
    [ChartedSpace HG GV] [ChartedSpace HM MV]
    (JG : ModelWithCorners ℝ EG HG) (JM : ModelWithCorners ℝ EM HM)
    (H : GV × MV → MV)
    (hH : ContMDiff (ModelWithCorners.prod JG JM) JM ∞ H)
    (a : GV) (F : ℝ × ℝ → MV) {D : Set (ℝ × ℝ)}
    (hF : ContMDiffOn IRP JM ∞ F D) :
    ContMDiffOn (ModelWithCorners.prod JG IRP) JM ∞ (fun t : GV × (ℝ × ℝ) => H (t.1,H (a,F t.2)))
      (@Prod.snd GV (ℝ × ℝ) ⁻¹' D) := by
  let U : ℝ × ℝ → MV := fun t => H (a,F t)
  have ha : ContMDiffOn IRP JG ∞ (fun _ : ℝ × ℝ => a) D := contMDiffOn_const
  have hP : ContMDiffOn IRP (ModelWithCorners.prod JG JM) ∞ (fun t : ℝ × ℝ => (a,F t)) D :=
    ha.prodMk hF
  have hU : ContMDiffOn IRP JM ∞ U D := hH.comp_contMDiffOn hP
  have hi : ContMDiffOn JG JG ∞ (@id GV) (univ : Set GV) := contMDiff_id.contMDiffOn
  have hV : ContMDiffOn (ModelWithCorners.prod JG IRP) (ModelWithCorners.prod JG JM)
      ∞ (Prod.map id U) ((univ : Set GV) ×ˢ D) := hi.prodMap hU
  have hD : (@Prod.snd GV (ℝ × ℝ) ⁻¹' D) ⊆ (univ : Set GV) ×ˢ D :=
    fun _ ht => ⟨mem_univ _,ht⟩
  exact hH.comp_contMDiffOn (hV.mono hD)

theorem actualShiftGaugeProductReconstructionFormula_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IGP IS ∞ (actualShiftGaugeProductReconstructionFormula hx)
      actualShiftGaugeProductPositiveDomain := by
  letI := actualCoadjointRotatedChartedSpace A
  exact smoothNestedActionOnRadialParams IG IS
    (fun p : G × ActualShiftSpace x => actualNativeShiftAction p.1 p.2)
    (actualNativeShiftAction_smooth A) (actualShiftGaugeFixedFrame hx)⁻¹
    (actualShiftGaugeSectionFormula hx) (actualShiftGaugeSectionFormula_smooth A)

def actualShiftGaugeProductReconstructionSliceDomain (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : Set ActualShiftGaugeAmbientParams :=
  actualShiftGaugeProductPositiveDomain ∩
    actualShiftGaugeProductReconstructionFormula hx ⁻¹' (actualNativeShiftedZeroChart A B g).source

def actualShiftGaugeProductReconstructionSliceCoordinate (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (t : ActualShiftGaugeAmbientParams) : Kl :=
  (actualNativeShiftedZeroChart A B g (actualShiftGaugeProductReconstructionFormula hx t)).1.2

theorem actualShiftGaugeProductReconstructionSliceDomain_open
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    IsOpen (actualShiftGaugeProductReconstructionSliceDomain A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  exact (actualShiftGaugeProductReconstructionFormula_smooth A).continuousOn.isOpen_inter_preimage
    actualShiftGaugeProductPositiveDomain_open (actualNativeShiftedZeroChart A B g).open_source

theorem actualShiftGaugeProductReconstructionSliceCoordinate_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    ContMDiffOn IGP IK ∞ (actualShiftGaugeProductReconstructionSliceCoordinate A B g)
      (actualShiftGaugeProductReconstructionSliceDomain A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  let D := actualShiftGaugeProductReconstructionSliceDomain A B g
  let N := actualNativeShiftedZeroChart A B g
  let R := actualShiftGaugeProductReconstructionFormula hx
  have hN : ContMDiffOn IS IN ∞ N N.source := actualNativeShiftedZeroChart_smooth A B g
  have hR : ContMDiffOn IGP IS ∞ R D :=
    (actualShiftGaugeProductReconstructionFormula_smooth A).mono (fun _ ht => ht.1)
  have hNR : ContMDiffOn IGP IN ∞ (N ∘ R) D := hN.comp hR (fun _ ht => ht.2)
  have hP : ContDiff ℝ ∞ (fun t : Nl => t.1.2) :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Nl → ActualAngularRadiusLevelModel q)).snd
  exact hP.contMDiff.comp_contMDiffOn hNR

theorem actualShiftGaugeProductReconstructionSliceCoordinate_inverse
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (t : ActualShiftGaugeAmbientParams)
    (ht : t ∈ actualShiftGaugeProductReconstructionSliceDomain A B g) :
    actualShiftGaugeProductReconstructionSliceCoordinate A B g t ∈ actualShiftedSliceWindow A B g ∧
    actualShiftedSliceInclusion A B g (actualShiftGaugeProductReconstructionSliceCoordinate A B g t) =
      actualShiftGaugeProductReconstructionFormula hx t := by
  let z := actualShiftGaugeProductReconstructionFormula hx t
  let N := actualNativeShiftedZeroChart A B g
  let k := actualShiftGaugeProductReconstructionSliceCoordinate A B g t
  have hz : z ∈ N.source := ht.2
  have h0 := (actualNativeShiftedZeroChart_zero_iff A B g hr z hz).mp
    (actualShiftGaugeProductReconstructionFormula_zero hx t ht.1)
  have hEq : N z = actualShiftedSliceLinear q x k := by
    change N z = ((0,k),0)
    exact Prod.ext (Prod.ext h0.1 rfl) h0.2
  constructor
  · change actualShiftedSliceLinear q x k ∈ N.target
    rw [← hEq]
    exact N.map_source hz
  · change N.symm (actualShiftedSliceLinear q x k) = z
    rw [← hEq]
    exact N.left_inv hz

/-- Genuine compatibility through the actual ambient chart-to-chart
change, on its literal overlap. No charted-space structure is assigned. -/
theorem actualShiftGaugeProductReconstructionSlice_agrees_on_overlap
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x)
    {q' : NativeCotangent} {hq' : 0 < actualAngularRadiusSquare q'}
    (B' : ActualAngularRadiusRegularChart q' hq') (g' : G)
    (hr' : actualAngularRadiusSquare q' = inner ℝ x x)
    (t : ActualShiftGaugeAmbientParams) (ht : t ∈ actualShiftGaugeProductReconstructionSliceDomain A B g)
    (ht' : t ∈ actualShiftGaugeProductReconstructionSliceDomain A B' g') :
    actualShiftGaugeProductReconstructionSliceCoordinate A B' g' t ∈ actualShiftedSliceWindow A B' g' ∧
    (actualNativeShiftedZeroChart A B' g'
      (actualShiftedSliceInclusion A B g (actualShiftGaugeProductReconstructionSliceCoordinate A B g t))).1.2 =
      actualShiftGaugeProductReconstructionSliceCoordinate A B' g' t := by
  refine ⟨(actualShiftGaugeProductReconstructionSliceCoordinate_inverse A B' g' hr' t ht').1,?_⟩
  rw [(actualShiftGaugeProductReconstructionSliceCoordinate_inverse A B g hr t ht).2]
  rfl

#print axioms actualShiftGaugeProductPositiveDomain_open
#print axioms actualShiftGaugeProductReconstructionFormula_exact
#print axioms actualShiftGaugeProductReconstructionFormula_zero
#print axioms actualShiftGaugeProductReconstructionFormula_smooth
#print axioms actualShiftGaugeProductReconstructionSliceDomain_open
#print axioms actualShiftGaugeProductReconstructionSliceCoordinate_smooth
#print axioms actualShiftGaugeProductReconstructionSliceCoordinate_inverse
#print axioms actualShiftGaugeProductReconstructionSlice_agrees_on_overlap

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth
