import CannasHarness.Chapter24ActualSO3NativeShiftGaugeSection
import CannasHarness.Chapter24ActualSO3NativeShiftLevelInclusion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual fixed section and radial pair in the original regular level slices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeLocalSmooth

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3AmbientKks Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftLevelInclusion
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeFrame
  Chapter24ActualSO3NativeShiftGaugeCoordinates Chapter24ActualSO3NativeShiftGaugeSection

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0} {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}

local notation "Kl" => (ActualAngularRadiusKernel q)
local notation "Nl" => (ActualShiftedNormalChartModel q x)
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IK" => (𝓘(ℝ,ActualAngularRadiusKernel q))
local notation "IN" => (𝓘(ℝ,ActualShiftedNormalChartModel q x))
local notation "IRP" => (𝓘(ℝ,ℝ × ℝ))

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

/-- The open physical radial parameter domain. The first coordinate is
the radius, not its square. -/
def actualShiftGaugePositivePlane : Set (ℝ × ℝ) := {t | 0 < t.1}

theorem actualShiftGaugePositivePlane_open : IsOpen actualShiftGaugePositivePlane :=
  isOpen_lt continuous_const continuous_fst

/-- Same fixed-frame section written on the genuine open radial plane.
The formula is total in Lean, but assertions only concern positive radii. -/
def actualShiftGaugeSectionFormula (hx : x ≠ 0) (t : ℝ × ℝ) : ActualShiftSpace x :=
  (phaseRieszPack (t.1 • actualShiftGaugeFixedU hx,
    t.2 • actualShiftGaugeFixedU hx + (‖x‖ / t.1) • actualShiftGaugeFixedV hx),actualOrbitBase x)

theorem actualShiftGaugeSectionFormula_exact (hx : x ≠ 0) (t : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugePositivePlane) :
    actualShiftGaugeSectionFormula hx t = (actualShiftGaugeSection hx ⟨t.1,ht⟩ t.2).val :=
  rfl

theorem actualShiftGaugeSectionFormula_zero (hx : x ≠ 0) (t : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugePositivePlane) :
    actualNativeShiftMoment (actualShiftGaugeSectionFormula hx t) = 0 :=
  actualShiftGaugeSection_zero hx ⟨t.1,ht⟩ t.2

theorem actualShiftGaugeSectionFormula_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IRP IS ∞ (actualShiftGaugeSectionFormula hx) actualShiftGaugePositivePlane := by
  letI := actualCoadjointRotatedChartedSpace A
  let u := actualShiftGaugeFixedU hx
  let v := actualShiftGaugeFixedV hx
  let R : Position →L[ℝ] Cov := innerSL ℝ
  have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1 • u) actualShiftGaugePositivePlane :=
    contDiff_fst.contDiffOn.smul contDiff_const.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ‖x‖ / p.1) actualShiftGaugePositivePlane :=
    contDiff_const.contDiffOn.div contDiff_fst.contDiffOn
      (fun t ht => (show 0 < t.1 from ht).ne')
  have hY : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2 • u + (‖x‖ / p.1) • v)
      actualShiftGaugePositivePlane := (contDiff_snd.contDiffOn.smul contDiff_const.contDiffOn).add
        (hd.smul contDiff_const.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1 • u,R (p.2 • u + (‖x‖ / p.1) • v)))
      actualShiftGaugePositivePlane := hQ.prodMk (R.contDiff.comp_contDiffOn hY)
  have hT : ContMDiffOn IRP IC ∞ (fun p : ℝ × ℝ =>
      phaseRieszPack (p.1 • u,p.2 • u + (‖x‖ / p.1) • v)) actualShiftGaugePositivePlane :=
    cotPack_smooth.comp_contMDiffOn hW.contMDiffOn
  exact hT.prodMk contMDiffOn_const

/-- Exact relative source for the section in a fixed actual shifted
normal chart. No global zero-level atlas is installed. -/
def actualShiftGaugeSectionSliceDomain (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) : Set (ℝ × ℝ) :=
  actualShiftGaugePositivePlane ∩
    actualShiftGaugeSectionFormula hx ⁻¹' (actualNativeShiftedZeroChart A B g).source

theorem actualShiftGaugeSectionSliceDomain_open
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    IsOpen (actualShiftGaugeSectionSliceDomain A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  exact (actualShiftGaugeSectionFormula_smooth A).continuousOn.isOpen_inter_preimage
    actualShiftGaugePositivePlane_open (actualNativeShiftedZeroChart A B g).open_source

def actualShiftGaugeSectionSliceCoordinate (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (t : ℝ × ℝ) : Kl :=
  (actualNativeShiftedZeroChart A B g (actualShiftGaugeSectionFormula hx t)).1.2

theorem actualShiftGaugeSectionSliceCoordinate_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    ContDiffOn ℝ ∞ (actualShiftGaugeSectionSliceCoordinate A B g)
      (actualShiftGaugeSectionSliceDomain A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  let D := actualShiftGaugeSectionSliceDomain A B g
  let N := actualNativeShiftedZeroChart A B g
  let S := actualShiftGaugeSectionFormula hx
  have hS : ContMDiffOn IRP IS ∞ S D :=
    (actualShiftGaugeSectionFormula_smooth A).mono (fun _ h => h.1)
  have hN : ContMDiffOn IS IN ∞ N N.source :=
    actualNativeShiftedZeroChart_smooth A B g
  have hNS : ContDiffOn ℝ ∞ (N ∘ S) D := (hN.comp hS (fun _ h => h.2)).contDiffOn
  have hP : ContDiff ℝ ∞ (fun t : Nl => t.1.2) :=
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Nl → ActualAngularRadiusLevelModel q)).snd
  exact hP.comp_contDiffOn hNS

/-- On every genuine overlapping source window, the smooth coordinate
really belongs to the true zero slice and its actual inverse is the section. -/
theorem actualShiftGaugeSectionSliceCoordinate_inverse
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (t : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugeSectionSliceDomain A B g) :
    actualShiftGaugeSectionSliceCoordinate A B g t ∈ actualShiftedSliceWindow A B g ∧
    actualShiftedSliceInclusion A B g (actualShiftGaugeSectionSliceCoordinate A B g t) =
      (actualShiftGaugeSection hx ⟨t.1,ht.1⟩ t.2).val := by
  let z := actualShiftGaugeSectionFormula hx t
  let N := actualNativeShiftedZeroChart A B g
  let k := actualShiftGaugeSectionSliceCoordinate A B g t
  have hz : z ∈ N.source := ht.2
  have h0 := (actualNativeShiftedZeroChart_zero_iff A B g hr z hz).mp
    (actualShiftGaugeSectionFormula_zero hx t ht.1)
  have hC : N z = actualShiftedSliceLinear q x k := by
    change N z = ((0,k),0)
    exact Prod.ext (Prod.ext h0.1 rfl) h0.2
  constructor
  · change actualShiftedSliceLinear q x k ∈ N.target
    rw [← hC]
    exact N.map_source hz
  · change N.symm (actualShiftedSliceLinear q x k) = z
    rw [← hC]
    exact N.left_inv hz

private theorem gauge_norm_exp_half_log (p : Position) (hp : p ≠ 0) :
    ‖p‖ = Real.exp ((1/2 : ℝ) * Real.log (inner ℝ p p)) := by
  rw [real_inner_self_eq_norm_sq,Real.log_pow]
  have h : (1/2 : ℝ) * ((2 : ℕ) * Real.log ‖p‖) = Real.log ‖p‖ := by push_cast; ring
  rw [h,Real.exp_log (norm_pos_iff.mpr hp)]

private theorem actualGaugeRadialNorm_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (f : E → Position) (hf : ContDiffOn ℝ ∞ f S) (h0 : ∀ a ∈ S, f a ≠ 0) :
    ContDiffOn ℝ ∞ (fun a => ‖f a‖) S := by
  have hSq : ContDiffOn ℝ ∞ (fun a => inner ℝ (f a) (f a)) S :=
    actualAxialRadiusSquare_smooth.comp_contDiffOn hf
  have hLog : ContDiffOn ℝ ∞ (fun a => Real.log (inner ℝ (f a) (f a))) S :=
    hSq.log (fun a ha => inner_self_ne_zero.mpr (h0 a ha))
  have hExp : ContDiffOn ℝ ∞ (fun a => Real.exp ((1/2 : ℝ) * Real.log (inner ℝ (f a) (f a)))) S :=
    Real.contDiff_exp.comp_contDiffOn (contDiff_const.contDiffOn.mul hLog)
  exact hExp.congr (fun a ha => gauge_norm_exp_half_log (f a) (h0 a ha))

/-- Literal physical radius and original covector applied to the unit
radial direction, composed with the actual native regular slice inverse. -/
def actualShiftGaugeSliceRadialPair (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) (u : Kl) : ℝ × ℝ :=
  let t := (actualShiftedSliceInclusion A B g u).1
  (‖t.proj‖,t.snd (‖t.proj‖⁻¹ • t.proj))

theorem actualShiftGaugeSliceRadialPair_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    ContDiffOn ℝ ∞ (actualShiftGaugeSliceRadialPair A B g) (actualShiftedSliceWindow A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  let S := actualShiftedSliceWindow A B g
  let I := actualShiftedSliceInclusion A B g
  let F := fun u : Kl => cotCoords (I u).1
  have hI : ContMDiffOn IK IS ∞ I S := actualShiftedSliceInclusion_smooth A B g
  have hCot : ContMDiffOn IK IC ∞ (fun u : Kl => (I u).1) S := contMDiff_fst.comp_contMDiffOn hI
  have hF : ContDiffOn ℝ ∞ F S := (cotCoords_smooth.comp_contMDiffOn hCot).contDiffOn
  have h0 (u : Kl) (hu : u ∈ S) : (F u).1 ≠ 0 := by
    let z : ActualShiftedZero x := ⟨I u,actualShiftedSliceInclusion_zero A B g hr u hu⟩
    exact norm_pos_iff.mp (actualShiftGaugeRadius_pos hx z)
  have hR : ContDiffOn ℝ ∞ (fun u => ‖(F u).1‖) S :=
    actualGaugeRadialNorm_contDiffOn _ hF.fst h0
  have hU : ContDiffOn ℝ ∞ (fun u => ‖(F u).1‖⁻¹ • (F u).1) S :=
    (hR.inv fun u hu => norm_ne_zero_iff.mpr (h0 u hu)).smul hF.fst
  have hP : ContDiffOn ℝ ∞ (fun u => (F u).2 (‖(F u).1‖⁻¹ • (F u).1)) S := hF.snd.clm_apply hU
  exact hR.prodMk hP

theorem actualShiftGaugeSliceRadialPair_exact
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (u : Kl) (hu : u ∈ actualShiftedSliceWindow A B g) :
    let z : ActualShiftedZero x :=
      ⟨actualShiftedSliceInclusion A B g u,actualShiftedSliceInclusion_zero A B g hr u hu⟩
    actualShiftGaugeSliceRadialPair A B g u =
      (actualShiftGaugeRadius z,actualShiftGaugeRadialCovector z) :=
  rfl

/-- The physical coordinate pair recovers its input from the exact section
coordinate in each original native regular chart. -/
theorem actualShiftGaugeSectionSlice_radial_inverse
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (t : ℝ × ℝ)
    (ht : t ∈ actualShiftGaugeSectionSliceDomain A B g) :
    actualShiftGaugeSliceRadialPair A B g (actualShiftGaugeSectionSliceCoordinate A B g t) = t := by
  have hm := (actualShiftGaugeSectionSliceCoordinate_inverse A B g hr t ht).2
  unfold actualShiftGaugeSliceRadialPair
  rw [hm]
  exact Prod.ext (actualShiftGaugeSection_radius hx ⟨t.1,ht.1⟩ t.2)
    (actualShiftGaugeSection_radialCovector hx ⟨t.1,ht.1⟩ t.2)

#print axioms actualShiftGaugePositivePlane_open
#print axioms actualShiftGaugeSectionSliceDomain_open
#print axioms actualShiftGaugeSectionFormula_exact
#print axioms actualShiftGaugeSectionFormula_zero
#print axioms actualShiftGaugeSectionFormula_smooth
#print axioms actualShiftGaugeSectionSliceCoordinate_smooth
#print axioms actualShiftGaugeSectionSliceCoordinate_inverse
#print axioms actualShiftGaugeSliceRadialPair_smooth
#print axioms actualShiftGaugeSliceRadialPair_exact
#print axioms actualShiftGaugeSectionSlice_radial_inverse

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeLocalSmooth
