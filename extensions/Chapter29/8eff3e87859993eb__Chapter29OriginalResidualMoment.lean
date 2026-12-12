import CannasHarness.Chapter29OriginalReducedSymplecticForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


local notation "G0" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts

/-- The original real extension of the genuinely constructed full
integral pivot basis, not a supplied real-normal splitting. -/
def actualResidualRealBasis : Basis (Fin n) ℝ D :=
  actualPeriodBasisRealExtension Gamma Z0 R0 h0 (G0).basis
local notation "B1" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- An ambient polynomial extension of the residual covector; its
restriction to the actual level is independent of these chosen pivots. -/
def actualResidualAmbientMoment (z : S.indices→ℂ) : D→L[ℝ]ℝ :=
  ∑k : Fin n,(bounds ((G0).index k).val-Complex.normSq (z ((G0).index k))/2)•
    ((B1).coord k).toContinuousLinearMap
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualAmbientMoment_basis (z : S.indices→ℂ) (k : Fin n) :
    muA z ((B1) k)=bounds ((G0).index k).val-Complex.normSq (z ((G0).index k))/2 := by
  classical
  simp [actualResidualAmbientMoment,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

/-- Actual normalization against the literal ambient affine moment;
no descended-moment witness is assumed. -/
theorem actualResidualAmbientMoment_eq_of_norms (z : S.indices→ℂ) (xi : D→L[ℝ]ℝ)
    (hxi : ∀i : S.indices,Complex.normSq (z i)=2*(bounds i.val-xi (normal i.val).val)) :
    muA z=xi := by
  have hL : (muA z).toLinearMap=xi.toLinearMap := (B1).ext (by
    intro k
    change muA z ((B1) k)=xi ((B1) k)
    rw [actualResidualAmbientMoment_basis]
    have hn : (normal ((G0).index k).val).val=(B1) k := by
      rw [(G0).normal_value]
      exact (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 (G0).basis k).symm
    have h := hxi ((G0).index k)
    rw [hn] at h
    linarith)
  ext v
  exact congrArg (fun L : D→ₗ[ℝ]ℝ↦L v) hL

/-- The literal original zero constraint forces every original normal
coordinate, not merely the selected pivot coordinates. -/
theorem actualResidualAmbientMoment_level_norms (z : Z) :
    ∀i : S.indices,Complex.normSq (z.val i)=2*(bounds i.val-muA z.val (normal i.val).val) := by
  obtain ⟨xi,hxi⟩ := (actual_restricted_zero_iff_original_covector Gamma normal bounds S.indices z.val).mp z.property
  rw [actualResidualAmbientMoment_eq_of_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z.val xi hxi]
  exact hxi

/-- Exact affine constraint mu_Td=F*mu on the original zero level. -/
theorem actualResidualAmbientMoment_affine_constraint (z : Z) :
    actualAffineAmbientMoment bounds S.indices z.val=
      (actualOriginalRealNormalMap Gamma normal S.indices).dualMap (muA z.val).toLinearMap := by
  have hn := actualResidualAmbientMoment_level_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
  ext v
  change (∑i,v i*(bounds i.val-Complex.normSq (z.val i)/2))=
    muA z.val (∑i,v i•(normal i.val).val)
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun a : ℝ↦v i*a)
  linarith [hn i]

theorem actualResidualAmbientMoment_mem (z : Z) : muA z.val∈P := by
  apply (congrArg (fun T : Set (D→L[ℝ]ℝ)↦muA z.val∈T) S.carrier).mpr
  intro i hi
  change muA z.val (normal i).val≤bounds i
  have h := actualResidualAmbientMoment_level_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z ⟨i,hi⟩
  have hn := Complex.normSq_nonneg (z.val ⟨i,hi⟩)
  nlinarith

/-- Invariance under the entire ORIGINAL coordinate torus, not only N. -/
theorem actualResidualAmbientMoment_rotation (g : S.indices→Circle) (z : S.indices→ℂ) :
    muA (g•z)=muA z := by
  unfold actualResidualAmbientMoment
  apply Finset.sum_congr rfl
  intro k _
  change (bounds ((G0).index k).val-Complex.normSq ((g ((G0).index k) : ℂ)*z ((G0).index k))/2)•_= _
  rw [Complex.normSq_mul,Circle.normSq_coe,one_mul]

def actualOriginalResidualMoment : Q0→D→L[ℝ]ℝ :=
  Quotient.lift (fun z : Z↦muA z.val) (by
    intro z w h
    obtain ⟨g,hg⟩ := h
    change actualKernelZeroRotation Gamma normal bounds S.indices g.val w=z at hg
    rw [←hg]
    exact actualResidualAmbientMoment_rotation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts g.val w.val)
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualOriginalResidualMoment_projection (z : Z) : muQ (pi0 z)=muA z.val := rfl

theorem actualOriginalResidualMoment_image : Set.range muQ=P := by
  ext xi
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨z,rfl⟩ := actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S b
    exact actualResidualAmbientMoment_mem Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
  · intro hxi
    have hs : ∀i∈S.indices,xi (normal i).val≤bounds i := by
      simpa only [S.carrier,selectedHalfspaceCarrier,actualOriginalNormalEvaluation,
        mem_setOf_eq,ContinuousLinearMap.apply_apply] using hxi
    let z : Z := ⟨actualMomentLevelPoint Gamma normal bounds S.indices xi,
      actualMomentLevelPoint_restricted_zero Gamma normal bounds S.indices xi hs⟩
    refine ⟨pi0 z,?_⟩
    exact actualResidualAmbientMoment_eq_of_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z.val xi
      (actualMomentLevelPoint_squared_norm Gamma normal bounds S.indices xi hs)

/-- Genuine ambient polynomial C-infinity, not smoothness of chosen
zero-level representatives. -/
theorem actualResidualAmbientMoment_contDiff : ContDiff ℝ ∞ muA := by
  have hs (i : S.indices) : ContDiff ℝ ∞ (fun z : S.indices→ℂ↦bounds i.val-Complex.normSq (z i)/2) := by
    have hr : ContDiff ℝ ∞ (fun z : S.indices→ℂ↦(z i).re) := Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
    have hi : ContDiff ℝ ∞ (fun z : S.indices→ℂ↦(z i).im) := Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
    have h := (contDiff_const (c := bounds i.val)).sub
      (((hr.mul hr).add (hi.mul hi)).mul (contDiff_const (c := (1/2 : ℝ))))
    convert! h using 1
    funext z
    rw [Complex.normSq_apply]
    ring
  exact ContDiff.sum (fun k (_ : k∈Finset.univ)↦
    (hs ((G0).index k)).smul (contDiff_const (c := ((B1).coord k).toContinuousLinearMap)))

/-- True smooth descent on the SAME old quotient atlas, derived from
its actual smooth local sections and the polynomial ambient formula. -/
theorem actualOriginalResidualMoment_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,D→L[ℝ]ℝ) ∞ muQ := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  intro b
  obtain ⟨U,hU,hb,s,hs,hPi⟩ := actualOriginalZero_local_section_at Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
  have hj := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  have h := ((actualResidualAmbientMoment_contDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).contMDiff.comp hj).comp_contMDiffOn hs
  apply (h.contMDiffAt (hU.mem_nhds hb)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hb] with x hx
  change muQ x=muA (s x).val
  exact (congrArg muQ (hPi x hx)).symm

end CannasHarness.Chapter29OriginalResidualMoment
