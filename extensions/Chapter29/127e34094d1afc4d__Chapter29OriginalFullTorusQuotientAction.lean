import CannasHarness.Chapter29OriginalResidualMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalFullTorusQuotientAction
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
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29PredicateLevelNativeMaps
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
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



local notation "TD" => S.indices→Circle
local notation "HT" => CircleProductModel S.indices

/-- Literal action of the WHOLE original coordinate torus descends to
this unchanged quotient by its original subgroup N. -/
def actualFullTorusQuotientAction (g : TD) : Q0→Q0 :=
  Quotient.map (actualKernelZeroRotation Gamma normal bounds S.indices g) (by
    intro z w h
    obtain ⟨a,ha⟩ := h
    change actualKernelZeroRotation Gamma normal bounds S.indices a.val w=z at ha
    refine ⟨a,?_⟩
    change actualKernelZeroRotation Gamma normal bounds S.indices a.val
      (actualKernelZeroRotation Gamma normal bounds S.indices g w)=
      actualKernelZeroRotation Gamma normal bounds S.indices g z
    rw [←actualKernelZeroRotation_mul,mul_comm,actualKernelZeroRotation_mul,ha])
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S

theorem actualFullTorusQuotientAction_projection (g : TD) (z : Z) :
    act g (pi0 z)=pi0 (actualKernelZeroRotation Gamma normal bounds S.indices g z) := rfl

theorem actualFullTorusQuotientAction_one (b : Q0) : act 1 b=b := by
  induction b using Quotient.inductionOn with
  | h z => change pi0 (actualKernelZeroRotation Gamma normal bounds S.indices 1 z)=pi0 z
           rw [actualKernelZeroRotation_one]

theorem actualFullTorusQuotientAction_mul (g h : TD) (b : Q0) :
    act (g*h) b=act g (act h b) := by
  induction b using Quotient.inductionOn with
  | h z => exact congrArg pi0 (actualKernelZeroRotation_mul Gamma normal bounds S.indices g h z)

/-- Every point of the ACTUAL original N acts trivially. -/
theorem actualFullTorusQuotientAction_kernel (g : N0) (b : Q0) : act g.val b=b := by
  induction b using Quotient.inductionOn with
  | h z => exact Quotient.sound ⟨g,rfl⟩

/-- Joint smoothness of the WHOLE original torus on the literal level,
not just the previously proved kernel action. -/
theorem actualFullTorusLevelAction_contMDiff :
    letI := standardCircleProductChartedSpace S.indices
    letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,HT).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,HZ) ∞
      (fun p : TD×Z↦actualKernelZeroRotation Gamma normal bounds S.indices p.1 p.2) := by
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  have hT := standardCircleProduct_complex_coe_contMDiff S.indices
  have hZ := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  have hMul : ContDiff ℝ ∞ (fun p : (S.indices→ℂ)×(S.indices→ℂ)↦p.1*p.2) :=
    contDiff_fst.mul contDiff_snd
  have h := hMul.contMDiff.comp ((hT.comp contMDiff_fst).prodMk_space (hZ.comp contMDiff_snd))
  have hAmbient : ContMDiff (𝓘(ℝ,HT).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,S.indices→ℂ) ∞
      (fun p : TD×Z↦(actualKernelZeroRotation Gamma normal bounds S.indices p.1 p.2).val) := by
    convert! h using 1
  exact predicateLevelMap_contMDiff
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun z↦actualKernelMomentDifferential Gamma normal S.indices z.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (𝓘(ℝ,HT).prod 𝓘(ℝ,HZ)) _ hAmbient

/-- Joint native smoothness on the SAME quotient atlas follows from
actual local sections, not an assumed smooth quotient-action witness. -/
theorem actualFullTorusQuotientAction_contMDiff :
    letI := CSN
    letI := standardCircleProductChartedSpace S.indices
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff (𝓘(ℝ,HT).prod 𝓘(ℝ,HQ)) 𝓘(ℝ,HQ) ∞ (fun p : TD×Q0↦act p.1 p.2) := by
  letI := CSN
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  intro p
  obtain ⟨U,hU,hp,s,hs,hPi⟩ := actualOriginalZero_local_section_at Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts p.2
  let V : Set (TD×Q0) := Set.univ×ˢU
  have hV : IsOpen V := isOpen_univ.prod hU
  have hpV : p∈V := ⟨mem_univ _,hp⟩
  have hs' : ContMDiffOn (𝓘(ℝ,HT).prod 𝓘(ℝ,HQ)) 𝓘(ℝ,HZ) ∞
      (fun x : TD×Q0↦s x.2) V :=
    hs.comp contMDiff_snd.contMDiffOn (fun x hx↦hx.2)
  have hf := contMDiff_fst.contMDiffOn.prodMk hs'
  have h := (actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).comp_contMDiffOn
    ((actualFullTorusLevelAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).comp_contMDiffOn hf)
  apply (h.contMDiffAt (hV.mem_nhds hpV)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hpV] with x hx
  change act x.1 x.2=pi0 (actualKernelZeroRotation Gamma normal bounds S.indices x.1 (s x.2))
  exact (congrArg (act x.1) (hPi x.2 hx.2)).symm

/-- Actual native SmoothAction of the full torus on the identical
original quotient; its entire actual N is in the kernel. -/
def actualFullTorusQuotientSmoothAction :
    letI := CSN
    letI := standardCircleProductChartedSpace S.indices
    letI := (B0).chartedSpace
    letI := CSQ
    SmoothAction HT TD HQ Q0 := by
  letI := CSN
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  letI := CSQ
  exact {
    action := act
    one := actualFullTorusQuotientAction_one Gamma normal bounds Z0 P S
    mul := actualFullTorusQuotientAction_mul Gamma normal bounds Z0 P S
    smooth := actualFullTorusQuotientAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts }

end CannasHarness.Chapter29OriginalFullTorusQuotientAction
