import CannasHarness.Chapter24ActualFirstWindowResidualGeneratorTransport
import CannasHarness.Chapter24ActualSmoothQuotientDescent

/-! Fixed elements of the original actual residual quotient group
preserve the actual first-window reduced symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualSymplectic

open Ch24ActualSmoothQuotientDescent Ch24ActualFirstReducedTwoForm Ch24ActualFirstOrbitBasicComparisons
open Ch24ActualFirstWindowResidualMomentFactor Ch24ActualFirstWindowResidualMomentSmooth
open Ch24ActualFirstOrbitSymplecticForm

open Ch24ActualFirstWindowResidualSmoothAction Ch24NativeMomentRestriction Ch24ActualOpenLevel
open Ch25CompactAdjoint

open Ch24ActualFirstOrbitEventualSection Ch24ActualNormalGroupQuotientSection
open Ch24ActualFirstOrbitProjectionSmooth

open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstOrbitResidualAction

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal Ch24ActualFirstLevelForm
open Ch24ActualFirstLevelOrbitChart Ch24ActualOrbitPatchProjection Ch24NativeNormalResidualDual
open Ch22OrbitStabilizer Ch30ActualSliceLevelAtlas

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)

local notation "hi" => e.smoothInclusion
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "α" => actualFirstLevelFullSmoothAction ψ w μ hm N e
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "q" => actualFirstLevelOrbitProjection ψ w μ hm N hi

variable (hN : IsClosed (N : Set G))

local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN

local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,H)
local notation "QG" => G ⧸ N
local notation "pG" => (QuotientGroup.mk : G → QG)
local notation "act" => actualFirstWindowResidualOrbitAction ψ w μ hm N e

local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "j" => actualOpenLevelInclusion W μN 0
local notation "dπG" => (quotientIdentityDerivative N : D →L[ℝ] H)
local notation "λa" => ambientResidualFunctional N μ e.surjProjection

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IHR" => 𝓘(ℝ,H →L[ℝ] ℝ)
local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N hi hN
local notation "Ω" => actualFirstLevelForm ψ w μ hm N hi
local notation "λq" => actualFirstWindowResidualMoment ψ w μ hm N e
local notation "γ" => actualFirstWindowResidualSmoothAction ψ w μ hm N e hN
local notation "red" => actualFirstOrbitSymplecticForm ψ w μ hm N hi hN
local notation "dp" => actualFirstOrbitDifferential ψ w μ hm N hi hN

/-- Every actual residual group element preserves the true reduced
symplectic form, not just its identity component. The equalities
are pulled back by the actual first projection to be compared. -/
theorem actual_firstWindowResidualAction_symplectic (hψ : ψ.IsSymplectic w) :
    letI := AQ
    letI := AM
    (γ).IsSymplectic (red hψ) := by
  letI := A
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  intro g
  obtain ⟨g₀,rfl⟩ := QuotientGroup.mk_surjective g
  let a : L → L := (α).action g₀
  let b : Q → Q := (γ).action (pG g₀)
  let η : Form F Q 2 := (red hψ).form
  have ha : ContMDiff IK IK ∞ a := (α).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff IF IF ∞ b := (γ).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hq := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hEq : b ∘ q = q ∘ a := funext (actual_firstWindowResidualSmoothAction_mk ψ w μ hm N e hN g₀)
  have hP : Form.pullback (E := K) q η = Ω :=
    actual_firstReducedTwoForm_pullback ψ w μ hm N hi hN hψ
  have hInv : Form.pullback (E := K) a Ω = Ω :=
    actual_firstLevel_form_full_invariant ψ w μ hm N e hψ g₀
  apply (actual_firstOrbit_pullback_twoForms_injective ψ w μ hm N hi hN)
  calc
    Form.pullback (E := K) q (Form.pullback (E := F) b η) = Form.pullback (E := K) (b ∘ q) η :=
      (stage_form_pullback_comp q b hq hb η).symm
    _ = Form.pullback (E := K) (q ∘ a) η :=
      congrArg (fun f : L → Q ↦ Form.pullback (E := K) f η) hEq
    _ = Form.pullback (E := K) a (Form.pullback (E := K) q η) := stage_form_pullback_comp a q ha hq η
    _ = Form.pullback (E := K) a Ω := congrArg (Form.pullback (E := K) a) hP
    _ = Ω := hInv
    _ = Form.pullback (E := K) q η := hP.symm

#print axioms actual_firstWindowResidualAction_symplectic
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualSymplectic
