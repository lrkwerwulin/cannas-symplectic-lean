import CannasHarness.Chapter24ActualFirstWindowResidualSymplectic

/-! The same actual residual covector satisfies the true Hamilton
equation and is a moment map on the literal first-window quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualHamiltonian

open Ch24ActualFirstWindowResidualGeneratorTransport Ch24ActualFirstWindowResidualSymplectic
open Ch24ActualFirstOrbitBasicComparisons Ch24ActualFirstOrbitProjectionSurjective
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

/-- Differentiate the same literal covector factor on the original
first-window level, then use the actual two-form pairing. Both the
quotient tangent and the group tangent lifts are actual surjections. -/
theorem actual_firstWindowResidualMoment_hamiltonDifferential (hψ : ψ.IsSymplectic w)
    (Y : H) (y : Q) (v : F) :
    letI := AQ
    letI := AM
    mfderiv IF IR (fun z ↦ λq z Y) y v =
      (red hψ).form.eval₂ y ((γ).fundamental Y y) v := by
  letI := A
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  obtain ⟨X,rfl⟩ := e.surjProjection Y
  obtain ⟨u,rfl⟩ := actual_firstOrbitProjection_mfderiv_surjective ψ w μ hm N hi hN x v
  let f : Q → ℝ := fun p ↦ λq p (dπG X)
  let g : M → ℝ := fun p ↦ μ p X
  have hf : ContMDiff IF IR ∞ f :=
    (ContinuousLinearMap.apply ℝ ℝ (dπG X)).contMDiff.comp
      (actual_firstWindowResidualMoment_smooth ψ w μ hm N e hN)
  have hg : ContMDiff IE IR ∞ g := (ContinuousLinearMap.apply ℝ ℝ X).contMDiff.comp hm.smooth
  have hj : ContMDiff IK IE ∞ j := (actual_firstWindowLevel_geometry ψ w μ hm N hi).2.2.1
  have hq := actual_firstOrbitProjection_smooth ψ w μ hm N hi hN
  have hEq : f ∘ q = g ∘ j :=
    funext (fun p ↦ DFunLike.congr_fun (actual_firstWindowResidualMoment_factor ψ w μ hm N e p) X)
  let dF : F →L[ℝ] ℝ := mfderiv IF IR f (q x)
  let dG : E →L[ℝ] ℝ := mfderiv IE IR g (j x)
  let dj : K →L[ℝ] E := mfderiv IK IE j x
  have hDf : (mfderiv IK IR (f ∘ q) x : K →L[ℝ] ℝ) = dF.comp (dp x) :=
    mfderiv_comp (I := IK) (I' := IF) (I'' := IR) x
      (hf.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
  have hDg : (mfderiv IK IR (g ∘ j) x : K →L[ℝ] ℝ) = dG.comp dj :=
    mfderiv_comp (I := IK) (I' := IE) (I'' := IR) x
      (hg.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  let differentiate (t : L → ℝ) : K →L[ℝ] ℝ := mfderiv IK IR t x
  have hDer : differentiate (f ∘ q) = differentiate (g ∘ j) := congrArg differentiate hEq
  have hExact : dF.comp (dp x) = dG.comp dj := hDf.symm.trans (hDer.trans hDg)
  have hd : dF (dp x u) = dG (dj u) := DFunLike.congr_fun hExact u
  have hP := actual_firstWindowResidualGenerator_pairing ψ w μ hm N e hN hψ X x u
  exact hd.trans ((hm.hamiltonian X (j x) (dj u)).trans hP.symm)

/-- Actual IsMomentMap on this already fixed first-window quotient. -/
theorem actual_firstWindowResidualMoment_isMomentMap (hψ : ψ.IsSymplectic w) :
    letI := AQ
    letI := AM
    IsMomentMap γ (red hψ) λq := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact ⟨actual_firstWindowResidualMoment_smooth ψ w μ hm N e hN,
    actual_firstWindowResidualMoment_hamiltonDifferential ψ w μ hm N e hN hψ,
    actual_firstWindowResidualMoment_coadjoint_smoothAction ψ w μ hm N e hN⟩

theorem actual_firstWindowResidualAction_isHamiltonian (hψ : ψ.IsSymplectic w) :
    letI := AQ
    letI := AM
    (γ).IsHamiltonian (red hψ) := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact ⟨actual_firstWindowResidualAction_symplectic ψ w μ hm N e hN hψ,
    λq,actual_firstWindowResidualMoment_isMomentMap ψ w μ hm N e hN hψ⟩

#print axioms actual_firstWindowResidualMoment_hamiltonDifferential
#print axioms actual_firstWindowResidualMoment_isMomentMap
#print axioms actual_firstWindowResidualAction_isHamiltonian
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualHamiltonian
