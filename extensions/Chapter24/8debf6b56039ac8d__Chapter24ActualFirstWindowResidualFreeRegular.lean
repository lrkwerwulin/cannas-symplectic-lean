import CannasHarness.Chapter24ActualFirstWindowResidualHamiltonian
import CannasHarness.Chapter24ActualResidualZeroRegular

/-! The true residual action is free at every class of the actual
first window, and its genuine moment differential is onto there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualFreeRegular

open Ch24ActualFirstWindowResidualHamiltonian Ch24ActualResidualRegular Ch24ActualFreeOrbit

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

/-- No symplectic-action hypothesis is needed for this freeness
part: fixing an actual orbit class means g and an original N
element act equally on an original free representative. -/
theorem actual_firstWindowResidualAction_free (g : QG) (y : Q) :
    letI := AQ
    (γ).action g y = y → g = 1 := by
  letI := A
  letI := AQ
  obtain ⟨g₀,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  intro h
  have he : q ((α).action g₀ x) = q x :=
    (actual_firstWindowResidualSmoothAction_mk ψ w μ hm N e hN g₀ x).symm.trans h
  obtain ⟨n,hn⟩ := (nativeActionOrbitProjection_eq_iff β ((α).action g₀ x) x).mp he
  have hng : (α).action n.val x = (α).action g₀ x :=
    (actual_firstLevel_full_restrict_subgroup ψ w μ hm N e n x).trans hn
  let k : G := n.val⁻¹*g₀
  have hk : (α).action k x = x := by
    change (α).action (n.val⁻¹*g₀) x = x
    rw [(α).mul,← hng,← (α).mul,inv_mul_cancel,(α).one]
  have hk₀ : k = 1 := actual_firstLevel_full_action_free ψ w μ hm N e k x hk
  have hMul : n.val*k = g₀ := by simp [k]
  have hg₀ : g₀ = n.val := hMul.symm.trans (by rw [hk₀,mul_one])
  exact (congrArg pG hg₀).trans ((QuotientGroup.eq_one_iff _).mpr n.property)

/-- The actual residual fundamental map is injective on the entire
current orbit quotient, without a residual zero-locus hypothesis. -/
theorem actual_firstWindowResidualGenerator_injective (y : Q) :
    letI := AQ
    letI := AM
    Injective (fun X : H ↦ (γ).fundamental X y) := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact actualFreeOrbitGenerator_injective γ y
    (fun g ↦ actual_firstWindowResidualAction_free ψ w μ hm N e hN g y)

/-- The general actual Hamiltonian at-a-free-point rank result now
applies everywhere to the true already constructed moment ν, not
to the old conditionally supplied whole-level reduction. -/
theorem actual_firstWindowResidualMoment_mfderiv_surjective (hψ : ψ.IsSymplectic w) (y : Q) :
    letI := AQ
    letI := AM
    Surjective (mfderiv IF IHR λq y) := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  exact actualMomentDerivative_surjective_of_free γ (red hψ) λq
    (actual_firstWindowResidualMoment_isMomentMap ψ w μ hm N e hN hψ) y
    (fun g ↦ actual_firstWindowResidualAction_free ψ w μ hm N e hN g y)

#print axioms actual_firstWindowResidualAction_free
#print axioms actual_firstWindowResidualGenerator_injective
#print axioms actual_firstWindowResidualMoment_mfderiv_surjective
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualFreeRegular
