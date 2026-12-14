import CannasHarness.Chapter24ActualFirstWindowResidualSmoothAction

/-! The actual moment covector factor descends to the literal
first-window orbit carrier, with exact coadjoint equivariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualMomentFactor

open Ch24ActualFirstWindowResidualSmoothAction Ch24NativeMomentRestriction Ch24ActualOpenLevel
open Ch25CompactAdjoint

open Ch24ActualFirstOrbitEventualSection Ch24ActualNormalGroupQuotientSection
open Ch24ActualFirstOrbitProjectionSmooth

open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstOrbitResidualAction

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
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

private theorem firstWindowResidualCovector_constantOnSubgroup (n : N) (x : L) :
    letI := A
    λa (j ((β).action n x)) = λa (j x) := by
  letI := A
  apply ContinuousLinearMap.ext
  intro v
  have hp : (QuotientGroup.mk' N) n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  let z : QG → H := fun g ↦ adjointAtOne (D := H) g⁻¹ v
  have hz : z 1 = v := by
    change adjointAtOne (D := H) ((1 : QG)⁻¹) v = v
    rw [inv_one,← identityTangentAd_apply,identityTangentAd_one]
    rfl
  have hc : z ((QuotientGroup.mk' N) n.val) = v := (congrArg z hp).trans hz
  rw [actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi n x,
    firstMomentZero_residualEquivariant N e ψ w μ hm n.val (j x) x.property v]
  exact congrArg (λa (j x)) hc

private theorem firstWindowResidualCovector_orbitConstant (x y : L) (h : q x = q y) :
    λa (j x) = λa (j y) := by
  letI := A
  obtain ⟨n,hn⟩ := (nativeActionOrbitProjection_eq_iff β x y).mp h
  exact (congrArg (λa ∘ j) hn.symm).trans
    (firstWindowResidualCovector_constantOnSubgroup ψ w μ hm N e n y)

/-- The actual covector descended directly through the first-window
orbit relation. No older entire-first-level quotient is used. -/
def actualFirstWindowResidualMoment : Q → H →L[ℝ] ℝ := by
  letI := A
  letI : MulAction N L := asMulAction β
  exact Quotient.lift (fun x : L ↦ λa (j x))
    (fun x y h ↦ firstWindowResidualCovector_orbitConstant ψ w μ hm N e x y (Quotient.sound h))

local notation "ν" => actualFirstWindowResidualMoment ψ w μ hm N e

theorem actual_firstWindowResidualMoment_mk (x : L) : ν (q x) = λa (j x) := rfl

/-- Exact covector factor on each real point of the original window. -/
theorem actual_firstWindowResidualMoment_factor (x : L) :
    (ν (q x)).comp dπG = μ (j x) :=
  ambientResidualFunctional_factor N μ e.surjProjection e.kerProjection (j x) x.property

theorem actual_firstWindowResidualMoment_zero_iff (x : L) :
    ν (q x) = 0 ↔ μ (j x) = 0 := by
  have hf := actual_firstWindowResidualMoment_factor ψ w μ hm N e x
  constructor
  · intro h
    simpa [h] using hf.symm
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨X,rfl⟩ := e.surjProjection v
    have he := DFunLike.congr_fun hf X
    rw [h] at he
    exact he

/-- Coadjoint equivariance for the precisely same already
constructed residual action on the literal restricted carrier. -/
theorem actual_firstWindowResidualMoment_coadjoint :
    letI : MulAction QG Q := act
    ∀ (g : QG) (y : Q) (v : H),
      ν (g • y) v = ν y (adjointAtOne (D := H) g⁻¹ v) := by
  letI := A
  letI : MulAction QG Q := act
  intro g y v
  obtain ⟨g₀,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  rw [actual_firstWindowResidualOrbitAction_mk ψ w μ hm N e g₀ x,
    actual_firstWindowResidualMoment_mk,actual_firstWindowResidualMoment_mk,
    actual_firstLevel_full_action_ambient ψ w μ hm N e g₀ x]
  exact firstMomentZero_residualEquivariant N e ψ w μ hm g₀ (j x) x.property v

/-- Same coadjoint identity for the exact bundled smooth action. -/
theorem actual_firstWindowResidualMoment_coadjoint_smoothAction (g : QG) (y : Q) (v : H) :
    letI := AQ
    ν ((actualFirstWindowResidualSmoothAction ψ w μ hm N e hN).action g y) v =
      ν y (adjointAtOne (D := H) g⁻¹ v) := by
  letI := AQ
  letI : MulAction QG Q := act
  exact actual_firstWindowResidualMoment_coadjoint ψ w μ hm N e g y v

#print axioms actual_firstWindowResidualMoment_mk
#print axioms actual_firstWindowResidualMoment_factor
#print axioms actual_firstWindowResidualMoment_zero_iff
#print axioms actual_firstWindowResidualMoment_coadjoint
#print axioms actual_firstWindowResidualMoment_coadjoint_smoothAction
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualMomentFactor
