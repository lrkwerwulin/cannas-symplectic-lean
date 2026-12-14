import CannasHarness.Chapter24ActualFirstWindowResidualHamiltonian


set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualHamiltonianRaw

open Ch24ActualFirstWindowResidualHamiltonian

open Ch24ActualFirstWindowResidualGeneratorTransport Ch24ActualFirstWindowResidualSymplectic
open Ch24ActualFirstOrbitBasicComparisons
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

/-- Exact native fundamental fields and actions on the literal
restricted carrier with its actual previously installed form. -/
theorem literalFirstWindowResidualHamiltonAction (hψ : ψ.IsSymplectic w) :
    letI := A
    let aN : SmoothAction C N K L := β
    letI : MulAction N L := asMulAction aN
    let Y := Quotient (MulAction.orbitRel N L)
    let q₀ : L → Y := Quotient.mk (MulAction.orbitRel N L)
    let F₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    letI : ChartedSpace F₀ Y := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    letI : IsManifold 𝓘(ℝ,F₀) ∞ Y := actualFirstOrbitIsManifold ψ w μ hm N hi hN
    let aG := actualFirstLevelFullSmoothAction ψ w μ hm N e
    let aQ := actualFirstWindowResidualSmoothAction ψ w μ hm N e hN
    let s := actualFirstOrbitSymplecticForm ψ w μ hm N hi hN hψ
    let ν := actualFirstWindowResidualMoment ψ w μ hm N e
    let d₀ : D →L[ℝ] H := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) (QuotientGroup.mk : G → G ⧸ N) (1 : G)
    (∀ (X : D) (x : L), mfderiv IK 𝓘(ℝ,F₀) q₀ x (aG.fundamental X x) =
      aQ.fundamental (d₀ X) (q₀ x)) ∧
    (∀ g : G ⧸ N, Form.pullback (E := F₀) (aQ.action g) s.form = s.form) ∧
    (∀ (V : H) (y : Y) (v : F₀),
      mfderiv 𝓘(ℝ,F₀) 𝓘(ℝ,ℝ) (fun z ↦ ν z V) y v =
        s.form.eval₂ y (aQ.fundamental V y) v) ∧
    IsMomentMap aQ s ν :=
  ⟨actual_firstWindowResidualGenerator_projection ψ w μ hm N e hN,
    actual_firstWindowResidualAction_symplectic ψ w μ hm N e hN hψ,
    actual_firstWindowResidualMoment_hamiltonDifferential ψ w μ hm N e hN hψ,
    actual_firstWindowResidualMoment_isMomentMap ψ w μ hm N e hN hψ⟩

#print axioms literalFirstWindowResidualHamiltonAction
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualHamiltonianRaw
