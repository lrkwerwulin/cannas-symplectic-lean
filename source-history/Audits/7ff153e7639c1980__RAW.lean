import CannasHarness.Chapter24ActualFirstWindowResidualSmoothAction


set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstWindowResidualSmoothActionRaw

open Ch24ActualFirstWindowResidualSmoothAction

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

/-- Audit on the actual W, literal orbit constructor, and literal
group quotient map, using the existing first-window quotient atlas. -/
theorem literalFirstWindowSmoothResidualAction :
    letI := A
    let aN : SmoothAction C N K L := β
    letI : MulAction N L := asMulAction aN
    let Y := Quotient (MulAction.orbitRel N L)
    let q₀ : L → Y := Quotient.mk (MulAction.orbitRel N L)
    let F₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    letI : ChartedSpace F₀ Y := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    letI : MulAction (G ⧸ N) Y := actualFirstWindowResidualOrbitAction ψ w μ hm N e
    let a := actualFirstWindowResidualSmoothAction ψ w μ hm N e hN
    (∀ (g : G) (x : L), a.action (QuotientGroup.mk g) (q₀ x) = q₀ ((α).action g x)) ∧
    ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F₀)) 𝓘(ℝ,F₀) ∞
      (fun z : (G ⧸ N) × Y ↦ z.1 • z.2) :=
  ⟨actual_firstWindowResidualSmoothAction_mk ψ w μ hm N e hN,
    actual_firstWindowResidualOrbitAction_smooth ψ w μ hm N e hN⟩

#print axioms literalFirstWindowSmoothResidualAction
end CannasHarness.Smooth.Ch24ActualFirstWindowResidualSmoothActionRaw
