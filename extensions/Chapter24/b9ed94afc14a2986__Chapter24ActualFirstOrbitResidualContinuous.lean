import CannasHarness.Chapter24ActualFirstOrbitResidualAction
import Mathlib.Topology.Algebra.Group.Quotient

/-! Joint continuity of the true residual action, using the
product of the original two open quotient maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitResidualContinuous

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

local notation "act" => actualFirstWindowResidualOrbitAction ψ w μ hm N e

/-- The true map (G/N) × Q → Q is jointly continuous. In particular,
this is not only separate continuity of its fixed elements. -/
theorem actual_firstWindowResidualOrbitAction_continuous :
    letI : MulAction (G ⧸ N) Q := act
    Continuous (fun z : (G ⧸ N) × Q ↦ z.1 • z.2) := by
  letI := A
  letI : MulAction (G ⧸ N) Q := act
  let f : (G ⧸ N) × Q → Q := fun z ↦ z.1 • z.2
  let p : G × L → (G ⧸ N) × Q := Prod.map (QuotientGroup.mk : G → G ⧸ N) q
  have hq := actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi
  have hMul : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun u : G × G ↦ u.1 * u.2) :=
    ContMDiffMul.contMDiff_mul
  letI : ContinuousMul G := ⟨hMul.continuous⟩
  have hp : IsOpenQuotientMap p := (QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap hq
  have he : f ∘ p = q ∘ (fun z : G × L ↦ (α).action z.1 z.2) :=
    funext (fun z ↦ actual_firstWindowResidualOrbitAction_mk ψ w μ hm N e z.1 z.2)
  apply hp.continuous_comp_iff.mp
  rw [he]
  exact hq.continuous.comp (α).smooth.continuous

theorem actual_firstWindowResidualOrbitAction_continuousSMul :
    letI : MulAction (G ⧸ N) Q := act
    ContinuousSMul (G ⧸ N) Q := by
  letI : MulAction (G ⧸ N) Q := act
  exact ⟨actual_firstWindowResidualOrbitAction_continuous ψ w μ hm N e⟩

#print axioms actual_firstWindowResidualOrbitAction_continuous
#print axioms actual_firstWindowResidualOrbitAction_continuousSMul
end CannasHarness.Smooth.Ch24ActualFirstOrbitResidualContinuous
