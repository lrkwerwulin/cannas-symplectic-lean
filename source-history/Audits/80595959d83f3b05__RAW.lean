import CannasHarness.Chapter24ActualFirstReducedTwoFormLocal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormRaw

open Ch22OrbitStabilizer Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstOrbitSmoothAtlas Ch30ActualSliceLevelAtlas
open Ch24ActualFirstReducedTwoForm Ch24ActualFirstReducedTwoFormLocal Ch24ActualFirstOrbitLocalSection Ch24ActualFirstLevelOrbitChart

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))
  (hN : IsClosed (N : Set G))

local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- Use the literal quotient constructor and literal manifold
derivative, and check the exact pullback, independence of both
lifts and representative, and uniqueness. -/
theorem literalFirstOrbitTwoTensorDescent (hψ : ψ.IsSymplectic w) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    letI : MulAction N L := asMulAction a
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let Q := Quotient (MulAction.orbitRel N L)
    let q : L → Q := Quotient.mk (MulAction.orbitRel N L)
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    let d (p : L) : K →L[ℝ] F := mfderiv IK 𝓘(ℝ,F) q p
    let Ω : Form K L 2 := actualFirstLevelForm ψ w μ hm N hi
    let ωred : Form F Q 2 := actualFirstReducedTwoForm ψ w μ hm N hi hN
    Form.pullback q ωred = Ω ∧ (∃! η : Form F Q 2, Form.pullback q η = Ω) ∧
      (∀ (y : Q) (p : L) (_ : q p = y) (U V : F) (u v : K),
        d p u = U → d p v = V → ωred y ![U,V] = Ω p ![u,v]) := by
  letI := A
  exact ⟨actual_firstReducedTwoForm_pullback ψ w μ hm N hi hN hψ,
    actual_firstReducedTwoForm_existsUnique ψ w μ hm N hi hN hψ,
    actual_firstReducedTwoForm_value_onRepresentative ψ w μ hm N hi hN hψ⟩

/-- The actual native smooth section on the exact chart source reads
the same recovered tensor, without a second independently chosen tensor. -/
theorem literalFirstOrbitTwoTensorOverChart (hψ : ψ.IsSymplectic w) (p : L) (g : N) :
    letI := A
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let Q := NativeFirstLevelOrbitQuotient ψ w μ hm N hi
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    let c := actualFirstOrbitCommonChart ψ w μ hm N hi hN p
    let O : Opens Q := ⟨c.source,c.open_source⟩
    let σ : O → L := actualFirstOrbitChartSection ψ w μ hm N hi hN p g
    Form.pullback (E := F) σ (actualFirstLevelForm ψ w μ hm N hi) =
      Form.pullback (E := F) (Subtype.val : O → Q) (actualFirstReducedTwoForm ψ w μ hm N hi hN) :=
  actual_firstReducedTwoForm_pullback_chartSection ψ w μ hm N hi hN hψ p g

#print axioms literalFirstOrbitTwoTensorDescent
#print axioms literalFirstOrbitTwoTensorOverChart
end CannasHarness.Smooth.Ch24ActualFirstReducedTwoFormRaw
