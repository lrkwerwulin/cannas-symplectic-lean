import CannasHarness.Chapter24ActualFirstOrbitSymplecticForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitSymplecticFormRaw

open Ch22OrbitStabilizer Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstOrbitSmoothAtlas Ch30ActualSliceLevelAtlas
open Ch24ActualFirstReducedTwoForm Ch24ActualFirstOrbitSymplecticForm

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

/-- The unchanged orbit carrier and quotient constructor, original
inclusion, and already descended two-tensor are all literal here. -/
theorem literalFirstOrbitSymplecticFormAndUniqueness (hψ : ψ.IsSymplectic w) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    letI : MulAction N L := asMulAction a
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let Q := Quotient (MulAction.orbitRel N L)
    let q : L → Q := Quotient.mk (MulAction.orbitRel N L)
    let j : L → M := fun p ↦ p.val.val
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    letI : IsManifold 𝓘(ℝ,F) ∞ Q := actualFirstOrbitIsManifold ψ w μ hm N hi hN
    let s : SymplecticForm F Q := actualFirstOrbitSymplecticForm ψ w μ hm N hi hN hψ
    (s.form = actualFirstReducedTwoForm ψ w μ hm N hi hN) ∧
    (Form.pullback (E := K) q s.form = Form.pullback (E := K) j w.form) ∧
    (∃! η : SymplecticForm F Q, Form.pullback (E := K) q η.form = Form.pullback (E := K) j w.form) := by
  letI := A
  exact ⟨actual_firstOrbitSymplecticForm_sameTensor ψ w μ hm N hi hN hψ,
    actual_firstOrbitSymplecticForm_pullback ψ w μ hm N hi hN hψ,
    actual_firstOrbitSymplecticForm_existsUnique ψ w μ hm N hi hN hψ⟩

#print axioms literalFirstOrbitSymplecticFormAndUniqueness
end CannasHarness.Smooth.Ch24ActualFirstOrbitSymplecticFormRaw
