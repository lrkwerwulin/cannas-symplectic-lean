import CannasHarness.Chapter24ActualFreeActionSlice

/-! Cannas §24.3 b010, genuine first-level local transverse parameters
for the actual lifted subgroup. No global quotient is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelLocalSlice

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch30ActualSliceLevelAtlas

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

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi

/-- In the original native first-level atlas, the actual lifted
orbit derivative and actual transverse parameter derivative add
to the derivative of the literal action Φ at (1,0). -/
theorem actual_firstLevel_localSlice_action_jet (p : L) :
    letI := A
    let V := actualSliceComplement (S p)
    let T := (actualSliceComplement (S p)).subtypeL
    let Φ := nativeActionSliceMap aN p T
    (mfderiv (ModelWithCorners.prod 𝓘(ℝ,C) 𝓘(ℝ,V)) IK Φ ((1 : N),(0 : V)) :
      (C × V) →L[ℝ] K) = actualSliceSum (S p) := by
  letI := A
  letI : IsManifold IK ∞ L := (actual_firstWindowLevel_geometry ψ w μ hm N hi).1
  exact native_actionSlice_derivative aN p (actualSliceComplement (S p)).subtypeL

/-- A genuine open local diffeomorphism with literal first-level
action as forward map and both inverse identities, obtained from
the actual injective generator. No saturation is asserted. -/
theorem actual_firstLevel_localSlice_inverse (p : L) :
    letI := A
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C N V
    let T := (actualSliceComplement (S p)).subtypeL
    let U := nativeActionSliceDomain (H := N) p T
    ∃ e : PartialDiffeomorph 𝓘(ℝ,C × V) IK U L ∞,
      nativeActionSliceCenter aN p ∈ e.source ∧ p ∈ e.target ∧
      (∀ z ∈ e.source, e z = (aN).action z.val.1 (nativeSliceParameter p T z.val.2)) ∧
      ∀ y ∈ e.target,
        (aN).action (e.symm y).val.1 (nativeSliceParameter p T (e.symm y).val.2) = y := by
  letI := A
  letI : IsManifold IK ∞ L := (actual_firstWindowLevel_geometry ψ w μ hm N hi).1
  exact native_free_actionSlice_localInverse aN p
    (actual_firstLevel_generator_injective ψ w μ hm N hi p)

#print axioms actual_firstLevel_localSlice_action_jet
#print axioms actual_firstLevel_localSlice_inverse
end CannasHarness.Smooth.Ch24ActualFirstLevelLocalSlice

