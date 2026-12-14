import CannasHarness.Chapter24ActualFirstLevelSaturation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelSaturationRaw

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFirstLevelSaturation Ch30ActualSliceLevelAtlas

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

local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- Independent literal first-level action and original ambient
readout, with both varying points and the whole original subgroup. -/
theorem literalOriginalFirstLevelSaturatedSlice (hN : IsClosed (N : Set G)) (p : L) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    let S : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
    let V := actualSliceComplement S
    let c := chartAt K p
    let d : K →L[ℝ] K := mfderiv IK IK (c : L → K) p
    let σ : V → L := fun u ↦ c.symm (c p + d u.val)
    let Φ : N × V → L := fun q ↦ a.action q.1 (σ q.2)
    let j : L → M := fun x ↦ x.val.val
    ∃ (P : Set N) (B : Set V), IsOpen P ∧ (1 : N) ∈ P ∧ IsOpen B ∧ (0 : V) ∈ B ∧
      (∀ u ∈ B, c p + d u.val ∈ c.target) ∧
      (∀ n (v z : V), v ∈ B → z ∈ B → a.action n (σ v) = σ z → n ∈ P) ∧
      IsOpen (Φ '' (P ×ˢ B)) ∧ InjOn Φ (univ ×ˢ B) ∧
      IsOpen (Φ '' (univ ×ˢ B)) ∧ p ∈ Φ '' (univ ×ˢ B) ∧
      (∀ n : N, a.action n '' (Φ '' (univ ×ˢ B)) = Φ '' (univ ×ˢ B)) ∧
      (∀ n (z : V), j (Φ (n,z)) = ψ.action n.val (j (σ z))) := by
  letI := A
  obtain ⟨P,B,hP,h1,hB,h0,hDom,hTransfer,hLoc,hInj,hOpen,hp,hInv⟩ :=
    actual_firstLevel_saturatedSlice_open_injective ψ w μ hm N hi hN p
  exact ⟨P,B,hP,h1,hB,h0,hDom,hTransfer,hLoc,hInj,hOpen,hp,hInv,fun n _ ↦
    actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi n _⟩

#print axioms literalOriginalFirstLevelSaturatedSlice
end CannasHarness.Smooth.Ch24ActualFirstLevelSaturationRaw

