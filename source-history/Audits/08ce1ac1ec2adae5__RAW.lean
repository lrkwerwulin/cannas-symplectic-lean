import CannasHarness.Chapter24ActualFirstLevelSaturatedDiffeomorph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelSaturatedDiffeomorphRaw

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualFirstLevelSaturatedDiffeomorph Ch30ActualSliceLevelAtlas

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

/-- Literal smooth inverse, right-inverse action, and original
ambient readout, all on the actual open saturation. -/
theorem literalOriginalSaturatedActionDiffeomorphism (hN : IsClosed (N : Set G)) (p : L) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    let S : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
    let V := actualSliceComplement S
    letI := nativeActionSliceProductCharts C N V
    let c := chartAt K p
    let dc : K →L[ℝ] K := mfderiv IK IK (c : L → K) p
    let σ : V → L := fun u ↦ c.symm (c p + dc u.val)
    let Φ : N × V → L := fun q ↦ a.action q.1 (σ q.2)
    let j : L → M := fun x ↦ x.val.val
    ∃ (B : Opens V) (R : Opens L)
      (d : Diffeomorph 𝓘(ℝ,C × V) IK (nativeSaturatedProductDomain (H := N) B) R ∞),
      (0 : V) ∈ (B : Set V) ∧ p ∈ (R : Set L) ∧
      (R : Set L) = Φ '' (univ ×ˢ (B : Set V)) ∧
      ContMDiff IK 𝓘(ℝ,C × V) ∞ d.symm ∧
      (∀ z, (d z).val = Φ z.val ∧ j (d z).val = ψ.action z.val.1.val (j (σ z.val.2))) ∧
      (∀ y : R, Φ (d.symm y).val = y.val) ∧
      ∀ n : N, a.action n '' (R : Set L) = R := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p))
  obtain ⟨B,R,d,h0,hp,hR,hd,hInv⟩ :=
    actual_firstLevel_saturated_diffeomorph ψ w μ hm N hi hN p
  refine ⟨B,R,d,h0,hp,hR,d.symm.contMDiff,?_,?_,hInv⟩
  · intro z
    exact ⟨hd z,(congrArg (fun x : L ↦ x.val.val) (hd z)).trans
      (actual_firstLevel_subgroup_action_ambient ψ w μ hm N hi z.val.1 _)⟩
  · intro y
    exact (hd (d.symm y)).symm.trans (congrArg Subtype.val (d.apply_symm_apply y))

#print axioms literalOriginalSaturatedActionDiffeomorphism
end CannasHarness.Smooth.Ch24ActualFirstLevelSaturatedDiffeomorphRaw

