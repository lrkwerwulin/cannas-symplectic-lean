import CannasHarness.Chapter24ActualSaturatedSmoothInverse

/-! Cannas §24.3 b010: the true saturated N slice has the actual
smooth inverse on the same first-level atlas. No orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelSaturatedDiffeomorph

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualSaturatedInverseWindow Ch24ActualSaturatedSmoothInverse Ch30ActualSliceLevelAtlas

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

/-- Actual saturated open image containing the original point, with
the actual subgroup action as forward diffeomorphism and a true native
smooth inverse. No quotient, nor global bundle, is installed. -/
theorem actual_firstLevel_saturated_diffeomorph (hN : IsClosed (N : Set G)) (p : L) :
    letI := A
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C N V
    let T := (actualSliceComplement (S p)).subtypeL
    let Φ := nativeActionSliceMap aN p T
    ∃ (B : Opens V) (R : Opens L)
      (d : Diffeomorph 𝓘(ℝ,C × V) IK (nativeSaturatedProductDomain (H := N) B) R ∞),
      (0 : V) ∈ (B : Set V) ∧ p ∈ (R : Set L) ∧
      (R : Set L) = Φ '' (nativeSaturatedProductDomain (H := N) B : Set (N × V)) ∧
      (∀ z, (d z).val = (aN).action z.val.1 (nativeSliceParameter p T z.val.2)) ∧
      (∀ (n : N), (aN).action n '' (R : Set L) = R) := by
  letI := A
  let V := actualSliceComplement (S p)
  letI := nativeActionSliceProductCharts C N V
  letI : IsManifold IK ∞ L := (actual_firstWindowLevel_geometry ψ w μ hm N hi).1
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let T := (actualSliceComplement (S p)).subtypeL
  let Φ := nativeActionSliceMap aN p T
  obtain ⟨e,B,R,h0,hDom,hE,hBase,hR,hInj⟩ :=
    native_actionSaturated_inverse_window aN p
      (actual_firstLevel_generator_injective ψ w μ hm N hi p)
      (fun n ↦ actual_firstLevel_subgroup_action_free ψ w μ hm N hi n p)
  obtain ⟨d,hd⟩ := native_actionSaturated_diffeomorph_from_window aN p e B R hDom hE hBase hR hInj
  have hp : p ∈ (R : Set L) := by
    rw [hR]
    exact ⟨(1,0),⟨mem_univ _,h0⟩,native_actionSlice_base aN p T⟩
  refine ⟨B,R,d,h0,hp,hR,hd,?_⟩
  intro n
  rw [hR]
  ext y
  constructor
  · rintro ⟨x,⟨⟨m,v⟩,hv,rfl⟩,rfl⟩
    exact ⟨(n*m,v),⟨mem_univ _,hv.2⟩,(aN).mul n m (nativeSliceParameter p T v)⟩
  · rintro ⟨⟨m,v⟩,hv,rfl⟩
    refine ⟨Φ (n⁻¹*m,v),⟨(n⁻¹*m,v),⟨mem_univ _,hv.2⟩,rfl⟩,?_⟩
    change (aN).action n ((aN).action (n⁻¹*m) (nativeSliceParameter p T v)) =
      (aN).action m (nativeSliceParameter p T v)
    rw [← (aN).mul,← mul_assoc,mul_inv_cancel,one_mul]

#print axioms actual_firstLevel_saturated_diffeomorph
end CannasHarness.Smooth.Ch24ActualFirstLevelSaturatedDiffeomorph

