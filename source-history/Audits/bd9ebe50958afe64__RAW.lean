import CannasHarness.Chapter22ActualHW17CoadjointStabilizerLieAlgebra

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open CannasHarness.Smooth.Ch22HW17.NativeGroup
namespace CannasHarness.Smooth.Ch22HW17.StabilizerRaw

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance rawLieThree : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)

local notation "St[" ξ "]" => (actualCoadjointStabilizer (G := G) I ξ : Type _)
local notation "K[" ξ "]" => stabilizerHorzKernelAtOne (G := G) I ξ
local notation "𝔤" => GroupLieAlgebra I G

theorem independent_native_stabilizer_raw (ξ : E →L[ℝ] ℝ) :
    IsClosed (actualCoadjointStabilizer (G := G) I ξ : Set G) ∧
    LieGroup 𝓘(ℝ,K[ξ]) ∞ St[ξ] ∧
    (∀ a : St[ξ], Function.Injective (show K[ξ] →L[ℝ] E from
      mfderiv 𝓘(ℝ,K[ξ]) I (actualNativeStabilizerInclusion (G := G) I ξ) a)) :=
  ⟨actualCoadjointStabilizer_isClosed (G := G) I ξ, actualNativeStabilizerLieGroup (G := G) I ξ,
    actualNativeStabilizerInclusion_derivative_injective (G := G) I ξ⟩

theorem independent_literal_radical_raw (ξ : E →L[ℝ] ℝ) (X : 𝔤) :
    (∀ Y : 𝔤, ξ (show E from (⁅X,Y⁆ : 𝔤)) = 0) ↔
      ∃ v : GroupLieAlgebra 𝓘(ℝ,K[ξ]) St[ξ],
        mfderiv 𝓘(ℝ,K[ξ]) I (actualNativeStabilizerInclusion (G := G) I ξ) (1 : St[ξ]) v = X := by
  let A := Kks.signedPairing 𝔤 (nativeCovectorDrop (G := G) I ξ)
  have h : (∀ Y : 𝔤, ξ (show E from (⁅X,Y⁆ : 𝔤)) = 0) ↔ X ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      exact LinearMap.ext h
    · intro h Y
      exact LinearMap.congr_fun h Y
  rw [h]
  change X ∈ LinearMap.ker (Kks.signedPairing 𝔤 (nativeCovectorDrop (G := G) I ξ)) ↔ _
  rw [homework17_3_actual_orbit_radical_eq_stabilizer_lie_algebra]
  rfl

#print axioms independent_native_stabilizer_raw
#print axioms independent_literal_radical_raw
end CannasHarness.Smooth.Ch22HW17.StabilizerRaw
