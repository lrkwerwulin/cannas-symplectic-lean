import CannasHarness.Chapter28ActualCouplingParameterSlots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Native continuous-dual separation and the injective actual balanced
K tangent map; the genuine curves were established in the frozen stage.
No old quotient projection or kernel matching is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualBalancedKernelTangent
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The literal continuous-dual annihilator separates exactly the
native orbit kernel; continuity of each algebraic dual is DERIVED. -/
theorem nativeKernelAnnihilator_separates (d : D) :
    (∀ ell : AnnK, ell.val d = 0) ↔ d ∈ K := by
  constructor
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K d).mp
    intro f hf
    have hc : f.toContinuousLinearMap ∈ (nativeKernelAnnihilator (ψ := ψ) (p := p)) := by
      intro b
      exact ((Submodule.mem_dualAnnihilator f).mp hf) b.val b.property
    exact h ⟨f.toContinuousLinearMap,hc⟩
  · intro hd ell
    exact ell.property ⟨d,hd⟩

variable (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber

/-- Constructed continuous linear map of ACTUAL realized native
balanced curve tangents, not an assumed stabilizer Lie-algebra action. -/
def actualBalancedKernelLinear (z : G×Fiber) : K →L[ℝ] X := by
  let L : K →ₗ[ℝ] X :=
   { toFun := fun b ↦ actualBalancedKernelTangent F W hW b z
     map_add' := by
       intro b c
       apply Prod.ext
       · change -nativeLeftTangent (D := D) z.1 (b+c).val =
           -nativeLeftTangent (D := D) z.1 b.val + -nativeLeftTangent (D := D) z.1 c.val
         simp [add_comm]
       · apply Prod.ext
         · change (0 : AnnK) = 0+0
           simp
         · apply Subtype.ext
           change actualKernelIsotropyDerivative F (b+c) z.2.2.val =
             actualKernelIsotropyDerivative F b z.2.2.val + actualKernelIsotropyDerivative F c z.2.2.val
           simp
     map_smul' := by
       intro r b
       apply Prod.ext
       · change -nativeLeftTangent (D := D) z.1 (r • b).val =
           r • (-nativeLeftTangent (D := D) z.1 b.val)
         simp
       · apply Prod.ext
         · change (0 : AnnK) = r • 0
           simp
         · apply Subtype.ext
           change actualKernelIsotropyDerivative F (r • b) z.2.2.val =
             r • actualKernelIsotropyDerivative F b z.2.2.val
           simp
   }
  have h := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := K) (F' := X) L
  exact h

/-- Literal pointwise equality with the already derived actual tangent. -/
theorem actualBalancedKernelLinear_apply (z : G×Fiber) (b : K) :
    actualBalancedKernelLinear F W hW z b = actualBalancedKernelTangent F W hW b z := rfl

/-- Actual balanced tangent map is injective, by its native original
G-slot and the proved inverse of the left coframe. -/
theorem actualBalancedKernelLinear_injective (z : G×Fiber) :
    Function.Injective (actualBalancedKernelLinear F W hW z) := by
  intro b c h
  have hFirst := congrArg (fun x : X ↦ x.1) h
  change -nativeLeftTangent (D := D) z.1 b.val = -nativeLeftTangent (D := D) z.1 c.val at hFirst
  have ht : nativeLeftTangent (D := D) z.1 b.val = nativeLeftTangent (D := D) z.1 c.val := neg_injective hFirst
  apply Subtype.ext
  exact (nativeLeftCoframeEquiv (D := D) z.1).symm.injective ht

/-- Therefore the realized actual vertical range has precisely dim K,
without a smooth subgroup atlas or quotient-kernel dimension premise. -/
theorem actualBalancedKernelLinear_range_finrank (z : G×Fiber) :
    Module.finrank ℝ (actualBalancedKernelLinear F W hW z).range = Module.finrank ℝ K := by
  exact LinearMap.finrank_range_of_inj (actualBalancedKernelLinear_injective F W hW z)

end CannasHarness.Chapter28ActualBalancedKernelRange
