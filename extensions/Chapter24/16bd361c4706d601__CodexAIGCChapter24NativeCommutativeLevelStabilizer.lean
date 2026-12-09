import CannasHarness.CodexAIGCChapter24NativeFiniteStabilizer
import Mathlib.GroupTheory.GroupAction.Defs

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteStabilizer

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The adjoint map is actually the identity for the abelian Lie group,
rather than a hypothesis that the moment value is fixed. -/
theorem adjointAtOne_comm_apply (g : G) (v : D) :
    adjointAtOne (D := D) g v = v := by
  have hc : (fun h : G ↦ g*h*g⁻¹) = id := by
    funext h
    change g*h*g⁻¹ = h
    rw [mul_comm g h,mul_assoc,mul_inv_cancel,mul_one]
  unfold adjointAtOne
  rw [hc,mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E]

theorem momentValue_preserved_comm
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ η μ) (g : G) (p : M) : μ (ψ.action g p) = μ p := by
  apply ContinuousLinearMap.ext
  intro v
  rw [hμ.equivariant,adjointAtOne_comm_apply]

abbrev NativeMomentLevel (μ : M → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ) :=
  {p : M // μ p = ξ}

/-- The actual group action on the exact closed level fiber at any value,
including nonzero values as in the torus example of §24.5. -/
@[reducible] def commMomentLevelAction (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (ξ : D →L[ℝ] ℝ) :
    MulAction G (NativeMomentLevel μ ξ) where
  smul g p := ⟨ψ.action g p.val,(momentValue_preserved_comm ψ η μ hμ g p.val).trans p.property⟩
  one_smul p := Subtype.ext (ψ.one p.val)
  mul_smul g k p := Subtype.ext (ψ.mul g k p.val)

theorem commMomentLevel_stabilizer_eq
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ η μ) (ξ : D →L[ℝ] ℝ) (p : NativeMomentLevel μ ξ) :
    letI := commMomentLevelAction ψ η μ hμ ξ
    MulAction.stabilizer G p = ψ.stabilizer p.val := by
  letI := commMomentLevelAction ψ η μ hμ ξ
  ext g
  rw [MulAction.mem_stabilizer_iff]
  change ((⟨ψ.action g p.val,_⟩ : NativeMomentLevel μ ξ) = p) ↔ ψ.action g p.val = p.val
  exact Subtype.ext_iff

/-- Exact regular-level finite stabilizer statement from the torus example.
This proves the finite-stabilizer implication; it does not construct or
assume a slice or an orbifold atlas for the quotient. -/
theorem commMomentLevel_stabilizers_finite
    [FiniteDimensional ℝ D]
    [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T1Space M]
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (ξ : D →L[ℝ] ℝ)
    (hξ : ∀ p : M, μ p = ξ → Function.Surjective (momentLinear (E := E) μ p)) :
    letI := commMomentLevelAction ψ η μ hμ ξ
    ∀ p : NativeMomentLevel μ ξ, Finite ↥(MulAction.stabilizer G p) := by
  letI := commMomentLevelAction ψ η μ hμ ξ
  intro p
  rw [commMomentLevel_stabilizer_eq ψ η μ hμ ξ p]
  exact stabilizer_finite_of_moment_regular ψ η μ hμ p.val (hξ p.val p.property)

end CannasHarness.Smooth.Ch24FiniteStabilizer
