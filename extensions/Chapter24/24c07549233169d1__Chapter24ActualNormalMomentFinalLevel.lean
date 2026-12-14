import CannasHarness.Chapter24ActualNormalOrbitStages
import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.Chapter22ActualStabilizerConjugacy
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Restrict the normal-subgroup comparison to the same genuine
G-invariant final level of the native moment map. Cannas §24.3 b010. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeNormalMomentStages

open Ch22OrbitStabilizer
open Chapter24ActualNormalOrbitStages

variable {D E G M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (ξ : D →L[ℝ] ℝ)
  (hξ : ∀ (g : G) (v : D), ξ (adjointAtOne (D := D) g⁻¹ v) = ξ v)

/-- The existing moment-map level itself, not an abstract surrogate:
it is G-invariant because its value is coadjoint-fixed. -/
def nativeFinalLevel :
    letI : MulAction G M := asMulAction ψ
    SubMulAction G M := by
  letI : MulAction G M := asMulAction ψ
  refine ⟨μ ⁻¹' {ξ},?_⟩
  intro g x hx
  change μ x = ξ at hx
  change μ (ψ.action g x) = ξ
  ext v
  exact (hμ.equivariant g x v).trans
    ((congrArg (fun l : D →L[ℝ] ℝ ↦ l (adjointAtOne (D := D) g⁻¹ v)) hx).trans (hξ g v))

variable (H : Subgroup G) [H.Normal]

/-- Both comparison quotients are taken on the identical invariant
moment level. Here the first quotient is by the genuine H action. -/
def nativeFinalNormalStages :
    letI : MulAction G M := asMulAction ψ
    let L := nativeFinalLevel ψ w μ hμ ξ hξ
    StagedOrbitQuotient (X := L) H ≃ₜ DirectOrbitQuotient (G := G) L :=
  normalOrbitStagesHomeomorph H

omit [FiniteDimensional ℝ D] in
/-- The residual action on the same first-stage moment-level quotient
is jointly continuous for the actual quotient group. -/
theorem nativeFinalNormalResidualContinuous :
    letI : MulAction G M := asMulAction ψ
    let L := nativeFinalLevel ψ w μ hμ ξ hξ
    letI : MulAction (G ⧸ H) (FirstOrbitQuotient H L) := residualAction H
    Continuous (fun p : (G ⧸ H) × FirstOrbitQuotient H L ↦ p.1 • p.2) := by
  letI : MulAction G M := asMulAction ψ
  let L := nativeFinalLevel ψ w μ hμ ξ hξ
  letI : MulAction (G ⧸ H) (FirstOrbitQuotient H L) := residualAction H
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ,D) ∞
  letI : ContinuousSMul G L := ⟨
    (ψ.smooth.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact residualAction_jointContinuous H

/-- In particular, the native zero level needs no fixed-value hypothesis. -/
def nativeZeroNormalStages :
    letI : MulAction G M := asMulAction ψ
    let L := nativeFinalLevel ψ w μ hμ 0 (fun _ _ ↦ rfl)
    StagedOrbitQuotient (X := L) H ≃ₜ DirectOrbitQuotient (G := G) L :=
  nativeFinalNormalStages ψ w μ hμ 0 (fun _ _ ↦ rfl) H

#print axioms nativeFinalLevel
#print axioms nativeFinalNormalStages
#print axioms nativeFinalNormalResidualContinuous
#print axioms nativeZeroNormalStages
end CannasHarness.Smooth.Ch24NativeNormalMomentStages

