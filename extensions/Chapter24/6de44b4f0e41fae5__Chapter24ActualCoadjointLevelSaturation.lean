import CannasHarness.Chapter24ActualFixedLevelSaturationQuotient
import CannasHarness.Chapter22ActualStabilizerConjugacy
import CannasHarness.Chapter25ActualIdentityTangentAdjoint

/-! The two actual coadjoint quotients of Cannas §24.4 b013, with
the historic native Hamiltonian data and continuous real dual. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeLevelSaturation

open Ch22OrbitStabilizer Ch25CompactAdjoint
open Chapter24ActualLevelSaturation

variable {D E G M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine coadjoint action on the actual continuous dual:
compose with the adjoint of the inverse group element. -/
@[reducible] def actualDualAction : MulAction G (D →L[ℝ] ℝ) where
  smul g z := z.comp (show D →L[ℝ] D from identityTangentAd g⁻¹)
  one_smul z := by
    change z.comp (show D →L[ℝ] D from identityTangentAd (D := D) (1 : G)⁻¹) = z
    rw [inv_one,identityTangentAd_one]
    rfl
  mul_smul g h z := by
    change z.comp (show D →L[ℝ] D from identityTangentAd ((g*h)⁻¹)) =
      (z.comp (show D →L[ℝ] D from identityTangentAd h⁻¹)).comp
        (show D →L[ℝ] D from identityTangentAd g⁻¹)
    rw [mul_inv_rev,identityTangentAd_mul]
    rfl

omit [FiniteDimensional ℝ D] in
theorem actualDualAction_eval (g : G) (z : D →L[ℝ] ℝ) (x : D) :
    letI : MulAction G (D →L[ℝ] ℝ) := actualDualAction
    (g • z) x = z (adjointAtOne (D := D) g⁻¹ x) := rfl

variable (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
  (ξ : D →L[ℝ] ℝ)

include hμ in
omit [FiniteDimensional ℝ D] in
theorem nativeMomentEquivariance :
    letI : MulAction G M := asMulAction ψ
    letI : MulAction G (D →L[ℝ] ℝ) := actualDualAction
    ∀ (g : G) (x : M), μ (g • x) = g • μ x := by
  intro g x
  ext v
  exact hμ.equivariant g x v

/-- The original fiber quotient uses the actual coadjoint stabilizer,
not an arbitrary subgroup or a freely acting replacement. -/
abbrev NativeFixedQuotient :=
  letI : MulAction G M := asMulAction ψ
  letI : MulAction G (D →L[ℝ] ℝ) := actualDualAction
  FixedLevelQuotient μ ξ (nativeMomentEquivariance ψ w μ hμ)

/-- The original saturated quotient uses the entire actual coadjoint orbit
and the entire group, with the inherited and quotient topologies. -/
abbrev NativeSaturatedQuotient :=
  letI : MulAction G M := asMulAction ψ
  letI : MulAction G (D →L[ℝ] ℝ) := actualDualAction
  SaturatedLevelQuotient μ ξ (nativeMomentEquivariance ψ w μ hμ)

variable [CompactSpace G]

def nativeLevelSaturationHomeomorph :
    NativeFixedQuotient ψ w μ hμ ξ ≃ₜ NativeSaturatedQuotient ψ w μ hμ ξ := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction G (D →L[ℝ] ℝ) := actualDualAction
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ,D) ∞
  letI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  exact fixedToSaturatedQuotientHomeomorph μ ξ (nativeMomentEquivariance ψ w μ hμ)
    hμ.smooth.continuous

omit [FiniteDimensional ℝ D] in
theorem nativeLevelSaturationHomeomorph_mk :
    letI : MulAction G M := asMulAction ψ
    letI : MulAction G (D →L[ℝ] ℝ) := actualDualAction
    ∀ p : fixedLevel μ ξ (nativeMomentEquivariance ψ w μ hμ),
      nativeLevelSaturationHomeomorph ψ w μ hμ ξ (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G ξ)
          (fixedLevel μ ξ (nativeMomentEquivariance ψ w μ hμ))) p) =
        Quotient.mk (MulAction.orbitRel G (saturatedLevel μ ξ (nativeMomentEquivariance ψ w μ hμ)))
          (includeLevel μ ξ (nativeMomentEquivariance ψ w μ hμ) p) :=
  fun _ ↦ rfl

#print axioms actualDualAction_eval
#print axioms nativeMomentEquivariance
#print axioms nativeLevelSaturationHomeomorph
#print axioms nativeLevelSaturationHomeomorph_mk
end CannasHarness.Smooth.Ch24NativeLevelSaturation

