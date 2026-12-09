import CannasHarness.CodexAIGCChapter24NativeStagesOrbits
import Mathlib.Topology.LocalAtTarget

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, for their actual quotient topologies. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth
open Ch24ProductMoment

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  (inferInstance : ChartedSpace (ModelProd D₁ D₂) (G₁ × G₂))

section
variable {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (h₁ : IsMomentMap (firstAction ψ) w (firstMoment μ))

local notation "B" => ProductReductionFirstQuotient h₁
local notation "ν" => productReductionSecondMoment h₁ (secondMoment_crossInvariant h)
local notation "Z" => {p : M // μ p = 0}
local notation "S" => {b : B // ν b = 0}
local notation "comm" => (fun a b p => (factorActions_commute ψ a b p).symm)
local notation "A" => productReductionResidualMulAction h₁ (firstMoment_crossInvariant h) comm

open Set Topology Function

local notation "L" => ProductReductionFirstLevel (firstMoment μ)
local notation "π" => productReductionFirstProjection h₁
local notation "s" => ({b : B | ν b = 0} : Set B)

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The actual direct zero level has the subspace topology of the
saturated preimage of the residual zero level in the first level. -/
def directZeroPreimageHomeomorph : Z ≃ₜ (π ⁻¹' s : Set L) where
  toFun z := ⟨⟨z.val, ((productMoment_eq_zero_iff μ z.val).1 z.property).1⟩,
    ((productMoment_eq_zero_iff μ z.val).1 z.property).2⟩
  invFun z := ⟨z.val.val, (productMoment_eq_zero_iff μ z.val.val).2
    ⟨z.val.property, z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ D₂] in
theorem stagedLevelProjection_isOpenQuotientMap :
    IsOpenQuotientMap (stagedLevelProjection h h₁) := by
  let e := directZeroPreimageHomeomorph h h₁
  have he : IsOpenQuotientMap e := ⟨e.surjective, e.continuous, e.isOpenMap⟩
  exact ((productReductionProjection_isOpenQuotientMap h₁).restrictPreimage s).comp he

local notation "R" => MulAction.orbitRel (G₁ × G₂) Z
local notation "T" => MulAction.orbitRel G₂ S

/-- The canonical point-set equivalence is a homeomorphism in the
unchanged native quotient topologies; smoothness is not asserted. -/
def stagedOrbitHomeomorph :
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    Quotient R ≃ₜ Quotient T := by
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  change Quotient R ≃ₜ Quotient T
  let e := stagedOrbitEquiv h h₁
  have hf : IsOpenQuotientMap (Quotient.mk T ∘ stagedLevelProjection h h₁) := by
    letI : ContinuousConstSMul G₂ S := by
      constructor
      intro g
      apply Continuous.subtype_mk
      change Continuous (fun x : S => productReductionResidualAction h₁
        (firstMoment_crossInvariant h) comm g x.val)
      exact (productReductionResidualAction_continuous h₁
        (firstMoment_crossInvariant h) comm).comp
        (continuous_const.prodMk continuous_subtype_val)
    exact (show IsOpenQuotientMap (Quotient.mk T) from
      ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩).comp
        (stagedLevelProjection_isOpenQuotientMap h h₁)
  have hcomp : e ∘ Quotient.mk R = Quotient.mk T ∘ stagedLevelProjection h h₁ := by
    funext x
    exact stagedOrbitEquiv_mk h h₁ x
  have hcont : Continuous e := isQuotientMap_quotient_mk'.continuous_iff.mpr (hcomp ▸ hf.continuous)
  have hopen : IsOpenMap e := by
    intro u hu
    have hu' := hf.isOpenMap ((Quotient.mk R) ⁻¹' u)
      (hu.preimage continuous_quotient_mk')
    rw [← hcomp, image_comp, (Quotient.mk_surjective : Surjective (Quotient.mk R)).image_preimage] at hu'
    exact hu'
  exact e.toHomeomorphOfContinuousOpen hcont hopen

#print axioms directZeroPreimageHomeomorph
#print axioms stagedLevelProjection_isOpenQuotientMap
#print axioms stagedOrbitHomeomorph
end
end CannasHarness.Smooth
