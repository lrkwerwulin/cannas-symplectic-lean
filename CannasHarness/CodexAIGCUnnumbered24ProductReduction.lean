import CannasHarness.CodexAIGCReduction
import Mathlib.Topology.Algebra.ConstMulAction

/-! §24.3, printed p.149, PDF p.157:b006–b008.
For two commuting factor actions, the residual action and second invariant
moment descend to the actual first-stage quotient. This does not assert
the residual moment identity or the exercise on iterated reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold
open Topology Set Function Filter

namespace CannasHarness.Smooth

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ, D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ, D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ψ₁ : SmoothAction D₁ G₁ E M} {ψ₂ : SmoothAction D₂ G₂ E M}
  {w : SymplecticForm E M} {μ₁ : M → D₁ →L[ℝ] ℝ}
  {μ₂ : M → D₂ →L[ℝ] ℝ}

abbrev ProductReductionFirstLevel (μ₁ : M → D₁ →L[ℝ] ℝ) := {x : M // μ₁ x = 0}
local notation "Z" => ProductReductionFirstLevel μ₁

/-- The exact orbit relation of the existing first-factor zero-level action. -/
def productReductionFirstSetoid (h₁ : IsMomentMap ψ₁ w μ₁) : Setoid Z :=
  letI : MulAction G₁ Z := zeroLevelAction h₁
  MulAction.orbitRel G₁ Z

abbrev ProductReductionFirstQuotient (h₁ : IsMomentMap ψ₁ w μ₁) :=
  Quotient (productReductionFirstSetoid h₁)

def productReductionFirstProjection (h₁ : IsMomentMap ψ₁ w μ₁) :
    Z → ProductReductionFirstQuotient h₁ := Quotient.mk (productReductionFirstSetoid h₁)

theorem productReductionProjection_isOpenQuotientMap (h₁ : IsMomentMap ψ₁ w μ₁) :
    IsOpenQuotientMap (productReductionFirstProjection h₁) := by
  letI : MulAction G₁ Z := zeroLevelAction h₁
  haveI : ContinuousConstSMul G₁ Z := by
    constructor
    intro g
    apply Continuous.subtype_mk
    change Continuous (fun z : Z => ψ₁.action g z.1)
    exact ψ₁.smooth.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  exact ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩

/-- Cross invariance of μ₁ restricts the second action to the literal zero level. -/
def productReductionResidualOnLevel
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x) (g : G₂) (x : Z) : Z :=
  ⟨ψ₂.action g x.1, (hInv₁ g x.1).trans x.2⟩

theorem productReductionResidualOnLevel_continuous
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x) :
    Continuous (fun gx : G₂ × Z => productReductionResidualOnLevel hInv₁ gx.1 gx.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun gx : G₂ × Z => ψ₂.action gx.1 gx.2.1)
  exact ψ₂.smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

section Descents
variable (h₁ : IsMomentMap ψ₁ w μ₁)
local notation "Q" => ProductReductionFirstQuotient h₁
local notation "π" => productReductionFirstProjection h₁

/-- The residual operation on the original quotient classes, by commutation
of the two factor actions. -/
def productReductionResidualAction
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x)
    (hcomm : ∀ (a : G₁) (g : G₂) (x : M),
      ψ₁.action a (ψ₂.action g x) = ψ₂.action g (ψ₁.action a x))
    (g : G₂) : Q → Q :=
  Quotient.map (productReductionResidualOnLevel hInv₁ g) (by
    intro x y h
    letI : MulAction G₁ Z := zeroLevelAction h₁
    obtain ⟨a,ha⟩ := MulAction.orbitRel_apply.mp h
    apply MulAction.orbitRel_apply.mpr
    refine ⟨a, Subtype.ext ?_⟩
    have he : ψ₁.action a y.1 = x.1 := congrArg Subtype.val ha
    change ψ₁.action a (ψ₂.action g y.1) = ψ₂.action g x.1
    rw [hcomm, he])

theorem productReductionResidualAction_projection
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x)
    (hcomm : ∀ (a : G₁) (g : G₂) (x : M),
      ψ₁.action a (ψ₂.action g x) = ψ₂.action g (ψ₁.action a x))
    (g : G₂) (x : Z) :
    productReductionResidualAction h₁ hInv₁ hcomm g (π x) =
      π (productReductionResidualOnLevel hInv₁ g x) := rfl

/-- The descended operation satisfies the actual action laws. -/
def productReductionResidualMulAction
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x)
    (hcomm : ∀ (a : G₁) (g : G₂) (x : M),
      ψ₁.action a (ψ₂.action g x) = ψ₂.action g (ψ₁.action a x)) : MulAction G₂ Q where
  smul := productReductionResidualAction h₁ hInv₁ hcomm
  one_smul := by
    intro q
    induction q using Quotient.inductionOn with
    | h z => exact congrArg π (Subtype.ext (ψ₂.one z.1))
  mul_smul := by
    intro g g' q
    induction q using Quotient.inductionOn with
    | h z => exact congrArg π (Subtype.ext (ψ₂.mul g g' z.1))

theorem productReductionResidualAction_continuous
    (hInv₁ : ∀ (g : G₂) (x : M), μ₁ (ψ₂.action g x) = μ₁ x)
    (hcomm : ∀ (a : G₁) (g : G₂) (x : M),
      ψ₁.action a (ψ₂.action g x) = ψ₂.action g (ψ₁.action a x)) :
    Continuous (fun gq : G₂ × Q => productReductionResidualAction h₁ hInv₁ hcomm gq.1 gq.2) := by
  have hp := productReductionProjection_isOpenQuotientMap h₁
  have hprod := (IsOpenQuotientMap.id (X := G₂)).prodMap hp
  apply hprod.isQuotientMap.continuous_iff.mpr
  exact hp.continuous.comp (productReductionResidualOnLevel_continuous hInv₁)

/-- The invariant second moment, as a literal function on the first-stage quotient. -/
def productReductionSecondMoment
    (hInv₂ : ∀ (a : G₁) (x : M), μ₂ (ψ₁.action a x) = μ₂ x) :
    Q → D₂ →L[ℝ] ℝ :=
  Quotient.lift (fun x : Z => μ₂ x.1) (by
    intro x y h
    letI : MulAction G₁ Z := zeroLevelAction h₁
    obtain ⟨a,ha⟩ := MulAction.orbitRel_apply.mp h
    have he : ψ₁.action a y.1 = x.1 := congrArg Subtype.val ha
    rw [← he,hInv₂])

/-- The literal equality μ₂∘π₁ = ψ₂∘ι₁, prior to smoothness claims. -/
theorem productReductionSecondMoment_projection
    (hInv₂ : ∀ (a : G₁) (x : M), μ₂ (ψ₁.action a x) = μ₂ x) :
    productReductionSecondMoment h₁ hInv₂ ∘ π = μ₂ ∘ (Subtype.val : Z → M) := rfl

theorem productReductionSecondMoment_continuous (h₂ : IsMomentMap ψ₂ w μ₂)
    (hInv₂ : ∀ (a : G₁) (x : M), μ₂ (ψ₁.action a x) = μ₂ x) :
    Continuous (productReductionSecondMoment h₁ hInv₂) := by
  apply (productReductionProjection_isOpenQuotientMap h₁).isQuotientMap.continuous_iff.mpr
  rw [productReductionSecondMoment_projection]
  exact h₂.smooth.continuous.comp continuous_subtype_val

end Descents
end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.productReductionProjection_isOpenQuotientMap
#print axioms CannasHarness.Smooth.productReductionResidualAction_projection
#print axioms CannasHarness.Smooth.productReductionResidualMulAction
#print axioms CannasHarness.Smooth.productReductionResidualAction_continuous
#print axioms CannasHarness.Smooth.productReductionSecondMoment_projection
#print axioms CannasHarness.Smooth.productReductionSecondMoment_continuous
