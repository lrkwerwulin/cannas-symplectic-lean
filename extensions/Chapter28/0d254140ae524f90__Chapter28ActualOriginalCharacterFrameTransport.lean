import CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant
import CannasHarness.Chapter28ActualMatchedComplexSliceReindex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualOriginalCharacterFrameTransport
open CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv
open CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex

variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype K]
variable (B : BilinForm ℝ E) (U W W' : Submodule ℝ E)
  (hW : U⊔W=B.orthogonal U) (hW' : U⊔W'=B.orthogonal U)
  (hD : Disjoint U W) (hD' : Disjoint U W')
  (τ : W'≃L[ℝ](K→ℂ))
local notation "C" => actualSameOrbitTransverseSliceEquiv U (B.orthogonal U) W hW hW' hD hD'

/-- An actual original frame in one native symplectic complement
is transported to the other actual complementary slice through
the true native quotient. The old primitive labels are retained. -/
def actualTransportedOriginalCharacterFrame : W≃L[ℝ](K→ℂ) :=
  (C).trans τ

omit [Fintype K] in
theorem actualTransportedOriginalCharacterFrame_apply (w : W) :
    actualTransportedOriginalCharacterFrame B U W W' hW hW' hD hD' τ w=τ (C w) := rfl

/-- The original entire signed area tensor transfers, not a
rescaled tensor and not merely the complex dimensions. -/
theorem actualTransportedOriginalCharacterFrame_form (hAlt : B.IsAlt)
    (hForm : ∀ x y : W',actualStandardSlicePair (τ x) (τ y)=B x.val y.val) (x y : W) :
    let S := actualTransportedOriginalCharacterFrame B U W W' hW hW' hD hD' τ
    actualStandardSlicePair (S x) (S y)=B x.val y.val := by
  change actualStandardSlicePair (τ (C x)) (τ (C y))=B x.val y.val
  exact (hForm (C x) (C y)).trans
    (actualSameOrbitTransverseSliceEquiv_preserves_form U (B.orthogonal U) W W' hW hW' hD hD' B hAlt rfl x y)

variable {G : Type} [Group G]

omit [Fintype K] in
/-- The same genuine full stabilizer acts by the same literal
characters in the transported coordinates. Independent creation
of a different set of weights or a matching permutation is
neither assumed nor necessary. -/
theorem actualTransportedOriginalCharacterFrame_action
    (ρ : G→*(E≃L[ℝ]E))
    (hUρ : ∀ (g : G)(u : E),u∈U→ρ g u∈U)
    (hWρ : ∀ (g : G)(w : W),ρ g w.val∈W)
    (hWρ' : ∀ (g : G)(w : W'),ρ g w.val∈W')
    (χ : K→G→*Circle)
    (hχ : ∀ (g : G)(w : W')(j : K),
      τ (actualRestrictedLinearNormalRep ρ W' hWρ' g w) j=(χ j g:ℂ)*τ w j)
    (g : G) (w : W) (j : K) :
    let S := actualTransportedOriginalCharacterFrame B U W W' hW hW' hD hD' τ
    S (actualRestrictedLinearNormalRep ρ W hWρ g w) j=(χ j g:ℂ)*S w j := by
  change τ (C (actualRestrictedLinearNormalRep ρ W hWρ g w)) j=(χ j g:ℂ)*τ (C w) j
  rw [actualSameOrbitTransverseSliceEquiv_intertwines U (B.orthogonal U) W W' hW hW' hD hD'
    ρ hUρ hWρ hWρ' g w]
  exact hχ g (C w) j

end CannasHarness.Chapter28ActualOriginalCharacterFrameTransport
