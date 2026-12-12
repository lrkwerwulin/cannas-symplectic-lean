import CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
import CannasHarness.Chapter28ActualThreeMarkMomentOverlap
import CannasHarness.Chapter28ActualPhysicalAffineGerms

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.Chapter28ActualThreeMarkAffineGermCocycle
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualPhysicalAffineGerms

variable {N:Type} [Fintype N]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Rᵖ" => (N→ℝ)
local notation "G" => (N→Circle)

/-- The value and the actual physical covector of a transition,
calibrated on the original torus period-one tangent. -/
def actualOriginalPhysicalAffineTransition
    (a a':V→Rᵖ) (f f':V→ℝ) (q:V) : ℝ × (V→L[ℝ]ℝ) :=
  (f q-f' q,actualOriginalPhysicalAngleCovector (a q-a' q))

theorem actualOriginalPhysicalAffineTransition_eqOn
    (a a':V→Rᵖ) (f f':V→ℝ) (C C':G) (Q:Set V) (q:V)
    (h:ActualCrossMarkPhysicalAffineDefect a a' f f' C C' Q q) :
    EqOn (fun v↦f v-f' v)
      (actualPhysicalAffineEval q (actualOriginalPhysicalAffineTransition a a' f f' q)) Q := by
  exact h.2.2.2.2.2

theorem actualOriginalPhysicalAffineTransition_unique
    (a a':V→Rᵖ) (f f':V→ℝ) (C C':G) (Q:Set V) (q:V)
    (h:ActualCrossMarkPhysicalAffineDefect a a' f f' C C' Q q)
    (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (hq:q∈Q)
    (j:ℝ × (V→L[ℝ]ℝ)) (hj:EqOn (fun v↦f v-f' v) (actualPhysicalAffineEval q j) Q) :
    j=actualOriginalPhysicalAffineTransition a a' f f' q :=
  actualPhysicalAffineEval_eqOn_injective q Q hQ hi hq _ _
    (hj.symm.trans (actualOriginalPhysicalAffineTransition_eqOn a a' f f' C C' Q q h))

theorem actualOriginalPhysicalAffineTransition_cocycle
    (a₀ a₁ a₂:V→Rᵖ) (f₀ f₁ f₂:V→ℝ) (q:V) :
    actualOriginalPhysicalAffineTransition a₀ a₁ f₀ f₁ q+
      actualOriginalPhysicalAffineTransition a₁ a₂ f₁ f₂ q=
      actualOriginalPhysicalAffineTransition a₀ a₂ f₀ f₂ q := by
  apply Prod.ext
  · exact sub_add_sub_cancel _ _ _
  · change actualOriginalPhysicalAngleCovector (a₀ q-a₁ q)+
      actualOriginalPhysicalAngleCovector (a₁ q-a₂ q)=actualOriginalPhysicalAngleCovector (a₀ q-a₂ q)
    rw [←map_add,sub_add_sub_cancel]

/-- The three germ equalities on the actual pair domains record
their common physical affine class. The three stored original
within differentials and constants have literally additive
affine coefficients. The phase ratios record the independent
constant phases of the three genuine anchors. -/
structure ActualThreeMarkPhysicalAffineGermCocycle
    (Y₀₁ Y₁₂ Y₀₂ Y Q:Set V) (q:V) (a₀ a₁ a₂:V→Rᵖ) (f₀ f₁ f₂:V→ℝ) (C₀ C₁ C₂:G) : Prop where
  defect₀₁ : ActualCrossMarkPhysicalAffineDefect a₀ a₁ f₀ f₁ C₀ C₁ Q q
  defect₁₂ : ActualCrossMarkPhysicalAffineDefect a₁ a₂ f₁ f₂ C₁ C₂ Q q
  defect₀₂ : ActualCrossMarkPhysicalAffineDefect a₀ a₂ f₀ f₂ C₀ C₂ Q q
  affine_cocycle : actualOriginalPhysicalAffineTransition a₀ a₁ f₀ f₁ q+
    actualOriginalPhysicalAffineTransition a₁ a₂ f₁ f₂ q=actualOriginalPhysicalAffineTransition a₀ a₂ f₀ f₂ q
  period_cocycle : actualStockPeriodExp (a₀ q-a₁ q)*actualStockPeriodExp (a₁ q-a₂ q)=
    actualStockPeriodExp (a₀ q-a₂ q)
  class₀₁ : actualPhysicalAffineGermClass Y₀₁ q f₀=actualPhysicalAffineGermClass Y₀₁ q f₁
  class₁₂ : actualPhysicalAffineGermClass Y₁₂ q f₁=actualPhysicalAffineGermClass Y₁₂ q f₂
  class₀₂ : actualPhysicalAffineGermClass Y₀₂ q f₀=actualPhysicalAffineGermClass Y₀₂ q f₂
  common_class : actualPhysicalAffineGermClass Y q f₀=actualPhysicalAffineGermClass Y q f₁ ∧
    actualPhysicalAffineGermClass Y q f₁=actualPhysicalAffineGermClass Y q f₂

theorem actualThreeMarkPhysicalAffineGermCocycle_of_corner
    (Y₀₁ Y₁₂ Y₀₂ Y Q:Set V) (q:V) (a₀ a₁ a₂:V→Rᵖ) (f₀ f₁ f₂:V→ℝ) (C₀ C₁ C₂:G)
    (h₀₁:ActualCrossMarkPhysicalAffineDefect a₀ a₁ f₀ f₁ C₀ C₁ Q q)
    (h₁₂:ActualCrossMarkPhysicalAffineDefect a₁ a₂ f₁ f₂ C₁ C₂ Q q)
    (h₀₂:ActualCrossMarkPhysicalAffineDefect a₀ a₂ f₀ f₂ C₀ C₂ Q q)
    (n₀₁:ActualPhysicalRelativeNeighborhood Y₀₁ q Q)
    (n₁₂:ActualPhysicalRelativeNeighborhood Y₁₂ q Q)
    (n₀₂:ActualPhysicalRelativeNeighborhood Y₀₂ q Q)
    (hs₀₁:Y⊆Y₀₁) (hs₁₂:Y⊆Y₁₂) :
    ActualThreeMarkPhysicalAffineGermCocycle Y₀₁ Y₁₂ Y₀₂ Y Q q a₀ a₁ a₂ f₀ f₁ f₂ C₀ C₁ C₂ := by
  have e₀₁ := actualPhysicalAffineGermClass_eq_of_relativeCorner Y₀₁ Q q f₀ f₁ _
    (actualOriginalPhysicalAffineTransition_eqOn a₀ a₁ f₀ f₁ C₀ C₁ Q q h₀₁) n₀₁
  have e₁₂ := actualPhysicalAffineGermClass_eq_of_relativeCorner Y₁₂ Q q f₁ f₂ _
    (actualOriginalPhysicalAffineTransition_eqOn a₁ a₂ f₁ f₂ C₁ C₂ Q q h₁₂) n₁₂
  have e₀₂ := actualPhysicalAffineGermClass_eq_of_relativeCorner Y₀₂ Q q f₀ f₂ _
    (actualOriginalPhysicalAffineTransition_eqOn a₀ a₂ f₀ f₂ C₀ C₂ Q q h₀₂) n₀₂
  refine ⟨h₀₁,h₁₂,h₀₂,actualOriginalPhysicalAffineTransition_cocycle a₀ a₁ a₂ f₀ f₁ f₂ q,?_,e₀₁,e₁₂,e₀₂,?_,?_⟩
  · rw [←actualStockPeriodExp_add,sub_add_sub_cancel]
  · exact congrArg (actualPhysicalAffineGermRestriction hs₀₁ q) e₀₁
  · exact congrArg (actualPhysicalAffineGermRestriction hs₁₂ q) e₁₂

theorem ActualThreeMarkPhysicalAffineGermCocycle.restrict_diagram
    {Y₀₁ Y₁₂ Y₀₂ Y Q:Set V} {q:V} {a₀ a₁ a₂:V→Rᵖ} {f₀ f₁ f₂:V→ℝ} {C₀ C₁ C₂:G}
    (h:ActualThreeMarkPhysicalAffineGermCocycle Y₀₁ Y₁₂ Y₀₂ Y Q q a₀ a₁ a₂ f₀ f₁ f₂ C₀ C₁ C₂)
    (hs₀₁:Y⊆Y₀₁) (hs₁₂:Y⊆Y₁₂) (hs₀₂:Y⊆Y₀₂) :
    actualPhysicalAffineGermRestriction hs₀₁ q (actualPhysicalAffineGermClass Y₀₁ q f₀)=
      actualPhysicalAffineGermRestriction hs₁₂ q (actualPhysicalAffineGermClass Y₁₂ q f₁) ∧
    actualPhysicalAffineGermRestriction hs₁₂ q (actualPhysicalAffineGermClass Y₁₂ q f₁)=
      actualPhysicalAffineGermRestriction hs₀₂ q (actualPhysicalAffineGermClass Y₀₂ q f₂) :=
  h.common_class

#print axioms actualOriginalPhysicalAffineTransition_eqOn
#print axioms actualOriginalPhysicalAffineTransition_unique
#print axioms actualOriginalPhysicalAffineTransition_cocycle
#print axioms actualThreeMarkPhysicalAffineGermCocycle_of_corner
#print axioms ActualThreeMarkPhysicalAffineGermCocycle.restrict_diagram
end CannasHarness.Chapter28ActualThreeMarkAffineGermCocycle
