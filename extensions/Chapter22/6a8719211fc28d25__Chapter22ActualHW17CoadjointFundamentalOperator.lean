import CannasHarness.Chapter22ActualHW17AdjointGenerator

/-! Continuous linear parameter dependence of the actual infinitesimal
coadjoint action and the genuine sign of its linear vector-field bracket.
The continuous endomorphisms are derived from the native adjoint
differential, not from an assumed representation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

local notation "D" => (E →L[ℝ] ℝ)
local notation "V" => (E →L[ℝ] E)
local notation "𝔤" => GroupLieAlgebra I G

def actualCoadjointInfinitesimalFamily : D →L[ℝ] E →L[ℝ] D :=
  let dA : E →L[ℝ] V := mfderiv I 𝓘(ℝ,V) (actualAdjoint (G := G) I) (1 : G)
  let P : (V →L[ℝ] D) →L[ℝ] (E →L[ℝ] D) :=
    (ContinuousLinearMap.compL ℝ E V D).flip (-dA)
  P.comp (ContinuousLinearMap.compL ℝ E E ℝ)

def actualCoadjointFundamentalOperator (X : E) : D →L[ℝ] D :=
  (actualCoadjointInfinitesimalFamily (G := G) I).flip X

theorem actualCoadjointInfinitesimalFamily_eq (η : D) :
    actualCoadjointInfinitesimalFamily (G := G) I η = actualCoadjointOrbitDerivative (G := G) I η := by
  ext X : 1
  ext Y : 1
  let A : E →L[ℝ] V := mfderiv I 𝓘(ℝ,V) (actualAdjoint (G := G) I) (1 : G)
  change η ((- A) X Y) = _
  rw [neg_apply,neg_apply,η.map_neg]
  exact (actualCoadjointOrbitDerivative_apply I η X Y).symm

theorem actualCoadjointFundamentalOperator_eq (η : D) (X : 𝔤) :
    actualCoadjointFundamentalOperator (G := G) I X η =
      actualCoadjointOrbitDerivative (G := G) I η X := by
  exact congrArg (fun T : E →L[ℝ] D => T X) (actualCoadjointInfinitesimalFamily_eq (G := G) I η)

variable [I.Boundaryless] [CompleteSpace E]

local instance nativeFundamentalLieThree : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)

theorem actualCoadjointFundamentalOperator_apply (η : D) (X Y : 𝔤) :
    actualCoadjointFundamentalOperator (G := G) I X η Y = η (show E from (⁅Y,X⁆ : 𝔤)) := by
  rw [actualCoadjointFundamentalOperator_eq]
  exact homework17_2_actual_coadjoint_generator I η X Y

def actualKksPairingFamily : D →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  let dA : E →L[ℝ] V := mfderiv I 𝓘(ℝ,V) (actualAdjoint (G := G) I) (1 : G)
  let P : (V →L[ℝ] D) →L[ℝ] (E →L[ℝ] D) :=
    (ContinuousLinearMap.compL ℝ E V D).flip dA
  P.comp (ContinuousLinearMap.compL ℝ E E ℝ)

omit [CompleteSpace E] in
theorem actualKksPairingFamily_apply (η : D) (X Y : 𝔤) :
    actualKksPairingFamily (G := G) I η X Y = η (show E from (⁅X,Y⁆ : 𝔤)) :=
  congrArg (fun z : 𝔤 => η z) (homework17_1_actual_adjoint_generator I X Y)

theorem actualCoadjointFundamentalOperator_antiBracket (η : D) (X Y : 𝔤) :
    actualCoadjointFundamentalOperator (G := G) I Y
          (actualCoadjointFundamentalOperator (G := G) I X η) -
      actualCoadjointFundamentalOperator (G := G) I X
          (actualCoadjointFundamentalOperator (G := G) I Y η) =
      -actualCoadjointFundamentalOperator (G := G) I (⁅X,Y⁆ : 𝔤) η := by
  ext Z : 1
  let W : 𝔤 := Z
  let A := actualCoadjointFundamentalOperator (G := G) I
  change A Y (A X η) W - A X (A Y η) W = -(A (⁅X,Y⁆ : 𝔤) η W)
  have hr : (⁅⁅W,Y⁆,X⁆ - ⁅⁅W,X⁆,Y⁆ : 𝔤) = -⁅W,⁅X,Y⁆⁆ := by
    rw [leibniz_lie W X Y, ← lie_skew (⁅W,Y⁆ : 𝔤) X]
    abel
  dsimp only [A]
  simp only [actualCoadjointFundamentalOperator_apply,← η.map_sub,← η.map_neg]
  exact congrArg (fun z : 𝔤 => η z) hr

#print axioms actualCoadjointInfinitesimalFamily_eq
#print axioms actualCoadjointFundamentalOperator_apply
#print axioms actualKksPairingFamily_apply
#print axioms actualCoadjointFundamentalOperator_antiBracket
end CannasHarness.Smooth.Ch22HW17.NativeGroup
