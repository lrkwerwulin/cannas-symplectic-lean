import CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
import CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "L" => (J→Circle)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J

omit [DecidableEq I] in
/-- The real angle coefficients in the literal common marked basis. -/
def actualStockMarkedAngleVector (R:Basis (I⊕J) ℝ Vᵃ) : Uᵃ→L[ℝ]Vᵃ :=
  R.equivFun.symm.toLinearMap.toContinuousLinearMap

omit [DecidableEq I] [Fintype N] in
theorem actualStockMarkedAngleVector_sum (R:Basis (I⊕J) ℝ Vᵃ) (v:Uᵃ) :
    actualStockMarkedAngleVector R v=∑i:I⊕J,v i • R i := R.equivFun_symm_apply v

omit [DecidableEq I] in
/-- Exactly the old integer monomial mark sends the actual two-factor
period-one exponentials to the true period-one exponential in the
original stock torus along its real integral-basis vector. -/
theorem actualStockMarkedAngleVector_periodExp
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ Vᵃ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (v:Uᵃ) :
    actualStockOverlapPairMark B (actualStockCornerPairPeriodExp v)=
      actualStockPeriodExp (actualStockMarkedAngleVector R v) := by
  let A:J→ℝ := v∘Sum.inr
  let Z:I→ℝ := v∘Sum.inl
  let B₁ : N→J→ℤ := fun n j↦B (Sum.inr j) n
  let B₀ : N→I→ℤ := fun n i↦B (Sum.inl i) n
  have he {K:Type} (w:K→ℝ) : actualStockPeriodExp w=actualTorusPeriodization w := rfl
  have h₁ : integerTorusHom B₁ (actualStockPeriodExp A)=actualStockPeriodExp (actualRealPeriodMatrix B₁ A) := by
    simpa only [one_smul,he] using actualIntegerTorusHom_periodLine B₁ A (1:ℝ)
  have h₀ : integerTorusHom B₀ (actualStockPeriodExp Z)=actualStockPeriodExp (actualRealPeriodMatrix B₀ Z) := by
    simpa only [one_smul,he] using actualIntegerTorusHom_periodLine B₀ Z (1:ℝ)
  change integerTorusHom B₁ (actualStockPeriodExp A)*integerTorusHom B₀ (actualStockPeriodExp Z)=_
  rw [h₁,h₀,←actualStockPeriodExp_add]
  apply congrArg actualStockPeriodExp
  funext n
  rw [actualStockMarkedAngleVector_sum,Finset.sum_apply,Fintype.sum_sum_type]
  simp only [actualRealPeriodMatrix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (B (Sum.inl i) n:ℝ)*v (Sum.inl i)=v (Sum.inl i)*R (Sum.inl i) n
    rw [←congrFun (hR (Sum.inl i)) n]
    exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro j _
    change (B (Sum.inr j) n:ℝ)*v (Sum.inr j)=v (Sum.inr j)*R (Sum.inr j) n
    rw [←congrFun (hR (Sum.inr j)) n]
    exact mul_comm _ _

omit [DecidableEq I] in
/-- Full native Lie tangent of an actual marked period angle. -/
def actualStockMarkedAngleTangent (R:Basis (I⊕J) ℝ Vᵃ) : Uᵃ→L[ℝ]Dɢ :=
  actualStockPeriodExponentialJet.comp (actualStockMarkedAngleVector R)

omit [DecidableEq I] in
theorem actualStockMarkedAngleTangent_pair (R:Basis (I⊕J) ℝ Vᵃ) (v:Uᵃ) (ξ:V) :
    ξ (actualStockMarkedAngleTangent R v)=
      ∑i:I⊕J,v i*ξ (actualBookMarkedNativeBasis R i) := by
  change ξ (actualStockPeriodExponentialJet (actualStockMarkedAngleVector R v))=_
  rw [actualStockMarkedAngleVector_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,actualBookMarkedNativeBasis_apply,smul_eq_mul]

omit [DecidableEq I] in
/-- The signed, constant linear part of the *physical* affine
moment coordinates. The free sign is plus; either active family
is the true negative-deficit coordinate. -/
def actualStockMixedMomentEncodeLinear (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) : V→L[ℝ]Y S :=
  ((actualStockFreeMomentRead R).prod
    (ContinuousLinearMap.pi fun j:ActualUncollapsedIndex S↦
      -ContinuousLinearMap.apply ℝ ℝ (actualStockPeriodExponentialJet (R (Sum.inl j.val))))).prod
    (ContinuousLinearMap.pi fun j:ActualCollapsedIndex S↦
      -ContinuousLinearMap.apply ℝ ℝ (actualStockPeriodExponentialJet (R (Sum.inl j.val))))

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem actualStockMixedMomentEncode_affine (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν:V) :
    actualStockMixedMomentEncode S R c ν=
      actualStockMixedMomentEncodeLinear S R ν+actualStockMixedMomentEncode S R c 0 := by
  refine Prod.ext (Prod.ext ?_ (funext ?_)) (funext ?_)
  · change actualStockFreeMomentRead R ν=actualStockFreeMomentRead R ν+actualStockFreeMomentRead R (0:V)
    rw [map_zero,add_zero]
  · intro j
    let ξ := actualStockPeriodExponentialJet (R (Sum.inl (j:ActualUncollapsedIndex S).val))
    change c ξ-ν ξ=-ν ξ+(c ξ-(0:V) ξ)
    rw [zero_apply]
    ring
  · intro j
    let ξ := actualStockPeriodExponentialJet (R (Sum.inl (j:ActualCollapsedIndex S).val))
    change c ξ-ν ξ=-ν ξ+(c ξ-(0:V) ξ)
    rw [zero_apply]
    ring

omit [Fintype I] [Fintype J] in
theorem actualStockMixedMomentEncodeLinear_bijective (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c:V) :
    Bijective (actualStockMixedMomentEncodeLinear S R) := by
  let A := actualStockMixedMomentEncode S R c
  let D := actualStockMixedMomentEncodeLinear S R
  have hA : ∀q,A q=D q+A 0 := actualStockMixedMomentEncode_affine S R c
  refine ⟨?_,?_⟩
  · intro q w he
    apply (show LeftInverse (actualStockMixedMomentRead S R c) A from
      actualStockMixedMomentRead_encode S R c).injective
    rw [hA q,hA w,he]
  · intro y
    refine ⟨actualStockMixedMomentRead S R c (y+A 0),?_⟩
    have hE : A (actualStockMixedMomentRead S R c (y+A 0))=y+A 0 :=
      actualStockMixedMomentEncode_read S R c _
    rw [hA] at hE
    exact add_right_cancel hE

/-- The inverse of the exact signed affine moment differential.
It is defined by the actual affine bijection, not an arbitrary
choice of ambient splitting. -/
def actualStockMixedMomentReadLinear (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) : Y S→L[ℝ]V :=
  (LinearEquiv.ofBijective (actualStockMixedMomentEncodeLinear S R).toLinearMap
    (actualStockMixedMomentEncodeLinear_bijective S R 0)).symm.toLinearMap.toContinuousLinearMap

theorem actualStockMixedMomentReadLinear_inverse (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (x:Y S) :
    actualStockMixedMomentEncodeLinear S R (actualStockMixedMomentReadLinear S R x)=x :=
  (LinearEquiv.ofBijective (actualStockMixedMomentEncodeLinear S R).toLinearMap
    (actualStockMixedMomentEncodeLinear_bijective S R 0)).apply_symm_apply x

theorem actualStockMixedMomentReadLinear_leftInverse (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (q:V) :
    actualStockMixedMomentReadLinear S R (actualStockMixedMomentEncodeLinear S R q)=q :=
  (LinearEquiv.ofBijective (actualStockMixedMomentEncodeLinear S R).toLinearMap
    (actualStockMixedMomentEncodeLinear_bijective S R 0)).symm_apply_apply q

theorem actualStockMixedMomentEncode_hasFDerivAt (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c q:V) :
    HasFDerivAt (actualStockMixedMomentEncode S R c) (actualStockMixedMomentEncodeLinear S R) q := by
  refine ((actualStockMixedMomentEncodeLinear S R).hasFDerivAt.add_const
    (actualStockMixedMomentEncode S R c 0)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall (actualStockMixedMomentEncode_affine S R c)

/-- The angle coefficients define an actual one-form in physical moment
coordinates: its evaluation uses the inverse signed moment differential
and the genuine calibrated tangent of the lift in the original group. -/
def actualStockGaugeAngleOneFormOperator (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) :
    Uᵃ→L[ℝ](Y S→L[ℝ]ℝ) :=
  (actualStockMixedMomentReadLinear S R).flip.comp (actualStockMarkedAngleTangent R)

@[simp] theorem actualStockGaugeAngleOneFormOperator_apply
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (a:Uᵃ) (x:Y S) :
    actualStockGaugeAngleOneFormOperator S R a x=
      actualStockMixedMomentReadLinear S R x (actualStockMarkedAngleTangent R a) := rfl

#print axioms actualStockMarkedAngleVector_periodExp
#print axioms actualStockMarkedAngleTangent_pair
#print axioms actualStockMixedMomentEncode_hasFDerivAt
#print axioms actualStockMixedMomentReadLinear_inverse
#print axioms actualStockGaugeAngleOneFormOperator_apply
end CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
