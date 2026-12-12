import CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace RawActualIntrinsicGaugePullback
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualCenteredRelativePhaseJet
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback
open CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev V := Fin 1→ℝ
abbrev T := Fin 1→Circle

local instance rawRotationAction : MulAction T ℂ where
  smul a z := (a 0:ℂ)*z
  one_smul z := by change ((1:Circle):ℂ)*z=z;rw [Circle.coe_one,one_mul]
  mul_smul a b z := by
    change ((a 0*b 0:Circle):ℂ)*z=(a 0:ℂ)*((b 0:ℂ)*z)
    rw [Circle.coe_mul,mul_assoc]

/-- Nonzero generator in the genuine complex rotation, with literal
book period: the derivative is 2πi, not i and not zero. -/
theorem raw_actual_period_rotation_nonzero :
    actualStockPeriodGenerator (K:=Fin 1) (E:=ℂ) (1:ℂ) (fun _↦1)=
      ((2*Real.pi:ℝ):ℂ)*Complex.I := by
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 1↦ℝ) 0
  have hL : HasFDerivAt (fun x : V↦x 0) L 0 := L.hasFDerivAt
  have h := (bookPolarAngularFactor_hasDerivAt (0:ℝ)).hasFDerivAt.comp (0:V) hL
  have h' : HasFDerivAt (fun x : V↦bookPolarAngularFactor (x 0)) _ (0:V) := h
  have he : (fun x : V↦actualStockPeriodAction (x,(1:ℂ)))=(fun x↦bookPolarAngularFactor (x 0)) := by
    funext x
    change (actualStockPeriodExp x 0:ℂ)*1=bookPolarAngularFactor (x 0)
    exact mul_one _
  unfold actualStockPeriodGenerator
  rw [he,mfderiv_eq_fderiv,h'.fderiv]
  change ((1:ℝ) • ((((2*Real.pi:ℝ):ℂ)*Complex.I)*bookPolarAngularFactor 0))=_
  rw [one_smul]
  simp [bookPolarAngularFactor]

example (D U : Set V) (hU : IsOpen U) (a : V→T)
    (ha : ∀ k,ContDiffOn ℝ ∞ (fun y=>(a y k:ℂ)) (D∩U)) (c : V) (hc : c∈D∩U) :
    ∃ W : Set V,IsOpen W ∧ c∈W ∧ W⊆U ∧ ∃ τ : V→V,
      τ c=0 ∧ ContDiffOn ℝ ∞ τ (D∩W) ∧
      (∀ x∈D∩W,a x=a c*actualStockPeriodExp (τ x)) ∧
      (∀ x∈D∩W,HasFDerivWithinAt τ (actualMarkedPhaseLog D a x) (D∩W) x) :=
  exists_actualCenteredRelativePhaseJet D U hU a ha c hc

example (S U : Set V) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (a : V→T)
    (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (S∩U)) (p : V) (hp : p∈S∩U) :
    actualRelativePhaseDefect S (fun y↦(a y)⁻¹) p= -actualRelativePhaseDefect S a p :=
  actualRelativePhaseInv_defect S U hS hU a ha p hp
end RawActualIntrinsicGaugePullback

#print axioms CannasHarness.Chapter28ActualCenteredRelativePhaseJet.exists_actualCenteredRelativePhaseJet
#print axioms CannasHarness.Chapter28ActualCenteredRelativePhaseJet.actualRelativePhaseAngle_moment_derivative
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet.actualNativeRelativeGauge
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet.actualNativeRelativeGauge_mfderiv
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback.actualNativeTwoForm_add_first
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback.actualNativeTwoForm_add_second
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback.actualNativeForm_pullback_apply_pair
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback.actualMarkedMomentDerivative_component
#print axioms CannasHarness.Chapter28ActualIntrinsicRelativeGaugePullback.actualIntrinsicRelativeGauge_pullback_eq_defect
#print axioms CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion.actualRelativePhaseInv_smooth
#print axioms CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion.actualMarkedPhaseLog_unit
#print axioms CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion.actualRelativePhaseInv_defect
#print axioms CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion.actualIntrinsicRelativeGauge_pullback_eq_of_defect_zero
#print axioms CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion.actualRelativeGauge_defect_zero_of_interior_submersions
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodExp
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodExp_zero
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodExp_native_smooth
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodAction
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodAction_zero
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodAction_native_smooth
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodGenerator
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodAction_at_zero_jet
#print axioms CannasHarness.Chapter28ActualStockPeriodActionJet.actualStockPeriodGenerator_momentDerivative_zero
#print axioms RawActualIntrinsicGaugePullback.raw_actual_period_rotation_nonzero
