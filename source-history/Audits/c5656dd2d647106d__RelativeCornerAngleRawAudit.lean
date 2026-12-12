import CannasHarness.Chapter28RelativeCornerSymplecticShear
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace RelativeCornerAngleRawAudit
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
open CannasHarness.Chapter28RelativeCornerSymplecticShear

section Angle
variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : E→ι→ℂ) (S : Set E) (c : E)
  (hA : ContDiffOn ℝ ∞ a S) (hc : c∈S) (hN : ∀x∈S,∀i : ι,‖a x i‖=1)
example :
    ∃ e : ℝ,0<e ∧ ContDiffOn ℝ ∞ (fun x i ↦
      Complex.arg ((a c i)⁻¹*a x i)/(2*Real.pi)) (Metric.ball c e∩S) ∧
      (∀i : ι,Complex.arg ((a c i)⁻¹*a c i)/(2*Real.pi)=0) ∧
      ∀x∈Metric.ball c e∩S,∀i : ι,
        a c i*(Circle.exp (2*Real.pi*cornerPeriodOneLift a c x i):ℂ)=a x i := by
  obtain ⟨e,he,hF,h0,hR⟩ := actualCornerPeriodOneLift_exists a S c hA hc hN
  refine ⟨e,he,hF,?_,hR⟩
  intro i
  exact congrFun h0 i

example (q : E) (i : ι) (B : E→L[ℝ]ℂ)
    (hB : HasFDerivWithinAt (fun x ↦ a x i) B S q) (hz : (a c i)⁻¹*a q i∈Complex.slitPlane) :
    HasFDerivWithinAt (fun x ↦ Complex.arg ((a c i)⁻¹*a x i)/(2*Real.pi))
      (actualPeriodOneAngleDifferential (a q i) B) S q :=
  cornerPeriodOneLift_hasFDerivWithinAt a c q i S B hB hz

example (c' q : E) (i : ι) (B : E→L[ℝ]ℂ) (hq : UniqueDiffWithinAt ℝ S q)
    (hB : HasFDerivWithinAt (fun x ↦ a x i) B S q)
    (hC : cornerPhaseRatio a c q i∈Complex.slitPlane)
    (hC' : cornerPhaseRatio a c' q i∈Complex.slitPlane) :
    fderivWithin ℝ (fun x ↦ cornerPeriodOneLift a c x i) S q =
      fderivWithin ℝ (fun x ↦ cornerPeriodOneLift a c' x i) S q :=
  cornerPeriodOneLift_centers_same_withinDerivative a c c' q i S hq B hB hC hC'

example (w : ℂ) (B : E→L[ℝ]ℂ) (v : E) :
    actualPeriodOneAngleDifferential w B v=((w⁻¹*B v).im)/(2*Real.pi) :=
  actualPeriodOneAngleDifferential_apply w B v
end Angle

section Shear
variable {ι : Type} [Fintype ι]
example (τ : (ι→ℝ)→(ι→ℝ)) (c : ι→ℝ) (e R : ℝ) (hR : 0<R)
    (hτ : ContDiffOn ℝ ∞ τ (Metric.ball c e∩finiteHalfMomentCorner R))
    (hSym : ∀q∈Metric.ball c e∩finitePositiveMomentCorner R,∀v w,
      cornerCanonicalTensor (cornerAngleShear (fderiv ℝ τ q) v) (cornerAngleShear (fderiv ℝ τ q) w)=
        cornerCanonicalTensor v w)
    (q : ι→ℝ) (hq : q∈Metric.ball c e∩finiteHalfMomentCorner R) (x y : ι→ℝ) :
    cornerDot y (fderivWithin ℝ τ (Metric.ball c e∩finiteHalfMomentCorner R) q x)=
      cornerDot x (fderivWithin ℝ τ (Metric.ball c e∩finiteHalfMomentCorner R) q y) :=
  (cornerAngleShear_symplectic_iff _).mp (finiteMomentCorner_shear_extends τ c e R hR hτ hSym q hq) x y
end Shear

private def asymmetric : (Fin 2→ℝ)→L[ℝ](Fin 2→ℝ) :=
  ContinuousLinearMap.pi fun i ↦ if i=0 then ContinuousLinearMap.proj (1:Fin 2) else 0

/-- A true nonsymmetric shear is rejected by the signed canonical
criterion, so not every phase gives a symplectic transition. -/
theorem real_offdiagonal_shear_not_symplectic :
    ¬∀v w,cornerCanonicalTensor (cornerAngleShear asymmetric v) (cornerAngleShear asymmetric w)=
      cornerCanonicalTensor v w := by
  intro h
  have hd := (cornerAngleShear_symplectic_iff asymmetric).mp h
    (Pi.single (1:Fin 2) (1:ℝ)) (Pi.single (0:Fin 2) (1:ℝ))
  norm_num [cornerDot,asymmetric,Fin.sum_univ_two,ContinuousLinearMap.pi_apply] at hd
end RelativeCornerAngleRawAudit

#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.arg_contDiffOn_slitPlane_real
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPhaseRatio
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPeriodOneLift
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPhaseRatio_self
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPeriodOneLift_self
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.two_pi_cornerPeriodOneLift
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPeriodOneLift_reconstruct
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPhaseRatio_exists_repositive_relative_ball
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.cornerPeriodOneLift_smoothOn
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngle.actualCornerPeriodOneLift_exists
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative.actualPeriodOneAngleDifferential
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative.actualPeriodOneAngleDifferential_apply
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative.cornerPeriodOneLift_hasFDerivWithinAt
#print axioms CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative.cornerPeriodOneLift_centers_same_withinDerivative
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.cornerDot
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.cornerCanonicalTensor
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.cornerAngleShear
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.cornerAngleShear_expansion
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.cornerAngleShear_symplectic_iff
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.continuous_cornerDot_right
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.cornerAngleShear_within_of_dense_regular
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finiteHalfMomentCorner
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finitePositiveMomentCorner
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finitePositiveMomentCorner_isOpen
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finitePositiveMomentCorner_subset_half
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finiteHalfMomentCorner_uniqueDiff
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finiteHalfMomentCorner_relBall_subset_closure_positive
#print axioms CannasHarness.Chapter28RelativeCornerSymplecticShear.finiteMomentCorner_shear_extends
#print axioms RelativeCornerAngleRawAudit.real_offdiagonal_shear_not_symplectic
