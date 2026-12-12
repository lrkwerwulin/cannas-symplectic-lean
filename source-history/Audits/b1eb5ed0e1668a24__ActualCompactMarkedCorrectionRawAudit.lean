import CannasHarness.Chapter28ActualLocalizedMarkedSymplecticCorrection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff BigOperators
namespace ActualCompactMarkedCorrectionRawAudit
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualBookPolarInverseTangent
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28ActualCornerGeneratingFunction
open CannasHarness.Chapter28ActualCornerGradientSymmetry
open CannasHarness.Chapter28ActualPhaseGaugeMap
open CannasHarness.Chapter28ActualGeneratedGaugeSymplectic
open CannasHarness.Chapter28LocalizedCornerGeneratingPotential
open CannasHarness.Chapter28ActualLocalizedMarkedSymplecticCorrection
open CannasHarness.Chapter28FiniteComplexRealSlice

section Native
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

example (a : C) (p : P) (ha : ∀i,‖a i‖=1) (hp : ∀i,0<p.2 i) (z : C) :
    fderiv ℝ (finiteBookPolar a) p (finiteBookPolarTangentInverse a p z)=z := by
  rw [(finiteBookPolar_hasFDerivAt a p hp).fderiv]
  exact finiteBookPolarDifferential_right_inverse a p ha hp z

example (φ : V→ℝ) (r : ℝ) (hr : 0<r)
    (hφ : ContDiffOn ℝ ∞ φ (finiteHalfMomentCorner (r^2))) :
    let τ := cornerWithinGradient φ (finiteHalfMomentCorner (r^2))
    ContDiffOn ℝ ∞ (actualBookPhaseGauge τ) (actualComplexPolydisk r) ∧
      ContDiffOn ℝ ∞ (actualBookPhaseGauge (-τ)) (actualComplexPolydisk r) ∧
      (∀z∈actualComplexPolydisk r,∀v w : C,
        complexEuclideanSymplecticTensor (fderiv ℝ (actualBookPhaseGauge τ) z v)
          (fderiv ℝ (actualBookPhaseGauge τ) z w)=complexEuclideanSymplecticTensor v w) ∧
      Function.LeftInverse (actualBookPhaseGauge (-τ)) (actualBookPhaseGauge τ) ∧
      Function.RightInverse (actualBookPhaseGauge (-τ)) (actualBookPhaseGauge τ) :=
  actualGradientBookGauge_symplectic φ r hr hφ

example (c : V) (s r : ℝ) (hr : 0<r)
    (hU : closedBall c s⊆Set.pi univ (fun _ : ι↦Iio (r^2))) :
    IsCompact ((fun z : C↦fun i↦‖z i‖^2) ⁻¹' closedBall c s) ∧
    ((fun z : C↦fun i↦‖z i‖^2) ⁻¹' closedBall c s)⊆actualComplexPolydisk r :=
  actualMomentBall_compact_in_complex_disk c s r hr hU

example (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C)
    (D : Set V) (e : ℝ) (hOut : χ.rOut<e) (hD : UniqueDiffOn ℝ D)
    (hφ : ContDiffOn ℝ ∞ φ (D∩ball c e)) (q : V) (hq : q∈D) (hIn : q∈ball c χ.rIn) :
    cornerWithinGradient (localizedCornerPotential c χ φ a) D q =
      cornerWithinGradient φ (D∩ball c e) q+fixedBookPhaseAngles a :=
  localizedCornerPotential_gradient_inner c χ φ a D e hOut hD hφ q hq hIn

example (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C)
    (D : Set V) (q : V) (hq : q∈D) (hOut : q∉closedBall c χ.rOut) :
    cornerWithinGradient (localizedCornerPotential c χ φ a) D q=0 :=
  localizedCornerPotential_gradient_outside c χ φ a D q hq hOut
end Native

private abbrev C₂ := Fin 2→ℂ
private abbrev V₂ := Fin 2→ℝ

private def splitSign : C₂→L[ℝ]C₂ :=
  ContinuousLinearMap.pi fun i ↦
    if i=0 then -(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2↦ℂ) i)
    else (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2↦ℂ) i)

/-- Genuine two-coordinate unequal phase rotation. The actual
extension must match this nontrivial rotation near the joint zero
moment corner, be the identity outside the constructed compact set,
and preserve symplecticity on the whole original complex disk. -/
theorem actual_example_mixed_rotation_compact_cutoff :
    ∃ s t : ℝ,0<s ∧ s<t ∧ ∃ G : C₂→C₂,
      (∀z∈actualComplexPolydisk 1,actualComplexMomentRadii z∈ball (0:V₂) s→G z=splitSign z) ∧
      (∀z : C₂,actualComplexMomentRadii z∉closedBall (0:V₂) t→G z=z) ∧
      (∀z∈actualComplexPolydisk 1,∀v w : C₂,
        complexEuclideanSymplecticTensor (fderiv ℝ G z v) (fderiv ℝ G z w)=
          complexEuclideanSymplecticTensor v w) ∧
      IsCompact ((actualComplexMomentRadii : C₂→V₂) ⁻¹' closedBall (0:V₂) t) := by
  have hF : ContDiffOn ℝ ∞ (⇑splitSign) (actualComplexPolydisk 1) := splitSign.contDiff.contDiffOn
  have hN : ∀z∈actualComplexPolydisk 1,∀i : Fin 2,‖splitSign z i‖=‖z i‖ := by
    intro z _ i
    by_cases h : i=0 <;> simp [splitSign,h]
  have hEq : ∀z∈actualComplexPolydisk 1,∀t : Fin 2→Circle,
    splitSign (finiteCircleRotate t z)=finiteCircleRotate t (splitSign z) := by
    intro z _ t
    funext i
    by_cases h : i=0 <;> simp [splitSign,finiteCircleRotate,h]
  have hS : ∀z∈actualComplexPolydisk 1,∀v w : C₂,
    complexEuclideanSymplecticTensor (fderiv ℝ (⇑splitSign) z v) (fderiv ℝ (⇑splitSign) z w)=
      complexEuclideanSymplecticTensor v w := by
    intro z _ v w
    rw [ContinuousLinearMap.fderiv]
    unfold complexEuclideanSymplecticTensor
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i=0 <;> simp [splitSign,complexCoordinateArea,h]
  have hc : (0:V₂)∈finiteHalfMomentCorner ((1:ℝ)^2) := by
    intro i _
    change (0:ℝ)∈Ico (0:ℝ) (1^2)
    norm_num
  obtain ⟨s,t,hs,hst,G,H,hG,hH,hDG,hDH,hL,hR,hΩ,hM,hI,hK,hKDisk⟩ :=
    actualCompactMarkedSymplecticCorrection_exists (⇑splitSign) 1 zero_lt_one hF hN hEq hS 0 hc
  exact ⟨s,t,hs,hst,G,hM,fun z hz↦(hI z hz).1,hΩ,hK⟩
end ActualCompactMarkedCorrectionRawAudit

#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.bookPolarScalar_literal_inverse
#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.bookPolarScalarDifferential_right_inverse
#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.finiteBookPolarValueInverse
#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.finiteBookPolar_right_inverse
#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.finiteBookPolarTangentInverse
#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.finiteBookPolarDifferential_right_inverse
#print axioms CannasHarness.Chapter28ActualBookPolarInverseTangent.finiteBookPolarDifferential_surjective
#print axioms CannasHarness.Chapter28ActualCornerGradientSymmetry.finiteCovectorCoordinates
#print axioms CannasHarness.Chapter28ActualCornerGradientSymmetry.finiteCovectorCoordinates_pairing
#print axioms CannasHarness.Chapter28ActualCornerGradientSymmetry.cornerWithinGradient_contDiffOn
#print axioms CannasHarness.Chapter28ActualCornerGradientSymmetry.cornerWithinGradient_regular_symmetry
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.continuous_complexEuclideanSymplecticTensor
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.regularComplex_symplectic_of_actualBookShear
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.actualPositiveComplexPolydisk
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.actualPositiveComplexPolydisk_subset
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.actualComplexPolydisk_subset_closure_positive
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.actualBookPhaseGauge_symplectic_of_closed
#print axioms CannasHarness.Chapter28ActualGeneratedGaugeSymplectic.actualGradientBookGauge_symplectic
#print axioms CannasHarness.Chapter28ActualLocalizedMarkedSymplecticCorrection.actualMomentBall_compact_in_complex_disk
#print axioms CannasHarness.Chapter28ActualLocalizedMarkedSymplecticCorrection.actualCompactMarkedSymplecticCorrection_exists
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.bookPolarAngularFactor_contDiff
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.bookPolarAngularFactor_cancel
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_norm
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_radii
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_mapsTo_disk
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_inv
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_two_sided
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualComplexMomentRadii_mapsTo_half
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_polar_eq
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualComplexMomentRadii_contDiff
#print axioms CannasHarness.Chapter28ActualPhaseGaugeMap.actualBookPhaseGauge_contDiffOn_complex
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.fixedBookPhaseAngles
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.fixedBookPhaseAngles_factor
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.bookPolarScalar_anchor_absorbed
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.localizedCornerPotential
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.localizedCornerPotential_eventually_zero
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.localizedCornerPotential_contDiffOn
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.localizedCornerPotential_gradient_inner
#print axioms CannasHarness.Chapter28LocalizedCornerGeneratingPotential.localizedCornerPotential_gradient_outside
#print axioms ActualCompactMarkedCorrectionRawAudit.actual_example_mixed_rotation_compact_cutoff
