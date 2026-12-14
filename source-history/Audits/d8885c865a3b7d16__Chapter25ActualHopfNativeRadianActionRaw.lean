import CannasHarness.Chapter25ActualHopfNativeRadianAction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] actualHopfRadianGroupChartedSpace
  hopfS3ChartedSpace bookRoundSphereChartedSpace hopfUnitPhaseChartedSpace

theorem rawOriginalGenuineRadianGroupJointHopfAction :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℝ)) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun q : RadianGroup × HopfS3 => rotate q.1 q.2) :=
  actualHopfRotate_joint_contMDiff

theorem rawOriginalBothNativeHopfCapsSameEquivariance (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i) × UnitPhase)
      (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℝ))
      (ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)) ∞
      (fun q : RadianGroup × ↥(hopfCapTotalOpen i) =>
        actualCapDiffeomorph i (rotateCap i q.1 q.2)) ∧
    (∀ (g : RadianGroup) (z : hopfCapTotalOpen i),
      (actualCapDiffeomorph i (rotateCap i g z)).1 = (actualCapDiffeomorph i z).1 ∧
      (actualCapDiffeomorph i (rotateCap i g z)).2.val =
        (actualHopfRadianUnitPhase g).val * (actualCapDiffeomorph i z).2.val) :=
  ⟨actualHopfCapDiffeomorph_rotate_joint_contMDiff i,
    actualHopfCapDiffeomorph_equivariant i⟩

#print axioms rawOriginalGenuineRadianGroupJointHopfAction
#print axioms rawOriginalBothNativeHopfCapsSameEquivariance
