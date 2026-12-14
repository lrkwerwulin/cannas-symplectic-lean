import CannasHarness.Chapter25ActualHopfNativePrincipalTransitions

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfEquatorialTransition
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace hopfUnitPhaseChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem rawActualHopfAllCapNativeOverlap (i j : Fin 2) :
    ContMDiff IB IR ∞ (actualHopfOverlapRadianPhase i j) ∧
    ∃ D : Diffeomorph IBR IBR (actualHopfNativeCapOverlap i j × RadianGroup)
          (actualHopfNativeCapOverlap i j × RadianGroup) ∞,
    ∀ p, D p = (p.1,p.2 * actualHopfOverlapRadianPhase i j p.1) ∧
      ((actualCapDiffeomorph j).symm
        (actualHopfOverlapRight i j p.1,actualHopfRadianPhaseDiffeomorph (D p).2)).val =
      ((actualCapDiffeomorph i).symm
        (actualHopfOverlapLeft i j p.1,actualHopfRadianPhaseDiffeomorph p.2)).val :=
  ⟨actualHopfOverlapRadianPhase_contMDiff i j,actualHopfNativeProductTransition i j,fun p =>
    ⟨actualHopfNativeProductTransition_formula i j p,actualHopfNativeProductTransition_compat i j p⟩⟩

theorem rawActualHopfTripleOverlapProductCocycle (i j k : Fin 2) (b : HopfS2)
    (hi : b ∈ cap i) (hj : b ∈ cap j) (hk : b ∈ cap k) (g : RadianGroup) :
    (actualHopfNativeProductTransition j k
      (⟨b,hj,hk⟩,(actualHopfNativeProductTransition i j (⟨b,hi,hj⟩,g)).2)).2 =
      (actualHopfNativeProductTransition i k (⟨b,hi,hk⟩,g)).2 :=
  actualHopfNativeProductTransition_cocycle i j k b hi hj hk g

theorem rawActualHopfSouthNorthUsesOriginalPhase (b : HopfOverlap) :
    (actualHopfRadianPhaseDiffeomorph
      (actualHopfOverlapRadianPhase 1 0 ⟨b.val,b.property.2,b.property.1⟩)).val =
      baseComplex b.val / (‖baseComplex b.val‖ : ℂ) :=
  actualHopfNativeSouthNorthRadianPhase b

#print axioms rawActualHopfAllCapNativeOverlap
#print axioms rawActualHopfTripleOverlapProductCocycle
#print axioms rawActualHopfSouthNorthUsesOriginalPhase
