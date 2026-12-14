import CannasHarness.Chapter28ActualBookHalfTurnCriticalTest

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold
open CannasHarness.Chapter28NativeFiniteInvolutionAverage
open CannasHarness.Chapter28NativeActualInvolutionFixedSlice
open CannasHarness.Chapter28ActualBookHalfTurnCriticalTest
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber

/-- The half-turn cannot detect the nonzero even cocharacter:
its half-period is already an integer full return. -/
theorem raw_actualBookHalfTurn_even_two :
    actualBookHalfTurnElement (fun _ : Fin 1 ↦ (2:ℤ)) = 1 := by
  change (fun _ : Fin 1 ↦ (2:ℤ) • (((1/2 : ℝ) : AddCircle (1:ℝ)))) =
    (0 : Fin 1 → AddCircle (1:ℝ))
  funext j
  have h := actualBookHalfClock_mul_self
  change (((1/2 : ℝ) : AddCircle (1:ℝ)) + ((1/2 : ℝ) : AddCircle (1:ℝ))) = 0 at h
  simpa only [two_zsmul,Pi.zero_apply] using h

section Original
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MulAction (ActualBookUnitTorus n) M]

local notation "D" => (Fin n → ℝ)
local notation "G" => ActualBookUnitTorus n
local notation "V" => ActualBookUnitMoment n
local notation "I" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,D)
local instance : ChartedSpace D G := actualBookUnitTorusChartedSpace n

theorem raw_actualBookHalfTurn_actualLocalFixedSlice [CompleteSpace E]
    (z : Fin n → ℤ) (p : M) (hp : actualBookHalfTurn z p = p)
    (hA : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : G × M ↦ gp.1 • gp.2)) :
    ∃ W : ActualInvolutionFixedSlice (E:=E) (actualBookHalfTurn z) p,
      ∀ v ∈ W.chart.target,
        actualBookHalfTurn z (W.chart.symm v) = W.chart.symm v ↔ actualBookHalfTurnJet (E:=E) z p v = v := by
  obtain ⟨W⟩ := exists_actualBookHalfTurnFixedSlice z p hp hA
  exact ⟨W,fun _ hv ↦ actualInvolutionFixedSlice_inverse_iff _ _ W hv⟩

theorem raw_actualBookHalfTurn_actualCriticalTest [CompleteSpace E]
    (z : Fin n → ℤ) (p : M) (hp : actualBookHalfTurn z p = p)
    (μ : M → V)
    (hA : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : G × M ↦ gp.1 • gp.2))
    (hInv : ∀ (g : G) (q : M), μ (g • q) = μ q)
    (hμ : ContMDiff I 𝓘(ℝ,V) ∞ μ) :
    ∃ W : ActualInvolutionFixedSlice (E:=E) (actualBookHalfTurn z) p,
      (mfderiv I IR (actualBookScalarMomentAlong μ z) p : E →L[ℝ] ℝ) = 0 ↔
      ∀ v : E, actualBookHalfTurnJet (E:=E) z p v = v →
        (mfderiv IR IR (fun t : ℝ ↦ actualBookScalarMomentAlong μ z (W.chart.symm (t • v)))
          0 : ℝ →L[ℝ] ℝ) (1:ℝ) = 0 := by
  obtain ⟨W⟩ := exists_actualBookHalfTurnFixedSlice z p hp hA
  exact ⟨W,actualBookHalfTurn_critical_iff_fixedSlice_curveJets μ z p hp hA hInv hμ W⟩

end Original

#print axioms raw_actualBookHalfTurn_even_two
#print axioms raw_actualBookHalfTurn_actualLocalFixedSlice
#print axioms raw_actualBookHalfTurn_actualCriticalTest
