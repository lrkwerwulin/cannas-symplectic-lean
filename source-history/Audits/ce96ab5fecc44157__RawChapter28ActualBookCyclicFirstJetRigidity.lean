import CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
import CannasHarness.Chapter28NativeCyclicSmoothConjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicInvariantFixedWindow
open CannasHarness.Chapter28NativeCyclicSmoothConjugacy
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas

abbrev RawCyclicThreeModel := Fin 3 → ℝ

def rawThreeCoordinateShift : RawCyclicThreeModel →L[ℝ] RawCyclicThreeModel :=
  ContinuousLinearMap.pi (fun j : Fin 3 ↦ ContinuousLinearMap.proj (j+1))

private theorem rawThree_it :
    (rawThreeCoordinateShift : RawCyclicThreeModel → RawCyclicThreeModel)^[3] = id := by
  funext x j
  change x (((j+1)+1)+1) = x j
  have h : ∀ i : Fin 3, (((i+1)+1)+1) = i := by decide
  exact congrArg x (h j)

/-- This is a literal order-three shift with a nonidentity native
jet, not the special identity-jet or involution case. Its actual
fixed-window coordinates read out the diagonal line of this model. -/
theorem raw_actual_order_three_fixed_diagonal :
    ∃ W : ActualCyclicFixedWindow (E:=RawCyclicThreeModel) rawThreeCoordinateShift 3 (0:RawCyclicThreeModel),
      ContMDiffOn 𝓘(ℝ,RawCyclicThreeModel) 𝓘(ℝ,RawCyclicThreeModel) ∞ W.chart W.chart.source ∧
      ContMDiffOn 𝓘(ℝ,RawCyclicThreeModel) 𝓘(ℝ,RawCyclicThreeModel) ∞ W.chart.symm W.chart.target ∧
      ∀ v ∈ W.chart.target, rawThreeCoordinateShift (W.chart.symm v) = W.chart.symm v ↔
        v 1 = v 0 ∧ v 2 = v 1 := by
  let E := RawCyclicThreeModel
  let L := rawThreeCoordinateShift
  have hL : nativeCyclicJet (E:=E) L (0:E) = L :=
    (L.hasFDerivAt (x:=(0:E))).hasMFDerivAt.mfderiv
  obtain ⟨W,hS,hT⟩ := exists_actualCyclicSmoothConjugacy L L.contMDiff 3 (by decide) rawThree_it
    (0:E) (map_zero L)
  refine ⟨W,hS,hT,fun v hv ↦ ?_⟩
  have h := actualCyclicFixedWindow_inverse_iff L 3 (0:E) W hv
  rw [hL] at h
  rw [h]
  constructor
  · intro hv
    exact ⟨congrFun hv (0:Fin 3),congrFun hv (1:Fin 3)⟩
  · rintro ⟨h01,h12⟩
    funext j
    have hh : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hh j with rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact (h12.trans h01).symm

theorem raw_actual_book_third_clock_returns :
    actualBookRationalClock 1 3 ^ 3 = 1 :=
  actualBookRationalClock_pow 1 3 (by decide)

section Original
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompleteSpace E] [T2Space M] [PreconnectedSpace M]
  [MulAction (ActualBookUnitTorus n) M]
local notation "G" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,D)
local instance : ChartedSpace D G := actualBookUnitTorusChartedSpace n

theorem raw_actual_book_primitive_third_fixed_jet_nonidentity
    (z c : Fin n → ℤ) (hprim : c ⬝ᵥ z = 1) (p : M)
    (hp : actualBookRationalOrbitMap z 1 3 p = p)
    (hA : ContMDiff (ModelWithCorners.prod IT I) I ∞ (fun gp : G × M ↦ gp.1 • gp.2))
    (hEff : ∀ g : G, (∀ q : M, g • q = q) → g = 1) :
    nativeCyclicJet (E:=E) (actualBookRationalOrbitMap z 1 3) p ≠ 1 := by
  intro h
  obtain ⟨j,hj⟩ := (actualBookPrimitiveRational_fixed_identity_jet_iff_return z c hprim
    1 3 (by decide) p hp hA hEff).mp h
  have hR : (3:ℝ)*(j:ℝ) = 1 := by rw [hj]; norm_num
  have hZ : (3:ℤ)*j = 1 := by exact_mod_cast hR
  omega

end Original

#print axioms raw_actual_order_three_fixed_diagonal
#print axioms raw_actual_book_third_clock_returns
#print axioms raw_actual_book_primitive_third_fixed_jet_nonidentity
