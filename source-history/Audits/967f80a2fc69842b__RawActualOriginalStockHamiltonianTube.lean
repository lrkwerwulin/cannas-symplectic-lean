import CannasHarness.Chapter28ActualMarkedFullFiberAction
import CannasHarness.Chapter28ActualOriginalStockHamiltonianSignedTube
import CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace ActualOriginalStockHamiltonianTubeRAW
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualOriginalStockHamiltonianSignedTube
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The literal bilinear readout cannot kill any original nonzero
native tangent direction. -/
theorem raw_actual_bilinear_nonzero (Ω : SymplecticForm E M) (p : M) (u : E) (hu : u≠0) :
    ∃ v : E,actualOriginalMomentBilinear Ω.form p u v≠0 := by
  by_contra! h
  exact hu (Ω.isSymplectic.2.2 p u (fun v↦(actualOriginalMomentBilinear_eval Ω.form p u v).symm.trans (h v)))

variable {I J : Type} {n : ℕ} [Fintype I] [Fintype J] [DecidableEq (I⊕J)]
local notation "G" => (Fin n→Circle)
local notation "Gᵣ" => (J→Circle)
local notation "Dᵣ" => CircleProductModel J
local notation "D₀" => CircleProductModel (Fin n)
local notation "IM" => 𝓘(ℝ,E)
local instance nativeStock : ChartedSpace D₀ G := standardCircleProductChartedSpace (Fin n)
local instance nativeRight : ChartedSpace Dᵣ Gᵣ := standardCircleProductChartedSpace J
variable (basis : Basis (I⊕J) ℤ (Fin n→ℤ)) (φ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→CircleProductModel (Fin n)→L[ℝ]ℝ)

theorem raw_actual_right_native_scalar (hm : IsMomentMap φ Ω μ) (v : Dᵣ) (p : M) (u : E) :
    (mfderiv IM 𝓘(ℝ,ℝ) (actualOriginalMarkedHamiltonian (C:=Dᵣ) (actualOriginalStockRightMark basis) μ v) p :
       E→L[ℝ]ℝ) u =
      Form.eval₂ Ω.form p (actualMarkedOrbitJet (actualOriginalStockMarkedRightAction basis φ) p v) u := by
  have h := actualOriginalMarkedHamiltonian_eq φ (actualOriginalStockRightMark basis)
    (actualOriginalStockRightMark_smooth basis) Ω μ hm v p u
  rw [actualOriginalMomentBilinear_eval] at h
  exact h

variable [CompleteSpace E] [T2Space M]

/-- An actual original Hamiltonian stock action yields the
nondegenerate transverse subspace in the exact original tube. -/
theorem raw_actual_original_nondegenerate_transverse_slice
    (hs : φ.IsSymplectic Ω) (hm : IsMomentMap φ Ω μ) (p : M)
    (hH : range (actualOriginalStockLeftMark basis)=(φ.stabilizer p:Set G)) :
    let β := actualOriginalMomentBilinear Ω.form p
    let O := (actualMarkedOrbitJet (actualOriginalStockMarkedRightAction basis φ) p).toLinearMap.range
    ∃ W : Submodule ℝ E, O⊔W=β.orthogonal O ∧ (β.restrict W).Nondegenerate := by
  obtain ⟨W,_T,_hT,_hDis,_hO,hUW,hND,_hW,_hTfix,_hTube⟩ :=
    exists_actualOriginalStockHamiltonianSignedTube basis φ Ω μ hs hm p hH
  exact ⟨W,hUW,hND⟩

end ActualOriginalStockHamiltonianTubeRAW

#print axioms CannasHarness.Chapter28ActualMarkedFullFiberAction.actualMarkedFullFiber_invariant
#print axioms CannasHarness.Chapter28ActualMarkedFullFiberAction.actualMarkedFullFiber_action
#print axioms CannasHarness.Chapter28ActualMarkedFullFiberAction.actualMarkedFullFiber_agrees_Bochner
#print axioms CannasHarness.Chapter28ActualMarkedFullFiberAction.actualMarkedFullFiber_operatorContinuous
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMomentBilinear
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMomentBilinear_eval
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMomentBilinear_alt
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMomentBilinear_nondegenerate
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMomentBilinear_preserved
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMarkJet
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMarkedFundamental
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMarkedHamiltonian
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMarkedHamiltonian_smooth
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMarkedHamiltonian_eq
#print axioms CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData.actualOriginalMoment_isInvariant
#print axioms CannasHarness.Chapter28ActualOriginalStockHamiltonianSignedTube.exists_actualOriginalStockHamiltonianSignedTube
#print axioms ActualOriginalStockHamiltonianTubeRAW.raw_actual_bilinear_nonzero
#print axioms ActualOriginalStockHamiltonianTubeRAW.raw_actual_right_native_scalar
#print axioms ActualOriginalStockHamiltonianTubeRAW.raw_actual_original_nondegenerate_transverse_slice
