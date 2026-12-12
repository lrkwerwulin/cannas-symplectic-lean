import CannasHarness.Chapter18ActualCompactHamiltonianLiouville

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch18ActualFlowPreservation
open CannasHarness.Smooth.Ch06ActualTimeFlow
open CannasHarness.Smooth.Ch30ActualTopWedge

section DirectOriginal
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

theorem audit_original_18_1_literal_Hamiltonian_flow
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x)
    (hHamilton : ∀ x u, w.form x ![X x,u]=mfderiv IE IR H x u)
    (ρ : ℝ×M→M) (hρ : ContMDiff IP IE ∞ ρ)
    (hODE : ∀ (t : ℝ) (x : M), HasMFDerivAt IR IE (fun r : ℝ => ρ (r,x)) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (ρ (t,x)))))
    (hStart : ∀ x, ρ (0,x)=x) :
    ∀ t : ℝ, Form.pullback (fun x : M => ρ (t,x)) w.form=w.form :=
  actual_original_hamiltonian_flow_pullback_eq w H hH X hHamilton ρ hρ hODE 0 hStart

theorem audit_original_18_1_compact_native_flow_exists [T2Space M] [CompactSpace M]
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x)
    (hHamilton : ∀ x u, w.form x ![X x,u]=mfderiv IE IR H x u)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    ∃ ρ : ℝ→M ≃ₘ⟮IE,IE⟯ M,
      (∀ x, ρ 0 x=x) ∧
      (∀ (t : ℝ) (x : M), HasMFDerivAt IR IE (fun r : ℝ => ρ r x) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (ρ t x)))) ∧
      (∀ t, Form.pullback (ρ t) w.form=w.form) := by
  obtain ⟨P,hP⟩ := exists_actual_compact_hamiltonian_symplectic_flow w H hH X hHamilton hX
  refine ⟨(fun t => P.diffeo (actual_stationary_native_section_is_smoothTimeField X hX) t 0),
    P.diagonal 0,?_,?_⟩
  · intro t x
    exact P.derivative 0 x t (mem_univ t)
  · intro t
    exact hP 0 t
end DirectOriginal

section ExactMeasure
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem audit_original_compact_Hamiltonian_book_measure
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x)
    (hHamilton : ∀ x u, w.form x ![X x,u]=mfderiv IE IR H x u)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    ∃ P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x), ∀ s t : ℝ,
      Form.pullback (P.eval t s) w.form=w.form ∧
      Form.pullback (P.eval t s) (actualOriginalSmoothSymplecticVolume w)=
        actualOriginalSmoothSymplecticVolume w ∧
      Measure.map (P.eval t s) η.measure=η.measure := by
  obtain ⟨P,hP⟩ := exists_actual_compact_hamiltonian_liouville_flow w η H hH X hHamilton hX
  exact ⟨P,hP⟩
end ExactMeasure

#print axioms audit_original_18_1_literal_Hamiltonian_flow
#print axioms audit_original_18_1_compact_native_flow_exists
#print axioms audit_original_compact_Hamiltonian_book_measure
