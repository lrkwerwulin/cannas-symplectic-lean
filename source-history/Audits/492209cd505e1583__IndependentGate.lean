import CannasHarness.Chapter18ActualNoncompactHamiltonianLiouville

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

section Native
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

/-- Neither ambient compactness, a supplied flow, nor support of V
is among the input assumptions. -/
theorem audit_noncompact_time_hamiltonian_exact_original
    (w : SymplecticForm E M) (η : LiouvilleMeasure w)
    (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    (V : ℝ→(x : M)→TangentSpace IE x)
    (hHam : ∀ t x u, w.form x ![V t x,u]=mfderiv IE IR (fun z : M => H (t,z)) x u)
    (hV : SmoothTimeField V)
    (hSup : ∀ a b : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ t∈Icc a b, ∀ x∉K, H (t,x)=0) :
    ∃ P : ActualGlobalTimeFlow V, ∀ s t : ℝ,
      Form.pullback (P.eval t s) w.form=w.form ∧
      Form.pullback (P.eval t s) (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
      Measure.map (P.eval t s) η.measure=η.measure ∧
      ∃ K : Set M, IsCompact K ∧ (∀ x∉K, P.eval t s x=x ∧ P.eval s t x=x) ∧
        (∀ x, P.eval t s x∈K ↔ x∈K) ∧ IsCompact (closure {x : M | P.eval t s x≠x}) :=
  exists_actual_noncompact_time_hamiltonian_liouville_flow w η H hH hHam hV hSup

theorem audit_noncompact_original_autonomous_supported_claim
    (w : SymplecticForm E M) (η : LiouvilleMeasure w)
    (H : M→ℝ) (hH : ContMDiff IE IR ∞ H) (hK : IsCompact (tsupport H))
    (X : (x : M)→TangentSpace IE x)
    (hHam : ∀ x u, w.form x ![X x,u]=mfderiv IE IR H x u)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    ∃ P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x), ∀ s t : ℝ,
      Form.pullback (P.eval t s) w.form=w.form ∧
      Form.pullback (P.eval t s) (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
      Measure.map (P.eval t s) η.measure=η.measure ∧
      (∀ x∉tsupport H, P.eval t s x=x) :=
  exists_actual_noncompact_compactly_supported_hamiltonian_liouville_flow w η H hH hK X hHam hX
end Native

theorem audit_original_real_two_coordinates_are_noncompact :
    NoncompactSpace (RealCoordinates 2) :=
  NormedSpace.noncompactSpace ℝ (RealCoordinates 2)

#print axioms audit_noncompact_time_hamiltonian_exact_original
#print axioms audit_noncompact_original_autonomous_supported_claim
#print axioms audit_original_real_two_coordinates_are_noncompact
