import CannasHarness.Chapter18ActualLocalClosedCartanLieIdentity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Bundle Manifold
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "Two" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- Literal non-global input: every point is in some open spatial
domain with a possibly different open time neighborhood and time ODE. -/
theorem audit_cannas_18_1_preserving_germs_force_native_contraction_closed
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLoc : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ IsOpen T ∧ IsOpen V ∧ 0∈T ∧ ContMDiffOn IP IE ∞ Φ (T×ˢV) ∧
      (∀ z∈V, Φ (0,z)=z) ∧
      (∀ t∈T, ∀ z∈V, HasMFDerivAt IR IE (fun r : ℝ => Φ (r,z)) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (Φ (t,z))))) ∧
      (∀ t∈T, ∀ z∈V, Form.pullback (fun q : M => Φ (t,q)) w.form z=w.form z)) :
    Form.IsClosed (fun x => (show Two from w.form x).curryLeft (show E from X x)) := by
  apply actual_preserving_local_flow_cover_contraction_closed w X
  intro x
  obtain ⟨Φ,T,V,hx,hT,hV,h0,hS,hD,hO,hP⟩ := hLoc x
  exact ⟨Φ,T,V,hx,⟨hT,hV,h0,hS,hD,hO⟩,hP⟩

theorem audit_cannas_18_1_raw_bundled_Lie_Cartan
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (Φ : ℝ×M→M) {T : Set ℝ} {V : Set M}
    (hT : IsOpen T) (hV : IsOpen V) (h0 : 0∈T)
    (hS : ContMDiffOn IP IE ∞ Φ (T×ˢV)) (hD : ∀ z∈V, Φ (0,z)=z)
    (hO : ∀ t∈T, ∀ z∈V, HasMFDerivAt IR IE (fun r : ℝ => Φ (r,z)) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (Φ (t,z)))))
    (x : M) (hx : x∈V) :
    HasDerivAt (fun t : ℝ => (show Two from Form.pullback (fun z : M => Φ (t,z)) w.form x))
      (Form.exteriorDerivative (fun z => (show Two from w.form z).curryLeft (show E from X z)) x) 0 :=
  actual_native_local_closed_Cartan_derivative w (⟨hT,hV,h0,hS,hD,hO⟩ : ActualOriginalLocalFlowOn X Φ T V) x hx

theorem audit_cannas_18_1_native_local_equivalence_three_conditions
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V) :
    ((∀ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M), ActualOriginalLocalFlowOn X Φ T V →
      IsPreconnected T → ∀ t∈T, ∀ x∈V, Form.pullback (fun z : M => Φ (t,z)) w.form x=w.form x) ↔
        Form.IsClosed (fun x => (show Two from w.form x).curryLeft (show E from X x))) ∧
    ((∀ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M), ActualOriginalLocalFlowOn X Φ T V →
      ∀ x∈V, deriv (fun t : ℝ => (show Two from Form.pullback (fun z : M => Φ (t,z)) w.form x)) 0=0) ↔
        Form.IsClosed (fun x => (show Two from w.form x).curryLeft (show E from X x))) :=
  ⟨actual_original_local_flow_preserves_iff_closed_contraction w X hLocal,
    actual_original_local_flow_lie_zero_iff_closed_contraction w X hLocal⟩

#print axioms audit_cannas_18_1_preserving_germs_force_native_contraction_closed
#print axioms audit_cannas_18_1_raw_bundled_Lie_Cartan
#print axioms audit_cannas_18_1_native_local_equivalence_three_conditions
