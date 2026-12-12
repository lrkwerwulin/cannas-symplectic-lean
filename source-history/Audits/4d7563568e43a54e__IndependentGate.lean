import CannasHarness.Chapter18OriginalStockTopologicalContractible
import CannasHarness.Chapter18OriginalSimplyConnectedPrimitive

set_option autoImplicit false

open Set
open scoped Topology ContDiff Manifold

namespace CannasHarness.Smooth.Ch18StockTopologyRaw

open Ch18PathPrimitive Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_stock_topological_contraction_realization {U : Set M} [ContractibleSpace U] :
    ∃ (p : U) (F : unitInterval × U → U), Continuous F ∧
      (∀ x, F (0,x) = p) ∧ ∀ x, F (1,x) = x := by
  obtain ⟨p,F,hF⟩ := (actual_topological_contraction_iff_stock_contractible U).mp inferInstance
  exact ⟨p,F,hF.continuous,hF.constant_at_zero,hF.identity_at_one⟩

theorem raw_stock_contractible_open_native_primitive_at_arbitrary_point
    (a : Form E M 1) (hS : a.IsSmooth) (hC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) [ContractibleSpace U] (p : U) :
    ∃ H : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ,E) x, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H x v = a x ![v] :=
  actual_stock_contractible_open_closed_one_form_primitive a hS hC hU p

theorem raw_closed_one_form_exact_from_path_characterization_not_contraction
    (a : Form E M 1) (hS : a.IsSmooth) (hC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) [PathConnectedSpace U]
    (h : ∀ {x y : U} (γ δ : Path x y), Path.Homotopic γ δ) (p : U) :
    ∃ H : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ,E) x, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H x v = a x ![v] :=
  actual_simply_connected_open_closed_one_form_primitive a hS hC hU h p

theorem raw_native_symplectic_is_hamiltonian_under_path_characterization
    (w : SymplecticForm E M) (X : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M),
      x ∈ V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    {U : Set M} (hU : IsOpen U) [PathConnectedSpace U]
    (h : ∀ {x y : U} (γ δ : Path x y), Path.Homotopic γ δ) (p : U) :
    ∃ H : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ,E) x,
        Form.eval₂ w.form x (X x) v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H x v :=
  actual_simply_connected_open_hamiltonian_of_preserving_germs w X hLocal hU h p

theorem raw_native_stock_contractible_manifold_needs_no_ambient_extension
    [ContractibleSpace M] (w : SymplecticForm E M) (X : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (h : ∀ x : M, ∃ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M),
      x ∈ V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    (p : M) :
    ∃ H : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H ∧ H p = 0 ∧
      ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ,E) x,
        Form.eval₂ w.form x (X x) v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H x v :=
  actual_stock_contractible_manifold_hamiltonian_of_preserving_germs w X h p

#print axioms raw_stock_topological_contraction_realization
#print axioms raw_stock_contractible_open_native_primitive_at_arbitrary_point
#print axioms raw_closed_one_form_exact_from_path_characterization_not_contraction
#print axioms raw_native_symplectic_is_hamiltonian_under_path_characterization
#print axioms raw_native_stock_contractible_manifold_needs_no_ambient_extension

end CannasHarness.Smooth.Ch18StockTopologyRaw
