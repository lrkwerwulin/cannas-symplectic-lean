import CannasHarness.Chapter18LocalPotentialPathComposition
import CannasHarness.Chapter18OriginalTopologicalContractionPrimitive
import Mathlib.Topology.Homotopy.Path

/-! Native closed-one-form exactness under the usual path-homotopy
characterization of simple connectivity, not a contractibility assumption.
The characteristic inputs are PathConnectedSpace and standard Path.Homotopic
between any same-endpoint pair. -/

set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff Manifold unitInterval

namespace CannasHarness.Smooth.Ch18PathPrimitive

open Ch18ActualFlowPreservation

variable {X : Type*} [TopologicalSpace X]

/-- Transport descends along the actual Mathlib path homotopy relation. -/
theorem actual_continuous_path_integral_eq_of_homotopic
    (A : LocalPotentialAtlas X) {p q : X} {γ δ : Path p q} (h : Path.Homotopic γ δ) :
    actualContinuousPathIntegral A γ = actualContinuousPathIntegral A δ := by
  obtain ⟨G⟩ := h
  let F : I × I → X := fun z => G (z.2,z.1)
  have hF : Continuous F := (map_continuous G).comp (continuous_snd.prodMk continuous_fst)
  exact actual_path_integral_invariant_under_continuous_endpoint_homotopy A γ δ F hF
    G.source G.target G.toHomotopy.apply_zero G.toHomotopy.apply_one

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The two path-characterization inputs for simple connectivity imply the
actual native primitive, normalized at an arbitrary prescribed point. -/
theorem actual_simply_connected_open_closed_one_form_primitive
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) [PathConnectedSpace U]
    (hHom : ∀ {x y : U} (γ δ : Path x y), Path.Homotopic γ δ) (p : U) :
    ∃ H : M → ℝ, ContMDiffOn IE IR ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace IE x, mfderiv IE IR H x v = a x ![v] := by
  let A := actualClosedOneFormLocalPotentialAtlas a haS haC hU
  let P := fun x : U => PathConnectedSpace.somePath p x
  letI : LocPathConnectedSpace E := LocPathConnectedSpace.of_bases
    (fun _ => Metric.nhds_basis_ball) (fun x r hr =>
      (convex_ball x r).isPathConnected ⟨x,Metric.mem_ball_self hr⟩)
  letI : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace E M
  letI : LocPathConnectedSpace U := hU.locPathConnectedSpace
  obtain ⟨hK,h0⟩ := actual_path_independent_transport_gives_local_potential_values A p P
    (fun _ γ δ => actual_continuous_path_integral_eq_of_homotopic A (hHom γ δ))
  let K := fun x => actualContinuousPathIntegral A (P x) - actualContinuousPathIntegral A (P p)
  obtain ⟨hS,hD⟩ := actual_native_differential_of_local_potential_values a haS haC hU K hK
  exact ⟨actualExtendOpenPotential K,hS,(actual_extend_open_potential_apply K p).trans h0,hD⟩

/-- Original positive sign: genuine symplectic flow-germ data on the original
manifold yield an actual Hamiltonian on every simply connected open domain. -/
theorem actual_simply_connected_open_hamiltonian_of_preserving_germs
    (w : SymplecticForm E M) (X : (x : M) → TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M),
      x ∈ V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    {U : Set M} (hU : IsOpen U) [PathConnectedSpace U]
    (hHom : ∀ {x y : U} (γ δ : Path x y), Path.Homotopic γ δ) (p : U) :
    ∃ H : M → ℝ, ContMDiffOn IE IR ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace IE x,
        Form.eval₂ w.form x (X x) v = mfderiv IE IR H x v := by
  have hCover : ActualOriginalLocalFlowCover X := by
    intro x
    obtain ⟨Φ,T,V,hx,h,_⟩ := hLocal x
    exact ⟨Φ,T,V,hx,h⟩
  obtain ⟨H,hS,h0,hD⟩ := actual_simply_connected_open_closed_one_form_primitive
    (actualOriginalLeftContraction w X) (actual_local_flow_cover_contraction_smooth w X hCover)
    (actual_preserving_local_flow_cover_contraction_closed w X hLocal) hU hHom p
  exact ⟨H,hS,h0,fun x hx v =>
    (actualOriginalLeftContraction_eval w X x v).symm.trans (hD x hx v).symm⟩

#print axioms actual_continuous_path_integral_eq_of_homotopic
#print axioms actual_simply_connected_open_closed_one_form_primitive
#print axioms actual_simply_connected_open_hamiltonian_of_preserving_germs

end CannasHarness.Smooth.Ch18PathPrimitive
