import CannasHarness.Chapter27ActualCircleMomentImageAndFixedHull
import CannasHarness.Chapter27ActualRegularClosedBandConnectedPieces
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Relation
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch27ActualFiniteLevelStack
open CannasHarness.Smooth.Ch27ActualLevelGluing

namespace IndependentCircleA1StackGate

theorem compact_connected_closed_quotient_model {M Y : Type*}
    [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
    (K : Set M) (hK : IsCompact K) (f : M → Y) (h : ContinuousOn f K)
    (hr : IsConnected (f '' K))
    (hFib : ∀ y∈f '' K, IsConnected (K∩f ⁻¹' {y})) :
    IsConnected K :=
  actual_compact_set_connected_of_image_and_fibers K hK f h hr hFib

theorem closed_cover_integral_actual_overlap {M I : Type*}
    [TopologicalSpace M] [PreconnectedSpace M] [Finite I]
    (W : I → Set M) (hW : ∀ i, IsClosed (W i)) (hne : ∀ i, (W i).Nonempty)
    (hc : ∀ x : M, ∃ i, x∈W i) :
    ∀ i j, EqvGen (fun i j => (W i∩W j).Nonempty) i j :=
  actual_closed_finite_cover_overlap_connected W hW hne hc

theorem finite_height_unbranched_injective {V : Type*} [Nonempty V]
    (h : V → ℕ) (R : V → V → Prop)
    (hstep : ∀ ⦃u v⦄, R u v → h v=h u+1)
    (hout : ∀ ⦃u v w⦄, R u v → R u w → v=w)
    (hin : ∀ ⦃u v w⦄, R v u → R w u → v=w)
    (hgraph : ∀ u v, EqvGen R u v) :
    Function.Injective h :=
  actual_unbranched_layer_stack_height_injective h R hstep hout hin hgraph

theorem direct_boundary_piece_component {M : Type*} [TopologicalSpace M]
    (f : M → ℝ) (a b t : ℝ) (L : ActualClosedBandLayer f a b)
    (ht : t∈Icc a b) (i : L.Index) (x : f ⁻¹' ({t} : Set ℝ)) (hx : x.1∈L.piece i) :
    connectedComponent x = Subtype.val ⁻¹' L.piece i :=
  actual_layer_piece_is_whole_level_component f a b t L ht i x hx

theorem actual_restrict_closed_subinterval {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (a b c d : ℝ)
    (L : ActualClosedBandLayer f a b) (h : Icc c d ⊆ Icc a b) :
    Nonempty (ActualClosedBandLayer f c d) :=
  actual_closed_layer_restrict f hf a b c d L h

theorem actual_ordered_layers_preconnected_native_fibers {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] (f : M → ℝ) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i j : ℕ, i<j → j≤n → c i<c j)
    (L : ∀ k : Fin n, ActualClosedBandLayer f (c k.val) (c (k.val+1)))
    (hCov : ∀ x : M, ∃ k : Fin n, f x∈Icc (c k.val) (c (k.val+1))) :
    ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ)) :=
  actual_ordered_closed_layers_give_connected_fibers f n c hc L hCov

theorem actual_centered_continuous_layer_lebesgue_global {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (f : M → ℝ) (hf : Continuous f)
    (hLoc : ∀ t : ℝ, ∃ r>0, Nonempty (ActualClosedBandLayer f (t-r) (t+r))) :
    ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ)) :=
  actual_compact_centered_layers_force_connected_fibers f hf hLoc

theorem actual_regular_layer_no_component_witness {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (a b : ℝ) (hab : a≤b)
    (hreg : ∀ p : M, f p∈Icc a b → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p ≠ 0) :
    Nonempty (ActualClosedBandLayer f a b) :=
  actual_compact_regular_band_has_closed_connected_layer f hf a b hab hreg

section Circle
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem actual_circle_component_global_no_morse_witness
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D=1)
    (X : D) (hX : X≠0) (c : ℝ) :
    IsPreconnected ((fun x : M => μ x X) ⁻¹' ({c} : Set ℝ)) :=
  actual_original_circle_scalar_levels_preconnected ψ w μ hμ hdim X hX c

theorem actual_circle_A1_original_dual_fiber
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D=1)
    (x : M) :
    IsConnected (μ ⁻¹' {μ x}) :=
  (actual_original_circle_A1_moment_levels ψ w μ hμ hdim).2 _ (mem_range_self x)

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [PreconnectedSpace G] [CompactSpace M] [T2Space M] in
theorem actual_circle_B1_original_dual_image
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D=1)
    (X : D) (hX : X≠0) :
    Convex ℝ (range μ) :=
  actual_original_circle_B1_image_convex ψ w μ hμ hdim X hX

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
theorem actual_circle_fixed_point_exact_original_dual_image
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D=1)
    (X : D) (hX : X≠0) :
    range μ = convexHull ℝ (μ '' {p : M | ∀ g : G, ψ.action g p=p}) :=
  actual_original_circle_image_eq_fixed_moment_hull ψ w μ hμ hdim X hX

end Circle

#print axioms compact_connected_closed_quotient_model
#print axioms closed_cover_integral_actual_overlap
#print axioms finite_height_unbranched_injective
#print axioms direct_boundary_piece_component
#print axioms actual_restrict_closed_subinterval
#print axioms actual_ordered_layers_preconnected_native_fibers
#print axioms actual_centered_continuous_layer_lebesgue_global
#print axioms actual_regular_layer_no_component_witness
#print axioms actual_circle_component_global_no_morse_witness
#print axioms actual_circle_A1_original_dual_fiber
#print axioms actual_circle_B1_original_dual_image
#print axioms actual_circle_fixed_point_exact_original_dual_image
end IndependentCircleA1StackGate
