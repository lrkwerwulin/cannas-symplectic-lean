import CannasHarness.Chapter27OriginalCircleCompactLevelGerms
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27OriginalLevelGerms
open CannasHarness.Smooth.Ch27ActualRegularChart

namespace IndependentCircleLevelGermsGate

theorem actual_linear_split_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] ℝ) (hD : D≠0) :
    ∃ L : E ≃L[ℝ] ℝ × LinearMap.ker D.toLinearMap,
      ∀ u : E, (L u).1 = D u :=
  exists_actual_scalar_functional_split D hD

theorem actual_capture_orig_fiber_open {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (f : M → ℝ) (hf : Continuous f) (c : ℝ) (O : Set M)
    (hO : IsOpen O) (h : ∀ x : M, f x=c → x∈O) :
    ∃ ε>0, ∀ x : M, |f x-c|<ε → x∈O := by
  obtain ⟨ε,hε,H⟩ := actual_compact_level_capture_window f hf c O hO (fun x hx => h x (mem_singleton_iff.mp hx))
  refine ⟨ε,hε,?_⟩
  intro x hx
  exact H ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩

section Regular
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_regular_native_local_slices_and_sides (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (p : M) (h : mfderiv IE IR f p≠0) (A : Set M) (hA : IsOpen A) (hpA : p∈A) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧
      (∀ q∈W, q∈closure {x : M | f x<f q} ∧ q∈closure {x : M | f q<f x}) ∧
      ∃ δ>0, ∀ t : ℝ, |t-f p|<δ → IsPathConnected (W∩f ⁻¹' {t}) :=
  exists_actual_regular_local_level_topology f hf p h A hA hpA

theorem actual_regular_native_projection (f : M → ℝ) (hf : ContMDiff IE IR ∞ f)
    (p : M) (h : mfderiv IE IR f p≠0) :
    let D : E →L[ℝ] ℝ := mfderiv IE IR f p
    ∃ e : OpenPartialHomeomorph M (ℝ × LinearMap.ker D.toLinearMap), p∈e.source ∧ e p=0 ∧
      ∀ y∈e.source, f y=f p+(e y).1 :=
  exists_actual_regular_scalar_projection_chart f hf p h
end Regular

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_every_original_fiber_has_local_slice_paths
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (n : Module.finrank ℝ D=1) (X : D) (hX : X≠0)
    (c : ℝ) (p : M) (hp : μ p X=c) (A : Set M) (hA : IsOpen A) (hpA : p∈A) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧
      IsPathConnected (W∩(fun y : M => μ y X) ⁻¹' {c}) := by
  obtain ⟨W,hW,hpW,hWA,_hProfile,δ,hδ,H⟩ := actual_original_circle_controlled_level_germ
    ψ w μ hμ n X hX c p hp A hA hpA
  obtain ⟨hC,_hN⟩ := H c (by simpa only [sub_self,abs_zero] using hδ)
  refine ⟨W,hW,hpW,hWA,?_⟩
  rcases hC with he | hpath
  · have h : p∈W∩(fun y : M => μ y X) ⁻¹' {c} := ⟨hpW,hp⟩
    rw [he] at h
    exact False.elim h
  · exact hpath

theorem actual_flags_original_subtype_local
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (n : Module.finrank ℝ D=1) (X : D) (hX : X≠0) (c : ℝ) :
    IsLocallyConstant (fun q : {x : M | μ x X=c} =>
      (q.1 ∈ closure {x : M | μ x X<c},q.1 ∈ closure {x : M | c<μ x X})) :=
  actual_original_circle_level_profile_locallyConstant ψ w μ hμ n X hX c

theorem actual_flags_original_component_pair
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (n : Module.finrank ℝ D=1) (X : D) (hX : X≠0) (c : ℝ)
    (x y : {q : M | μ q X=c}) (hy : y∈connectedComponent x) :
    (y.1∈closure {q : M | c<μ q X} ↔ x.1∈closure {q : M | c<μ q X}) ∧
    (y.1∈closure {q : M | μ q X<c} ↔ x.1∈closure {q : M | μ q X<c}) := by
  have h := actual_original_circle_level_component_profile_constant ψ w μ hμ n X hX c x y hy
  exact ⟨Iff.of_eq (congrArg Prod.snd h),Iff.of_eq (congrArg Prod.fst h)⟩

theorem actual_every_compact_original_level_finite_clopen [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (n : Module.finrank ℝ D=1) (X : D) (hX : X≠0) (c : ℝ) :
    Finite (ConnectedComponents {q : M | μ q X=c}) ∧
      ∀ q : {q : M | μ q X=c}, IsClopen (connectedComponent q) :=
  actual_original_circle_level_components_finite ψ w μ hμ n X hX c

end Original

#print axioms actual_linear_split_first
#print axioms actual_capture_orig_fiber_open
#print axioms actual_regular_native_local_slices_and_sides
#print axioms actual_regular_native_projection
#print axioms actual_every_original_fiber_has_local_slice_paths
#print axioms actual_flags_original_subtype_local
#print axioms actual_flags_original_component_pair
#print axioms actual_every_compact_original_level_finite_clopen
end IndependentCircleLevelGermsGate
