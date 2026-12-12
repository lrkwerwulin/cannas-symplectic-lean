import CannasHarness.Chapter27OriginalCircleActualCompactLevelCrossing
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Relation
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27OriginalLevelGerms
open CannasHarness.Smooth.Ch27ActualLevelGluing

namespace IndependentOriginalLevelCrossingGate

theorem actual_finite_radius_calibration {ι : Type*} [Finite ι] (r : ι → ℝ)
    (h : ∀ i, 0<r i) : ∃ δ>0, ∀ i, δ≤r i :=
  actual_finite_common_positive_bound r h

theorem actual_preserved_edge_paths {M ι : Type*} [TopologicalSpace M] [Nonempty ι]
    (K : Set M) (hK : IsConnected K) (U V : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hC : ∀ x∈K, ∃ i, x∈U i) (hMeet : ∀ i, (K∩U i).Nonempty)
    (hP : ∀ i, IsPathConnected (V i))
    (hE : ∀ i j, (K ∩ (U i ∩ U j)).Nonempty → (V i∩V j).Nonempty) :
    IsPathConnected (⋃ i, V i) :=
  actual_level_retained_overlap_path_glue K hK.isPreconnected U V hU hC hMeet hP hE

theorem actual_finite_disjoint_ambient_open_separation {M ι : Type*}
    [TopologicalSpace M] [NormalSpace M] [Finite ι]
    (K : ι → Set M) (hK : ∀ i, IsClosed (K i)) (hD : Pairwise (Disjoint on K)) :
    ∃ W : ι → Set M, (∀ i, IsOpen (W i) ∧ K i⊆W i) ∧ Pairwise (Disjoint on W) :=
  actual_finite_level_disjoint_open_neighborhoods K hK hD

theorem actual_whole_component_retains_original_center {M : Type*} [TopologicalSpace M]
    (f : M → ℝ) (c : ℝ) (K A : Set M) (hKc : IsCompact K) (hK : IsConnected K)
    (hKf : K⊆f ⁻¹' {c}) (hA : IsOpen A) (hKA : K⊆A) (hIso : A∩f ⁻¹' {c}⊆K)
    (p : M) (hp : p∈K)
    (hG : ∀ q∈K, ∀ O : Set M, IsOpen O → q∈O → ActualLocalLevelGerm f c q O) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ A ∧ W∩f ⁻¹' {c}=K ∧
      ∃ ε>0, ∀ t : ℝ, |t-c|<ε →
        ((W∩f ⁻¹' {t})=∅ ∨ IsPathConnected (W∩f ⁻¹' {t})) ∧
        (((W∩f ⁻¹' {t}).Nonempty) ↔
          t=c ∨ (t<c ∧ p∈closure {x : M | f x<c}) ∨ (c<t ∧ p∈closure {x : M | c<f x})) :=
  actual_compact_level_component_local_band f c K A hKc hK hKf hA hKA hIso p hp hG

theorem actual_closed_component_id_from_near_slice_partition {M ι : Type*}
    [TopologicalSpace M] (f : M → ℝ) (t : ℝ) (W : ι → Set M)
    (hW : ∀ i, IsOpen (W i)) (hD : Pairwise (Disjoint on W))
    (hCov : f ⁻¹' ({t} : Set ℝ) ⊆ ⋃ i, W i)
    (hS : ∀ i, (W i∩f ⁻¹' {t})=∅ ∨ IsPathConnected (W i∩f ⁻¹' {t})) :
    ∃ e : ConnectedComponents (f ⁻¹' ({t} : Set ℝ)) ≃ {i : ι // (W i∩f ⁻¹' {t}).Nonempty},
      ∀ x : f ⁻¹' ({t} : Set ℝ), x.1∈W (e (ConnectedComponents.mk x)).1 :=
  actual_level_component_lookup_equiv f t W hW hD hCov hS

theorem actual_compact_generic_crossing_no_given_chambers {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (c : ℝ)
    (hG : ∀ q : M, f q=c → ∀ A : Set M, IsOpen A → q∈A → ActualLocalLevelGerm f c q A) :
    ActualCompactLevelCrossing f c :=
  actual_compact_controlled_germs_give_level_crossing f hf c hG

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem actual_original_circle_crosses_all_critical_values
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D=1) (X : D) (hX : X≠0) (c : ℝ) :
    ActualCompactLevelCrossing (fun x : M => μ x X) c :=
  actual_original_circle_compact_level_crossing ψ w μ hμ hdim X hX c

theorem actual_original_side_exact_near_component_bijection
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D=1) (X : D) (hX : X≠0) (c : ℝ) :
    let I := ConnectedComponents {x : M | μ x X=c}
    ∃ r : I → {x : M | μ x X=c}, (∀ i, ConnectedComponents.mk (r i)=i) ∧
      ∃ ε>0, ∀ t : ℝ, |t-c|<ε →
        Nonempty (ConnectedComponents {x : M | μ x X=t} ≃
          {i : I // t=c ∨ (t<c ∧ (r i).1∈closure {q : M | μ q X<c}) ∨
            (c<t ∧ (r i).1∈closure {q : M | c<μ q X})}) := by
  obtain ⟨r,hr,_W,_hW,_hWd,_hWL,ε,hε,H⟩ :=
    actual_original_circle_compact_level_crossing ψ w μ hμ hdim X hX c
  refine ⟨r,hr,ε,hε,?_⟩
  intro t ht
  obtain ⟨_hCov,_hSlice,e,_he⟩ := H t ht
  exact ⟨e⟩
end Original

#print axioms actual_finite_radius_calibration
#print axioms actual_preserved_edge_paths
#print axioms actual_finite_disjoint_ambient_open_separation
#print axioms actual_whole_component_retains_original_center
#print axioms actual_closed_component_id_from_near_slice_partition
#print axioms actual_compact_generic_crossing_no_given_chambers
#print axioms actual_original_circle_crosses_all_critical_values
#print axioms actual_original_side_exact_near_component_bijection
end IndependentOriginalLevelCrossingGate
