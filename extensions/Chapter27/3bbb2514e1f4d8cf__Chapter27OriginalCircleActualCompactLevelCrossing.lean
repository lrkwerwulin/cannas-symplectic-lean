import CannasHarness.Chapter27ActualCompactLevelCrossingPartition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualLevelGluing
open Ch27OriginalLevelGerms

variable {M : Type*} [TopologicalSpace M]

/-- A true local band partition of actual level components, all of
whose nearby connected components have a single original label with
exact side availability. Both the ambient open chambers and actual
component labels are retained for composing different bands. -/
def ActualCompactLevelCrossing (f : M → ℝ) (c : ℝ) : Prop :=
  let F (t : ℝ) := f ⁻¹' ({t} : Set ℝ)
  let I := ConnectedComponents (F c)
  ∃ r : I → F c, (∀ i, ConnectedComponents.mk (r i)=i) ∧
    ∃ W : I → Set M, (∀ i, IsOpen (W i)) ∧ Pairwise (Disjoint on W) ∧
      (∀ i, W i ∩ F c = actualAmbientLevelComponent f c i) ∧
      ∃ ε>0, ∀ t : ℝ, |t-c|<ε →
        (F t ⊆ ⋃ i, W i) ∧
        (∀ i, ((W i ∩ F t)=∅ ∨ IsPathConnected (W i ∩ F t)) ∧
          ((W i ∩ F t).Nonempty ↔ actualSideAllows f c (r i).1 t)) ∧
        ∃ e : ConnectedComponents (F t) ≃ {i : I // actualSideAllows f c (r i).1 t},
          ∀ x : F t, x.1 ∈ W (e (ConnectedComponents.mk x)).1

/-- A generic compact source: actual controlled germs suffice to
construct the real ambient disjoint partition and true nearby
connected-component labels. No graph or near-component bijection
premise. -/
theorem actual_compact_controlled_germs_give_level_crossing [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (c : ℝ)
    (hGerm : ∀ q : M, f q=c → ∀ A : Set M, IsOpen A → q∈A → ActualLocalLevelGerm f c q A) :
    ActualCompactLevelCrossing f c := by
  obtain ⟨r,hr,W,hW,hWd,hWc,ε,hε,H⟩ := actual_compact_level_crossing_partition f hf c hGerm
  refine ⟨r,hr,W,hW,hWd,hWc,ε,hε,?_⟩
  intro t ht
  obtain ⟨hCov,hSlices⟩ := H t ht
  obtain ⟨e,he⟩ := actual_level_component_lookup_equiv f t W hW hWd hCov (fun i => (hSlices i).1)
  let j := Equiv.subtypeEquivRight (fun i => (hSlices i).2)
  refine ⟨hCov,hSlices,e.trans j,?_⟩
  intro x
  exact he x

variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- ORIGINAL circle moment component: exact controlled crossing of
ANY actual level, including actual critical values. Explicit true
connected-component labels of nearby original fibers, preserved by
their original ambient disjoint chambers. This does NOT yet prove
global connectedness, nor the torus convexity theorem. -/
theorem actual_original_circle_compact_level_crossing
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (c : ℝ) :
    ActualCompactLevelCrossing (fun x : M => μ x X) c := by
  have hsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x : M => μ x X) :=
    hμ.smooth.clm_apply contMDiff_const
  exact actual_compact_controlled_germs_give_level_crossing _ hsm.continuous c
    (fun q hc A hA hq => actual_original_circle_controlled_level_germ ψ w μ hμ hdim X hX c q hc A hA hq)

#print axioms ActualCompactLevelCrossing
#print axioms actual_compact_controlled_germs_give_level_crossing
#print axioms actual_original_circle_compact_level_crossing
end CannasHarness.Smooth.Ch27ActualLevelGluing
