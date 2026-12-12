import CannasHarness.Chapter30ActualPhaseFirstCoverWindowData

/-! Select a countable cover by actual constructed phase sheets,
then form disjoint Borel owners upstairs. Intersect with the
literal complete inverse image of the original test set, with
no assumption that one phase sheet covers an entire orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualCoverLiouville

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (μ : M→(D→L[ℝ]ℝ)) {I J : Type*}

section CountableCover
variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ B]
  [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  [Fintype I] [DecidableEq I] [Fintype J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

include hμ hmul b d in
theorem exists_actual_coarea_countable_open_upstairs_cover [LindelofSpace (G×X)] [Nonempty (G×X)] :
    ∃ Q : ℕ→ActualCoareaPhaseWindowData W μ I J, (⋃ i,(Q i).sourceOpen:Set (G×X))=univ := by
  classical
  choose P hp using fun x : G×X => exists_actual_coarea_phase_window_at_upstairs_point W μ I J hμ hmul b d x
  let V (x : G×X) := ((P x).sourceOpen:Set (G×X))
  have hCover : (univ:Set (G×X))⊆⋃ x,V x := fun x _=>mem_iUnion.mpr ⟨x,hp x⟩
  obtain ⟨T,hT,hTc⟩ := isLindelof_univ.elim_countable_subcover V (fun x=>(P x).sourceOpen.isOpen) hCover
  obtain ⟨x₀⟩ := ‹Nonempty (G×X)›
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hTc (mem_univ x₀))
  obtain ⟨u,hu⟩ := hT.exists_eq_range ⟨x,hx⟩
  rw [hu,biUnion_range] at hTc
  exact ⟨fun i=>P (u i),univ_subset_iff.mp hTc⟩
end CountableCover

variable {W μ} (Q : ℕ→ActualCoareaPhaseWindowData W μ I J)

def actualCoareaOwnedUpstairs (A : Set M) (i : ℕ) : Set (G×X) :=
  disjointed (fun j=>((Q j).sourceOpen:Set (G×X))) i ∩ W.ambient ⁻¹' A

def actualCoareaOwnedParameters (A : Set M) (i : ℕ) : Set (D×(TD×KS)) :=
  (Q i).parameterSubset (actualCoareaOwnedUpstairs Q A i)

theorem actual_coarea_owned_upstairs_subset (A : Set M) (i : ℕ) :
    actualCoareaOwnedUpstairs Q A i ⊆ (Q i).sourceOpen :=
  inter_subset_left.trans (disjointed_subset _ i)

theorem actual_coarea_owned_parameters_domain (A : Set M) (i : ℕ) :
    actualCoareaOwnedParameters Q A i ⊆ (Q i).domain :=
  (Q i).parameter_subset_domain _

theorem actual_coarea_owned_parameters_image (A : Set M) (i : ℕ) :
    actualCoareaSourceParam (Q i).phase (Q i).split '' actualCoareaOwnedParameters Q A i =
      actualCoareaOwnedUpstairs Q A i :=
  (Q i).parameter_subset_image_eq _ (actual_coarea_owned_upstairs_subset Q A i)

theorem actual_coarea_owned_upstairs_disjoint (A : Set M) :
    Pairwise (Disjoint on actualCoareaOwnedUpstairs Q A) := by
  intro i j hij
  exact ((disjoint_disjointed (fun j=>((Q j).sourceOpen:Set (G×X)))) hij).mono
    inter_subset_left inter_subset_left

theorem actual_coarea_owned_upstairs_union
    (hQ : (⋃ i,(Q i).sourceOpen:Set (G×X))=univ) (A : Set M) :
    (⋃ i,actualCoareaOwnedUpstairs Q A i)=W.ambient ⁻¹' A := by
  unfold actualCoareaOwnedUpstairs
  rw [←iUnion_inter,iUnion_disjointed,hQ,univ_inter]

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (G×X)] [BorelSpace (G×X)]

theorem actual_coarea_owned_upstairs_measurable (A : Set M) (hA : MeasurableSet A) (i : ℕ) :
    MeasurableSet (actualCoareaOwnedUpstairs Q A i) :=
  (MeasurableSet.disjointed (fun j=>(Q j).sourceOpen.isOpen.measurableSet) i).inter
    (W.ambient_localDiff.contMDiff.continuous.measurable hA)

variable [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]

theorem actual_coarea_owned_parameters_measurable (A : Set M) (hA : MeasurableSet A) (i : ℕ) :
    MeasurableSet (actualCoareaOwnedParameters Q A i) :=
  (Q i).parameter_subset_measurable _ (actual_coarea_owned_upstairs_measurable Q A hA i)

#print axioms exists_actual_coarea_countable_open_upstairs_cover
#print axioms actual_coarea_owned_parameters_image
#print axioms actual_coarea_owned_upstairs_disjoint
#print axioms actual_coarea_owned_upstairs_union
#print axioms actual_coarea_owned_parameters_measurable
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
