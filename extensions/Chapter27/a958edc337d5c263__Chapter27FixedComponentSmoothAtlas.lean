import CannasHarness.Chapter27FixedComponentAtlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedAtlas
open Ch27MorseFixed Ch27FixedConjugacy Ch27FixedComponents Ch27HaarFixedTangent
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual linear inclusion of the common component model in the local
fixed tangent model and then ORIGINAL ambient tangent space. -/
def componentCoordinateInclusion (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) : actualFixedSpace ψ p →L[ℝ] E :=
  (actualFixedSpace ψ q.1).subtypeL.comp (componentModelEquiv ψ p q).symm.toContinuousLinearMap

/-- Actual chart transition is a restriction of the ORIGINAL ambient
smooth transition composed with actual linear fixed projection/inclusion. -/
theorem componentTransition_formula (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q r : ActualFixedComponent ψ p) (x : actualFixedSpace ψ p)
    (hx : x ∈ ((componentOpenChart ψ p q).symm.trans (componentOpenChart ψ p r)).source) :
    componentOpenChart ψ p r ((componentOpenChart ψ p q).symm x) =
      componentModelEquiv ψ p r
        (haarFixedProjectionCLM (fixedTangentRepresentation ψ r.1 r.1.2)
          (fixedTangentRepresentation_contMDiff ψ r.1 r.1.2).continuous
          ((actualFixedCoordinates ψ r.1).ambient
            ((actualFixedCoordinates ψ q.1).ambient.symm (componentCoordinateInclusion ψ p q x)))) := by
  have hs : ((componentOpenChart ψ p q).symm x).1 ∈ (actualFixedOpenChart ψ r.1).source := by
    simpa only [OpenPartialHomeomorph.symm_symm,componentOpenChart_source,mem_preimage] using hx.2
  rw [componentOpenChart_forward,actualFixedOpenChart_projection ψ r.1 _ hs,
    componentOpenChart_inverse ψ p q x hx.1]
  rfl

/-- Native C∞ of every actual overlap transition, from the actual smooth
original inverse/forward charts and actual linear Haar projector. -/
theorem componentTransition_contDiffAt (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q r : ActualFixedComponent ψ p) (x : actualFixedSpace ψ p)
    (hx : x ∈ ((componentOpenChart ψ p q).symm.trans (componentOpenChart ψ p r)).source) :
    ContDiffAt ℝ ∞ (fun z => componentOpenChart ψ p r ((componentOpenChart ψ p q).symm z)) x := by
  let A := actualFixedCoordinates ψ q.1
  let B := actualFixedCoordinates ψ r.1
  let J := componentCoordinateInclusion ψ p q
  let P := haarFixedProjectionCLM (fixedTangentRepresentation ψ r.1 r.1.2)
    (fixedTangentRepresentation_contMDiff ψ r.1 r.1.2).continuous
  let L := componentModelEquiv ψ p r
  have hJ : ContMDiff 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) ∞ J := J.contDiff.contMDiff
  have hP : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,actualFixedSpace ψ r.1) ∞ P := P.contDiff.contMDiff
  have hL : ContMDiff 𝓘(ℝ,actualFixedSpace ψ r.1) 𝓘(ℝ,actualFixedSpace ψ p) ∞ L := L.contDiff.contMDiff
  have ht : J x ∈ A.ambient.target := componentOpenChart_target_ambient ψ p q x hx.1
  have hA : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.ambient.symm (J x) :=
    (A.smoothSymm _ ht).contMDiffAt (A.ambient.open_target.mem_nhds ht)
  have hs : A.ambient.symm (J x) ∈ B.ambient.source := by
    change (actualFixedCoordinates ψ q.1).ambient.symm
      ((componentModelEquiv ψ p q).symm x : E) ∈ (actualFixedCoordinates ψ r.1).ambient.source
    rw [← componentOpenChart_inverse ψ p q x hx.1]
    simpa only [OpenPartialHomeomorph.symm_symm,componentOpenChart_source,actualFixedOpenChart_source,mem_preimage] using hx.2
  have hB : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ B.ambient (A.ambient.symm (J x)) :=
    (B.smooth _ hs).contMDiffAt (B.ambient.open_source.mem_nhds hs)
  have hf : ContMDiffAt 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,actualFixedSpace ψ p) ∞
      (fun z => L (P (B.ambient (A.ambient.symm (J z))))) x :=
    hL.contMDiffAt.comp x (hP.contMDiffAt.comp x (hB.comp x (hA.comp x hJ.contMDiffAt)))
  apply hf.contDiffAt.congr_of_eventuallyEq
  filter_upwards [((componentOpenChart ψ p q).symm.trans
    (componentOpenChart ψ p r)).open_source.mem_nhds hx] with z hz
  exact componentTransition_formula ψ p q r z hz

/-- The actual inherited-topology fixed connected component is a genuine
native C∞ manifold. The native atlas was CONSTRUCTED, and every overlap
was proved smooth above; no submanifold/atlas/smoothness witness is input. -/
theorem actualFixedComponent_isManifold (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    IsManifold 𝓘(ℝ,actualFixedSpace ψ p) ∞ (ActualFixedComponent ψ p) := by
  letI := componentChartedSpace ψ p
  apply isManifold_of_contDiffOn
  intro c d hc hd
  change c ∈ Set.range (componentOpenChart ψ p) at hc
  change d ∈ Set.range (componentOpenChart ψ p) at hd
  obtain ⟨q,rfl⟩ := hc
  obtain ⟨r,rfl⟩ := hd
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_def,id_eq,
    Set.preimage_id,Set.range_id,Set.inter_univ]
  intro x hx
  exact (componentTransition_contDiffAt ψ p q r x hx).contDiffWithinAt

#print axioms componentTransition_formula
#print axioms componentTransition_contDiffAt
#print axioms actualFixedComponent_isManifold
end CannasHarness.Smooth.Ch27FixedAtlas
