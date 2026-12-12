import CannasHarness.Chapter27FixedOpenCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedAtlas
open Ch27MorseFixed Ch27FixedConjugacy Ch27FixedComponents Ch27HaarFixedTangent
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
abbrev actualFixedSpace (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) :=
  fixedVectorSubspace (fixedTangentRepresentation ψ q q.2)

/-- Chosen FROM the proved native Bochner theorem, not an input atlas. -/
structure ActualFixedCoordinates (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) where
  ambient : OpenPartialHomeomorph M E
  mem : (q : M) ∈ ambient.source
  zero : ambient q = 0
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ambient ambient.source
  smoothSymm : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ambient.symm ambient.target
  fixed_iff : ∀ r ∈ ambient.source, r ∈ originalFixedSet ψ ↔ ambient r ∈ actualFixedSpace ψ q
  H : {r : originalFixedSet ψ // (r : M) ∈ ambient.source} ≃ₜ
    {v : actualFixedSpace ψ q // (v : E) ∈ ambient.target}
  forward : ∀ r, ((H r).1 : E) = ambient (r.1 : M)
  inverse : ∀ v, ((H.symm v).1 : M) = ambient.symm (v.1 : E)

/-- Construct actual data at every original fixed point. -/
def actualFixedCoordinates (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) :
    ActualFixedCoordinates ψ q := Classical.choice (show Nonempty (ActualFixedCoordinates ψ q) from by
  obtain ⟨e,hq,hzero,he,hi,_hinv,hfix,H,hH,hHi⟩ :=
    exists_actual_fixed_locus_coordinates ψ q q.2
  exact ⟨⟨e,hq,hzero,he,hi,hfix,H,hH,hHi⟩⟩)

/-- Actual partial chart in the inherited fixed-locus topology. -/
def actualFixedOpenChart (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) :
    OpenPartialHomeomorph (originalFixedSet ψ) (actualFixedSpace ψ q) := by
  let A := actualFixedCoordinates ψ q
  let U : Set (originalFixedSet ψ) := Subtype.val ⁻¹' A.ambient.source
  let V : Set (actualFixedSpace ψ q) := Subtype.val ⁻¹' A.ambient.target
  exact chartFromOpenHomeomorph U V
    (A.ambient.open_source.preimage continuous_subtype_val)
    (A.ambient.open_target.preimage continuous_subtype_val) A.H ⟨q,A.mem⟩

theorem actualFixedOpenChart_source (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) :
    (actualFixedOpenChart ψ q).source =
      Subtype.val ⁻¹' (actualFixedCoordinates ψ q).ambient.source := by
  simp only [actualFixedOpenChart,chartFromOpenHomeomorph_source]

theorem actualFixedOpenChart_target (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) :
    (actualFixedOpenChart ψ q).target =
      Subtype.val ⁻¹' (actualFixedCoordinates ψ q).ambient.target := by
  simp only [actualFixedOpenChart,chartFromOpenHomeomorph_target]

theorem actualFixedOpenChart_mem (ψ : SmoothAction D G E M) (q : originalFixedSet ψ) :
    q ∈ (actualFixedOpenChart ψ q).source := by
  rw [actualFixedOpenChart_source]
  exact (actualFixedCoordinates ψ q).mem

/-- Exact ambient formula on the genuine SOURCE. -/
theorem actualFixedOpenChart_forward (ψ : SmoothAction D G E M)
    (q r : originalFixedSet ψ) (hr : r ∈ (actualFixedOpenChart ψ q).source) :
    (actualFixedOpenChart ψ q r : E) = (actualFixedCoordinates ψ q).ambient (r : M) := by
  rw [actualFixedOpenChart_source] at hr
  let A := actualFixedCoordinates ψ q
  have h := chartFromOpenHomeomorph_apply
    (Subtype.val ⁻¹' A.ambient.source : Set (originalFixedSet ψ))
    (Subtype.val ⁻¹' A.ambient.target : Set (actualFixedSpace ψ q))
    (A.ambient.open_source.preimage continuous_subtype_val)
    (A.ambient.open_target.preimage continuous_subtype_val) A.H ⟨q,A.mem⟩ ⟨r,hr⟩
  exact (congrArg (fun v : actualFixedSpace ψ q => (v : E)) h).trans (A.forward ⟨r,hr⟩)

/-- Exact ambient inverse formula on the genuine TARGET. -/
theorem actualFixedOpenChart_inverse (ψ : SmoothAction D G E M)
    (q : originalFixedSet ψ) (v : actualFixedSpace ψ q)
    (hv : v ∈ (actualFixedOpenChart ψ q).target) :
    ((actualFixedOpenChart ψ q).symm v : M) = (actualFixedCoordinates ψ q).ambient.symm (v : E) := by
  rw [actualFixedOpenChart_target] at hv
  let A := actualFixedCoordinates ψ q
  have h := chartFromOpenHomeomorph_symm_apply
    (Subtype.val ⁻¹' A.ambient.source : Set (originalFixedSet ψ))
    (Subtype.val ⁻¹' A.ambient.target : Set (actualFixedSpace ψ q))
    (A.ambient.open_source.preimage continuous_subtype_val)
    (A.ambient.open_target.preimage continuous_subtype_val) A.H ⟨q,A.mem⟩ ⟨v,hv⟩
  exact (congrArg (fun r : originalFixedSet ψ => (r : M)) h).trans (A.inverse ⟨v,hv⟩)

/-- Source chart equals true ambient chart followed by actual smooth
linear Haar projector: a proved transition-smoothness ingredient. -/
theorem actualFixedOpenChart_projection [FiniteDimensional ℝ E] (ψ : SmoothAction D G E M)
    (q r : originalFixedSet ψ) (hr : r ∈ (actualFixedOpenChart ψ q).source) :
    actualFixedOpenChart ψ q r =
      haarFixedProjectionCLM (fixedTangentRepresentation ψ q q.2)
        (fixedTangentRepresentation_contMDiff ψ q q.2).continuous
        ((actualFixedCoordinates ψ q).ambient (r : M)) := by
  have hsource : (r : M) ∈ (actualFixedCoordinates ψ q).ambient.source := by
    simpa only [actualFixedOpenChart_source,mem_preimage] using hr
  have hfixed := ((actualFixedCoordinates ψ q).fixed_iff r hsource).mp r.2
  have hp := haarFixedProjectionCLM_fixed (fixedTangentRepresentation ψ q q.2)
    (fixedTangentRepresentation_contMDiff ψ q q.2).continuous
    (⟨(actualFixedCoordinates ψ q).ambient (r : M),hfixed⟩ : actualFixedSpace ψ q)
  apply Subtype.ext
  exact (actualFixedOpenChart_forward ψ q r hr).trans (congrArg Subtype.val hp).symm
#print axioms actualFixedCoordinates
#print axioms actualFixedOpenChart_source
#print axioms actualFixedOpenChart_target
#print axioms actualFixedOpenChart_mem
#print axioms actualFixedOpenChart_forward
#print axioms actualFixedOpenChart_inverse
#print axioms actualFixedOpenChart_projection
end CannasHarness.Smooth.Ch27FixedAtlas
