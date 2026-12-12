import CannasHarness.Chapter27FixedComponentSmoothAtlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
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

/-- Actual set-theoretic inclusion into the original M, never an arbitrary
map of a transported manifold. -/
def componentInclusion (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    ActualFixedComponent ψ p → M := fun q => q.1.1

/-- Constructed component-native smoothness of the actual inclusion, from
the exact original ambient inverse-chart formula. -/
theorem componentInclusion_contMDiff (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ContMDiff 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) ∞ (componentInclusion ψ p) := by
  letI := componentChartedSpace ψ p
  letI := actualFixedComponent_isManifold ψ p
  intro q
  let c := componentOpenChart ψ p q
  let A := actualFixedCoordinates ψ q.1
  let J := componentCoordinateInclusion ψ p q
  have hq : q ∈ c.source := componentOpenChart_mem ψ p q
  have hc : ContMDiffAt 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,actualFixedSpace ψ p) ∞ c q :=
    (contMDiffOn_chart (I := 𝓘(ℝ,actualFixedSpace ψ p)) q hq).contMDiffAt (c.open_source.mem_nhds hq)
  have hJ : ContMDiff 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) ∞ J := J.contDiff.contMDiff
  have ht : J (c q) ∈ A.ambient.target :=
    componentOpenChart_target_ambient ψ p q (c q) (c.map_source hq)
  have hA : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.ambient.symm (J (c q)) :=
    (A.smoothSymm _ ht).contMDiffAt (A.ambient.open_target.mem_nhds ht)
  have hf : ContMDiffAt 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) ∞
      (fun r => A.ambient.symm (J (c r))) q := hA.comp q (hJ.contMDiffAt.comp q hc)
  apply hf.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hq] with r hr
  have h := componentOpenChart_inverse ψ p q (c r) (c.map_source hr)
  rw [c.left_inv hr] at h
  exact h

/-- The actual inclusion differential is injective, from the true chart
identity L∘P∘e∘inclusion=componentChart, not a supplied immersion. -/
theorem componentInclusion_mfderiv_injective (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ∀ q : ActualFixedComponent ψ p,
      Function.Injective (mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (componentInclusion ψ p) q) := by
  letI := componentChartedSpace ψ p
  letI := actualFixedComponent_isManifold ψ p
  intro q
  let c := componentOpenChart ψ p q
  let A := actualFixedCoordinates ψ q.1
  let P := haarFixedProjectionCLM (fixedTangentRepresentation ψ q.1 q.1.2)
    (fixedTangentRepresentation_contMDiff ψ q.1 q.1.2).continuous
  let L := componentModelEquiv ψ p q
  let f : M → actualFixedSpace ψ p := fun z => L (P (A.ambient z))
  have hq : q ∈ c.source := componentOpenChart_mem ψ p q
  have hA : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A.ambient (componentInclusion ψ p q) :=
    (A.smooth _ A.mem).contMDiffAt (A.ambient.open_source.mem_nhds A.mem)
  have hP : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,actualFixedSpace ψ q.1) ∞ P := P.contDiff.contMDiff
  have hL : ContMDiff 𝓘(ℝ,actualFixedSpace ψ q.1) 𝓘(ℝ,actualFixedSpace ψ p) ∞ L := L.contDiff.contMDiff
  have hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,actualFixedSpace ψ p) ∞ f (componentInclusion ψ p q) :=
    hL.contMDiffAt.comp _ (hP.contMDiffAt.comp _ hA)
  have hi := (componentInclusion_contMDiff ψ p).mdifferentiableAt (x := q) (by simp)
  have heq : (f ∘ componentInclusion ψ p) =ᶠ[𝓝 q] c := by
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    have hr' : r.1 ∈ (actualFixedOpenChart ψ q.1).source := by
      simpa only [c,componentOpenChart_source,mem_preimage] using hr
    exact ((componentOpenChart_forward ψ p q r).trans
      (congrArg L (actualFixedOpenChart_projection ψ q.1 r.1 hr'))).symm
  let T : actualFixedSpace ψ p →L[ℝ] E :=
    mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (componentInclusion ψ p) q
  let U : E →L[ℝ] actualFixedSpace ψ p :=
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,actualFixedSpace ψ p) f (componentInclusion ψ p q)
  have hd : (show actualFixedSpace ψ p →L[ℝ] actualFixedSpace ψ p from
      mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,actualFixedSpace ψ p) c q) = U.comp T :=
    heq.mfderiv_eq.symm.trans (mfderiv_comp q (hf.mdifferentiableAt (by simp)) hi)
  have hci := (mdifferentiable_chart (I := 𝓘(ℝ,actualFixedSpace ψ p)) q).mfderiv_injective hq
  intro u v huv
  apply hci
  exact (congrArg (fun V : actualFixedSpace ψ p →L[ℝ] actualFixedSpace ψ p => V u) hd).trans
    ((congrArg U huv).trans (congrArg (fun V : actualFixedSpace ψ p →L[ℝ] actualFixedSpace ψ p => V v) hd).symm)

/-- Every original native inclusion tangent vector is actually fixed by
all original action derivatives, by differentiating ψ_g∘i=i. -/
theorem componentInclusion_range_le_fixed (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ∀ q : ActualFixedComponent ψ p,
      LinearMap.range (mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E)
        (componentInclusion ψ p) q).toLinearMap ≤ actualFixedSpace ψ q.1 := by
  letI := componentChartedSpace ψ p
  letI := actualFixedComponent_isManifold ψ p
  intro q v hv
  obtain ⟨u,rfl⟩ := hv
  intro g
  have hact : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := (componentInclusion_contMDiff ψ p).mdifferentiableAt (x := q) (by simp)
  have hcomp := mfderiv_comp q (hact.mdifferentiableAt (by simp)) hi
  have heq : ψ.action g ∘ componentInclusion ψ p = componentInclusion ψ p :=
    funext (fun r => r.1.2 g)
  have hd : (fixedTangentRepresentation ψ q.1 q.1.2 g).toContinuousLinearMap.comp
      (show actualFixedSpace ψ p →L[ℝ] E from
        mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (componentInclusion ψ p) q) =
      (show actualFixedSpace ψ p →L[ℝ] E from
        mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (componentInclusion ψ p) q) :=
    hcomp.symm.trans (congrArg (fun f : ActualFixedComponent ψ p → M =>
      (show actualFixedSpace ψ p →L[ℝ] E from mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) f q)) heq)
  exact congrArg (fun V : actualFixedSpace ψ p →L[ℝ] E => V u) hd

/-- Exact native tangent-image equality with the ORIGINAL common-fixed
tangent space. Injectivity and rank equality were PROVED, not assumed. -/
theorem componentInclusion_range_eq_fixed (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ∀ q : ActualFixedComponent ψ p,
      LinearMap.range (mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E)
        (componentInclusion ψ p) q).toLinearMap = actualFixedSpace ψ q.1 := by
  letI := componentChartedSpace ψ p
  intro q
  let T : actualFixedSpace ψ p →L[ℝ] E :=
    mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (componentInclusion ψ p) q
  change LinearMap.range T.toLinearMap = actualFixedSpace ψ q.1
  have hle : LinearMap.range T.toLinearMap ≤ actualFixedSpace ψ q.1 :=
    componentInclusion_range_le_fixed ψ p q
  have hi : Function.Injective T.toLinearMap := componentInclusion_mfderiv_injective ψ p q
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((LinearMap.finrank_range_of_inj hi).trans
      (actualFixedDimension_on_component ψ p q.1 q.2).symm)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual inclusion is a CLOSED topological embedding, using the true
closed fixed locus and true closed connected component, not compactness. -/
theorem componentInclusion_isClosedEmbedding [T2Space M]
    (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    Topology.IsClosedEmbedding (componentInclusion ψ p) :=
  (originalFixedSet_closed ψ).isClosedEmbedding_subtypeVal.comp
    isClosed_connectedComponent.isClosedEmbedding_subtypeVal

/-- A genuine native closed embedded fixed component, CONSTRUCTED from
original action data. No submanifold/immersion/tangent witness input. -/
def actualFixedClosedSubmanifold [T2Space M]
    (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    letI := actualFixedComponent_isManifold ψ p
    ClosedSubmanifold (actualFixedSpace ψ p) (ActualFixedComponent ψ p) E M := by
  letI := componentChartedSpace ψ p
  letI := actualFixedComponent_isManifold ψ p
  exact {
    inclusion := componentInclusion ψ p
    closedEmbedding := ⟨⟨componentInclusion_contMDiff ψ p,
      componentInclusion_mfderiv_injective ψ p⟩,
      (componentInclusion_isClosedEmbedding ψ p).injective,
      fun _ hK => (componentInclusion_isClosedEmbedding ψ p).isCompact_preimage hK⟩ }

#print axioms componentInclusion_isClosedEmbedding
#print axioms actualFixedClosedSubmanifold
#print axioms componentInclusion_contMDiff
#print axioms componentInclusion_mfderiv_injective
#print axioms componentInclusion_range_le_fixed
#print axioms componentInclusion_range_eq_fixed
end CannasHarness.Smooth.Ch27FixedAtlas
