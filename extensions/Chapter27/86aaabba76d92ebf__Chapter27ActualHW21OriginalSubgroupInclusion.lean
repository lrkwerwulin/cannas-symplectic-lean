import CannasHarness.Chapter27ActualHW21OriginalSubgroupSmoothAtlas

/-!
# Native inclusion derivative and closed embedding of each actual component

The identity center jet of the genuine ambient chart proves the
inclusion derivative formula. Surjectivity of the actual chart
differential gives the full fixed tangent image beyond rank comparison.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21OriginalFixed
open Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K
variable (ψ : SmoothAction (CircleProductModel K) (K → Circle) E M) (G : Subgroup (K → Circle))

/-- Literal nested-subtype inclusion, not an alternative immersion. -/
def hw21ComponentInclusion (p : (HW21OriginalFix ψ G)) : (HW21FixedComponent ψ G p) → M := fun q => q.val.val

theorem hw21ComponentInclusion_range (p : (HW21OriginalFix ψ G)) :
    Set.range (hw21ComponentInclusion ψ G p) =
      {r : M | ∃ hr : r ∈ hw21SubgroupFix ψ G, (⟨r,hr⟩ : (HW21OriginalFix ψ G)) ∈ connectedComponent p} := by
  ext r
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val.property,q.property⟩
  · rintro ⟨hr,hc⟩
    exact ⟨⟨⟨r,hr⟩,hc⟩,rfl⟩

theorem hw21ComponentInclusion_isClosedEmbedding [T2Space M] (p : (HW21OriginalFix ψ G)) :
    Topology.IsClosedEmbedding (hw21ComponentInclusion ψ G p) :=
  (hw21SubgroupFix_closed ψ G).isClosedEmbedding_subtypeVal.comp
    isClosed_connectedComponent.isClosedEmbedding_subtypeVal

variable [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E] [T2Space M] [FiniteDimensional ℝ E]

/-- Smoothness of the literal inclusion using the actual original
ambient inverse on the true component coordinate open neighborhood. -/
theorem hw21ComponentInclusion_contMDiff (p : (HW21OriginalFix ψ G)) :
    letI := hw21ComponentChartedSpace ψ G p
    ContMDiff (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM ∞ (hw21ComponentInclusion ψ G p) := by
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  intro q
  let c := hw21ComponentChart ψ G p q
  let A := (hw21OriginalFixedCoordinates ψ G q.val).ambient
  let J := hw21ComponentCoordinateInclusion ψ G p q
  have hq : q ∈ c.source := hw21ComponentChart_mem ψ G p q
  have hc : ContMDiffAt (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) ∞ c q :=
    (contMDiffOn_chart (I := 𝓘(ℝ, HW21FixedSpace ψ G p.val)) q hq).contMDiffAt (c.open_source.mem_nhds hq)
  have hJ : ContMDiff (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM ∞ J := J.contDiff.contMDiff
  have ht : J (c q) ∈ A.target := hw21ComponentChart_target_ambient ψ G p q (c q) (c.map_source hq)
  have hA : ContMDiffAt IM IM ∞ A.symm (J (c q)) :=
    (A.contMDiffOn_invFun _ ht).contMDiffAt (A.open_target.mem_nhds ht)
  have hf : ContMDiffAt (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM ∞ (fun r => A.symm (J (c r))) q :=
    hA.comp q (hJ.contMDiffAt.comp q hc)
  apply hf.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hq] with r hr
  have eq := hw21ComponentChart_inverse ψ G p q (c r) (c.map_source hr)
  change (c.symm (c r)).val.val = A.symm (J (c r)) at eq
  rw [c.left_inv hr] at eq
  exact eq

/-- Exact native inclusion derivative. At the chart center, the
original ambient Bochner chart has genuine identity derivative. -/
theorem hw21ComponentInclusion_differential (p : (HW21OriginalFix ψ G)) :
    letI := hw21ComponentChartedSpace ψ G p
    ∀ q : (HW21FixedComponent ψ G p),
      (show (HW21FixedSpace ψ G p.val) →L[ℝ] E from mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM (hw21ComponentInclusion ψ G p) q) =
        (hw21ComponentCoordinateInclusion ψ G p q).comp
          (mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (hw21ComponentChart ψ G p q) q) := by
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  intro q
  let c := hw21ComponentChart ψ G p q
  let A := hw21OriginalFixedCoordinates ψ G q.val
  let J := hw21ComponentCoordinateInclusion ψ G p q
  let f := hw21ComponentInclusion ψ G p
  have hq : q ∈ c.source := hw21ComponentChart_mem ψ G p q
  have hc : c.MDifferentiable (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) := mdifferentiable_chart (I := 𝓘(ℝ, HW21FixedSpace ψ G p.val)) q
  have hf : MDifferentiableAt (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM f q :=
    (hw21ComponentInclusion_contMDiff ψ G p).mdifferentiableAt (by simp)
  have ha : HasMFDerivAt IM IM A.ambient (f q) (ContinuousLinearMap.id ℝ E) := A.centerJet
  have hleft := mfderiv_comp q ha.mdifferentiableAt hf
  let T0 : (HW21FixedSpace ψ G p.val) →L[ℝ] E := mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM f q
  have hleft' : (show (HW21FixedSpace ψ G p.val) →L[ℝ] E from mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM (A.ambient ∘ f) q) = T0 := by
    have he : (show E →L[ℝ] E from mfderiv IM IM A.ambient (f q)) =
        ContinuousLinearMap.id ℝ E := ha.mfderiv
    exact hleft.trans ((congrArg (fun V : E →L[ℝ] E => V.comp T0) he).trans
      (ContinuousLinearMap.id_comp T0))
  have hD : HasMFDerivAt (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM J (c q) J := J.hasFDerivAt.hasMFDerivAt
  have hright := mfderiv_comp q hD.mdifferentiableAt (hc.mdifferentiableAt hq)
  have hright' : (show (HW21FixedSpace ψ G p.val) →L[ℝ] E from mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM (J ∘ c) q) =
      J.comp (mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) c q) := by
    rw [hright,hD.mfderiv]
  have heq : (A.ambient ∘ f) =ᶠ[𝓝 q] (J ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    exact (hw21ComponentChart_forward_val ψ G p q r hr).symm
  exact hleft'.symm.trans ((heq.mfderiv_eq (I := 𝓘(ℝ, HW21FixedSpace ψ G p.val)) (I' := IM)).trans hright')

/-- The inclusion is an immersion at every actual component point. -/
theorem hw21ComponentInclusion_mfderiv_injective (p : (HW21OriginalFix ψ G)) :
    letI := hw21ComponentChartedSpace ψ G p
    ∀ q : (HW21FixedComponent ψ G p), Function.Injective (mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM (hw21ComponentInclusion ψ G p) q) := by
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  intro q
  let J := hw21ComponentCoordinateInclusion ψ G p q
  let L := hw21ComponentModelEquiv ψ G p q
  have hJ : Function.Injective J := fun u v h => L.symm.injective (Subtype.ext h)
  let B : HW21FixedSpace ψ G p.val →L[ℝ] HW21FixedSpace ψ G p.val :=
    mfderiv 𝓘(ℝ,HW21FixedSpace ψ G p.val) 𝓘(ℝ,HW21FixedSpace ψ G p.val) (hw21ComponentChart ψ G p q) q
  have hB : Function.Injective B :=
    (mdifferentiable_chart (I := 𝓘(ℝ,HW21FixedSpace ψ G p.val)) q).mfderiv_injective
      (hw21ComponentChart_mem ψ G p q)
  have he := hw21ComponentInclusion_differential ψ G p q
  intro u v huv
  apply hB
  apply hJ
  exact (congrArg (fun V : HW21FixedSpace ψ G p.val →L[ℝ] E => V u) he).symm.trans
    (huv.trans (congrArg (fun V : HW21FixedSpace ψ G p.val →L[ℝ] E => V v) he))

/-- Equality with the common fixed subspace for the literal original
group and original tangent derivatives, not just an inclusion. -/
theorem hw21ComponentInclusion_mfderiv_range (p : (HW21OriginalFix ψ G)) :
    letI := hw21ComponentChartedSpace ψ G p
    ∀ q : (HW21FixedComponent ψ G p),
      LinearMap.range (mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM (hw21ComponentInclusion ψ G p) q).toLinearMap =
        (HW21FixedSpace ψ G q.val.val) := by
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  intro q
  let J := hw21ComponentCoordinateInclusion ψ G p q
  let L := hw21ComponentModelEquiv ψ G p q
  let B : (HW21FixedSpace ψ G p.val) →L[ℝ] (HW21FixedSpace ψ G p.val) := mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (hw21ComponentChart ψ G p q) q
  let F : (HW21FixedSpace ψ G p.val) →L[ℝ] E := mfderiv (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM (hw21ComponentInclusion ψ G p) q
  have hF : F = J.comp B := hw21ComponentInclusion_differential ψ G p q
  have hB : Function.Surjective B := (mdifferentiable_chart (I := 𝓘(ℝ, HW21FixedSpace ψ G p.val)) q).mfderiv_surjective
    (hw21ComponentChart_mem ψ G p q)
  change LinearMap.range F.toLinearMap = (HW21FixedSpace ψ G q.val.val)
  ext v
  constructor
  · rintro ⟨u,hu⟩
    change F u = v at hu
    rw [hF] at hu
    exact hu ▸ (L.symm (B u)).property
  · intro hv
    obtain ⟨u,hu⟩ := hB (L ⟨v,hv⟩)
    refine ⟨u,?_⟩
    change F u = v
    rw [hF]
    change (L.symm (B u)).val = v
    rw [hu,L.symm_apply_apply]

/-- Native closed embedded submanifold on the actual component and
actual inclusion, with no supplied immersion or properness. -/
def hw21OriginalFixedClosedSubmanifold (p : (HW21OriginalFix ψ G)) :
    letI := hw21ComponentChartedSpace ψ G p
    letI := hw21Component_isManifold ψ G p
    ClosedSubmanifold ((HW21FixedSpace ψ G p.val)) ((HW21FixedComponent ψ G p)) E M := by
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  exact {
    inclusion := hw21ComponentInclusion ψ G p
    closedEmbedding := ⟨⟨hw21ComponentInclusion_contMDiff ψ G p,hw21ComponentInclusion_mfderiv_injective ψ G p⟩,
      (hw21ComponentInclusion_isClosedEmbedding ψ G p).injective,
      fun _ hK => (hw21ComponentInclusion_isClosedEmbedding ψ G p).isCompact_preimage hK⟩ }

#print axioms hw21ComponentInclusion_range
#print axioms hw21ComponentInclusion_isClosedEmbedding
#print axioms hw21ComponentInclusion_contMDiff
#print axioms hw21ComponentInclusion_differential
#print axioms hw21ComponentInclusion_mfderiv_injective
#print axioms hw21ComponentInclusion_mfderiv_range
#print axioms hw21OriginalFixedClosedSubmanifold
end CannasHarness.Smooth.Ch27HW21OriginalFixed
