import CannasHarness.Chapter06ConvexNormalRefinement
import CannasHarness.Chapter09NoncompactNormalTube
import CannasHarness.Chapter13SmoothMetricExhaustion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ConvexTubularComplete
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative Ch06ConvexNormalRefinement
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE"=>𝓘(ℝ,E)

omit [FiniteDimensional ℝ F] in
/-- The original proper smooth closed inclusion derives sigma-compact
base topology; no countability or compactness of N is supplied. -/
theorem original_base_sigmaCompact (S:ClosedSubmanifold F N E M):SigmaCompactSpace N:=by
  letI:LocallyCompactSpace M:=Manifold.locallyCompact_of_finiteDimensional IE
  have hProper:IsProperMap S.inclusion:=isProperMap_iff_isCompact_preimage.mpr
    ⟨S.closedEmbedding.1.1.continuous,fun K hK=>S.closedEmbedding.2.2 K hK⟩
  have hClosed:Topology.IsClosedEmbedding S.inclusion:=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      S.closedEmbedding.1.1.continuous S.closedEmbedding.2.1 hProper.isClosedMap
  exact hClosed.sigmaCompactSpace

section Nonempty
variable [Nonempty N]

/-- Constructed actual native partial tube with a true fiberwise
convex source; the existing tube is SHRUNK, not postulated convex. -/
theorem exists_actual_convex_normal_tube (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    letI:=nativeAtlas S g
    ∃e:PartialDiffeomorph IE IE (OrthogonalNormalBundle S g) M ∞,
      (∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈e.source ∧
        e (orthogonalNormalPoint p 0)=S.inclusion p) ∧
      ∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈e.source}:=by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  letI:T2Space N:=T2Space.of_injective_continuous S.closedEmbedding.2.1 S.closedEmbedding.1.1.continuous
  letI:SigmaCompactSpace N:=original_base_sigmaCompact S
  obtain ⟨e,he⟩:=Ch09NoncompactNormalTube.exists_noncompact_normal_tube S g
  obtain ⟨_,_,_,V,hVo,hVz,hVe,hVc⟩:=exists_convex_normal_refinement S g e.source e.open_source
    (fun p=>(he p).1)
  let r:=e.toOpenPartialHomeomorph.restrOpen V hVo
  have hs:r.source=V:=Set.inter_eq_right.mpr hVe
  let φ:PartialDiffeomorph IE IE (OrthogonalNormalBundle S g) M ∞:={
    toPartialEquiv:=r.toPartialEquiv
    open_source:=r.open_source
    open_target:=r.open_target
    contMDiffOn_toFun:=e.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun:=e.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨φ,?_,?_⟩
  · intro p
    exact ⟨hs.symm ▸ hVz p,(he p).2⟩
  · intro p
    change Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈r.source}
    rw [hs]
    exact hVc p

/-- Faithful bridge to the UNCHANGED historical total-partial-inverse
API when N is nonempty. This premise belongs ONLY to that old
representation, not to the intrinsic original theorem below. -/
theorem convex_normal_tubular_historical_api (S:ClosedSubmanifold F N E M)
    (g:SmoothRiemannianMetric E M):convexNormalTubularStatement S g:=by
  obtain ⟨e,he,hconv⟩:=exists_actual_convex_normal_tube S g
  refine ⟨nativeAtlas S g,?_⟩
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  have hnormal:IsOrthogonalNormalAtlas S g:=
    ⟨native_inclusion_smooth S g,native_inclusion_injective_mfderiv S g⟩
  refine ⟨inferInstance,hnormal,?_⟩
  intro _
  exact ⟨e.toOpenPartialHomeomorph,he,e.contMDiffOn_toFun,e.contMDiffOn_invFun,fun _=>hconv⟩
end Nonempty

/-- Cannas ORIGINAL Theorem6.5: TRUE fiberwise-CONVEX open neighborhood
of the entire zero section, true native diffeomorphism onto a true
ambient open neighborhood, fixing original inclusion. NONCOMPACT and
EMPTY submanifolds included. Actual normal atlas, metric balls, smooth
positive-radius selection, tube, inverse and convexity are all built;
no one of those conclusions is left as a premise. The old total inverse
API is NOT imposed in the empty case. -/
theorem original_convex_tubular_theorem_6_5 (S:ClosedSubmanifold F N E M)
    (g:SmoothRiemannianMetric E M):
    letI:=nativeAtlas S g
    ∃(U₀:TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (U:TopologicalSpace.Opens M)
      (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈U₀)
      (_:∀p:N,S.inclusion p∈U) (ψ:U₀≃ₘ⟮IE,IE⟯U),
      (∀p:N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩:M)=S.inclusion p) ∧
      ∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈U₀}:=by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  rcases isEmpty_or_nonempty N with hN|hN
  · letI:=hN
    refine ⟨⊥,⊥,(fun p=>isEmptyElim p),(fun p=>isEmptyElim p),?_,(fun p=>isEmptyElim p),fun p=>isEmptyElim p⟩
    exact Ch09EmptyTubeRepresentation.empty_open_diffeomorph (F := E)
      (N := OrthogonalNormalBundle S g) (M := M)
  · letI:=hN
    obtain ⟨e,he,hconv⟩:=exists_actual_convex_normal_tube S g
    let U₀:TopologicalSpace.Opens (OrthogonalNormalBundle S g):=⟨e.source,e.open_source⟩
    let U:TopologicalSpace.Opens M:=⟨e.target,e.open_target⟩
    have hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈U₀:=fun p=>(he p).1
    have hi:∀p:N,S.inclusion p∈U:=by
      intro p
      have h:=e.toOpenPartialHomeomorph.map_source (hz p)
      change e (orthogonalNormalPoint p 0)∈U at h
      rwa [(he p).2] at h
    exact ⟨U₀,U,hz,hi,Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE e,
      (fun p=>(he p).2),hconv⟩

/-- The book does not supply a metric. This final entry constructs
an actual global smooth positive metric and then the actual convex
tube, without adding any metric, radius, or tube assumption. -/
theorem original_convex_tubular_metric_constructed (S:ClosedSubmanifold F N E M):
    ∃g:SmoothRiemannianMetric E M,
    letI:=nativeAtlas S g
    ∃(U₀:TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (U:TopologicalSpace.Opens M)
      (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈U₀)
      (_:∀p:N,S.inclusion p∈U) (ψ:U₀≃ₘ⟮IE,IE⟯U),
      (∀p:N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩:M)=S.inclusion p) ∧
      ∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈U₀}:=by
  letI:LocallyCompactSpace M:=Manifold.locallyCompact_of_finiteDimensional IE
  let g:=Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  exact ⟨g,original_convex_tubular_theorem_6_5 S g⟩

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Formal representation audit, NOT a mathematical counterexample to
6.5: an empty original normal bundle cannot have the historical total
ambient inverse from a nonempty manifold. -/
theorem historical_convex_api_empty_obstruction [IsEmpty N] [Nonempty M]
    (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    ¬convexNormalTubularStatement S g:=by
  rintro ⟨a,i,hna,ht⟩
  letI:=a
  letI:=i
  obtain ⟨e,_,_,_,_⟩:=ht hna
  exact IsEmpty.false (e.symm (Classical.arbitrary M)).1.1

#print axioms original_base_sigmaCompact
#print axioms exists_actual_convex_normal_tube
#print axioms convex_normal_tubular_historical_api
#print axioms original_convex_tubular_theorem_6_5
#print axioms original_convex_tubular_metric_constructed
#print axioms historical_convex_api_empty_obstruction
end CannasHarness.Smooth.Ch06ConvexTubularComplete
