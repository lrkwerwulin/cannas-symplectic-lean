import CannasHarness.Chapter09NativeGlobalLocalAddition
import CannasHarness.Chapter09IntrinsicCompactTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NoncompactNormalTube
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

section Nonempty
variable [Nonempty N]

/-- Genuine whole-zero native tubular diffeomorphism for an arbitrary
NONCOMPACT properly embedded submanifold. The original proper embedding
is explicit; no compactness, symplectic structure, normal chart, local
addition, differential, flow, tube, or inverse is supplied. -/
theorem exists_noncompact_normal_tube (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S g) M ∞,
      ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈e.source ∧
        e (orthogonalNormalPoint p 0)=S.inclusion p := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  letI : Nonempty (OrthogonalNormalBundle S g) := ⟨orthogonalNormalPoint (Classical.arbitrary N) 0⟩
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09NativeGlobalLocalAddition.exists_native_global_local_addition (E := E) (M := M)
  let f := Ch09GeneralNormalAdditionGerm.addition S g A
  let i₀ : N→OrthogonalNormalBundle S g := fun p=>orthogonalNormalPoint p 0
  have hi₀ : Continuous i₀ := by
    have h : Continuous (fun q : N=>(q,(⟨S.inclusion q,0⟩ : TangentBundle IE M))) :=
      continuous_id.prodMk ((Bundle.Trivialization.continuous_zeroSection ℝ).comp
        S.closedEmbedding.1.1.continuous)
    exact h.subtype_mk (fun q=>(i₀ q).2)
  have hzero (p : N) : f (i₀ p)=S.inclusion p := hA0 _
  have hlocal (p : N) : IsLocalDiffeomorphAt IE IE ∞ f (i₀ p) :=
    Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S g A O hO hA hz hA0 p (hvert _)
  obtain ⟨U,hU,hzU,hUlocal⟩ := Ch09CompactLagrangianTube.exists_open_local_domain i₀ f hlocal
  have hfunc : f ∘ i₀=S.inclusion := funext hzero
  have hproper : IsProperMap (f ∘ i₀) := by
    rw [hfunc]
    exact isProperMap_iff_isCompact_preimage.mpr
      ⟨S.closedEmbedding.1.1.continuous,fun C hC=>S.closedEmbedding.2.2 C hC⟩
  have hinj : Function.Injective (f ∘ i₀) := hfunc ▸ S.closedEmbedding.2.1
  obtain ⟨e,hez,_,heq,_⟩ := Ch09GlobalTubularGerm.exists_global_partialDiffeomorph IE IE
    (CompactExhaustion.choice M) i₀ hi₀ f U hU hzU hproper hinj hUlocal
  exact ⟨e,fun p=>⟨hez ⟨p,rfl⟩,(heq (i₀ p)).trans (hzero p)⟩⟩

/-- The precise historical normal-harness statement, now without any
compact-source or Lagrangian restriction. Nonempty is required ONLY
by its old total ambient inverse representation. -/
theorem noncompact_standard_normal_tubular (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) : standardNormalTubularStatement S g := by
  obtain ⟨e,he⟩ := exists_noncompact_normal_tube S g
  refine ⟨nativeAtlas S g,?_⟩
  letI := nativeAtlas S g
  letI := native_manifold S g
  have hnormal : IsOrthogonalNormalAtlas S g :=
    ⟨native_inclusion_smooth S g,native_inclusion_injective_mfderiv S g⟩
  refine ⟨inferInstance,hnormal,?_⟩
  intro _
  refine ⟨e.toOpenPartialHomeomorph,he,e.contMDiffOn_toFun,e.contMDiffOn_invFun,?_⟩
  intro hfalse
  cases hfalse
end Nonempty

/-- Intrinsic, EMPTY-INCLUSIVE whole-zero tubular theorem for every
actual properly embedded submanifold in arbitrary codimension.
No compactness or nonempty premise remains. This makes no assertion
about nonproper embeddings and no fiberwise-convex neighborhood claim. -/
theorem intrinsic_noncompact_normal_tubular (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
      (_ : ∀ p : N,S.inclusion p∈V)
      (ψ : U≃ₘ⟮IE,IE⟯V),
      ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=S.inclusion p := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    refine ⟨⊥,⊥,(fun p=>isEmptyElim p),(fun p=>isEmptyElim p),?_,(fun p=>isEmptyElim p)⟩
    exact Ch09EmptyTubeRepresentation.empty_open_diffeomorph (F := E)
      (N := OrthogonalNormalBundle S g) (M := M)
  · letI := hN
    obtain ⟨e,he⟩ := exists_noncompact_normal_tube S g
    let U : TopologicalSpace.Opens (OrthogonalNormalBundle S g) := ⟨e.source,e.open_source⟩
    let V : TopologicalSpace.Opens M := ⟨e.target,e.open_target⟩
    have hz (p : N) : orthogonalNormalPoint (S := S) (g := g) p 0∈U := (he p).1
    have hi (p : N) : S.inclusion p∈V := by
      have h := e.toOpenPartialHomeomorph.map_source (hz p)
      change e (orthogonalNormalPoint p 0)∈V at h
      rwa [(he p).2] at h
    exact ⟨U,V,hz,hi,Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE e,fun p=>(he p).2⟩

#print axioms exists_noncompact_normal_tube
#print axioms noncompact_standard_normal_tubular
#print axioms intrinsic_noncompact_normal_tubular
end CannasHarness.Smooth.Ch09NoncompactNormalTube
