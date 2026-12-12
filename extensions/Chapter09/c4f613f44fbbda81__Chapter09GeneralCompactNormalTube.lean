import CannasHarness.Chapter09GeneralNormalAdditionGerm
import CannasHarness.Chapter09CompactLagrangianTube
import CannasHarness.Chapter09EmptyTubeRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralCompactNormalTube
open Ch09GeneralNormalFrames Ch09GeneralNormalAtlas Ch09GeneralNormalNative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nonempty N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Genuine general compact normal tube. No symplectic form,
Lagrangian dimension, cotangent equivalence, normal atlas, local
addition, invertible derivative, tube, or inverse is supplied. -/
theorem exists_compact_normal_tube (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S g) M ∞,
      ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈e.source ∧
        e (orthogonalNormalPoint p 0)=S.inclusion p := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  letI : Nonempty (OrthogonalNormalBundle S g) := ⟨orthogonalNormalPoint (Classical.arbitrary N) 0⟩
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  have hK : IsCompact (range S.inclusion) := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) _ hK
  let f := Ch09GeneralNormalAdditionGerm.addition S g A
  let i₀ : N→OrthogonalNormalBundle S g := fun p=>orthogonalNormalPoint p 0
  have hi₀ : Continuous i₀ := by
    have h : Continuous (fun q : N=>(q,(⟨S.inclusion q,0⟩ : TangentBundle IE M))) :=
      continuous_id.prodMk ((Bundle.Trivialization.continuous_zeroSection ℝ).comp
        S.closedEmbedding.1.1.continuous)
    exact h.subtype_mk (fun q=>(i₀ q).2)
  have hzero (p : N) : f (i₀ p)=S.inclusion p := hA0 _
  have hlocal (p : N) : IsLocalDiffeomorphAt IE IE ∞ f (i₀ p) :=
    Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S g A O hO hA hz hA0 p
      (hvert _ ⟨p,rfl⟩)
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

/-- The actual ORIGINAL standard normal tubular conclusion for every
compact nonempty embedded submanifold, in arbitrary codimension.
This removes the former Lagrangian restriction, not the genuine
remaining noncompact-addition prerequisite of the full theorem. -/
theorem compact_standard_normal_tubular (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) : standardNormalTubularStatement S g := by
  obtain ⟨e,he⟩ := exists_compact_normal_tube S g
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

#print axioms exists_compact_normal_tube
#print axioms compact_standard_normal_tubular
end CannasHarness.Smooth.Ch09GeneralCompactNormalTube
