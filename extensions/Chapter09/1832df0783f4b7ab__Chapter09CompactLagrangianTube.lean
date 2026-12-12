import CannasHarness.Chapter09NormalAdditionGerm
import CannasHarness.Chapter09GlobalTubularGerm
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09CompactLagrangianTube
open Ch09NativeNormalFiber Ch09NormalBundleMaps Ch09NormalLiftCharts Ch09NormalCotangentComplete
open Ch09NormalAdditionDerivative Ch09NormalAdditionGerm

section GermNeighborhood
variable {E F X Y N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- An actual open whole-zero local-diffeomorphism domain from proved
point germs. No common inverse or neighborhood is assumed. -/
theorem exists_open_local_domain (i : N→X) (f : X→Y)
    (h : ∀ p : N,IsLocalDiffeomorphAt IE IF ∞ f (i p)) :
    ∃ O : Set X,IsOpen O ∧ range i⊆O ∧ ∀ x∈O,IsLocalDiffeomorphAt IE IF ∞ f x := by
  classical
  choose d hd heq using h
  refine ⟨⋃ p : N,(d p).source,isOpen_iUnion (fun p=>(d p).open_source),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact mem_iUnion.mpr ⟨p,hd p⟩
  · intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact ⟨d p,hp,heq p⟩
end GermNeighborhood

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [CompactSpace N] [Nonempty N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)

/-- A genuine whole-zero tube in the actual cotangent model of a
compact Lagrangian normal bundle. All local additions, derivatives,
local inverses and global inverse are constructed from the original
compact manifold, embedding, form and auxiliary metric data. -/
theorem exists_cotangent_tube (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ∃ e : PartialDiffeomorph IC IE (CotangentBundle F N) M ∞,
      ∀ p : N,(⟨p,0⟩ : CotangentBundle F N)∈e.source ∧ e ⟨p,0⟩=S.inclusion p := by
  letI := cotangent_manifold (F := F) (N := N)
  letI : Nonempty (CotangentBundle F N) := ⟨⟨Classical.arbitrary N,0⟩⟩
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let K : Set M := range S.inclusion
  have hK : IsCompact K := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) K hK
  let f := addition S g w hLag A
  let i₀ : N→CotangentBundle F N := fun p=>⟨p,0⟩
  have hi₀ : Continuous i₀ := Bundle.Trivialization.continuous_zeroSection ℝ
  have hzero (p : N) : f (i₀ p)=S.inclusion p := addition_zero S g w hLag A hA0 p
  have hlocal (p : N) : IsLocalDiffeomorphAt IC IE ∞ f (i₀ p) :=
    isLocalDiffeomorphAt_zero S g w hLag A O hO hA hz hA0 p (hvert _ ⟨p,rfl⟩)
  obtain ⟨U,hU,hzU,hUlocal⟩ := exists_open_local_domain i₀ f hlocal
  have hfunc : f ∘ i₀=S.inclusion := funext hzero
  have hproper : IsProperMap (f ∘ i₀) := by
    rw [hfunc]
    exact isProperMap_iff_isCompact_preimage.mpr
      ⟨S.closedEmbedding.1.1.continuous,fun C hC=>S.closedEmbedding.2.2 C hC⟩
  have hinj : Function.Injective (f ∘ i₀) := hfunc ▸ S.closedEmbedding.2.1
  obtain ⟨e,hez,_,heq,_⟩ :=
    Ch09GlobalTubularGerm.exists_global_partialDiffeomorph IC IE
      (CompactExhaustion.choice M) i₀ hi₀ f U hU hzU hproper hinj hUlocal
  exact ⟨e,fun p=>⟨hez ⟨p,rfl⟩,(heq (i₀ p)).trans (hzero p)⟩⟩

/-- The compact Lagrangian subcase of the ORIGINAL standard normal
tubular conclusion, in the actual metric-normal subspace topology
and its proved native normal atlas. This is not full arbitrary-
submanifold or noncompact Theorem9.2. -/
theorem compact_lagrangian_standard_normal_tubular (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) : standardNormalTubularStatement S g := by
  obtain ⟨e,he⟩ := exists_cotangent_tube S g w hLag
  refine ⟨nativeAtlas S g w hLag,?_⟩
  letI := nativeAtlas S g w hLag
  letI := native_manifold S g w hLag
  have hnormal : IsOrthogonalNormalAtlas S g :=
    ⟨native_inclusion_smooth S g w hLag,native_inclusion_injective_mfderiv S g w hLag⟩
  refine ⟨inferInstance,hnormal,?_⟩
  intro _
  let d := nativeDiffeomorph S g w hLag
  let r := d.toPartialDiffeomorph.trans e
  have hd0 (p : N) : d (orthogonalNormalPoint (S := S) (g := g) p 0)=
      (⟨p,0⟩ : CotangentBundle F N) := by
    change toCotangent S g w hLag (orthogonalNormalPoint p 0)=_
    rw [toCotangent_point,map_zero]
  refine ⟨r.toOpenPartialHomeomorph,?_,r.contMDiffOn_toFun,r.contMDiffOn_invFun,?_⟩
  · intro p
    have hz : orthogonalNormalPoint (S := S) (g := g) p 0∈r.source := by
      change orthogonalNormalPoint p 0∈d.toPartialDiffeomorph.source ∧
        d (orthogonalNormalPoint p 0)∈e.source
      exact ⟨mem_univ _,hd0 p ▸ (he p).1⟩
    refine ⟨hz,?_⟩
    change e (d (orthogonalNormalPoint p 0))=S.inclusion p
    rw [hd0]
    exact (he p).2
  · intro hfalse
    cases hfalse

#print axioms exists_open_local_domain
#print axioms exists_cotangent_tube
#print axioms compact_lagrangian_standard_normal_tubular
end CannasHarness.Smooth.Ch09CompactLagrangianTube
