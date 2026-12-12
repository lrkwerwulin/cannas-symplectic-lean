import CannasHarness.Chapter09GlobalVaryingRadiusRestriction
import CannasHarness.Chapter09InjectiveLocalDiffeomorph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GlobalTubularGerm
open Ch09ProperZeroGlobalInjectivity Ch09SmoothVaryingRadius
open Ch09GlobalVaryingRadiusRestriction

section GeneralNative
variable {E F H H' X Y N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  [TopologicalSpace X] [ChartedSpace H X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y]
  [TopologicalSpace N]

/-- A single actual native whole-zero partial diffeomorphism from an
actual local-diffeomorphism germ with proper injective zero restriction.
This works for arbitrary normal-bundle total-space models, not only
products. The germ itself is retained as an explicit prerequisite. -/
theorem exists_global_partialDiffeomorph (K : CompactExhaustion Y)
    (i₀ : N→X) (hi₀ : Continuous i₀) (f : X→Y)
    (O : Set X) (hO : IsOpen O) (hz : range i₀⊆O)
    (hproper : IsProperMap (f ∘ i₀)) (hzero : Function.Injective (f ∘ i₀))
    (hlocal : ∀ x∈O,IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ e : PartialDiffeomorph I J X Y ∞,
      range i₀⊆e.source ∧ e.source⊆O ∧
      (∀ x : X,e x=f x) ∧ range (f ∘ i₀)⊆e.target := by
  have hOn : IsLocalDiffeomorphOn I J ∞ f O := fun x=>hlocal x x.property
  have hloc (p : N) : ∃ V∈𝓝 (i₀ p),InjOn f V := by
    obtain ⟨d,hd,heq⟩ := hlocal (i₀ p) (hz ⟨p,rfl⟩)
    refine ⟨d.source,d.open_source.mem_nhds hd,?_⟩
    intro x hx y hy hxy
    exact d.toOpenPartialHomeomorph.injOn hx hy
      ((heq hx).symm.trans (hxy.trans (heq hy)))
  obtain ⟨U,hU,hzU,hUO,hUinj⟩ := exists_global_injective_open_germ
    K i₀ hi₀ f O hO hz hOn.contMDiffOn.continuousOn hproper hzero hloc
  have hUlocal : IsLocalDiffeomorphOn I J ∞ f U := fun x=>hlocal x (hUO x.property)
  obtain ⟨e,hs,heq⟩ := Ch09InjectiveLocalDiffeomorph.exists_partialDiffeomorph I J f U hU hUinj hUlocal
  refine ⟨e,hs ▸ hzU,hs ▸ hUO,heq,?_⟩
  rintro _ ⟨p,rfl⟩
  have h : e (i₀ p)∈e.target := e.toOpenPartialHomeomorph.map_source (hs ▸ hzU ⟨p,rfl⟩)
  rwa [heq] at h
end GeneralNative

section VaryingRadius
variable {F N V E M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [Nonempty N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual full-zero smooth varying-radius partial diffeomorphism.
All radius, global injection and global inverse-smoothness conclusions
are proved. The actual original local-diffeomorphism germ remains an
explicit input, so this is not asserted to prove Theorem9.2 by itself. -/
theorem exists_global_radius_partialDiffeomorph (K : CompactExhaustion M)
    (f : N×V→M) (O : Set (N×V)) (hO : IsOpen O) (hz : ∀ p : N,(p,0)∈O)
    (hproper : IsProperMap (fun p : N=>f (p,0)))
    (hzero : Function.Injective (fun p : N=>f (p,0)))
    (hlocal : ∀ z∈O,IsLocalDiffeomorphAt ((IF).prod 𝓘(ℝ,V)) IE ∞ f z) :
    ∃ ρ : N→ℝ, ContMDiff IF IR ∞ ρ ∧ (∀ p : N,0<ρ p) ∧
      ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,V)) IE (N×V) M ∞,
        e.source=radiusTube ρ ∧ e.source⊆O ∧
        (∀ z : N×V,e z=f z) ∧
        (∀ p : N,(p,0)∈e.source ∧ e (p,0)=f (p,0)) ∧
        (∀ p : N,Convex ℝ {v : V | (p,v)∈e.source}) ∧
        (∀ p : N,f (p,0)∈e.target) := by
  have hOn : IsLocalDiffeomorphOn ((IF).prod 𝓘(ℝ,V)) IE ∞ f O :=
    fun z=>hlocal z z.property
  have hloc (p : N) : ∃ W∈𝓝 (p,(0:V)),InjOn f W := by
    obtain ⟨d,hd,heq⟩ := hlocal (p,0) (hz p)
    refine ⟨d.source,d.open_source.mem_nhds hd,?_⟩
    intro x hx y hy hxy
    exact d.toOpenPartialHomeomorph.injOn hx hy
      ((heq hx).symm.trans (hxy.trans (heq hy)))
  obtain ⟨ρ,hρ,hpos,hopen,hzeros,hsub,hinj,hconv⟩ := exists_global_injective_radius (F := F)
    K f O hO hz hOn.contMDiffOn.continuousOn hproper hzero hloc
  have hTlocal : IsLocalDiffeomorphOn ((IF).prod 𝓘(ℝ,V)) IE ∞ f (radiusTube ρ) :=
    fun z=>hlocal z (hsub z.property)
  obtain ⟨e,hs,heq⟩ := Ch09InjectiveLocalDiffeomorph.exists_partialDiffeomorph
    ((IF).prod 𝓘(ℝ,V)) IE f (radiusTube ρ) hopen hinj hTlocal
  refine ⟨ρ,hρ,hpos,e,hs,hs ▸ hsub,heq,?_,?_,?_⟩
  · intro p
    exact ⟨hs ▸ hzeros p,heq _⟩
  · intro p
    simpa only [hs] using hconv p
  · intro p
    have h : e (p,0)∈e.target := e.toOpenPartialHomeomorph.map_source (hs ▸ hzeros p)
    rwa [heq] at h
end VaryingRadius

#print axioms exists_global_partialDiffeomorph
#print axioms exists_global_radius_partialDiffeomorph
end CannasHarness.Smooth.Ch09GlobalTubularGerm
