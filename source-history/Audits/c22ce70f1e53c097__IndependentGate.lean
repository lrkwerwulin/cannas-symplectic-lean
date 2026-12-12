import CannasHarness.Chapter09GlobalTubularGerm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasGlobalTubularIndependentGate
open CannasHarness.Smooth
open Ch09ProperZeroGlobalInjectivity Ch09SmoothVaryingRadius Ch09GlobalTubularGerm

section General
variable {E F H H' X Y N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  [TopologicalSpace X] [ChartedSpace H X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y]
  [TopologicalSpace N]

theorem raw_native_whole_zero_germ (K : CompactExhaustion Y)
    (i₀ : N→X) (hi₀ : Continuous i₀) (f : X→Y)
    (O : Set X) (hO : IsOpen O) (hz : range i₀⊆O)
    (hproper : IsProperMap (f ∘ i₀)) (hzero : Function.Injective (f ∘ i₀))
    (hlocal : ∀ x∈O,IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ e : PartialDiffeomorph I J X Y ∞,
      range i₀⊆e.source ∧ e.source⊆O ∧
      (∀ x : X,e x=f x) ∧ range (f ∘ i₀)⊆e.target := by
  exact exists_global_partialDiffeomorph I J K i₀ hi₀ f O hO hz hproper hzero hlocal


theorem raw_both_native_inverse_maps (K : CompactExhaustion Y)
    (i₀ : N→X) (hi₀ : Continuous i₀) (f : X→Y)
    (O : Set X) (hO : IsOpen O) (hz : range i₀⊆O)
    (hproper : IsProperMap (f ∘ i₀)) (hzero : Function.Injective (f ∘ i₀))
    (hlocal : ∀ x∈O,IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ e : PartialDiffeomorph I J X Y ∞,
      range i₀⊆e.source ∧ e.source⊆O ∧ (∀ x : X,e x=f x) ∧
      ContMDiffOn I J ∞ e e.source ∧ ContMDiffOn J I ∞ e.symm e.target ∧
      (∀ x∈e.source,e.symm (e x)=x) ∧ (∀ y∈e.target,e (e.symm y)=y) := by
  obtain ⟨e,hzE,hs,heq,_⟩ := exists_global_partialDiffeomorph I J K i₀ hi₀ f O hO hz hproper hzero hlocal
  exact ⟨e,hzE,hs,heq,e.contMDiffOn_toFun,e.contMDiffOn_invFun,
    fun _ hx=>e.toOpenPartialHomeomorph.left_inv hx,fun _ hy=>e.toOpenPartialHomeomorph.right_inv hy⟩

omit [Nonempty X] in
theorem raw_global_injection_without_native_witness (K : CompactExhaustion Y)
    (i : N→X) (hi : Continuous i) (f : X→Y) (O : Set X) (hO : IsOpen O)
    (hz : range i⊆O) (hf : ContinuousOn f O)
    (hp : IsProperMap (f ∘ i)) (hi0 : Function.Injective (f ∘ i))
    (hl : ∀ p : N,∃ V∈𝓝 (i p),InjOn f V) :
    ∃ U : Set X,IsOpen U ∧ range i⊆U ∧ U⊆O ∧ InjOn f U :=
  exists_global_injective_open_germ K i hi f O hO hz hf hp hi0 hl
end General

section Radius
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

theorem raw_constructed_radius_and_inverse (K : CompactExhaustion M)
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
  exact exists_global_radius_partialDiffeomorph K f O hO hz hproper hzero hlocal


theorem raw_radius_genuine_global_injection (K : CompactExhaustion M)
    (f : N×V→M) (O : Set (N×V)) (hO : IsOpen O) (hz : ∀ p : N,(p,0)∈O)
    (hp : IsProperMap (fun p : N=>f (p,0)))
    (hi0 : Function.Injective (fun p : N=>f (p,0)))
    (hl : ∀ z∈O,IsLocalDiffeomorphAt ((IF).prod 𝓘(ℝ,V)) IE ∞ f z) :
    ∃ ρ : N→ℝ,ContMDiff IF IR ∞ ρ ∧ (∀ p : N,0<ρ p) ∧
      ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,V)) IE (N×V) M ∞,
        e.source=radiusTube ρ ∧
        ∀ x∈radiusTube ρ,∀ y∈radiusTube ρ,f x=f y → x=y := by
  obtain ⟨ρ,hρ,hpos,e,hs,_,heq,_,_,_⟩ :=
    exists_global_radius_partialDiffeomorph K f O hO hz hp hi0 hl
  refine ⟨ρ,hρ,hpos,e,hs,?_⟩
  intro x hx y hy hxy
  exact e.toOpenPartialHomeomorph.injOn (hs ▸ hx) (hs ▸ hy)
    ((heq x).trans (hxy.trans (heq y).symm))

theorem raw_convex_whole_base_fibers (K : CompactExhaustion M)
    (f : N×V→M) (O : Set (N×V)) (hO : IsOpen O) (hz : ∀ p : N,(p,0)∈O)
    (hp : IsProperMap (fun p : N=>f (p,0)))
    (hi0 : Function.Injective (fun p : N=>f (p,0)))
    (hl : ∀ z∈O,IsLocalDiffeomorphAt ((IF).prod 𝓘(ℝ,V)) IE ∞ f z) :
    ∃ ρ : N→ℝ,ContMDiff IF IR ∞ ρ ∧ (∀ p : N,0<ρ p) ∧
      ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,V)) IE (N×V) M ∞,
        e.source=radiusTube ρ ∧
        (∀ p : N,(p,0)∈e.source) ∧ (∀ p : N,Convex ℝ {v : V | (p,v)∈e.source}) := by
  obtain ⟨ρ,hρ,hpos,e,hs,_,_,hzero,hconv,_⟩ :=
    exists_global_radius_partialDiffeomorph K f O hO hz hp hi0 hl
  exact ⟨ρ,hρ,hpos,e,hs,fun p=>(hzero p).1,hconv⟩

omit [Nonempty N] in
theorem raw_native_source_contraction (O : Set (N×V)) (hO : IsOpen O)
    (hz : ∀ p : N,(p,0)∈O) :
    ∃ ρ : N→ℝ,ContMDiff IF IR ∞ ρ ∧ (∀ p : N,0<ρ p) ∧ radiusTube ρ⊆O ∧
      ContMDiff ((IR).prod ((IF).prod 𝓘(ℝ,V))) ((IF).prod 𝓘(ℝ,V)) ∞
        (Ch09GlobalVaryingRadiusRestriction.scale (N := N) (V := V)) ∧
      MapsTo (Ch09GlobalVaryingRadiusRestriction.scale (N := N) (V := V))
        (Icc (0:ℝ) 1×ˢradiusTube ρ) (radiusTube ρ) := by
  obtain ⟨ρ,hρ,hpos,hsub⟩ := exists_smooth_radius (F := F) O hO hz
  exact ⟨ρ,hρ,hpos,fun z hz=>hsub z.1 z.2 hz,
    Ch09GlobalVaryingRadiusRestriction.scale_smooth,
    Ch09GlobalVaryingRadiusRestriction.scale_mapsTo ρ hpos⟩

end Radius

theorem raw_nonuniform_original_open_domain :
    ∃ ρ : ℝ→ℝ,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ ρ ∧
      (∀ p : ℝ,0<ρ p) ∧
      ∀ (p v : ℝ),‖v‖<ρ p → ‖v‖<Real.exp (-p^2) := by
  let O : Set (ℝ×ℝ) := {z | ‖z.2‖<Real.exp (-z.1^2)}
  have hO : IsOpen O :=
    isOpen_lt (continuous_norm.comp continuous_snd)
      (Real.continuous_exp.comp ((continuous_fst.pow 2).neg))
  have hz (p : ℝ) : (p,(0:ℝ))∈O := by
    simpa only [O,mem_setOf_eq,norm_zero] using Real.exp_pos (-p^2)
  obtain ⟨ρ,hρ,hpos,hs⟩ := exists_smooth_radius (F := ℝ) O hO hz
  exact ⟨ρ,hρ,hpos,hs⟩

theorem raw_actual_identity_germ :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      (0:ℝ)∈e.source ∧ e.source⊆Ioo (-1:ℝ) 1 ∧ (∀ x : ℝ,e x=x) ∧
        (0:ℝ)∈e.target := by
  let K := CompactExhaustion.choice ℝ
  have hz : range (fun _ : Unit=>(0:ℝ))⊆Ioo (-1:ℝ) 1 := by
    rintro _ ⟨u,rfl⟩
    norm_num
  have hp : IsProperMap (id ∘ (fun _ : Unit=>(0:ℝ))) :=
    (continuous_const : Continuous (fun _ : Unit=>(0:ℝ))).isProperMap
  have hi0 : Function.Injective (id ∘ (fun _ : Unit=>(0:ℝ))) :=
    fun _ _ _=>Subsingleton.elim _ _
  have hl (x : ℝ) (_ : x∈Ioo (-1:ℝ) 1) :
      IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ id x :=
    (Diffeomorph.refl 𝓘(ℝ,ℝ) ℝ ∞).isLocalDiffeomorph x
  obtain ⟨e,hs,hO,heq,ht⟩ := exists_global_partialDiffeomorph
    𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) K (fun _ : Unit=>(0:ℝ)) continuous_const
    id (Ioo (-1:ℝ) 1) isOpen_Ioo hz hp hi0 hl
  exact ⟨e,hs ⟨(),rfl⟩,hO,heq,ht ⟨(),rfl⟩⟩

#print axioms raw_native_whole_zero_germ
#print axioms raw_both_native_inverse_maps
#print axioms raw_global_injection_without_native_witness
#print axioms raw_constructed_radius_and_inverse
#print axioms raw_radius_genuine_global_injection
#print axioms raw_convex_whole_base_fibers
#print axioms raw_native_source_contraction
#print axioms raw_nonuniform_original_open_domain
#print axioms raw_actual_identity_germ
end CannasGlobalTubularIndependentGate
