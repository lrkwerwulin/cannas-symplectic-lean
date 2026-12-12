import CannasHarness.Chapter09ProperZeroGlobalInjectivity
import CannasHarness.Chapter09SmoothVaryingRadius
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GlobalVaryingRadiusRestriction
open Ch09ProperZeroGlobalInjectivity Ch09SmoothVaryingRadius
variable {F N V Y : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y] [T2Space Y]
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual globally injective smooth varying-radius restriction of a
given whole-zero local germ. There is no compact-base hypothesis,
supplied radius function, or assumed global injection.
The existence of the original local-addition/germ is NOT proved here. -/
theorem exists_global_injective_radius (K : CompactExhaustion Y)
    (f : N×V→Y) (O : Set (N×V)) (hO : IsOpen O)
    (hz : ∀ p : N,(p,0)∈O) (hf : ContinuousOn f O)
    (hproper : IsProperMap (fun p : N=>f (p,0)))
    (hzero : Function.Injective (fun p : N=>f (p,0)))
    (hloc : ∀ p : N,∃ W∈𝓝 (p,(0:V)),InjOn f W) :
    ∃ ρ : N→ℝ, ContMDiff IF IR ∞ ρ ∧ (∀ p : N,0<ρ p) ∧
      IsOpen (radiusTube (V := V) ρ) ∧
      (∀ p : N,(p,(0:V))∈radiusTube ρ) ∧
      radiusTube ρ⊆O ∧ InjOn f (radiusTube ρ) ∧
      (∀ p : N,Convex ℝ {v : V | (p,v)∈radiusTube ρ}) := by
  let i : N→N×V := fun p=>(p,0)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  obtain ⟨U,hU,hiU,hUO,hUinj⟩ := exists_global_injective_open_germ
    K i hi f O hO (by rintro _ ⟨p,rfl⟩; exact hz p) hf hproper hzero hloc
  obtain ⟨ρ,hρ,hpos,hinside⟩ := exists_smooth_radius (F := F) U hU
    (fun p=>hiU ⟨p,rfl⟩)
  have hρU : radiusTube (V := V) ρ⊆U := fun z hz=>hinside z.1 z.2 hz
  refine ⟨ρ,hρ,hpos,radiusTube_open hρ.continuous,?_,hρU.trans hUO,
    hUinj.mono hρU,radiusTube_fiber_convex ρ⟩
  intro p
  simpa only [radiusTube,mem_setOf_eq,norm_zero] using hpos p

/-- Literal native radial contraction of the constructed source. -/
def scale (tm : ℝ×(N×V)) : N×V := (tm.2.1,tm.1 • tm.2.2)

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ N]
  [T2Space N] [SigmaCompactSpace N] in
theorem scale_smooth :
    ContMDiff ((IR).prod ((IF).prod 𝓘(ℝ,V))) ((IF).prod 𝓘(ℝ,V)) ∞
      (scale (N := N) (V := V)) :=
  contMDiff_snd.fst.prodMk (contMDiff_fst.smul contMDiff_snd.snd)

omit [FiniteDimensional ℝ F] [IsManifold IF ∞ N]
  [T2Space N] [SigmaCompactSpace N] in
omit [TopologicalSpace N] in
theorem scale_mapsTo (ρ : N→ℝ) (hpos : ∀ p : N,0<ρ p) :
    MapsTo (scale (N := N) (V := V)) (Icc (0:ℝ) 1×ˢradiusTube ρ) (radiusTube ρ) := by
  intro tm htm
  have hzero : (0:V)∈{v : V | (tm.2.1,v)∈radiusTube ρ} := by
    simpa only [radiusTube,mem_setOf_eq,norm_zero] using hpos tm.2.1
  exact (radiusTube_fiber_convex ρ tm.2.1).smul_mem_of_zero_mem hzero htm.2 htm.1

#print axioms exists_global_injective_radius
#print axioms scale_smooth
#print axioms scale_mapsTo
end CannasHarness.Smooth.Ch09GlobalVaryingRadiusRestriction
