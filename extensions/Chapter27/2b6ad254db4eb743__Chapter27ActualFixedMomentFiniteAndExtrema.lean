import CannasHarness.Chapter27ActualRealMomentFiniteCriticalValues
import CannasHarness.Chapter27ActualRegularLocalLevelTopology
import CannasHarness.Chapter27ActualIntegerPivotNativeCalibration

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualRegularChart Ch27ActualRealClosureCritical
open Ch27MorseFixed Ch27NativeMomentRegularity Ch27GeneralConvexity Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold

section Maximum
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuine global maximum of an original smooth scalar has zero
native differential; the actual regular chart would give an actual
strictly higher point. -/
theorem actual_native_global_maximum_critical (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (p : M) (hMax : ∀ q : M, f q≤f p) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p=0 := by
  by_contra hn
  obtain ⟨U,_hU,hp,_hUun,hAbove,_e,_he,_hS⟩ :=
    exists_actual_regular_local_level_topology f hf p hn univ isOpen_univ (mem_univ p)
  have hD := (hAbove p hp).2
  obtain ⟨q,_hq,hq'⟩ := mem_closure_iff_nhds.mp hD univ univ_mem
  exact (not_lt.mpr (hMax q)) hq'

end Maximum

section Native
variable {I M : Type*} [Fintype I] [DecidableEq I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The ACTUAL set of whole-original-torus fixed moment covectors is
finite. Each literal coordinate lies in the already proved finite
critical-value set of that exact original moment component. The
actual native dual coordinate map is injective. -/
theorem actual_original_full_fixed_moment_image_finite :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → (μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p}).Finite := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  let L := nativeCircleDualCoordinates (I := I)
  let X (i : I) : CircleProductModel I := Pi.single i circleCoordinateOne
  let f (i : I) : M → ℝ := fun q => μ q (X i)
  let V (i : I) := f i '' originalScalarCriticalLocus (E := E) (f i)
  have hV (i : I) : (V i).Finite :=
    actual_original_real_moment_critical_values_finite ψ w μ hμ (X i)
  have hC (i : I) (p : M) (hp : p∈{p : M | ∀ g : I → Circle, ψ.action g p=p}) :
      p∈originalScalarCriticalLocus (E := E) (f i) := by
    obtain ⟨x,hx⟩ := (actual_native_periodization_jet_bijective (I := I)).2 (X i)
    have hX : ψ.fundamental (X i) p=0 := hx ▸
      (actual_native_infinitesimal_zero_iff_real_closure_fixes ψ p x).mpr (fun g _ => hp g)
    exact (moment_component_critical_iff ψ w μ hμ (X i) p).mpr hX
  have hLF : (L '' (μ '' {p : M | ∀ g : I → Circle, ψ.action g p=p})).Finite := (Set.Finite.pi' hV).subset (by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    intro i
    exact ⟨p,hC i p hp,rfl⟩)
  exact hLF.of_finite_image L.injective.injOn
end Native

#print axioms actual_native_global_maximum_critical
#print axioms actual_original_full_fixed_moment_image_finite
end CannasHarness.Smooth.Ch27HigherRank
