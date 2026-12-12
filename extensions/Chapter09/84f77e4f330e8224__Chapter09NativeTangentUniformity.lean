import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UniformSpace.OfCompactT2
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeTangentUniformity
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [T2Space N]
local notation "IF" => 𝓘(ℝ,F)
local notation "TN" => TangentBundle IF N

omit [FiniteDimensional ℝ F] in
/-- The TRUE tangent-bundle topology is Hausdorff, proved by original
base-point separation or the actual local linear trivialization. -/
theorem native_tangent_t2 : T2Space TN := by
  constructor
  intro u v huv
  by_cases hp : u.proj = v.proj
  · let e := trivializationAt F (TangentSpace IF) u.proj
    have hu : u ∈ e.source := e.mem_source.mpr (mem_chart_source F u.proj)
    have hv : v ∈ e.source := e.mem_source.mpr (by
      change v.proj ∈ (chartAt F u.proj).source
      rw [← hp]
      exact mem_chart_source F u.proj)
    have hne : e u ≠ e v := fun h => huv (e.toPartialEquiv.injOn hu hv h)
    obtain ⟨U,V,hU,hV,huU,hvV,hUV⟩ := t2_separation hne
    refine ⟨e.source ∩ e ⁻¹' U,e.source ∩ e ⁻¹' V,
      e.continuousOn.isOpen_inter_preimage e.open_source hU,
      e.continuousOn.isOpen_inter_preimage e.open_source hV,
      ⟨hu,huU⟩,⟨hv,hvV⟩,?_⟩
    exact (hUV.preimage e).mono inter_subset_right inter_subset_right
  · exact separated_by_continuous (FiberBundle.continuous_proj F (TangentSpace IF)) hp

/-- Construct a uniform structure compatible with the ORIGINAL native
tangent-bundle topology via its genuine one-point compactification.
No tangent uniformization is assumed as additional geometry. -/
theorem exists_native_tangent_uniformity :
    ∃ ut : UniformSpace TN, ut.toTopologicalSpace = (inferInstance : TopologicalSpace TN) := by
  letI : T2Space TN := native_tangent_t2 (F := F) (N := N)
  letI : LocallyCompactSpace TN := Manifold.locallyCompact_of_finiteDimensional (ModelWithCorners.tangent IF)
  letI : UniformSpace (OnePoint TN) := uniformSpaceOfCompactR1
  refine ⟨UniformSpace.comap ((↑) : TN → OnePoint TN) inferInstance,?_⟩
  exact OnePoint.isOpenEmbedding_coe.isInducing.eq_induced.symm

#print axioms native_tangent_t2
#print axioms exists_native_tangent_uniformity
end CannasHarness.Smooth.Ch09NativeTangentUniformity
