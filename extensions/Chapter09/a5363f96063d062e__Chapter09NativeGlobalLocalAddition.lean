import CannasHarness.Chapter09LocallyFiniteChartComposition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch09NativeGlobalLocalAddition
open Ch09FiniteChartLocalAddition Ch09LocallyFiniteChartComposition
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent IE
section GivenPartition
variable [LinearOrder ι]

def chartData (ρ : SmoothPartitionOfUnity ι IE M univ) (center : ι→M)
    (hs : ∀ i,tsupport (ρ i)⊆(chartAt E (center i)).source) (i : ι) : Data (E := E) (M := M) :=
  ⟨center i,ρ i,(ρ i).contMDiff,hs i⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LinearOrder ι] in
theorem chartData_locallyFinite (ρ : SmoothPartitionOfUnity ι IE M univ) (center : ι→M)
    (hs : ∀ i,tsupport (ρ i)⊆(chartAt E (center i)).source) :
    LocallyFinite (fun i=>tsupport (chartData (E := E) ρ center hs i).weight) :=
  ρ.locallyFinite.closure

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual finite closed-support sum equals the ORIGINAL infinite
partition sum, not an assumed local normalization. -/
theorem active_weightSum (ρ : SmoothPartitionOfUnity ι IE M univ) (center : ι→M)
    (hs : ∀ i,tsupport (ρ i)⊆(chartAt E (center i)).source) (p : M) :
    weightSum (orderedData (chartData (E := E) ρ center hs)
      (active (chartData (E := E) ρ center hs) (chartData_locallyFinite ρ center hs) p)) p=1 := by
  let D := chartData (E := E) ρ center hs
  let s := active D (chartData_locallyFinite ρ center hs) p
  have hm : (((s.sort (·≤·)).map D).map (fun a=>a.weight p)).sum=∑ i∈s,ρ i p := by
    rw [List.map_map]
    exact (((s.sort_perm_toList (·≤·)).map (fun i=>ρ i p)).sum_eq).trans
      (Finset.sum_map_toList s (fun i=>ρ i p))
  change (((s.sort (·≤·)).map D).map (fun a=>a.weight p)).sum=1
  rw [hm]
  have hsupp : Function.support (fun i=>ρ i p)⊆s := by
    intro i hi
    apply (mem_active D (chartData_locallyFinite ρ center hs) p i).mpr
    exact subset_closure hi
  rw [← finsum_eq_sum_of_support_subset _ hsupp]
  exact ρ.sum_eq_one (mem_univ p)

/-- The truly locally finite chart construction has actual identity
vertical derivative at EVERY point of a noncompact manifold. -/
theorem addition_vertical_identity (ρ : SmoothPartitionOfUnity ι IE M univ) (center : ι→M)
    (hs : ∀ i,tsupport (ρ i)⊆(chartAt E (center i)).source) (p : M) :
    HasMFDerivAt IE IE
      (fun v : E=>addition (chartData (E := E) ρ center hs) (chartData_locallyFinite ρ center hs)
        (⟨p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E) :=
  compose_vertical_identity _ p (active_weightSum ρ center hs p)

end GivenPartition

section Constructed
variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- Native globally constructed local addition on an arbitrary original
finite-dimensional Hausdorff sigma-compact manifold. No partition,
finite cover, local smooth germ, derivative identity, flow, or chart
shift is supplied. Every real shift domain is enforced; C∞ and vertical
identity hold near/at the WHOLE zero section, not only a compact subset. -/
theorem exists_native_global_local_addition :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ (∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈O) ∧
      ContMDiffOn IT IE ∞ A O ∧
      (∀ p : M,A (⟨p,0⟩ : TangentBundle IE M)=p) ∧
      ∀ p : M,HasMFDerivAt IE IE
        (fun v : E=>A (⟨p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E) := by
  letI : LinearOrder M := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source IE M
  let D := chartData (E := E) ρ (fun p : M=>p) hρ
  let hD := chartData_locallyFinite ρ (fun p : M=>p) hρ
  exact ⟨addition D hD,validDomain D hD,validDomain_open D hD,
    zero_mem_validDomain D hD,addition_smoothOn D hD,addition_zero D hD,
    addition_vertical_identity ρ (fun p : M=>p) hρ⟩

end Constructed
#print axioms chartData_locallyFinite
#print axioms active_weightSum
#print axioms addition_vertical_identity
#print axioms exists_native_global_local_addition
end CannasHarness.Smooth.Ch09NativeGlobalLocalAddition
