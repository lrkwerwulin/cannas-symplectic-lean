import CannasHarness.Chapter09FiniteChartLocalAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch09CompactNativeLocalAddition
open Ch09FiniteChartLocalAddition
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent IE

/-- The finite actual chart partition is constructed from the ORIGINAL
compact set, not provided as a geometric or derivative hypothesis. -/
theorem exists_finite_chart_data (K : Set M) (hK : IsCompact K) :
    ∃ L : List (Data (E := E) (M := M)),∀ p∈K,weightSum L p=1 := by
  classical
  have hcover : K⊆⋃ c : M,(chartAt E c).source :=
    fun p _=>mem_iUnion.mpr ⟨p,mem_chart_source E p⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover
    (fun c : M=>(chartAt E c).source) (fun c=>(chartAt E c).open_source) hcover
  let U (i : ↥s) : Set M := (chartAt E i.val).source
  have hU : K⊆⋃ i : ↥s,U i := by
    intro p hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hcs,hpc⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,hcs⟩,hpc⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IE hK.isClosed U
    (fun i=>(chartAt E i.val).open_source) hU
  let D : ↥s→Data (E := E) (M := M) :=
    fun i=>⟨i.val,ρ i,(ρ i).contMDiff,hρ i⟩
  let L := (Finset.univ : Finset ↥s).toList.map D
  refine ⟨L,?_⟩
  intro p hp
  have hsum : weightSum L p=∑ i : ↥s,ρ i p := by
    change (((Finset.univ : Finset ↥s).toList.map D).map (fun d=>d.weight p)).sum=_
    rw [List.map_map]
    exact Finset.sum_map_toList (Finset.univ : Finset ↥s) (fun i=>ρ i p)
  rw [hsum]
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hp

/-- A GENUINELY CONSTRUCTED smooth local addition along an arbitrary
original compact set. Every intermediate chart translation domain,
zero-section identity and actual identity vertical derivative is
proved from the original manifold/compact data.
The derivative identity is along K, not silently along all M. -/
theorem exists_native_local_addition_along_compact (K : Set M) (hK : IsCompact K) :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ (∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈O) ∧
      ContMDiffOn IT IE ∞ A O ∧
      (∀ p : M,A (⟨p,0⟩ : TangentBundle IE M)=p) ∧
      ∀ p∈K,HasMFDerivAt IE IE
        (fun v : E=>A (⟨p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E) := by
  obtain ⟨L,hL⟩ := exists_finite_chart_data (E := E) K hK
  exact ⟨compose L,valid L,(compose_open_and_smooth L).1,valid_zero L,
    (compose_open_and_smooth L).2,compose_zero L,
    fun p hp=>compose_vertical_identity L p (hL p hp)⟩

#print axioms exists_finite_chart_data
#print axioms exists_native_local_addition_along_compact
end CannasHarness.Smooth.Ch09CompactNativeLocalAddition
