import CannasHarness.Chapter29ActualFacetActiveIntegerReadouts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter29ActualFacetVertexActiveSpan
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

/-- Every nonzero direction annihilating the complete active family
would give two actual feasible opposite perturbations of this same
vertex. Neither compactness nor an additional dimension assumption
is needed to contradict extremality. -/
theorem facetVertex_annihilator_eq_zero (v : V) (hv : v ∈ P.extremePoints ℝ) (d : V)
    (h : ∀ i : facetPhysicalActive A v, d (realRow (A.rows i.val.val)) = 0) : d = 0 := by
  let N := realRow ∘ A.rows
  have hvH : v ∈ finiteHalfspacePolytope N A.bounds A.indices := A.carrier ▸ hv.1
  have hActive (i : I) (hi : i ∈ A.indices) (ha : v (N i) = A.bounds i) : d (N i) = 0 :=
    h ⟨⟨i,hi⟩,ha⟩
  obtain ⟨rp,hp,Hpos⟩ := nativeFiniteFeasibleDirection N A.bounds A.indices v d hvH
    (fun i hi ha ↦ (hActive i hi ha).le)
  obtain ⟨rn,hn,Hneg⟩ := nativeFiniteFeasibleDirection N A.bounds A.indices v (-d) hvH
    (fun i hi ha ↦ by simp [hActive i hi ha])
  let t : ℝ := min rp rn / 2
  have ht : 0 < t := half_pos (lt_min hp hn)
  have htrp : t < rp := (half_lt_self (lt_min hp hn)).trans_le (min_le_left _ _)
  have htrn : t < rn := (half_lt_self (lt_min hp hn)).trans_le (min_le_right _ _)
  have hplus : v + t • d ∈ P := by rw [A.carrier]; exact Hpos t ⟨ht.le,htrp⟩
  have hminus : v - t • d ∈ P := by
    rw [A.carrier]
    simpa only [smul_neg,sub_eq_add_neg] using Hneg t ⟨ht.le,htrn⟩
  have he := (mem_extremePoints.mp hv).2 _ hplus _ hminus
    (mem_openSegment_add_sub (𝕜 := ℝ) v (t • d))
  exact (smul_eq_zero.mp (add_eq_left.mp he.1)).resolve_left ht.ne'

/-- The full true active family at every genuine extreme vertex spans
the original real period coordinate space. It is not a chosen
independent subfamily and does not require an integer assumption. -/
theorem facetVertex_active_span_eq_top (v : V) (hv : v ∈ P.extremePoints ℝ) :
    Submodule.span ℝ (range (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val))) =
      ⊤ := by
  let S := Submodule.span ℝ (range (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val)))
  apply top_unique
  intro u _
  change u ∈ S
  by_contra hu
  obtain ⟨f,hfu,hVan⟩ := S.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let d : V := f.toContinuousLinearMap
  have h0 (i : facetPhysicalActive A v) : d (realRow (A.rows i.val.val)) = 0 := by
    have hm : f (realRow (A.rows i.val.val)) ∈ S.map f :=
      Submodule.mem_map.mpr ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    rw [hVan] at hm
    exact (Submodule.mem_bot ℝ).mp hm
  exact hfu (DFunLike.congr_fun (facetVertex_annihilator_eq_zero A v hv d h0) u)

#print axioms facetVertex_annihilator_eq_zero
#print axioms facetVertex_active_span_eq_top
end CannasHarness.Chapter29ActualFacetVertexActiveSpan
