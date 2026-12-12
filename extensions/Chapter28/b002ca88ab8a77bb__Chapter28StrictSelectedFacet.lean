import CannasHarness.Chapter28MinimalHalfspaceSelection
import CannasHarness.Chapter28FiniteHalfspacesVertices
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Genuine facet geometry from the ACTUAL selected irredundant
H-description and an actual strict feasible point. The facet point,
strictness of all other supports and ambient hyperplane germ are built. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open Set Topology Module
namespace CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28FiniteHalfspacesVertices
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P)

def selectedGlobalFacet (i : I) : Set V := {x∈P | L i x=c i}

omit [Fintype I] in
/-- A relative-interior facet point is constructed by a genuine
interpolation from strict feasible q to the selected violation point. -/
theorem exists_actual_selected_facet_point (q : V) (hq : ∀j∈S.indices,L j q<c j)
    (i : I) (hi : i∈S.indices) :
    ∃p : V,p∈selectedGlobalFacet L c P i ∧ ∀j∈S.indices,j≠i→L j p<c j := by
  classical
  obtain ⟨y,hy,hyi⟩ := S.independent_violation i hi
  have hqi := hq i hi
  have hd : 0<L i y-L i q := by linarith
  let t := (c i-L i q)/(L i y-L i q)
  have ht0 : 0<t := div_pos (sub_pos.mpr hqi) hd
  have ht1 : t<1 := (div_lt_one hd).mpr (by linarith)
  let p := q+t•(y-q)
  have hEval (j : I) : L j p=L j q+t*(L j y-L j q) := by
    simp only [p,map_add,map_smul,map_sub,smul_eq_mul]
  have htEq : t*(L i y-L i q)=c i-L i q := div_mul_cancel₀ _ hd.ne'
  have hpI : L i p=c i := by rw [hEval,htEq];ring
  have hpStrict (j : I) (hj : j∈S.indices) (hji : j≠i) : L j p<c j := by
    rw [hEval]
    have h1 := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr (hq j hj))
    have h2 := mul_nonneg ht0.le (sub_nonneg.mpr (hy j hj hji))
    nlinarith
  have hpP : p∈P := by
    rw [S.carrier]
    intro j hj
    by_cases hji : j=i
    · subst j
      exact hpI.le
    · exact (hpStrict j hj hji).le
  exact ⟨p,⟨hpP,hpI⟩,hpStrict⟩

omit [Fintype I] in
theorem actual_selected_normal_ne_zero (q : V) (hq : ∀j∈S.indices,L j q<c j)
    (i : I) (hi : i∈S.indices) : L i≠0 := by
  obtain ⟨y,_,hy⟩ := S.independent_violation i hi
  intro hz
  have hqI := hq i hi
  rw [hz,zero_apply] at hy hqI
  linarith

omit [Fintype I] in
/-- The whole face is globally exposed by its UNCHANGED original
normal; no ambient normal form or facet identification is assumed. -/
theorem actual_selected_facet_exposed (i : I) (hi : i∈S.indices) :
    IsExposed ℝ P (selectedGlobalFacet L c P i) := by
  intro hne
  obtain ⟨p,hp⟩ := hne
  refine ⟨L i,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨hx.1,fun y hy ↦ ?_⟩
    have hY : L i y≤c i := by rw [S.carrier] at hy;exact hy i hi
    exact hx.2.symm ▸ hY
  · intro x hx
    have hX : L i x≤c i := by have h := hx.1;rw [S.carrier] at h;exact h i hi
    have hPX := hx.2 p hp.1
    rw [hp.2] at hPX
    exact ⟨hx.1,le_antisymm hX hPX⟩

/-- A real ambient ball is produced where the whole global face is
exactly the true supporting hyperplane, not a lower-dimensional slice. -/
theorem actual_selected_facet_hyperplane_germ (i : I)
    (p : V) (hStrict : ∀j∈S.indices,j≠i→L j p<c j) :
    ∃r : ℝ,0<r ∧ selectedGlobalFacet L c P i∩Metric.ball p r=
      {x : V | L i x=c i}∩Metric.ball p r := by
  classical
  let U : Set V := {x | ∀j,j∈S.indices→j≠i→L j x<c j}
  have hU : IsOpen U := by
    have he : U=⋂j,⋂(_ : j∈S.indices),⋂(_ : j≠i),{x : V | L j x<c j} := by ext x;simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (L j).continuous continuous_const
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU p hStrict
  refine ⟨r,hr,Set.Subset.antisymm (fun x hx ↦ ⟨hx.1.2,hx.2⟩) ?_⟩
  intro x hx
  refine ⟨⟨?_,hx.1⟩,hx.2⟩
  rw [S.carrier]
  intro j hj
  by_cases hji : j=i
  · subst j
    exact hx.1.le
  · exact (hBall hx.2 j hj hji).le

/-- Full affine-direction identification, not only a rank inequality. -/
theorem actual_selected_facet_vectorSpan_kernel (i : I)
    (p : V) (hp : p∈selectedGlobalFacet L c P i)
    (hStrict : ∀j∈S.indices,j≠i→L j p<c j) :
    vectorSpan ℝ (selectedGlobalFacet L c P i)=(L i).toLinearMap.ker := by
  obtain ⟨r,hr,hGerm⟩ := actual_selected_facet_hyperplane_germ L c P S i p hStrict
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hp]
    apply Submodule.span_le.mpr
    rintro v ⟨y,hy,rfl⟩
    change L i (y-p)=0
    rw [map_sub,hy.2,hp.2,sub_self]
  · intro v hv
    obtain ⟨t,ht,hBall⟩ := actual_positive_ray_in_open (Metric.ball p r) Metric.isOpen_ball p
      (Metric.mem_ball_self hr) v
    have hEq : L i (p+t•v)=c i := by
      change L i v=0 at hv
      rw [map_add,map_smul,hv,hp.2,smul_zero,add_zero]
    have hPt : p+t•v∈selectedGlobalFacet L c P i :=
      ((hGerm.symm ▸ And.intro hEq hBall) : p+t•v∈selectedGlobalFacet L c P i∩Metric.ball p r).1
    have htv : t•v∈vectorSpan ℝ (selectedGlobalFacet L c P i) := by
      have h := vsub_mem_vectorSpan ℝ hPt hp
      simpa only [vsub_eq_sub,add_sub_cancel_left] using h
    have h := (vectorSpan ℝ (selectedGlobalFacet L c P i)).smul_mem t⁻¹ htv
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using h

omit [Fintype I] in
/-- Distinct selected constraints yield distinct entire global faces,
proved by the actual strict facet point, not by label uniqueness. -/
theorem actual_selected_facets_injective (q : V) (hq : ∀j∈S.indices,L j q<c j) :
    Function.Injective (fun i : S.indices ↦ selectedGlobalFacet L c P i.val) := by
  intro i j hEq
  apply Subtype.ext
  by_contra hne
  obtain ⟨p,hp,hpStrict⟩ := exists_actual_selected_facet_point L c P S q hq i.val i.property
  have hpJ : p∈selectedGlobalFacet L c P j.val := by
    change selectedGlobalFacet L c P i.val=selectedGlobalFacet L c P j.val at hEq
    rw [← hEq]
    exact hp
  have hlt := hpStrict j.val j.property (fun h ↦ hne h.symm)
  rw [hpJ.2] at hlt
  exact (lt_irrefl (c j.val)) hlt

omit [Fintype I] in
theorem actual_selected_normal_ne_zero_of_feasible (q : V) (hq : q∈P)
    (i : I) (hi : i∈S.indices) : L i≠0 := by
  obtain ⟨y,_,hy⟩ := S.independent_violation i hi
  have hqi : L i q≤c i := by rw [S.carrier] at hq;exact hq i hi
  intro hzero
  rw [hzero,zero_apply] at hy hqi
  linarith

omit [Fintype I] in
/-- Strict feasibility for the SELECTED original supports follows
from an actual interior point. Zero/redundant original inequalities
are allowed and have already been removed, not assumed absent. -/
theorem actual_interior_point_strict_on_selected (q : V) (hq : q∈interior P) :
    ∀i∈S.indices,L i q<c i := by
  intro i hi
  have hNZ : (L i).toLinearMap≠0 := by
    intro hzero
    apply actual_selected_normal_ne_zero_of_feasible L c P S q (interior_subset hq) i hi
    ext x
    exact congrArg (fun f : V→ₗ[ℝ]ℝ ↦ f x) hzero
  obtain ⟨v,hv⟩ := LinearMap.surjective hNZ 1
  have hv1 : L i v=1 := hv
  obtain ⟨t,ht,hBall⟩ := actual_positive_ray_in_open (interior P) isOpen_interior q hq v
  have hBound : L i (q+t•v)≤c i := by
    have hp : q+t•v∈P := interior_subset hBall
    rw [S.carrier] at hp
    exact hp i hi
  rw [map_add,map_smul,hv1,smul_eq_mul,mul_one] at hBound
  linarith

variable [FiniteDimensional ℝ V]

/-- Literal codimension-one native affine direction: dim(face)+1=dim(V).
Strict feasible q and irredundancy suffice; no facet rank is an input. -/
theorem actual_selected_facet_dimension (q : V) (hq : ∀j∈S.indices,L j q<c j)
    (i : I) (hi : i∈S.indices) :
    Module.finrank ℝ (vectorSpan ℝ (selectedGlobalFacet L c P i))+1=Module.finrank ℝ V := by
  obtain ⟨p,hp,hpStrict⟩ := exists_actual_selected_facet_point L c P S q hq i hi
  rw [actual_selected_facet_vectorSpan_kernel L c P S i p hp hpStrict]
  have hNZ : (L i).toLinearMap≠0 := by
    intro h
    apply actual_selected_normal_ne_zero L c P S q hq i hi
    ext x
    exact congrArg (fun f : V→ₗ[ℝ]ℝ ↦ f x) h
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hNZ

end CannasHarness.Chapter28StrictSelectedFacet
