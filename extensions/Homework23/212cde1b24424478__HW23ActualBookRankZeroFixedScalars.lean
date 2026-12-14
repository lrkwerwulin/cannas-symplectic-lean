import CannasHarness.HW23ActualBookMovingHorizontalTop
import CannasHarness.HW23ActualOrdinaryFormDegreeOperators

/-! The actual zero-dimensional case behind the boundary of HW23 4(b).
A compact literal zero-dimensional charted manifold is finite discrete,
the original action fixes all points, and the original entire native
invariant exterior algebra has exactly the genuine scalar evaluations.
No integration or orientation is redefined here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))

theorem hw23ActualBookRankZero_chart_discrete (hdim : Module.finrank ℝ E = 0) :
    DiscreteTopology M := by
  letI : Subsingleton E := Module.finrank_zero_iff.mp hdim
  exact ChartedSpace.discreteTopology (H:=E) (M:=M)

theorem hw23ActualBookRankZero_compact_finite [CompactSpace M]
    (hdim : Module.finrank ℝ E = 0) : Finite M := by
  letI : DiscreteTopology M := hw23ActualBookRankZero_chart_discrete (E:=E) hdim
  exact finite_of_compact_of_discrete

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [MulAction Circle M]
local notation "Fms" => invariantForms IM M

theorem hw23ActualBookRankZero_fixed_all
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) : MulAction.fixedPoints Circle M = univ := by
  letI : IsEmpty (hw23ActualBookMovingOpen h) := hw23ActualBookMoving_empty_of_finrank_zero h hdim
  refine subset_antisymm (subset_univ _) ?_
  intro p _
  by_contra hp
  exact isEmptyElim (⟨p,hp⟩ : hw23ActualBookMovingOpen h)

omit [T2Space M] in
theorem hw23ActualBookRankZero_all_ordinary_degree_zero
    (hdim : Module.finrank ℝ E = 0) (a : Fms) :
    a ∈ formDegree IM M Fms 0 := by
  have hh := hw23ActualFormGrade_finite a
  simp only [hdim,zero_add,Finset.sum_range_one] at hh
  rw [← hh]
  exact hw23ActualFormGrade_mem 0 a

def hw23ActualBookRankZeroScalarSection
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) (f : M → ℝ) : Fms := by
  letI : DiscreteTopology M := hw23ActualBookRankZero_chart_discrete (E:=E) hdim
  have hf : ContMDiff IM IR ∞ f := contMDiff_of_discreteTopology
  let s : Sections IM M := fun p => algebraMap ℝ _ (f p)
  refine ⟨s,?_,?_⟩
  · intro p
    apply Algebra.subset_adjoin
    exact Or.inr (Or.inl ⟨f,univ,Filter.univ_mem,hf.contMDiffOn,rfl⟩)
  · intro g p
    have hp : p ∈ MulAction.fixedPoints Circle M := by
      rw [hw23ActualBookRankZero_fixed_all h hdim]
      exact mem_univ _
    have eq : g • p = p := hp g
    exact (congrArg (fun x => rotationPull IM M g p (algebraMap ℝ _ (f x))) eq).trans
      ((rotationPull IM M g p).commutes (f p))

def hw23ActualBookRankZeroScalarEquiv
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) : Fms ≃ₗ[ℝ] (M → ℝ) where
  toFun a := augment IM M a.val
  invFun f := hw23ActualBookRankZeroScalarSection h hdim f
  left_inv a := by
    apply Subtype.ext
    funext p
    exact augment_scalar_at IM M a.val p (hw23ActualBookRankZero_all_ordinary_degree_zero hdim a p)
  right_inv f := by
    funext p
    exact ExteriorAlgebra.algebraMap_leftInverse (Module.Dual ℝ (TangentSpace IM p)) (f p)
  map_add' a b := funext fun p => map_add (ExteriorAlgebra.algebraMapInv : EA _ →ₐ[ℝ] ℝ) (a.val p) (b.val p)
  map_smul' r a := funext fun p => map_smul (ExteriorAlgebra.algebraMapInv : EA _ →ₐ[ℝ] ℝ) r (a.val p)

theorem hw23ActualBookRankZeroScalarEquiv_literal_value
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) (a : Fms) (p : M) :
    algebraMap ℝ _ (hw23ActualBookRankZeroScalarEquiv h hdim a p) = a.val p :=
  augment_scalar_at IM M a.val p (hw23ActualBookRankZero_all_ordinary_degree_zero hdim a p)

#print axioms hw23ActualBookRankZero_chart_discrete
#print axioms hw23ActualBookRankZero_compact_finite
#print axioms hw23ActualBookRankZero_fixed_all
#print axioms hw23ActualBookRankZero_all_ordinary_degree_zero
#print axioms hw23ActualBookRankZeroScalarEquiv_literal_value
end CannasHarness.HW23
