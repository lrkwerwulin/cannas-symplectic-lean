import CannasHarness.Chapter29ActualFacetVertexActiveSpan

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators Classical
namespace CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexActiveSpan

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

private def dot {R : Type} [CommRing R] (d : K → R) : (K → R) →ₗ[R] R where
  toFun n := ∑ k, d k * n k
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_left_comm]

private def columns {R L : Type} [CommRing R] [Fintype L] (n : L → K → R) :
    (L → R) →ₗ[R] (K → R) where
  toFun c := ∑ i, c i • n i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,Finset.smul_sum]

omit [Fintype K] in
private theorem columns_single {R L : Type} [CommRing R] [Fintype L] [DecidableEq L]
    (n : L → K → R) (i : L) : columns n (Pi.single i 1) = n i := by
  simp [columns,Pi.single_apply,ite_smul]

private theorem realDot_cast (d n : K → ℤ) :
    dot (realRow d) (realRow n) = (facetIntegerRowEval d n : ℝ) := by
  simp [dot,realRow,facetIntegerRowEval,Int.cast_sum,Int.cast_mul]

/-- True simultaneous integral vertex readouts, including full
reconstruction in the unchanged original ambient lattice. -/
structure FacetVertexIntegralDual (v : V) where
  row : facetPhysicalActive A v → K → ℤ
  read_column : ∀ i j : facetPhysicalActive A v, facetIntegerRowEval (row i) (A.rows j.val.val) = if j = i then 1 else 0
  reconstruct : ∀ n : K → ℤ, (∑ i : facetPhysicalActive A v, facetIntegerRowEval (row i) n • A.rows i.val.val) = n

private theorem realRead_column (v : V) (d : facetPhysicalActive A v → K → ℤ)
    (hd : ∀ i j : facetPhysicalActive A v, facetIntegerRowEval (d i) (A.rows j.val.val) = if j = i then 1 else 0) (j : facetPhysicalActive A v) :
    LinearMap.pi (fun i : facetPhysicalActive A v ↦ dot (realRow (d i))) (realRow (A.rows j.val.val)) = Pi.single j (1 : ℝ) := by
  funext i
  change dot (realRow (d i)) (realRow (A.rows j.val.val)) = _
  rw [realDot_cast,hd]
  by_cases hij : j = i
  · subst i
    simp
  · simp [hij,Ne.symm hij]

/-- Opposite feasible perturbations prove real spanning, which
upgrades the actual chosen integer left readouts to a two-sided
inverse. The passage back to integers is injectivity of real
casting, without an index or a hidden saturation assumption. -/
def facetVertexIntegralDual (v : V) (hv : v ∈ P.extremePoints ℝ)
    (h : FacetActiveIntegerReadoutsAt A v) : FacetVertexIntegralDual A v := by
  let d : facetPhysicalActive A v → K → ℤ := fun i ↦ Classical.choose (h i)
  have hd (i j : facetPhysicalActive A v) : facetIntegerRowEval (d i) (A.rows j.val.val) = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      simpa [d] using (Classical.choose_spec (h i)).1
    · simpa only [if_neg hj] using (Classical.choose_spec (h i)).2 j hj
  let C := columns (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val))
  let D := LinearMap.pi (fun i : facetPhysicalActive A v ↦ dot (realRow (d i)))
  have hCD : C.comp D = LinearMap.id := by
    apply LinearMap.ext_on (facetVertex_active_span_eq_top A v hv)
    rintro _ ⟨j,rfl⟩
    change C (D (realRow (A.rows j.val.val))) = realRow (A.rows j.val.val)
    rw [show D (realRow (A.rows j.val.val)) = Pi.single j 1 from realRead_column A v d hd j]
    exact columns_single _ j
  refine ⟨d,hd,fun n ↦ ?_⟩
  funext k
  apply Int.cast_injective (α := ℝ)
  have hN := congrFun (DFunLike.congr_fun hCD (realRow n)) k
  change (∑ i : facetPhysicalActive A v, dot (realRow (d i)) (realRow n) • realRow (A.rows i.val.val)) k = realRow n k at hN
  simp only [Finset.sum_apply,Pi.smul_apply] at hN ⊢
  simpa only [zsmul_eq_mul,smul_eq_mul,realDot_cast,realRow,Int.cast_sum,Int.cast_mul] using hN

/-- Real independence is already a consequence of the simultaneous
actual integer readouts at any physical point. -/
theorem facetActive_realIndependent_of_readouts (v : V) (h : FacetActiveIntegerReadoutsAt A v) :
    LinearIndependent ℝ (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val)) := by
  let d : facetPhysicalActive A v → K → ℤ := fun i ↦ Classical.choose (h i)
  have hd (i j : facetPhysicalActive A v) : facetIntegerRowEval (d i) (A.rows j.val.val) = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      simpa [d] using (Classical.choose_spec (h i)).1
    · simpa only [if_neg hj] using (Classical.choose_spec (h i)).2 j hj
  apply Fintype.linearIndependent_iffₛ.mpr
  intro a b hab i
  have hTest (c : facetPhysicalActive A v → ℝ) :
      (LinearMap.pi (fun j : facetPhysicalActive A v ↦ dot (realRow (d j))) (∑ j : facetPhysicalActive A v, c j • realRow (A.rows j.val.val))) i =
        c i := by
    rw [map_sum]
    simp [map_smul,realRead_column A v d hd,Pi.single_apply,mul_ite]
  have hh := congrFun (congrArg (fun x ↦ LinearMap.pi (fun j : facetPhysicalActive A v ↦ dot (realRow (d j))) x) hab) i
  simpa only [hTest] using hh

theorem facetVertex_realIndependent_of_integerReadouts (h : FacetVertexActiveIntegerReadouts A) :
    FacetVertexActiveIndependent A :=
  fun v hv ↦ facetActive_realIndependent_of_readouts A v (h v hv)

private def latticeReadout (v : V) (D : FacetVertexIntegralDual A v) : (K → ℤ) →ₗ[ℤ] (facetPhysicalActive A v → ℤ) :=
  LinearMap.pi (fun i ↦ dot (D.row i))

private theorem latticeReadout_column (v : V) (D : FacetVertexIntegralDual A v) (j : facetPhysicalActive A v) :
    latticeReadout A v D (A.rows j.val.val) = Pi.single j (1 : ℤ) := by
  funext i
  change facetIntegerRowEval (D.row i) (A.rows j.val.val) = _
  rw [D.read_column]
  by_cases h : j = i
  · subst i
    simp
  · simp [h,Ne.symm h]

/-- Actual integral coordinates on every unchanged original period
vector, with literal synthesis from the full active columns. -/
def facetVertexLatticeEquiv (v : V) (D : FacetVertexIntegralDual A v) : (K → ℤ) ≃ₗ[ℤ] (facetPhysicalActive A v → ℤ) := by
  refine LinearEquiv.ofLinear (latticeReadout A v D) (columns (fun i : facetPhysicalActive A v ↦ A.rows i.val.val)) ?_ ?_
  · apply LinearMap.ext
    intro a
    funext i
    change (latticeReadout A v D (∑ j : facetPhysicalActive A v, a j • A.rows j.val.val)) i = a i
    rw [map_sum]
    simp only [map_smul,latticeReadout_column,Finset.sum_apply,Pi.smul_apply,
      Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  · exact LinearMap.ext D.reconstruct

def facetVertexActualIntegerBasis (v : V) (D : FacetVertexIntegralDual A v) : Basis (facetPhysicalActive A v) ℤ (K → ℤ) :=
  Basis.ofEquivFun (facetVertexLatticeEquiv A v D)

theorem facetVertexActualIntegerBasis_column (v : V) (D : FacetVertexIntegralDual A v) (i : facetPhysicalActive A v) :
    facetVertexActualIntegerBasis A v D i = A.rows i.val.val := by
  rw [facetVertexActualIntegerBasis,Basis.coe_ofEquivFun]
  change columns (fun i : facetPhysicalActive A v ↦ A.rows i.val.val) (Pi.single i 1) = A.rows i.val.val
  exact columns_single _ _

/-- The square inverse identity in literal original period coordinates,
with active index running over all true active facet labels. -/
theorem facetVertexIntegerDual_matrix (v : V) (D : FacetVertexIntegralDual A v) (l k : K) :
    (∑ i : facetPhysicalActive A v, D.row i l * A.rows i.val.val k) = if k = l then 1 else 0 := by
  have h := congrFun (D.reconstruct (Pi.single l 1)) k
  have hdot (d : K → ℤ) : facetIntegerRowEval d (Pi.single l 1) = d l := by
    simp [facetIntegerRowEval,Pi.single_apply,mul_ite]
  simp only [Finset.sum_apply,Pi.smul_apply] at h
  simpa only [zsmul_eq_mul,Int.cast_id,hdot,Pi.single_apply] using h

theorem facetVertex_active_card_of_integerReadouts (v : V) (hv : v ∈ P.extremePoints ℝ)
    (h : FacetActiveIntegerReadoutsAt A v) : Fintype.card (facetPhysicalActive A v) = Fintype.card K := by
  let b := Basis.mk (facetActive_realIndependent_of_readouts A v h)
    (facetVertex_active_span_eq_top A v hv).ge
  exact (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_pi ℝ)

#print axioms facetVertexIntegralDual
#print axioms facetVertex_realIndependent_of_integerReadouts
#print axioms facetVertexLatticeEquiv
#print axioms facetVertexActualIntegerBasis_column
#print axioms facetVertexIntegerDual_matrix
#print axioms facetVertex_active_card_of_integerReadouts
end CannasHarness.Chapter29ActualFacetVertexIntegralBasis
