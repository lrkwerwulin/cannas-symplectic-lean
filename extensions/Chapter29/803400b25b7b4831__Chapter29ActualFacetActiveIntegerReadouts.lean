import CannasHarness.Chapter29ActualFacetVertexActiveIndependence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence

variable {K : Type} [Fintype K]

/-- A literal integer character row on the unchanged period coordinates. -/
def facetIntegerRowEval (d n : K → ℤ) : ℤ :=
  ∑ k, d k * n k

theorem facetIntegerRowEval_integralFunctional (f : (K → ℤ) →ₗ[ℤ] ℤ) (n : K → ℤ) :
    facetIntegerRowEval (fun k ↦ f ((Pi.basisFun ℤ K) k)) n = f n := by
  classical
  let e : Basis K ℤ (K → ℤ) := Pi.basisFun ℤ K
  have h : (∑ k, n k • e k) = n := by simpa only [e,Pi.basisFun_repr] using e.sum_repr n
  calc
    facetIntegerRowEval (fun k ↦ f ((Pi.basisFun ℤ K) k)) n = ∑ k, f (n k • e k) := by
      unfold facetIntegerRowEval
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_smul,smul_eq_mul,e,mul_comm]
    _ = f (∑ k, n k • e k) := (map_sum f _ _).symm
    _ = f n := congrArg f h

variable {I : Type} {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

/-- For each actual active label, an integral readout is 1 on its own
normal and 0 on ALL the other actual active normals. Individual
primitivity or real independence is not this simultaneous condition. -/
def FacetActiveIntegerReadoutsAt (q : V) : Prop :=
  ∀ i : facetPhysicalActive A q, ∃ d : K → ℤ,
    facetIntegerRowEval d (A.rows i.val.val) = 1 ∧
      ∀ j : facetPhysicalActive A q, j ≠ i → facetIntegerRowEval d (A.rows j.val.val) = 0

def FacetVertexActiveIntegerReadouts : Prop :=
  ∀ v ∈ P.extremePoints ℝ, FacetActiveIntegerReadoutsAt A v

/-- Matching the complete active family to an injective subfamily
of a true full ambient integer basis gives the simultaneous readouts. -/
theorem facetActiveIntegerReadouts_of_ambient_basis (q : V) {L : Type}
    (B : Basis L ℤ (K → ℤ)) (m : facetPhysicalActive A q ↪ L)
    (hB : ∀ i, B (m i) = A.rows i.val.val) :
    FacetActiveIntegerReadoutsAt A q := by
  classical
  intro i
  let f := B.coord (m i)
  refine ⟨fun k ↦ f ((Pi.basisFun ℤ K) k),?_,?_⟩
  · rw [facetIntegerRowEval_integralFunctional,← hB i]
    simp [f,Basis.coord_apply]
  · intro j hj
    rw [facetIntegerRowEval_integralFunctional,← hB j]
    have hne : m j ≠ m i := fun h ↦ hj (m.injective h)
    simp [f,Basis.coord_apply,hne]

/-- The genuine active-face embedding into an original extreme
vertex transmits the same integer rows to every actual attained q.
Only true vertex readouts, no per-point saturation, are inputs. -/
theorem facetActiveIntegerReadouts_of_vertices (hP : IsCompact P)
    (hV : FacetVertexActiveIntegerReadouts A) (q : V) (hq : q ∈ P) :
    FacetActiveIntegerReadoutsAt A q := by
  obtain ⟨v,hv,m,hm⟩ := facetActualActiveEmbedding_to_original_vertex A hP q hq
  intro i
  obtain ⟨d,h1,h0⟩ := hV v hv (m i)
  refine ⟨d,?_,?_⟩
  · simpa only [hm i] using h1
  · intro j hj
    simpa only [hm j] using h0 (m j) (fun he ↦ hj (m.injective he))

#print axioms facetIntegerRowEval_integralFunctional
#print axioms facetActiveIntegerReadouts_of_ambient_basis
#print axioms facetActiveIntegerReadouts_of_vertices
end CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
