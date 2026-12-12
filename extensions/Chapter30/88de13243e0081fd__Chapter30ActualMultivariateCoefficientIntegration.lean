import CannasHarness.Chapter30ActualCouplingPolynomialCoefficientContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integrate an actual finite-degree family by a single bounded
set of native multiindices. No scalar univariate interpolation or
coordinatewise box assumption on the target measure is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I : Type*} [Fintype I] [DecidableEq I]

def bookVectorDegreeIndices (d : ℕ) : Finset (I→₀ℕ) :=
  (Finset.univ.image (fun v : I→Fin (d+1) =>
    (Finsupp.equivFunOnFinite : (I→₀ℕ)≃(I→ℕ)).symm (fun i => (v i:ℕ)))).filter
      (fun v => v.sum (fun _ e => e)≤d)

private theorem book_vector_polynomial_support_in_indices
    (d : ℕ) (p : MvPolynomial I ℝ) (hp : p.totalDegree≤d) :
    p.support⊆bookVectorDegreeIndices d := by
  intro s hs
  have hsum : s.sum (fun _ e => e)≤d := (MvPolynomial.le_totalDegree hs).trans hp
  have hcoord (i : I) : s i≤d := by
    by_cases hi : i∈s.support
    · exact (Finset.single_le_sum (s:=s.support) (f:=fun j => s j)
        (fun _ _ => Nat.zero_le _) hi).trans hsum
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  let w : I→Fin (d+1) := fun i => ⟨s i,Nat.lt_succ_of_le (hcoord i)⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w,Finset.mem_univ _,?_⟩,hsum⟩
  apply Finsupp.equivFunOnFinite.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem book_vector_polynomial_eval_fixed_degree {d : ℕ} (p : MvPolynomial I ℝ)
    (hp : p.totalDegree≤d) (t : I→ℝ) :
    MvPolynomial.eval t p=∑ s∈bookVectorDegreeIndices d, p.coeff s*s.prod (fun i e => t i^e) := by
  have hRep : p=∑ s∈bookVectorDegreeIndices d,MvPolynomial.monomial s (p.coeff s) := by
    calc
      p=∑ s∈p.support,MvPolynomial.monomial s (p.coeff s) := p.as_sum
      _=_ := Finset.sum_subset (book_vector_polynomial_support_in_indices d p hp)
        (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])
  have h := congrArg (MvPolynomial.eval t) hRep
  simpa only [map_sum,MvPolynomial.eval_monomial] using h

theorem book_integral_actual_multivariate_polynomial {D : Type*} [MeasurableSpace D]
    (μ : Measure D) (d : ℕ) (q : D→MvPolynomial I ℝ)
    (hD : ∀ᵐ x ∂μ,(q x).totalDegree≤d)
    (hI : ∀ m∈bookVectorDegreeIndices d,Integrable (fun x => (q x).coeff m) μ) :
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤d ∧
      ∀ t : I→ℝ,Integrable (fun x => MvPolynomial.eval t (q x)) μ ∧
        (∫ x,MvPolynomial.eval t (q x) ∂μ)=MvPolynomial.eval t Q := by
  let S : Finset (I→₀ℕ) := bookVectorDegreeIndices d
  let Q : MvPolynomial I ℝ := ∑ m∈S,MvPolynomial.monomial m (∫ x,(q x).coeff m ∂μ)
  have hQ : Q.totalDegree≤d := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro m hm
    exact (MvPolynomial.totalDegree_monomial_le m _).trans (Finset.mem_filter.mp hm).2
  refine ⟨Q,hQ,?_⟩
  intro t
  let A (m : I→₀ℕ) : ℝ := m.prod (fun i e => t i^e)
  have he : (fun x => MvPolynomial.eval t (q x))=ᵐ[μ]
      (fun x => ∑ m∈S,(q x).coeff m*A m) :=
    hD.mono (fun x h => book_vector_polynomial_eval_fixed_degree (q x) h t)
  have hInt (m : I→₀ℕ) (hm : m∈S) :
      Integrable (fun x => (q x).coeff m*A m) μ := (hI m hm).mul_const _
  refine ⟨(integrable_finsetSum S hInt).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum S hInt]
  simp only [Q,map_sum,MvPolynomial.eval_monomial,integral_mul_const,A]

/-- Genuine measurable cells inside a compact coordinate patch
supply integrability of all the continuous coefficient functions. -/
theorem book_integrate_multivariate_polynomial_on_compact_cell
    {D : Type*} [TopologicalSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [IsFiniteMeasureOnCompacts μ]
    (d : ℕ) (q : D→MvPolynomial I ℝ) (U K S : Set D)
    (hK : IsCompact K) (hKU : K⊆U) (hS : MeasurableSet S) (hSK : S⊆K)
    (hD : ∀ x∈U,(q x).totalDegree≤d)
    (hC : NativeVectorCoeffContinuousOn q U) :
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤d ∧
      ∀ t : I→ℝ,IntegrableOn (fun x => MvPolynomial.eval t (q x)) S μ ∧
        (∫ x in S,MvPolynomial.eval t (q x) ∂μ)=MvPolynomial.eval t Q := by
  have hDAE : ∀ᵐ x ∂(μ.restrict S),(q x).totalDegree≤d :=
    (ae_restrict_mem hS).mono (fun x hx => hD x (hKU (hSK hx)))
  have hI (m : I→₀ℕ) (_hm : m∈bookVectorDegreeIndices d) :
      IntegrableOn (fun x => (q x).coeff m) S μ := by
    exact (ContinuousOn.integrableOn_compact hK ((hC m).mono hKU)).mono_set hSK
  exact book_integral_actual_multivariate_polynomial (μ.restrict S) d q hDAE hI

#print axioms book_vector_polynomial_eval_fixed_degree
#print axioms book_integral_actual_multivariate_polynomial
#print axioms book_integrate_multivariate_polynomial_on_compact_cell
end CannasHarness.Smooth.Ch30BookCircle
