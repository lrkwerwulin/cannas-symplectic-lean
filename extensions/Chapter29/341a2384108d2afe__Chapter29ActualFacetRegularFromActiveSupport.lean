import CannasHarness.Chapter29ActualFacetConstructedRegularChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetConstructedRegularChart

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

abbrev facetOffZero (z : ↥A.indices → ℂ) := {i : ↥A.indices // z i ≠ 0}
abbrev facetZeroIndices (z : ↥A.indices → ℂ) := {i : ↥A.indices // z i = 0}

def facetOffZeroRead (z : ↥A.indices → ℂ) :
    facetNormalKernel A →ₗ[ℝ] (facetOffZero A z → ℝ) where
  toFun a i := a.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If no nonzero vector of the actual real normal kernel is supported
only on zero coordinates, every covector has a genuine velocity lift.
The lift is constructed in the actual complex radial coordinates. -/
theorem facetRestrictedMomentJet_onto_of_offZero_injective (z : ↥A.indices → ℂ)
    (hI : Injective (facetOffZeroRead A z)) :
    Surjective (facetRestrictedMomentJet A z) := by
  classical
  let R := facetOffZeroRead A z
  obtain ⟨L,hL⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hI)
  intro y
  let ℓ := y.toLinearMap.comp L
  let b : Basis (facetOffZero A z) ℝ (facetOffZero A z → ℝ) := Pi.basisFun ℝ _
  let c (i : facetOffZero A z) := ℓ (b i)
  let d (i : ↥A.indices) : ℝ := if h : z i ≠ 0 then c ⟨i,h⟩ else 0
  let u (i : ↥A.indices) : ℂ := (-(d i) / Complex.normSq (z i)) • z i
  refine ⟨u,?_⟩
  ext a
  have hX : L (R a) = a := DFunLike.congr_fun hL a
  have hsum : (∑ i : facetOffZero A z, a.val i.val * c i) = y a := by
    have he : (∑ i : facetOffZero A z,(R a i) • b i) = R a := by
      simpa only [b,Pi.basisFun_repr] using b.sum_repr (R a)
    have h := congrArg ℓ he
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    change (∑ i : facetOffZero A z, a.val i.val * c i) = y (L (R a)) at h
    rwa [hX] at h
  have hD (i : ↥A.indices) : -((z i).re * (u i).re + (z i).im * (u i).im) = d i := by
    by_cases hi : z i = 0
    · simp [hi,d]
    · have hh : Complex.normSq (z i) ≠ 0 := mt Complex.normSq_eq_zero.mp hi
      change -((z i).re * ((-(d i) / Complex.normSq (z i)) • z i).re +
        (z i).im * ((-(d i) / Complex.normSq (z i)) • z i).im) = d i
      rw [Complex.smul_re,Complex.smul_im]
      simp only [smul_eq_mul]
      calc
        _ = d i / Complex.normSq (z i) * ((z i).re*(z i).re+(z i).im*(z i).im) := by ring
        _ = _ := by rw [← Complex.normSq_apply,div_mul_cancel₀ _ hh]
  have hFilt : (∑ i : ↥A.indices, a.val i * d i) =
      ∑ i : facetOffZero A z, a.val i.val * c i := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), a.val i * d i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have h0 : z i = 0 := by simpa using hi
        simp [d,h0]
      _ = ∑ i : facetOffZero A z, a.val i.val * d i.val := by
        exact Finset.sum_subtype (p:=fun i ↦ z i ≠ 0) _ (fun _ ↦ by simp)
          (fun i ↦ a.val i * d i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have hd : d i.val = c i := dif_pos i.property
        rw [hd]
  rw [facetRestrictedMomentJet_value,← Finset.sum_neg_distrib]
  calc
    _ = ∑ i : ↥A.indices, a.val i * d i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_neg,hD]
    _ = _ := hFilt.trans hsum

/-- Linear independence of the true zero-slot normal columns excludes
any nonzero actual normal-kernel vector supported on those slots. -/
theorem facetOffZeroRead_injective_of_zero_normal_independent (z : ↥A.indices → ℂ)
    (hAct : LinearIndependent ℝ
      (fun i : facetZeroIndices A z ↦ realRow (A.rows i.val.val))) :
    Injective (facetOffZeroRead A z) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  have hNZ (i : ↥A.indices) (hi : z i ≠ 0) : a.val i = 0 :=
    congrFun ha (⟨i,hi⟩ : facetOffZero A z)
  have hT : (∑ i : ↥A.indices, a.val i • realRow (A.rows i.val)) = 0 := a.property
  have hS : (∑ i : facetZeroIndices A z, a.val i.val • realRow (A.rows i.val.val)) = 0 := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ z i = 0), a.val i • realRow (A.rows i.val) :=
        (Finset.sum_subtype (p:=fun i ↦ z i = 0) _ (fun _ ↦ by simp)
          (fun i ↦ a.val i • realRow (A.rows i.val))).symm
      _ = ∑ i : ↥A.indices, a.val i • realRow (A.rows i.val) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have h0 : z i ≠ 0 := by simpa using hi
        rw [hNZ i h0,zero_smul]
      _ = _ := hT
  apply Subtype.ext
  funext i
  by_cases hi : z i = 0
  · exact (Fintype.linearIndependent_iff.mp hAct) (fun i ↦ a.val i.val) hS ⟨i,hi⟩
  · exact hNZ i hi

abbrev facetPhysicalActive (q : (K → ℝ) →L[ℝ] ℝ) :=
  {i : ↥A.indices // q (realRow (A.rows i.val)) = A.bounds i.val}

theorem facetFeasibleGraph_zero_coordinate (z : ↥A.indices → ℂ) (q : (K → ℝ) →L[ℝ] ℝ)
    (hGraph : facetFeasibleCovectorGraph A z q) (i : ↥A.indices) :
    z i = 0 ↔ q (realRow (A.rows i.val)) = A.bounds i.val := by
  rw [← Complex.normSq_eq_zero,hGraph.2 i]
  constructor <;> intro h <;> linarith

theorem facetFeasibleGraph_native_zero (z : ↥A.indices → ℂ) (q : (K → ℝ) →L[ℝ] ℝ)
    (hGraph : facetFeasibleCovectorGraph A z q) : facetAffineKernelLevel A z := by
  intro a ha
  have hv (i : ↥A.indices) :
      A.bounds i.val - Complex.normSq (z i) / 2 = q (realRow (A.rows i.val)) := by
    linarith [hGraph.2 i]
  have h0 : (∑ i : ↥A.indices, a i • realRow (A.rows i.val)) = 0 := ha
  have hQ := congrArg q h0
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hQ
  simp only [facetAffineValue,hv]
  exact hQ

/-- The actual derivative is onto at the actual complex tuple when the
literal physical active rows are real-linearly independent. The proof
uses the original affine graph, including precisely its zero slots. -/
theorem facetRestrictedMomentJet_onto_of_physical_active (z : ↥A.indices → ℂ)
    (q : (K → ℝ) →L[ℝ] ℝ) (hGraph : facetFeasibleCovectorGraph A z q)
    (hActive : LinearIndependent ℝ (fun i : facetPhysicalActive A q ↦ realRow (A.rows i.val.val))) :
    Surjective (facetRestrictedMomentJet A z) := by
  apply facetRestrictedMomentJet_onto_of_offZero_injective A z
  apply facetOffZeroRead_injective_of_zero_normal_independent A z
  let f : facetZeroIndices A z → facetPhysicalActive A q :=
    fun i ↦ ⟨i.val,(facetFeasibleGraph_zero_coordinate A z q hGraph i.val).mp i.property⟩
  have hF : Injective f := by
    intro i j h
    apply Subtype.ext
    exact congrArg (fun k : facetPhysicalActive A q ↦ k.val) h
  exact hActive.comp f hF

/-- Use actual feasible covector-and-radius data and independence of its
actual active columns to construct the true native regular normal chart.
No zero membership, surjectivity, splitting, or normal chart is supplied. -/
def facetConstructedRegularChart_of_actual_active_support (z : ↥A.indices → ℂ)
    (q : (K → ℝ) →L[ℝ] ℝ) (hGraph : facetFeasibleCovectorGraph A z q)
    (hActive : LinearIndependent ℝ (fun i : facetPhysicalActive A q ↦ realRow (A.rows i.val.val))) :
    FacetRegularChart A ⟨z,facetFeasibleGraph_native_zero A z q hGraph⟩ :=
  facetConstructedRegularChart A ⟨z,facetFeasibleGraph_native_zero A z q hGraph⟩
    (facetRestrictedMomentJet_onto_of_physical_active A z q hGraph hActive)

#print axioms facetRestrictedMomentJet_onto_of_offZero_injective
#print axioms facetOffZeroRead_injective_of_zero_normal_independent
#print axioms facetFeasibleGraph_zero_coordinate
#print axioms facetRestrictedMomentJet_onto_of_physical_active
#print axioms facetConstructedRegularChart_of_actual_active_support
end CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
