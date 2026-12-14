import CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetReducedNativeNondegenerate
open CannasHarness.Smooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Q" => facetQuotient A
local notation "Ered" => (K → ℂ)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Mark" => FacetQuotientVertexMark A
local notation "Chart" => facetQuotientFixedComplexChart A
local notation "Ω" => facetActualReducedNativeForm A hP hInt

/-- The genuine inverse marked chart jet is onto at the coordinate of
an original point in its source: the original left inverse holds as an
actual open germ, so its own native derivative provides a right inverse. -/
theorem facetActualFixedChart_inverseJet_comp_chartJet (m : Mark) (x : Q)
    (hx : x ∈ (Chart m).source) :
    letI := QA
    (mfderiv Iq Iq ((Chart m).symm : Ered → Q) (Chart m x)).comp
      (mfderiv Iq Iq (Chart m : Q → Ered) x) = ContinuousLinearMap.id ℝ Ered := by
  letI := QA
  let f : Ered → Q := (Chart m).symm
  let g : Q → Ered := Chart m
  have hy : g x ∈ (Chart m).target := (Chart m).map_source hx
  have hf := ((facetQuotientFixedComplexChart_symm_contMDiffOn A hP hInt m).contMDiffAt
    ((Chart m).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hg := ((facetQuotientFixedComplexChart_contMDiffOn A hP hInt m).contMDiffAt
    ((Chart m).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : f ∘ g =ᶠ[𝓝 x] (id : Q → Q) := by
    filter_upwards [(Chart m).open_source.mem_nhds hx] with y hy
    exact (Chart m).left_inv hy
  have hc : mfderiv Iq Iq (f ∘ g) x =
      (mfderiv Iq Iq f (g x)).comp (mfderiv Iq Iq g x) := mfderiv_comp x hf hg
  have hi : mfderiv Iq Iq (f ∘ g) x = ContinuousLinearMap.id ℝ Ered :=
    (he.mfderiv_eq (I := Iq) (I' := Iq)).trans mfderiv_id
  exact hc.symm.trans hi

private theorem fixedModel_normSq_pair (a : Ered) :
    (∑ k : K, ((a k).re * (Complex.I * a k).im - (a k).im * (Complex.I * a k).re)) =
      ∑ k, Complex.normSq (a k) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
    zero_sub,Complex.normSq_apply]
  ring

/-- Nondegeneracy on the unchanged native quotient chart. Pair the
actual inverse-chart lift of a tangent vector with the lift of its
coordinate imaginary rotation; the checked signed standard formula
is a positive multiple of the sum of squared coordinate norms. -/
theorem facetActualReducedNativeForm_isNondegenerate :
    letI := QA
    Form.IsNondegenerate Ω := by
  letI := QA
  intro x u hu
  let m := facetQuotientActualMarkAt A hP hInt x
  let g : Q → Ered := Chart m
  let f : Ered → Q := (Chart m).symm
  let y := g x
  let d : Ered →L[ℝ] Ered := mfderiv Iq Iq f y
  let e : Ered →L[ℝ] Ered := mfderiv Iq Iq g x
  let a := e u
  let b : Ered := fun k ↦ Complex.I * a k
  have hx : x ∈ (Chart m).source := facetQuotientActualMarkAt_mem_source A hP hInt x
  have hy : y ∈ (Chart m).target := (Chart m).map_source hx
  have hfx : f y = x := (Chart m).left_inv hx
  have hdu : d a = u :=
    DFunLike.congr_fun (facetActualFixedChart_inverseJet_comp_chartJet A hP hInt m x hx) u
  have hV : (fun i : Fin 2 ↦ d (![a,b] i)) = ![u,d b] := by
    funext i
    fin_cases i
    · exact hdu
    · rfl
  have hC := facetActualReducedTwoForm_in_fixedChart_formula A m hP hInt y hy ![a,b]
  change Ω (f y) (fun i : Fin 2 ↦ d (![a,b] i)) =
    (2 * Real.pi)⁻¹ * (∑ k : K, ((a k).re * (b k).im - (a k).im * (b k).re)) at hC
  rw [hfx,hV] at hC
  have hz : (2 * Real.pi)⁻¹ * (∑ k : K, Complex.normSq (a k)) = 0 := by
    have h := hC.symm.trans (hu (d b))
    change (2 * Real.pi)⁻¹ * (∑ k : K,
      ((a k).re * (Complex.I * a k).im - (a k).im * (Complex.I * a k).re)) = 0 at h
    rwa [fixedModel_normSq_pair] at h
  have hs : (∑ k : K, Complex.normSq (a k)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (by positivity))
  have ha : a = 0 := by
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Complex.normSq_nonneg (a k))).mp hs i
        (Finset.mem_univ i))
  exact hdu.symm.trans ((congrArg (fun v : Ered ↦ d v) ha).trans d.map_zero)

#print axioms facetActualFixedChart_inverseJet_comp_chartJet
#print axioms facetActualReducedNativeForm_isNondegenerate
end CannasHarness.Chapter29ActualFacetReducedNativeNondegenerate
