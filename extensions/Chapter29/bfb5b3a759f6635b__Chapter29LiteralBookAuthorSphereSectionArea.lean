import CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
import CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Filter Function Complex Topology
namespace CannasHarness.Chapter29LiteralBookAuthorSphereSectionArea
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea

/-- The true positive square-root derivative via a punctured-neighborhood
difference quotient. No separate special-function object is needed. -/
private theorem sqrt_deriv_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt Real.sqrt ((Real.sqrt x + Real.sqrt x)⁻¹) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hp : ∀ᶠ y : ℝ in 𝓝[≠] x, 0 < y :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx)
  have hh : ContinuousAt (fun y : ℝ => (Real.sqrt y + Real.sqrt x)⁻¹) x :=
    (Real.continuous_sqrt.continuousAt.add continuousAt_const).inv₀
      (add_pos (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hx)).ne'
  apply (hh.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hp,self_mem_nhdsWithin] with y hy hne
  change y ≠ x at hne
  rw [slope_def_field]
  have hs : Real.sqrt y + Real.sqrt x ≠ 0 :=
    (add_pos (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hx)).ne'
  field_simp [sub_ne_zero.mpr hne,hs]
  nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

theorem bookAuthorSectionRadius_differentiableAt (z : ℂ) :
    DifferentiableAt ℝ bookSphereAuthorSectionRadius z := by
  have hd : DifferentiableAt ℝ bookRoundSphereDenominator z :=
    (differentiableAt_const (1 : ℝ)).add (bookSphere_normSq_hasFDerivAt z).differentiableAt
  have hm : DifferentiableAt ℝ (fun q : ℂ => Real.pi * bookRoundSphereDenominator q) z :=
    hd.const_mul Real.pi
  have hmn := mul_ne_zero Real.pi_ne_zero (bookRoundSphereDenominator_pos z).ne'
  have hi : DifferentiableAt ℝ (fun q : ℂ => (Real.pi * bookRoundSphereDenominator q)⁻¹) z :=
    hm.inv hmn
  have ht : DifferentiableAt ℝ (fun q : ℂ => 2/(Real.pi * bookRoundSphereDenominator q)) z := by
    simp only [div_eq_mul_inv]
    exact hi.const_mul (2 : ℝ)
  exact (sqrt_deriv_pos _ (div_pos (by norm_num)
    (mul_pos Real.pi_pos (bookRoundSphereDenominator_pos z)))).differentiableAt.comp z ht

private theorem authorRadiusCoercion_derivable (z : ℂ) :
    DifferentiableAt ℝ (fun q : ℂ => (bookSphereAuthorSectionRadius q : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z (bookAuthorSectionRadius_differentiableAt z)

theorem bookNorthAuthorAmbientSection_differentiableAt (z : ℂ) :
    DifferentiableAt ℝ bookNorthAuthorAmbientSection z := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact authorRadiusCoercion_derivable z
  · exact (authorRadiusCoercion_derivable z).mul differentiableAt_id

theorem bookSouthAuthorAmbientSection_differentiableAt (z : ℂ) :
    DifferentiableAt ℝ bookSouthAuthorAmbientSection z := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (authorRadiusCoercion_derivable z).mul differentiableAt_id
  · exact authorRadiusCoercion_derivable z

private theorem actual_section_jet_mem_kernel (s : ℂ → C2) (z u : ℂ)
    (hs : ∀ y, bookAuthorDiagonalMoment (s y) = 0) (hd : DifferentiableAt ℝ s z) :
    fderiv ℝ s z u ∈ BookAuthorDiagonalKernel (s z) := by
  have hD := ((bookAuthorDiagonalMoment_hasFDerivAt (s z)).comp z hd.hasFDerivAt).fderiv
  have he : bookAuthorDiagonalMoment ∘ s = fun _ => 0 := funext hs
  rw [he,fderiv_const_apply] at hD
  change fderiv ℝ bookAuthorDiagonalMoment (s z) (fderiv ℝ s z u) = 0
  rw [(bookAuthorDiagonalMoment_hasFDerivAt (s z)).fderiv]
  exact (DFunLike.congr_fun hD u).symm

private theorem actual_section_ratio_jet (s : ℂ → C2) (i j : Fin 2) (z u : ℂ)
    (hs : ∀ y, bookAuthorRatio i j (s y) = y)
    (h0 : s z i ≠ 0) (hd : DifferentiableAt ℝ s z) :
    fderiv ℝ (bookAuthorRatio i j) (s z) (fderiv ℝ s z u) = u := by
  have hD := ((bookAuthorRatio_hasFDerivAt i j (s z) h0).comp z hd.hasFDerivAt).fderiv
  have he : bookAuthorRatio i j ∘ s = id := funext hs
  rw [he,fderiv_id] at hD
  rw [(bookAuthorRatio_hasFDerivAt i j (s z) h0).fderiv]
  exact (DFunLike.congr_fun hD u).symm

theorem bookNorthAuthorSection_jet_in_actual_level (z u : ℂ) :
    fderiv ℝ bookNorthAuthorAmbientSection z u ∈ BookAuthorDiagonalKernel (bookNorthAuthorSection z).val :=
  actual_section_jet_mem_kernel bookNorthAuthorAmbientSection z u
    (fun y => (bookNorthAuthorSection y).property) (bookNorthAuthorAmbientSection_differentiableAt z)

theorem bookSouthAuthorSection_jet_in_actual_level (z u : ℂ) :
    fderiv ℝ bookSouthAuthorAmbientSection z u ∈ BookAuthorDiagonalKernel (bookSouthAuthorSection z).val :=
  actual_section_jet_mem_kernel bookSouthAuthorAmbientSection z u
    (fun y => (bookSouthAuthorSection y).property) (bookSouthAuthorAmbientSection_differentiableAt z)

theorem bookNorthAuthorSection_ratio_jet (z u : ℂ) :
    fderiv ℝ (bookAuthorRatio 0 1) (bookNorthAuthorSection z).val
        (fderiv ℝ bookNorthAuthorAmbientSection z u) = u :=
  actual_section_ratio_jet bookNorthAuthorAmbientSection 0 1 z u
    (fun y => mul_div_cancel_left₀ y (bookSphereAuthorSectionRadius_complex_ne y))
    (bookSphereAuthorSectionRadius_complex_ne z) (bookNorthAuthorAmbientSection_differentiableAt z)

theorem bookSouthAuthorSection_ratio_jet (z u : ℂ) :
    fderiv ℝ (bookAuthorRatio 1 0) (bookSouthAuthorSection z).val
        (fderiv ℝ bookSouthAuthorAmbientSection z u) = u :=
  actual_section_ratio_jet bookSouthAuthorAmbientSection 1 0 z u
    (fun y => mul_div_cancel_left₀ y (bookSphereAuthorSectionRadius_complex_ne y))
    (bookSphereAuthorSectionRadius_complex_ne z) (bookSouthAuthorAmbientSection_differentiableAt z)

/-- Genuine ambient pullback along the actual positive-real north lift
on the literal quotient, including its pole. -/
theorem bookNorthAuthorSection_actual_area (z u v : ℂ) :
    bookAuthorAmbientArea (fderiv ℝ bookNorthAuthorAmbientSection z u)
        (fderiv ℝ bookNorthAuthorAmbientSection z v) =
      bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea u v := by
  have h := bookAuthorNorth_full_kernel_pullback (bookNorthAuthorSection z)
    (bookSphereAuthorSectionRadius_complex_ne z) _ _
    (bookNorthAuthorSection_jet_in_actual_level z u) (bookNorthAuthorSection_jet_in_actual_level z v)
  rwa [bookNorthAuthorSection_chart,bookNorthAuthorSection_ratio_jet,
    bookNorthAuthorSection_ratio_jet] at h

/-- Genuine ambient pullback along the actual south lift. With the
conjugated horizontal south chart the sign is the same. -/
theorem bookSouthAuthorSection_actual_area (z u v : ℂ) :
    bookAuthorAmbientArea (fderiv ℝ bookSouthAuthorAmbientSection z u)
        (fderiv ℝ bookSouthAuthorAmbientSection z v) =
      bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea u v := by
  have h := bookAuthorSouth_full_kernel_pullback (bookSouthAuthorSection z)
    (bookSphereAuthorSectionRadius_complex_ne z) _ _
    (bookSouthAuthorSection_jet_in_actual_level z u) (bookSouthAuthorSection_jet_in_actual_level z v)
  rwa [bookSouthAuthorSection_chart,bookSouthAuthorSection_ratio_jet,
    bookSouthAuthorSection_ratio_jet] at h

#print axioms bookAuthorSectionRadius_differentiableAt
#print axioms bookNorthAuthorAmbientSection_differentiableAt
#print axioms bookSouthAuthorAmbientSection_differentiableAt
#print axioms bookNorthAuthorSection_jet_in_actual_level
#print axioms bookSouthAuthorSection_jet_in_actual_level
#print axioms bookNorthAuthorSection_ratio_jet
#print axioms bookSouthAuthorSection_ratio_jet
#print axioms bookNorthAuthorSection_actual_area
#print axioms bookSouthAuthorSection_actual_area
end CannasHarness.Chapter29LiteralBookAuthorSphereSectionArea
