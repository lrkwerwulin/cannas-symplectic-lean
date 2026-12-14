import CannasHarness.Chapter29LiteralBookSphereOutwardArea
import Mathlib.Analysis.Normed.Module.Alternating.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Filter Function Complex Topology
open scoped ContDiff
namespace CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookSphereOutwardArea

/-- The actual overlap OPH, with its true source rather than the whole
plane. For distinct indices the existing sphere proof gives reciprocal. -/
def bookSphereAreaTransition (i j : Bool) : OpenPartialHomeomorph ℂ ℂ :=
  (bookSphereTwoCharts i).symm.trans (bookSphereTwoCharts j)

theorem bookSphereAreaTransition_mem_iff (i j : Bool) (z : ℂ) :
    z ∈ (bookSphereAreaTransition i j).source ↔
      (bookSphereTwoCharts i).symm z ∈ (bookSphereTwoCharts j).source := by
  rw [bookSphereAreaTransition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    bookSphereTwoCharts_target]
  simp

theorem bookSphereAreaTransition_self (i : Bool) :
    (bookSphereAreaTransition i i : ℂ → ℂ) = id := by
  funext z
  apply (bookSphereTwoCharts i).right_inv
  rw [bookSphereTwoCharts_target]
  exact mem_univ z

private theorem differentiableAt_of_reciprocal
    (T : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) (h : ∀ w : ℂ, w ≠ 0 → T w = w⁻¹) :
    DifferentiableAt ℝ T z := by
  have hd := ((hasFDerivAt_inv hz).restrictScalars ℝ).differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).eventually_mem hz] with w hw
  exact h w hw

theorem bookSphereAreaTransition_differentiableAt (i j : Bool) (z : ℂ)
    (hz : z ∈ (bookSphereAreaTransition i j).source) :
    DifferentiableAt ℝ (bookSphereAreaTransition i j) z := by
  cases i <;> cases j
  · rw [bookSphereAreaTransition_self]
    exact differentiableAt_id
  · apply differentiableAt_of_reciprocal _ z
    · exact (bookNorthSphereInverse_mem_south z).mp ((bookSphereAreaTransition_mem_iff _ _ _).mp hz)
    · exact bookSphereNorthToSouth_inv
  · apply differentiableAt_of_reciprocal _ z
    · exact (bookSouthSphereInverse_mem_north z).mp ((bookSphereAreaTransition_mem_iff _ _ _).mp hz)
    · exact bookSphereSouthToNorth_inv
  · rw [bookSphereAreaTransition_self]
    exact differentiableAt_id

/-- Both charts really parametrize the same ambient point on the
overlap, so the two Cartesian readouts are equal, not just isometric. -/
theorem bookSphereAreaTransition_cartesian_eq (i j : Bool) (z : ℂ)
    (hz : z ∈ (bookSphereAreaTransition i j).source) :
    bookSphereChartCartesian j (bookSphereAreaTransition i j z) =
      bookSphereChartCartesian i z := by
  exact congrArg bookSphereCartesian
    ((bookSphereTwoCharts j).left_inv ((bookSphereAreaTransition_mem_iff _ _ _).mp hz))

theorem bookSphereAreaTransition_cartesian_jet (i j : Bool) (z : ℂ)
    (hz : z ∈ (bookSphereAreaTransition i j).source) :
    fderiv ℝ (bookSphereChartCartesian i) z =
      (fderiv ℝ (bookSphereChartCartesian j) (bookSphereAreaTransition i j z)).comp
        (fderiv ℝ (bookSphereAreaTransition i j) z) := by
  have he : (bookSphereChartCartesian j ∘ bookSphereAreaTransition i j) =ᶠ[𝓝 z] bookSphereChartCartesian i := by
    filter_upwards [(bookSphereAreaTransition i j).open_source.eventually_mem hz] with w hw
    exact bookSphereAreaTransition_cartesian_eq i j w hw
  have hg : DifferentiableAt ℝ (bookSphereChartCartesian j) (bookSphereAreaTransition i j z) :=
    (bookSphereChartCartesian_contDiff j).differentiable (by simp) _
  have hf := bookSphereAreaTransition_differentiableAt i j z hz
  have hc := (hg.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [← he.fderiv_eq (𝕜 := ℝ)]
  exact hc

/-- Compatibility in the actual two charts is deduced from the
outward orientation of their COMMON Cartesian parametrization. -/
theorem bookSphereAreaTransition_actual_author_value (i j : Bool) (z : ℂ)
    (hz : z ∈ (bookSphereAreaTransition i j).source) (u v : ℂ) :
    bookAuthorSphereSignedCoefficient (bookSphereAreaTransition i j z) *
      bookAuthorPlaneArea (fderiv ℝ (bookSphereAreaTransition i j) z u)
        (fderiv ℝ (bookSphereAreaTransition i j) z v) =
      bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea u v := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  have hpt := bookSphereAreaTransition_cartesian_eq i j z hz
  have hjet (t : ℂ) :
      fderiv ℝ (bookSphereChartCartesian i) z t =
        fderiv ℝ (bookSphereChartCartesian j) (bookSphereAreaTransition i j z)
          (fderiv ℝ (bookSphereAreaTransition i j) z t) :=
    DFunLike.congr_fun (bookSphereAreaTransition_cartesian_jet i j z hz) t
  rw [← bookSphereChart_actual_outward_area j (bookSphereAreaTransition i j z)
    (fderiv ℝ (bookSphereAreaTransition i j) z u) (fderiv ℝ (bookSphereAreaTransition i j) z v),
    ← bookSphereChart_actual_outward_area i z u v,hpt,← hjet u,← hjet v]

/-- The real alternating area of the actual complex chart model. -/
def bookSpherePlaneAlternating : ℂ [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := bookAuthorPlaneArea (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [bookAuthorPlaneArea_dxdy,Complex.add_re,Complex.add_im] <;> ring
  map_update_smul' v i t x := by
    fin_cases i <;> simp [bookAuthorPlaneArea_dxdy,Complex.mul_re,Complex.mul_im,smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v i j he hij := by
    fin_cases i <;> fin_cases j <;> simp_all [bookAuthorPlaneArea_dxdy] <;> ring
  cont := by
    have h0 : Continuous (fun v : Fin 2 → ℂ => v 0) := continuous_apply 0
    have h1 : Continuous (fun v : Fin 2 → ℂ => v 1) := continuous_apply 1
    rw [show (fun v : Fin 2 → ℂ => bookAuthorPlaneArea (v 0) (v 1)) =
      fun v => (v 0).re*(v 1).im - (v 0).im*(v 1).re from
        funext fun v => bookAuthorPlaneArea_dxdy (v 0) (v 1)]
    exact ((Complex.continuous_re.comp h0).mul (Complex.continuous_im.comp h1)).sub
      ((Complex.continuous_im.comp h0).mul (Complex.continuous_re.comp h1))

def bookSphereLocalAlternating (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  bookAuthorSphereSignedCoefficient z • bookSpherePlaneAlternating

theorem bookSphereLocalAlternating_apply (z : ℂ) (v : Fin 2 → ℂ) :
    bookSphereLocalAlternating z v = bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea (v 0) (v 1) :=
  rfl

theorem bookSphereLocalAlternating_contDiff : ContDiff ℝ ∞ bookSphereLocalAlternating := by
  letI : IsBoundedSMul ℝ (ℂ [⋀^Fin 2]→L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := ℂ [⋀^Fin 2]→L[ℝ] ℝ)
  have h : (fun z : ℂ => (2*Real.pi)⁻¹ * (bookSphereInvScale z)^2) =
      bookAuthorSphereSignedCoefficient := by
    funext z
    rw [bookSphereInvScale_sq_matches_author,← mul_assoc,inv_mul_cancel₀
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero),one_mul]
  have hc : ContDiff ℝ ∞ bookAuthorSphereSignedCoefficient := by
    rw [← h]
    exact contDiff_const.mul (bookSphereScale_contDiff.pow 2)
  exact hc.smul contDiff_const

theorem bookSphereAreaTransition_actual_tensor (i j : Bool) (z : ℂ)
    (hz : z ∈ (bookSphereAreaTransition i j).source) :
    (bookSphereLocalAlternating (bookSphereAreaTransition i j z)).compContinuousLinearMap
        (fderiv ℝ (bookSphereAreaTransition i j) z) =
      bookSphereLocalAlternating z := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    bookSphereLocalAlternating_apply,Function.comp_apply]
  exact bookSphereAreaTransition_actual_author_value i j z hz (v 0) (v 1)

theorem bookSphereLocalAlternating_nondegenerate (z u : ℂ)
    (h : ∀ v : ℂ, bookSphereLocalAlternating z ![u,v] = 0) : u = 0 := by
  have he := h (u * Complex.I)
  change bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea u (u * Complex.I) = 0 at he
  have hp := (bookAuthorSphereSignedCoefficient_pos z).ne'
  have e : bookAuthorPlaneArea u (u*Complex.I) = Complex.normSq u := by
    rw [bookAuthorPlaneArea_dxdy,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
    ring
  rw [e] at he
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp)

#print axioms bookSphereAreaTransition_mem_iff
#print axioms bookSphereAreaTransition_differentiableAt
#print axioms bookSphereAreaTransition_cartesian_eq
#print axioms bookSphereAreaTransition_cartesian_jet
#print axioms bookSphereAreaTransition_actual_author_value
#print axioms bookSpherePlaneAlternating
#print axioms bookSphereLocalAlternating_contDiff
#print axioms bookSphereAreaTransition_actual_tensor
#print axioms bookSphereLocalAlternating_nondegenerate
end CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
