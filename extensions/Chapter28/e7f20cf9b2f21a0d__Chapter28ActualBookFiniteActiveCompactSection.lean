import CannasHarness.Chapter28ActualBookFiniteActiveHeight

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteActiveCompactSection
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter28ActualBookFiniteActiveHeight

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "C" => actualBookActiveDirectionCone
local notation "H" => actualBookFiniteActiveHeight

private theorem normalize_cone_to_unit {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    {d : V} (hd : d ∈ C A q) (hn : d ≠ 0) :
    (‖d‖)⁻¹ • d ∈ C A q ∩ Metric.sphere (0 : V) 1 := by
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hn
  refine ⟨actualBookActiveCone_nonnegative_smul A q hd (inv_nonneg.mpr hnorm.le),?_⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hnorm.le),inv_mul_cancel₀ hnorm.ne']

/-- Actual finite active height is uniformly coercive at a true
vertex, from its real unit section. The original Q itself is not
assumed compact in this assertion. The zero cone is also covered. -/
theorem actualBookFiniteActiveHeight_coercive {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    (hq : q ∈ bookQ.extremePoints ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ C A q, ε * ‖d‖ ≤ H A q d := by
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective
    (actualBookMomentCoordinates n).toLinearEquiv.toLinearMap (actualBookMomentCoordinates n).injective
  let S := C A q ∩ Metric.sphere (0 : V) 1
  have hSc : IsCompact S := by
    change IsCompact (C A q ∩ Metric.sphere (0 : V) 1)
    rw [inter_comm]
    exact (isCompact_sphere (0 : V) 1).inter_right (actualBookActiveCone_isClosed A q)
  by_cases hne : S.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hSc.exists_isMinOn hne (H A q).continuous.continuousOn
    have hu0 : u ≠ 0 := by
      intro huZ
      have h := hu.2
      rw [huZ,Metric.mem_sphere,dist_self] at h
      norm_num at h
    have hpos := actualBookFiniteActiveHeight_pos A q hq hu.1 hu0
    refine ⟨H A q u,hpos,fun d hd ↦ ?_⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    have hNorm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hh := isMinOn_iff.mp hmin ((‖d‖)⁻¹ • d) (normalize_cone_to_unit A q hd hd0)
    rw [map_smul,smul_eq_mul] at hh
    calc
      H A q u * ‖d‖ ≤ ((‖d‖)⁻¹ * H A q d) * ‖d‖ := mul_le_mul_of_nonneg_right hh hNorm.le
      _ = H A q d := by rw [mul_comm ((‖d‖)⁻¹ * H A q d) ‖d‖,←mul_assoc,mul_inv_cancel₀ hNorm.ne',one_mul]
  · refine ⟨1,by norm_num,fun d hd ↦ ?_⟩
    have hd0 : d = 0 := by
      by_contra hn
      exact hne ⟨_,normalize_cone_to_unit A q hd hn⟩
    simp [hd0]

/-- Height-one slice of the actual finite active radial cone. -/
def actualBookFiniteActiveSection {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : Set V :=
  C A q ∩ {d | H A q d = 1}

local notation "T" => actualBookFiniteActiveSection

theorem actualBookFiniteActiveSection_convex {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : Convex ℝ (T A q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(actualBookActiveCone_convex A q) hx.1 hy.1 ha hb hab,?_⟩
  change H A q (a • x + b • y) = 1
  rw [map_add,map_smul,map_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]

theorem actualBookFiniteActiveSection_compact {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    (hq : q ∈ bookQ.extremePoints ℝ) : IsCompact (T A q) := by
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective
    (actualBookMomentCoordinates n).toLinearEquiv.toLinearMap (actualBookMomentCoordinates n).injective
  obtain ⟨ε,hε,hBound⟩ := actualBookFiniteActiveHeight_coercive A q hq
  apply (isCompact_closedBall (0 : V) (1/ε)).of_isClosed_subset
    ((actualBookActiveCone_isClosed A q).inter (isClosed_eq (H A q).continuous continuous_const))
  intro d hd
  have hh := hBound d hd.1
  rw [hd.2] at hh
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (le_div_iff₀ hε).mpr
  simpa only [mul_comm] using hh

/-- Every nonzero actual feasible direction has a canonical
normalization on this actual compact slice, with no guessed scale. -/
theorem actualBookFiniteActiveSection_normalize {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    (hq : q ∈ bookQ.extremePoints ℝ) {d : V} (hd : d ∈ C A q) (hn : d ≠ 0) :
    (H A q d)⁻¹ • d ∈ T A q ∧ d = H A q d • ((H A q d)⁻¹ • d) := by
  have hPos := actualBookFiniteActiveHeight_pos A q hq hd hn
  refine ⟨⟨actualBookActiveCone_nonnegative_smul A q hd (inv_nonneg.mpr hPos.le),?_⟩,?_⟩
  · change H A q ((H A q d)⁻¹ • d) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hPos.ne']
  · rw [smul_smul,mul_inv_cancel₀ hPos.ne',one_smul]

#print axioms actualBookFiniteActiveHeight_coercive
#print axioms actualBookFiniteActiveSection_convex
#print axioms actualBookFiniteActiveSection_compact
#print axioms actualBookFiniteActiveSection_normalize
end CannasHarness.Chapter28ActualBookFiniteActiveCompactSection
