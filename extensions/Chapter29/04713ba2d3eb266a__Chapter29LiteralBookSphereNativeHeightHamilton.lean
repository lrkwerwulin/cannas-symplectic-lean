import CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology Complex ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₃" => 𝓘(ℝ,BookCartesian3)

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold

theorem bookSphereHeight_literal_residual_moment (w : BookAuthorIntervalLevel) :
    bookSphereHeight (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) =
      bookAuthorAmbientMoment w.val 1 := by
  rw [bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorLevelSphere_height,
    bookAuthorLevelMoment_factor]
  rfl

/-- The ambient determinant is the direct geometric Hamilton pairing:
for the actual tangent condition the radial term vanishes. -/
theorem bookSphereOutward_period_generator_pairing (p : BookRoundSphere) (v : TangentSpace I₂ p) :
    bookOutwardCartesianArea (bookSphereCartesian p) (bookSphereClockCartesianVelocity p)
      (mfderiv I₂ I₃ bookSphereCartesian p v) =
      (2*Real.pi) * (mfderiv I₂ I₃ bookSphereCartesian p v) 2 := by
  let P := bookSphereCartesian p
  let V := mfderiv I₂ I₃ bookSphereCartesian p v
  have hUnit : bookSphereCartesianEnergy P = 1 :=
    bookSphereCartesianEnergy_unit p
  have hTan : bookSphereCartesianDot P V = 0 :=
    bookSphereNativeCartesian_tangent p v
  change bookOutwardCartesianArea P ![-(2*Real.pi) * P 1,(2*Real.pi) * P 0,0] V = _
  calc
    _ = (2*Real.pi) * (bookSphereCartesianEnergy P * V 2 - P 2 * bookSphereCartesianDot P V) := by
      simp only [bookOutwardCartesianArea,bookSphereCartesianEnergy,bookSphereCartesianDot,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
      ring
    _ = _ := by rw [hUnit,hTan]; ring

/-- Literal Hamiltonian sign of the original printed negative-square
moment: the contraction in the FIRST slot is plus dh. The action is
the actual original residual period-one clock, with no radian rescaling. -/
theorem bookSphereNativeHeight_hamiltonian (p : BookRoundSphere) (v : TangentSpace I₂ p) :
    bookSphereNativeAuthorArea p ![bookSpherePeriodGenerator p,v] =
      mfderiv I₂ I₁ bookSphereHeight p v := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  rw [bookSphereNativeAuthorArea_matches_round_outward,bookSphereNativeGenerator_cartesian,
    bookSphereOutward_period_generator_pairing,bookPhysicalHeight_mfderiv]

theorem bookSphereRealRotation_fixed_axis (t : ℝ) (p : BookRoundSphere)
    (hp : bookSphereHorizontal p = 0) : bookSphereRealRotation t p = p := by
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereRealRotation_horizontal,hp,mul_zero]
  · exact bookSphereRealRotation_height t p

theorem bookSpherePeriodGenerator_zero_axis (p : BookRoundSphere) (hp : bookSphereHorizontal p = 0) :
    bookSpherePeriodGenerator p = 0 := by
  have h : (fun t : ℝ => bookSphereRealRotation t p) = fun _ : ℝ => p :=
    funext (fun t => bookSphereRealRotation_fixed_axis t p hp)
  rw [bookSpherePeriodGenerator,h,mfderiv_const]
  rfl

theorem bookSpherePhysicalHeight_critical_axis (p : BookRoundSphere) (hp : bookSphereHorizontal p = 0)
    (v : TangentSpace I₂ p) : mfderiv I₂ I₁ bookSphereHeight p v = 0 := by
  have h := bookSphereNativeHeight_hamiltonian p v
  rw [bookSpherePeriodGenerator_zero_axis p hp] at h
  rw [← h]
  exact (bookSphereNativeAuthorArea p).toAlternatingMap.map_coord_zero (i := 0) rfl

theorem bookSphereAxisPoleHorizontal :
    bookSphereHorizontal bookNorthSpherePole = 0 ∧ bookSphereHorizontal bookSouthSpherePole = 0 :=
  ⟨bookSpherePoint_horizontal 0 1 _,bookSpherePoint_horizontal 0 (-1) _⟩

theorem bookSphereBothPoles_fixed_and_critical :
    (∀ t : ℝ, bookSphereRealRotation t bookNorthSpherePole = bookNorthSpherePole ∧
      bookSphereRealRotation t bookSouthSpherePole = bookSouthSpherePole) ∧
    (bookSpherePeriodGenerator bookNorthSpherePole = 0 ∧ bookSpherePeriodGenerator bookSouthSpherePole = 0) ∧
    ((∀ v : TangentSpace I₂ bookNorthSpherePole,
      mfderiv I₂ I₁ bookSphereHeight bookNorthSpherePole v = 0) ∧
     (∀ v : TangentSpace I₂ bookSouthSpherePole,
      mfderiv I₂ I₁ bookSphereHeight bookSouthSpherePole v = 0)) :=
  ⟨fun t => ⟨bookSphereRealRotation_fixed_axis t _ bookSphereAxisPoleHorizontal.1,
             bookSphereRealRotation_fixed_axis t _ bookSphereAxisPoleHorizontal.2⟩,
    ⟨bookSpherePeriodGenerator_zero_axis _ bookSphereAxisPoleHorizontal.1,
     bookSpherePeriodGenerator_zero_axis _ bookSphereAxisPoleHorizontal.2⟩,
    ⟨bookSpherePhysicalHeight_critical_axis _ bookSphereAxisPoleHorizontal.1,
     bookSpherePhysicalHeight_critical_axis _ bookSphereAxisPoleHorizontal.2⟩⟩

#print axioms bookSphereHeight_literal_residual_moment
#print axioms bookSphereOutward_period_generator_pairing
#print axioms bookSphereNativeHeight_hamiltonian
#print axioms bookSphereRealRotation_fixed_axis
#print axioms bookSpherePeriodGenerator_zero_axis
#print axioms bookSpherePhysicalHeight_critical_axis
#print axioms bookSphereBothPoles_fixed_and_critical
end CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton
