import CannasHarness.Chapter11HoferActualMobiusBoundaryContraction

/-! Three genuinely separated target marks and one actual modulus
threshold for the unnormalized boundary trace prevent the Möbius
center from approaching the boundary. This supplies a conditional
gauge estimate, not a modulus for the original Bishop sequence. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace CannasHarness.Smooth.Ch11HoferActualSeparatedMarks

theorem actual_hofer_three_marks_at_least_two_away {κ : ℝ} (marks : Fin 3 → ℂ) (u : ℂ)
    (hSep : ∀ ⦃i j : Fin 3⦄, i ≠ j → κ ≤ ‖marks i - marks j‖) :
    ∃ i j : Fin 3, i ≠ j ∧ κ/2 ≤ ‖marks i-u‖ ∧ κ/2 ≤ ‖marks j-u‖ := by
  have hT (i j : Fin 3) : ‖marks i - marks j‖ ≤ ‖marks i-u‖ + ‖marks j-u‖ := by
    calc
      _ = ‖(marks i-u)-(marks j-u)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  by_cases h0 : κ/2 ≤ ‖marks 0-u‖
  · by_cases h1 : κ/2 ≤ ‖marks 1-u‖
    · exact ⟨0,1,by decide,h0,h1⟩
    · have h2 : κ/2 ≤ ‖marks 2-u‖ := by
        by_contra! h
        have h12 := hSep (show (1 : Fin 3) ≠ 2 by decide)
        linarith only [lt_of_not_ge h1,h,hT 1 2,h12]
      exact ⟨0,2,by decide,h0,h2⟩
  · have hfar (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : κ/2 ≤ ‖marks j-u‖ := by
      by_contra! h
      linarith only [lt_of_not_ge h0,h,hT 0 j,hSep hj]
    exact ⟨1,2,by decide,hfar 1 (by decide),hfar 2 (by decide)⟩

theorem actual_hofer_two_of_three_mobius_images_quantitatively_collapse
    {ρ κ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hκ : 0 < κ)
    {u η : ℂ} (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (marks : Fin 3 → ℂ) (hM : ∀ i, marks i ∈ actualHoferSourceCircle)
    (hSep : ∀ ⦃i j : Fin 3⦄, i ≠ j → κ ≤ ‖marks i - marks j‖)
    (hε : 1-ρ ≤ κ/4) :
    ∃ i j : Fin 3, i ≠ j ∧
      ‖actualHoferBoundaryFraction ρ u η (marks i) -
        actualHoferBoundaryFraction ρ u η (marks j)‖ ≤ 16*(1-ρ)/κ := by
  obtain ⟨i,j,hij,hi,hj⟩ := actual_hofer_three_marks_at_least_two_away marks u hSep
  have hδ : 0 < κ/2 := by positivity
  have hε' : 1-ρ ≤ (κ/2)/2 := by linarith only [hε]
  have hI := actual_hofer_fraction_collapses_far_from_pole h0 h1 hu hη (hM i) hδ hi hε'
  have hJ := actual_hofer_fraction_collapses_far_from_pole h0 h1 hu hη (hM j) hδ hj hε'
  let F := actualHoferBoundaryFraction ρ u η
  refine ⟨i,j,hij,?_⟩
  calc
    ‖F (marks i)-F (marks j)‖ = ‖(F (marks i)+η*u)-(F (marks j)+η*u)‖ := by
      congr 1
      ring
    _ ≤ ‖F (marks i)+η*u‖ + ‖F (marks j)+η*u‖ := norm_sub_le _ _
    _ ≤ 4*(1-ρ)/(κ/2) + 4*(1-ρ)/(κ/2) := add_le_add hI hJ
    _ = _ := by ring

def actualHoferGaugeMargin (κ r : ℝ) : ℝ := min (κ/4) (κ*r/16)

theorem actual_hofer_gauge_margin_positive {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < actualHoferGaugeMargin κ r := by
  unfold actualHoferGaugeMargin
  exact lt_min (by positivity) (by positivity)

theorem actual_hofer_separated_target_marks_force_mobius_compact_margin
    {M : Type*} [PseudoMetricSpace M] {ρ κ r δ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hκ : 0 < κ)
    {u η : ℂ} (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (marks : Fin 3 → ℂ) (hM : ∀ i, marks i ∈ actualHoferSourceCircle)
    (hSep : ∀ ⦃i j : Fin 3⦄, i ≠ j → κ ≤ ‖marks i - marks j‖)
    (f : ℂ → M)
    (hMod : ∀ v ∈ actualHoferSourceCircle, ∀ w ∈ actualHoferSourceCircle,
      ‖v-w‖ < r → dist (f v) (f w) < δ)
    (hTarget : ∀ ⦃i j : Fin 3⦄, i ≠ j → δ ≤
      dist (f (actualHoferBoundaryFraction ρ u η (marks i)))
        (f (actualHoferBoundaryFraction ρ u η (marks j)))) :
    actualHoferGaugeMargin κ r ≤ 1-ρ := by
  by_contra! h
  have h4 := h.trans_le (min_le_left (κ/4) (κ*r/16))
  have h16 := h.trans_le (min_le_right (κ/4) (κ*r/16))
  obtain ⟨i,j,hij,hBound⟩ := actual_hofer_two_of_three_mobius_images_quantitatively_collapse
    h0 h1 hκ hu hη marks hM hSep h4.le
  have hStrict : 16*(1-ρ)/κ < r := (div_lt_iff₀ hκ).2 (by linarith only [h16])
  have hN := hMod _ (actual_hofer_boundary_fraction_maps_true_circle h0 h1 hu hη (hM i))
    _ (actual_hofer_boundary_fraction_maps_true_circle h0 h1 hu hη (hM j))
    (hBound.trans_lt hStrict)
  exact (not_lt_of_ge (hTarget hij)) hN

#print axioms actual_hofer_three_marks_at_least_two_away
#print axioms actual_hofer_two_of_three_mobius_images_quantitatively_collapse
#print axioms actual_hofer_gauge_margin_positive
#print axioms actual_hofer_separated_target_marks_force_mobius_compact_margin

end CannasHarness.Smooth.Ch11HoferActualSeparatedMarks
