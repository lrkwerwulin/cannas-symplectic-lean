import CannasHarness.Chapter19ActualKeplerFocusDirectrix

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped InnerProductSpace
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum CannasHarness.Chapter19ActualKeplerRungeLenz

theorem raw_Ch19_actual_affine_directrix_in_original_plane {L u : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (c : ℝ) :
    Module.finrank ℝ (actualKeplerDirectrixReadout L u).ker = 1 ∧
      {y : Position | y ∈ orbitPlane L ∧ ⟪u,y⟫_ℝ = c} =
        Set.range (fun z : (actualKeplerDirectrixReadout L u).ker => c • u + ((z.1 : orbitPlane L) : Position)) :=
  actualKeplerDirectrix_is_affine_line hL huP hu c

theorem raw_Ch19_actual_focal_distance_to_native_affine_line {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : 0 < actualKeplerEccentricity m κ (q t₀) (p t₀)) :
    let L := angularMomentum (q t₀) (p t₀)
    let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
    let u := e⁻¹ • actualKeplerEccentricityVector m κ (q t₀) (p t₀)
    let c := ‖L‖^2/(-(m*κ))/e
    0 < c ∧ ⟪u,q t⟫_ℝ < c ∧
      ∃ y : Position, y ∈ orbitPlane L ∧ ⟪u,y⟫_ℝ = c ∧ ‖q t‖ = e * dist y (q t) ∧
        ∀ z : Position, z ∈ orbitPlane L → ⟪u,z⟫_ℝ = c → dist y (q t) ≤ dist z (q t) := by
  have hF := actualKepler_focus_directrix_on_trajectory h hκ hs hc h₀ hL he
  have hT := hF.2.2.2 t ht
  exact ⟨hF.1,hT.2.2.1,_,hT.2.1.1,hT.2.1.2,hT.2.2.2.1,fun z hz hz' => hT.2.2.2.2 z ⟨hz,hz'⟩⟩

theorem raw_Ch19_actual_zero_eccentricity_centered_circle {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : actualKeplerEccentricity m κ (q t₀) (p t₀) = 0) :
    q t ∈ orbitPlane (angularMomentum (q t₀) (p t₀)) ∧
      ‖q t‖ = ‖angularMomentum (q t₀) (p t₀)‖^2/(-(m*κ)) :=
  (actualKepler_circle_of_zero_eccentricity h hκ hs hc h₀ hL he).2.2 t ht

theorem raw_Ch19_actual_energy_signs_of_eccentricity {m κ : ℝ}
    (hm : 0 < m) (hκ : κ < 0) {q : Position} (hq : q ≠ 0) (p : Position)
    (hL : angularMomentum q p ≠ 0) :
    let E := ‖p‖^2/(2*m)+κ/‖q‖
    let e := ‖(-(m*κ))⁻¹ • (angularMomentum p (angularMomentum q p) + ((m*κ)/‖q‖) • q)‖
    (E<0 ↔ e<1) ∧ (E=0 ↔ e=1) ∧ (0<E ↔ 1<e) :=
  actualKepler_energy_sign_classifies_eccentricity hm hκ hq p hL

#print axioms raw_Ch19_actual_affine_directrix_in_original_plane
#print axioms raw_Ch19_actual_focal_distance_to_native_affine_line
#print axioms raw_Ch19_actual_zero_eccentricity_centered_circle
#print axioms raw_Ch19_actual_energy_signs_of_eccentricity
