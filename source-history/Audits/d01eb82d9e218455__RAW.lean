import CannasHarness.Chapter19ActualKeplerCartesianConic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped InnerProductSpace
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum CannasHarness.Chapter19ActualKeplerRungeLenz

theorem raw_Ch19_actual_Cartesian_loci_and_branch {L u q : Position}
    (hL : L ≠ 0) (huP : ⟪L,u⟫_ℝ=0) (hu : ‖u‖=1) (hqP : ⟪L,q⟫_ℝ=0)
    {b e : ℝ} (hb : 0<b) (he : 0<e) :
    let x := ⟪u,q⟫_ℝ
    let y := ⟪‖L‖⁻¹ • angularMomentum L u,q⟫_ℝ
    ‖q‖+e*x=b ↔
      (e<1 ∧ (1-e^2)*(x+b*e/(1-e^2))^2+y^2=b^2/(1-e^2)) ∨
      (e=1 ∧ y^2=2*b*(b/2-x)) ∨
      (1<e ∧ (e^2-1)*(x-b*e/(e^2-1))^2-y^2=b^2/(e^2-1) ∧ x≤b/(e+1)) :=
  actualKeplerCartesian_locus_iff_normalForms hL ((orbitPlane_membership L u).2 huP) hu
    ((orbitPlane_membership L q).2 hqP) hb he

theorem raw_Ch19_opposite_hyperbola_branch_not_original_focus {b e r x y : ℝ}
    (he : 1<e) (hb : 0<b) (hr : 0≤r) (hrr : r^2=x^2+y^2)
    (hEq : (e^2-1)*(x-b*e/(e^2-1))^2-y^2=b^2/(e^2-1)) :
    b-e*x≤0 ↔ b/(e-1)≤x :=
  actualKeplerCartesian_right_branch_cut hb he hr hrr ((actualKeplerCartesian_hyperbola_iff he).2 hEq)

theorem raw_Ch19_original_positive_energy_has_only_left_hyperbola {m κ : ℝ}
    {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : 0 < actualKeplerEccentricity m κ (q t₀) (p t₀))
    (hH : 0 < ‖p t₀‖^2/(2*m)+κ/‖q t₀‖) :
    let L := angularMomentum (q t₀) (p t₀)
    let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
    let u := e⁻¹ • actualKeplerEccentricityVector m κ (q t₀) (p t₀)
    let b := ‖L‖^2/(-(m*κ))
    let x := ⟪u,q t⟫_ℝ
    let y := ⟪‖L‖⁻¹ • angularMomentum L u,q t⟫_ℝ
    (e^2-1)*(x-b*e/(e^2-1))^2-y^2=b^2/(e^2-1) ∧ x≤b/(e+1) :=
  ((actualKepler_noncollision_three_cartesian_conics h hκ hs hc h₀ hL he).2.2.2 t ht).2.2.2.2 hH

theorem raw_Ch19_original_negative_or_zero_energy_cartesian_equations {m κ : ℝ}
    {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : 0 < actualKeplerEccentricity m κ (q t₀) (p t₀)) :
    let L := angularMomentum (q t₀) (p t₀)
    let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
    let u := e⁻¹ • actualKeplerEccentricityVector m κ (q t₀) (p t₀)
    let b := ‖L‖^2/(-(m*κ))
    let x := ⟪u,q t⟫_ℝ
    let y := ⟪‖L‖⁻¹ • angularMomentum L u,q t⟫_ℝ
    let H := ‖p t₀‖^2/(2*m)+κ/‖q t₀‖
    (H<0 → (1-e^2)*(x+b*e/(1-e^2))^2+y^2=b^2/(1-e^2)) ∧
      (H=0 → y^2=2*b*(b/2-x)) := by
  have hC := (actualKepler_noncollision_three_cartesian_conics h hκ hs hc h₀ hL he).2.2.2 t ht
  exact ⟨hC.2.2.1,hC.2.2.2.1⟩

/-- At zero angular momentum eccentricity one does not license a
parabola: the claimed two-dimensional frame has collapsed. -/
theorem raw_Ch19_zero_angular_momentum_is_degenerate_even_at_eccentricity_one {m κ : ℝ}
    (hm : m ≠ 0) (hκ : κ ≠ 0) {q : Position} (hq : q ≠ 0) (p u : Position)
    (hL : angularMomentum q p = 0) :
    actualKeplerEccentricity m κ q p = 1 ∧
      orbitPlane (angularMomentum q p) = ⊤ ∧ actualKeplerTransverseAxis (angularMomentum q p) u = 0 := by
  have hs := actualKeplerEccentricity_sq hm hκ hq p
  have hs' : actualKeplerEccentricity m κ q p ^ 2 = (1:ℝ)^2 := by
    simpa only [hL,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,add_zero,one_pow] using hs
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hs',?_,?_⟩
  · rw [hL]
    ext x
    rw [orbitPlane_membership]
    simp
  · rw [hL,actualKeplerTransverseAxis,norm_zero,inv_zero,zero_smul]

theorem raw_Ch19_zero_eccentricity_circle_without_focal_axes {m κ : ℝ}
    {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : actualKeplerEccentricity m κ (q t₀) (p t₀) = 0) :
    (actualKeplerEccentricity m κ (q t₀) (p t₀))⁻¹ •
        actualKeplerEccentricityVector m κ (q t₀) (p t₀) = 0 ∧
    q t ∈ orbitPlane (angularMomentum (q t₀) (p t₀)) ∧
      ‖q t‖ = ‖angularMomentum (q t₀) (p t₀)‖^2/(-(m*κ)) := by
  constructor
  · rw [he,inv_zero,zero_smul]
  · exact (actualKepler_circle_of_zero_eccentricity h hκ hs hc h₀ hL he).2.2 t ht

#print axioms raw_Ch19_actual_Cartesian_loci_and_branch
#print axioms raw_Ch19_opposite_hyperbola_branch_not_original_focus
#print axioms raw_Ch19_original_positive_energy_has_only_left_hyperbola
#print axioms raw_Ch19_original_negative_or_zero_energy_cartesian_equations
#print axioms raw_Ch19_zero_angular_momentum_is_degenerate_even_at_eccentricity_one
#print axioms raw_Ch19_zero_eccentricity_circle_without_focal_axes
