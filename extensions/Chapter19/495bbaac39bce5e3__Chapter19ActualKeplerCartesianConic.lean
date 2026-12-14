import CannasHarness.Chapter19ActualKeplerConicAxes
import CannasHarness.Chapter19ActualKeplerCartesianConicAlgebra

/-! Completed-square Cartesian equations in the actual oriented
axes of the original conserved plane. Only a containing locus,
not traversal or periodicity of the specific trajectory, is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.Chapter19ActualKeplerRungeLenz
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy

/-- Exact locus comparison in the true plane, for any point in it.
The left-cut inequality is present under the actual focal convention. -/
theorem actualKeplerCartesian_locus_iff_normalForms {L u q : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (hqP : q ∈ orbitPlane L)
    {b e : ℝ} (hb : 0<b) (he : 0<e) :
    let x := ⟪u,q⟫_ℝ
    let y := ⟪actualKeplerTransverseAxis L u,q⟫_ℝ
    ‖q‖+e*x=b ↔ actualKeplerStandardConic b e x y :=
  actualKeplerCartesian_focal_iff_normalForms hb he (norm_nonneg q)
    (actualKeplerAxis_norm_square hL huP hu hqP)

/-- Real phase points satisfy the explicit ellipse, parabola or
left-branch hyperbola equation according to the sign of their actual
constant Hamiltonian. Nothing asserts that every point is visited. -/
theorem actualKepler_noncollision_three_cartesian_conics {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : 0 < actualKeplerEccentricity m κ (q t₀) (p t₀)) :
    let L := angularMomentum (q t₀) (p t₀)
    let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
    let u := e⁻¹ • actualKeplerEccentricityVector m κ (q t₀) (p t₀)
    let v := actualKeplerTransverseAxis L u
    let b := actualKeplerSemilatus m κ L
    let H := phaseEnergy m κ (q t₀,p t₀)
    ‖u‖=1 ∧ ‖v‖=1 ∧ ⟪u,v⟫_ℝ=0 ∧
      ∀ t ∈ s,
        let x := ⟪u,q t⟫_ℝ
        let y := ⟪v,q t⟫_ℝ
        q t = x • u + y • v ∧ ‖q t‖+e*x=b ∧
        (H<0 → (1-e^2)*(x+b*e/(1-e^2))^2+y^2=b^2/(1-e^2)) ∧
        (H=0 → y^2=2*b*(b/2-x)) ∧
        (0<H → (e^2-1)*(x-b*e/(e^2-1))^2-y^2=b^2/(e^2-1) ∧ x≤b/(e+1)) := by
  let L := angularMomentum (q t₀) (p t₀)
  let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
  let W := actualKeplerEccentricityVector m κ (q t₀) (p t₀)
  let u := e⁻¹ • W
  let v := actualKeplerTransverseAxis L u
  let b := actualKeplerSemilatus m κ L
  have hF := actualKepler_focus_directrix_on_trajectory h hκ hs hc ht₀ hL he
  have hu : ‖u‖=1 := hF.2.1
  have huP : u∈orbitPlane L :=
    (orbitPlane L).smul_mem _ (actualKeplerEccentricityVector_mem_plane _ _ _ _)
  have hK : 0 < -(m*κ) := neg_pos.mpr (mul_neg_of_pos_of_neg h.mass_pos hκ)
  have hb : 0<b := div_pos (pow_pos (norm_pos_iff.mpr hL) 2) hK
  have hSigns := actualKepler_energy_sign_classifies_eccentricity h.mass_pos hκ
    (h.avoids_collision t₀ ht₀) (p t₀) hL
  refine ⟨hu,actualKeplerTransverseAxis_norm hL huP hu,actualKeplerTransverseAxis_orthogonal L u,?_⟩
  intro t ht
  let x := ⟪u,q t⟫_ℝ
  let y := ⟪v,q t⟫_ℝ
  have hx := ((actual_orbit_lies_in_fixed_plane h hs hc ht₀ hL).2 t ht).1
  have hnorm : ‖q t‖^2 = x^2+y^2 := actualKeplerAxis_norm_square hL huP hu hx
  have hmul : e*x = ⟪W,q t⟫_ℝ := by
    change e * ⟪e⁻¹ • W,q t⟫_ℝ = _
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ he.ne',one_mul]
  have hSigned : ‖q t‖+e*x=b := by
    rw [hmul]
    exact actualKeplerFocus_relation h hκ hs hc ht ht₀
  have hQ := (actualKeplerCartesian_signed_focus_iff hb (norm_nonneg (q t)) hnorm).1 hSigned
  refine ⟨actualKeplerAxis_coordinates_reconstruct hL huP hu hx,hSigned,?_,?_,?_⟩
  · intro hneg
    exact (actualKeplerCartesian_ellipse_iff he (hSigns.1.1 hneg)).1 hQ.2
  · intro hzero
    have hE : e=1 := hSigns.2.1.1 hzero
    have hpoly := hQ.2
    rw [hE] at hpoly
    exact (actualKeplerCartesian_parabola_iff b x y).1 hpoly
  · intro hpos
    exact ⟨(actualKeplerCartesian_hyperbola_iff (hSigns.2.2.1 hpos)).1 hQ.2,
      (actualKeplerCartesian_signed_iff_left_cut hb he (norm_nonneg (q t)) hnorm hQ.2).1 hQ.1⟩

#print axioms actualKeplerCartesian_locus_iff_normalForms
#print axioms actualKepler_noncollision_three_cartesian_conics
end CannasHarness.Chapter19ActualKeplerRungeLenz
