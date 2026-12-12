import CannasHarness.Chapter11ViterboActualCylinderBrouwer
import CannasHarness.Chapter11ViterboActualFrechetBoundaryMinimax

/-! A bounded, negative-boundary genuine cylinder plus its Brouwer
link yields a strictly positive critical level of an actual smooth
functional under its Fréchet Palais–Smale condition. The cylinder
radius is picked, not postulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology Metric
open scoped RealInnerProductSpace NNReal ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualCylindricalMinimax
open Ch11ViterboActualCylinderClamp Ch11ViterboActualCylindricalLink
open Ch11ViterboActualCylinderBrouwer Ch11ViterboActualFrechetBoundaryMinimax
open Ch11ViterboActualReducedLipschitzPS
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem actual_viterbo_negative_boundary_positive_sphere_critical
    (W : Submodule ℝ X) [W.HasOrthogonalProjection] [FiniteDimensional ℝ W]
    (e : X) (he : e∈Wᗮ) (heN : ‖e‖=1) (f : X→ℝ)
    (hf : ContDiff ℝ 1 f) {B : ℝ≥0} (hLip : LipschitzWith B (fderiv ℝ f))
    (hPS : ActualViterboFrechetPS f) {r β c : ℝ} (hr : 0<r) (hb : 0<β) (hc : 0<c)
    (A : ℝ) (h0 : ∀ w : W,f w≤0) (hMinus : ∀ (w : W) (t : ℝ),f ((w:X)+t•e)≤A-c*‖(w:X)+t•e‖^2)
    (hPlus : ∀ v∈Wᗮ,‖v‖=r→β≤f v) :
    ∃ x : X,fderiv ℝ f x=0 ∧ β≤f x := by
  let R := max (r+1) (max 1 (A/c))
  have hRr : r<R := (lt_add_of_pos_right r zero_lt_one).trans_le (le_max_left _ _)
  have hR : 0<R := hr.trans hRr
  have hR1 : 1≤R := (le_max_left (1:ℝ) (A/c)).trans (le_max_right _ _)
  have hR2 : R≤R^2 := by nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hRA : A≤c*R^2 := by
    have hmin : A/c≤R := (le_max_right (1:ℝ) (A/c)).trans (le_max_right _ _)
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp (hmin.trans hR2)
  let Q := ↥(actualViterboCylinder (W:=W) R)
  have hQ : IsCompact (actualViterboCylinder (W:=W) R) :=
    (isCompact_closedBall (0:W) R).prod isCompact_Icc
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  letI : Nonempty Q := ⟨⟨(0,0),mem_closedBall_self hR.le,left_mem_Icc.mpr hR.le⟩⟩
  let g₀ := actualViterboCylinderInclusion W e R
  let A₀ := actualViterboCylinderBoundary (W:=W) R
  have hBoundary : ∀ z∈A₀,f (g₀ z)≤0 := by
    intro z hz
    let w := z.val.1
    let t := z.val.2
    change f ((w:X)+t•e)≤0
    change ‖w‖=R ∨ t=0 ∨ t=R at hz
    have hOrt : ⟪(w:X),t•e⟫=0 :=
      Submodule.inner_right_of_mem_orthogonal w.property (Wᗮ.smul_mem _ he)
    have hSq : ‖(w:X)+t•e‖^2=‖w‖^2+t^2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w:X) (t•e) hOrt
      simp only [←pow_two,norm_smul,heN,mul_one,Real.norm_eq_abs,sq_abs] at h
      exact h
    have hSide (h : R^2≤‖w‖^2+t^2) : f ((w:X)+t•e)≤0 := by
      have hM := hMinus w t
      rw [hSq] at hM
      have hh := mul_le_mul_of_nonneg_left h hc.le
      linarith only [hM,hh,hRA]
    rcases hz with hw|ht|ht
    · exact hSide (by rw [hw]; linarith only [sq_nonneg t])
    · rw [ht,zero_smul,add_zero]
      exact h0 w
    · exact hSide (by rw [ht]; linarith only [sq_nonneg ‖w‖])
  have hLink : ∀ g : C(Q,X),EqOn g g₀ A₀→∃ z : Q,β≤f (g z) := by
    intro g hg
    obtain ⟨z,hz,hzN⟩ := actual_viterbo_half_cylinder_links_orthogonal_sphere W e he heN
      R r hr hRr g hg
    exact ⟨z,hPlus (g z) hz hzN⟩
  obtain ⟨x,hx,hVal,_⟩ := actual_viterbo_frechet_boundary_minimax_critical f hf hLip hPS
    g₀ A₀ 0 β hb hBoundary hLink
  exact ⟨x,hx,hVal⟩

#print axioms actual_viterbo_negative_boundary_positive_sphere_critical
end CannasHarness.Smooth.Ch11ViterboActualCylindricalMinimax

