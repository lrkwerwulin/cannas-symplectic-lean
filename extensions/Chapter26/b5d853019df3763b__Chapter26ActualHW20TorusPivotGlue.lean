import CannasHarness.Chapter26ActualHW20PivotTransition
import CannasHarness.Chapter26ActualHW20ProjectiveTorusMoment

/-! The genuine coordinate torus acts compatibly on every two-pivot
overlap, not merely along a near-zero path. Its actual native fundamental
vectors and (uncentered and centered) moment covectors therefore match
through the exact change of affine chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Function Set Complex ContinuousLinearMap
open scoped Topology Manifold ContDiff
open scoped CannasHarness.Smooth.Ch25HW19Weights
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Weights CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "T" => (N → Circle)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "E" => EuclideanSpace ℂ N
local notation "B" => CircleProductModel N

/-- Full group-level commutation for the literal diagonal torus. A point
in the true two-pivot overlap remains there under every unit phase vector. -/
theorem bookPivotTransition_torus_group (i j : N) (g : T) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    (bookProjectiveTorusAction i).action g w ∈ bookPivotTransitionDomain i j ∧
    bookPivotTransition i j ((bookProjectiveTorusAction i).action g w) =
      (bookProjectiveTorusAction j).action g (bookPivotTransition i j w) := by
  let z : E := bookChartRep i w
  let y : E := WithLp.toLp 2 (actualWeightedLinear (fun _ : N => (1:ℤ)) g (WithLp.ofLp z))
  have hI : y i ≠ 0 := bookProjectiveTorus_homogeneous_stays i g z (bookChartRep_pivot_ne i w)
  have hJ : y j ≠ 0 := bookProjectiveTorus_homogeneous_stays j g z hw
  have hq : bookDehomog i y = (bookProjectiveTorusAction i).action g w := by
    have gg := bookProjectiveTorusAction_matches_homogeneous i g z
    change bookDehomog i y = (bookProjectiveTorusAction i).action g (bookDehomog i (bookChartRep i w)) at gg
    rwa [bookDehomog_chartRep] at gg
  rw [← hq]
  exact ⟨(bookPivotTransition_mem_on_ray i j y hI).mpr hJ,
    (bookPivotTransition_on_ray i j y hI hJ).trans (bookProjectiveTorusAction_matches_homogeneous j g z)⟩

theorem bookProjectiveTorusAngleOrbit_zero (i : N) (a : N → ℝ) (w : A) :
    bookProjectiveTorusAngleOrbit i a w 0 = w := by
  rw [bookProjectiveTorusAngleOrbit,bookProjectiveTorusAngle_zero,SmoothAction.one]

theorem bookPivotTransition_torus_angle_generator (i j : N) (a : N → ℝ) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookPivotTransition i j) w (deriv (bookProjectiveTorusAngleOrbit i a w) 0) =
      deriv (bookProjectiveTorusAngleOrbit j a (bookPivotTransition i j w)) 0 := by
  have hT : DifferentiableAt ℝ (bookPivotTransition i j) w :=
    ((bookPivotTransition_hasFDerivAt_complex i j w hw).restrictScalars ℝ).differentiableAt
  have hT' : HasFDerivAt (bookPivotTransition i j) (fderiv ℝ (bookPivotTransition i j) w)
      (bookProjectiveTorusAngleOrbit i a w 0) := by
    rw [bookProjectiveTorusAngleOrbit_zero]
    exact hT.hasFDerivAt
  have hO : HasDerivAt (bookProjectiveTorusAngleOrbit i a w)
      (deriv (bookProjectiveTorusAngleOrbit i a w) 0) 0 :=
    (bookProjectiveTorusAngleOrbit_hasDerivAt i a w).differentiableAt.hasDerivAt
  have he : bookProjectiveTorusAngleOrbit j a (bookPivotTransition i j w) =ᶠ[𝓝 (0:ℝ)]
      bookPivotTransition i j ∘ bookProjectiveTorusAngleOrbit i a w :=
    Filter.Eventually.of_forall fun t =>
      (bookPivotTransition_torus_group i j (bookProjectiveTorusAngle a t) w hw).2.symm
  exact (((hT'.comp_hasDerivAt 0 hO).congr_of_eventuallyEq he).deriv).symm

private theorem bookProjectiveTorus_fundamental_as_angle_deriv (i : N) (X : B) (w : A) :
    (bookProjectiveTorusAction i).fundamental X w =
      deriv (bookProjectiveTorusAngleOrbit i (actualBookRadianCoords N X) w) 0 :=
  (bookProjectiveTorus_fundamental i X w).trans
    (bookProjectiveTorusAngleOrbit_hasDerivAt i (actualBookRadianCoords N X) w).deriv.symm

/-- All actual native torus tangent vectors transform by the real
differential of the literal overlap map. -/
theorem bookPivotTransition_torus_generator (i j : N) (X : B) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookPivotTransition i j) w ((bookProjectiveTorusAction i).fundamental X w) =
      (bookProjectiveTorusAction j).fundamental X (bookPivotTransition i j w) := by
  simpa only [bookProjectiveTorus_fundamental_as_angle_deriv] using
    bookPivotTransition_torus_angle_generator i j (actualBookRadianCoords N X) w hw

/-- Genuine native torus covectors glue as entire objects, not merely
along one predefined coordinate weight. -/
theorem bookPivotTransition_torus_moment (i j : N) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    bookProjectiveTorusMoment j (bookPivotTransition i j w) = bookProjectiveTorusMoment i w := by
  apply ContinuousLinearMap.ext
  intro X
  let z := bookChartRep i w
  have h₁ := bookProjectiveTorusMoment_value_on_ray i z (bookChartRep_pivot_ne i w) X
  have h₂ := bookProjectiveTorusMoment_value_on_ray j z hw X
  have h : bookProjectiveTorusMoment j (bookDehomog j z) X =
      bookProjectiveTorusMoment i (bookDehomog i z) X := h₂.trans h₁.symm
  rw [show bookDehomog i z = w from bookDehomog_chartRep i w] at h
  exact h

theorem bookPivotTransition_torus_centered_moment (i j : N) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    bookProjectiveTorusNormalizedMoment j (bookPivotTransition i j w) =
      bookProjectiveTorusNormalizedMoment i w := by
  simp only [bookProjectiveTorusNormalizedMoment,bookPivotTransition_torus_moment i j w hw]

theorem bookPivotTransition_torus_moment_jet (i j : N) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookProjectiveTorusMoment i) w =
      (fderiv ℝ (bookProjectiveTorusMoment j) (bookPivotTransition i j w)).comp
        (fderiv ℝ (bookPivotTransition i j) w) :=
  bookPivotTransition_fderiv_glue i j w hw _ _
    ((bookProjectiveTorusMoment_smooth j).differentiable (by simp)).differentiableAt
    (fun v hv => (bookPivotTransition_torus_moment i j v hv).symm)

theorem bookPivotTransition_torus_centered_moment_jet (i j : N) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookProjectiveTorusNormalizedMoment i) w =
      (fderiv ℝ (bookProjectiveTorusNormalizedMoment j) (bookPivotTransition i j w)).comp
        (fderiv ℝ (bookPivotTransition i j) w) := by
  have hs : ContDiff ℝ ∞ (bookProjectiveTorusNormalizedMoment j) :=
    (bookProjectiveTorusMoment_smooth j).add contDiff_const
  exact bookPivotTransition_fderiv_glue i j w hw _ _ (hs.differentiable (by simp)).differentiableAt
    (fun v hv => (bookPivotTransition_torus_centered_moment i j v hv).symm)

#print axioms bookPivotTransition_torus_group
#print axioms bookPivotTransition_torus_angle_generator
#print axioms bookPivotTransition_torus_generator
#print axioms bookPivotTransition_torus_moment
#print axioms bookPivotTransition_torus_centered_moment
#print axioms bookPivotTransition_torus_moment_jet
#print axioms bookPivotTransition_torus_centered_moment_jet
end CannasHarness.Smooth.Ch26HW20Hopf
