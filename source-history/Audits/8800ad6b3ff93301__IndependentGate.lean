import CannasHarness.Chapter30ActualBookCircleCurvatureCalibration

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

theorem raw_actual_book_primitive_period_and_identity_jet :
    (∀ t : ℝ, Circle.exp (2*Real.pi*t)=1 ↔ ∃ k : ℤ, t=(k:ℝ)) ∧
    HasMFDerivAt IR IC (fun t : ℝ => Circle.exp (2*Real.pi*t)) 0
      actualBookCircleLieCoordinate.toContinuousLinearMap ∧
    (show StockCircleModel→L[ℝ]ℂ from mfderiv IC 𝓘(ℝ,ℂ)
      (fun z : Circle => (z:ℂ)) (1:Circle)) (actualBookCircleLieCoordinate 1)=
        ((2*Real.pi:ℝ):ℂ)*Complex.I := by
  refine ⟨actual_book_circle_exp_eq_one_iff,?_,?_⟩
  · rw [actual_book_circle_lie_coordinate_derivative]
    exact (actual_book_circle_exp_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  · rw [actual_book_circle_lie_coordinate_apply,one_smul]
    exact actual_book_circle_generator_ambient

variable {F H Z B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)

/-- Use the literal period-one orbit curve as the source hypothesis
and recover the actual complex connection, actual exterior
curvature equation and real minus sign on the base. -/
theorem raw_actual_book_connection_curvature_sign
    (φ : SmoothAction StockCircleModel Circle F Z) (π : Z→B)
    (α : Form F Z 1) (β : Form H B 2)
    (hα : α.IsSmooth) (hβs : β.IsSmooth)
    (hInv : ∀ g, (Form.pullback (φ.action g) α : Form F Z 1)=α)
    (hNorm : ∀ z, Form.eval₁ α z
      ((show ℝ→L[ℝ] F from mfderiv IR IZ (fun t : ℝ => φ.action (Circle.exp (2*Real.pi*t)) z) 0) 1)=1)
    (hCurv : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α) :
    let A : NativeCoeffForm F Z ℂ 1 := actualBookImaginaryConnection α
    let C : NativeCoeffForm H B ℂ 2 := actualBookImaginaryCurvature β
    (∀ z, A z ![((show ℝ→L[ℝ] F from
      mfderiv IR IZ (fun t : ℝ => φ.action (Circle.exp (2*Real.pi*t)) z) 0) 1)]=
        ((2*Real.pi:ℝ):ℂ)*Complex.I) ∧
    nativeCoeffExterior A=nativeCoeffPullback π C ∧
    nativeCoeffMap actualBookChernWeight C=nativeCoeffMap Complex.ofRealCLM (-β : Form H B 2) := by
  have hn (z : Z) : Form.eval₁ α z (φ.fundamental actualBookCircleGenerator z)=1 := by
    have h := hNorm z
    change Form.eval₁ α z ((show ℝ→L[ℝ] F from mfderiv IR IZ
      (fun t : ℝ => φ.action (actualBookCircleExp t) z) 0) 1)=1 at h
    rw [actual_book_circle_fundamental_is_period_one_orbit_jet] at h
    exact h
  exact ⟨(actual_book_imaginary_connection_calibrated φ α hα hInv hn).2.2,
    (actual_book_curvature_and_signed_representative π α β hα hβs hCurv).2⟩

/-- The existing real-coordinate unit is *not* silently identified
with the period-one unit. The actual marking drives rescaling. -/
theorem raw_actual_book_marked_connection_rescaling
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup IR ∞ G]
    (j : ActualBookCircleMarking G) (φ : SmoothAction ℝ G F Z)
    (π : Z→B) (α : Form F Z 1) (β : Form H B 2) (hs : α.IsSmooth)
    (hn : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hb : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α) :
    j.scale≠0 ∧
    (∀ z, Form.eval₁ (j.scale⁻¹ • α) z
      ((show ℝ→L[ℝ] F from mfderiv IR IZ (fun t : ℝ => φ.action (j.exp t) z) 0) 1)=1) ∧
    (Form.pullback π (j.scale⁻¹ • β) : Form F Z 2)=Form.exteriorDerivative (j.scale⁻¹ • α) :=
  ⟨j.scale_ne_zero,(actual_marked_circle_connection_curvature_rescale j φ π α β hs hn hb).2⟩

#print axioms raw_actual_book_primitive_period_and_identity_jet
#print axioms raw_actual_book_connection_curvature_sign
#print axioms raw_actual_book_marked_connection_rescaling
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
