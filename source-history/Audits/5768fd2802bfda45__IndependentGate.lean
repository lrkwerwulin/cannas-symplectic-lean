import CannasHarness.Chapter30ActualSurfaceReducedAffineVolume
import CannasHarness.Chapter30ActualClockReferenceOrientation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open scoped ContDiff Manifold
open Set MeasureTheory Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30NativeVolume CannasHarness.Smooth.Ch30ActualTopWedge
  CannasHarness.Smooth.Ch30NativeChern CannasHarness.Smooth.Ch30ActualBasicBand

namespace IndependentGate
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates 2) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 2) ∞ M]
local notation "E₂" => RealCoordinates 2
local notation "I₂" => 𝓘(ℝ,E₂)

theorem literal_clock_cannot_flip_area
    (r : ℝ) (hr : 0<r) (w0 : SymplecticForm E₂ M)
    (Γ : Form (E₂×ℝ) (M×BookNativeMomentClock r) 2) (hΓ : Γ.IsSmooth)
    (β : Form E₂ M 2) (F : BookNativeMomentClock r → SymplecticForm E₂ M)
    (hF : ∀ t,(F t).form=Form.pullback (E:=E₂) (actualNativeClockSection t) Γ-t.val • β)
    (h0 : (F (bookNativeBandZero r hr)).form=w0.form) (t : BookNativeMomentClock r) (q : M) :
    0<actualOrientedTopRatio (n:=1) w0 (F t).form q := by
  rw [←actual_symplectic_surface_normalized_top_form_eq (F t)]
  exact actual_clock_native_volume_ratio_positive (n:=1) hr w0 Γ hΓ β F hF h0 t q

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [CompactSpace M]

omit [CompactSpace M] in
theorem literal_reweighted_area_under_true_diffeomorphism
    (w0 v : SymplecticForm E₂ M) (η : LiouvilleMeasure (n:=1) w0) (ν : LiouvilleMeasure (n:=1) v)
    (e : M ≃ₘ⟮I₂,I₂⟯ M)
    (h : ∀ x,0≤actualOrientedTopRatio (n:=1) w0 (Form.pullback e v.form) x) :
    (∫ x,actualOrientedTopRatio (n:=1) w0 (Form.pullback e v.form) x ∂η.measure)=
      (ν.measure univ).toReal := by
  rw [←actual_symplectic_surface_normalized_top_form_eq v] at h ⊢
  exact actual_oriented_top_integral_eq_transported_liouville (n:=1) w0 v η ν e h

omit [LindelofSpace M] in
theorem literal_curvature_integral_linear
    (w0 : SymplecticForm E₂ M) (η : LiouvilleMeasure (n:=1) w0)
    (β : Form E₂ M 2) (hβ : β.IsSmooth) (t : ℝ) :
    (∫ x,actualOrientedTopRatio (n:=1) w0 (w0.form-t • β) x ∂η.measure)=
      (η.measure univ).toReal-t * ∫ x,actualOrientedTopRatio (n:=1) w0 β x ∂η.measure :=
  actual_half_one_affine_oriented_integral (m:=1) rfl rfl w0 η β hβ t

#print axioms literal_clock_cannot_flip_area
#print axioms literal_reweighted_area_under_true_diffeomorphism
#print axioms literal_curvature_integral_linear
end IndependentGate
