import CannasHarness.Chapter30ActualNativeClockPencilDifferential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
noncomputable section
open scoped ContDiff Manifold
open Set Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualJointPencil CannasHarness.Smooth.Ch30ActualBasicBand
  CannasHarness.Smooth.Ch30NativeChern

namespace IndependentGate
variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (RealCoordinates 2) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates 2) ∞ Q]
local notation "E₂" => RealCoordinates 2
local notation "A₂" => E₂ [⋀^Fin 2]→L[ℝ]ℝ

theorem literal_true_joint_chart
    {r : ℝ} (w0 β : Form E₂ Q 2) (hw : w0.IsSmooth) (hb : β.IsSmooth)
    (Γ : Form (E₂×ℝ) (Q×BookNativeMomentClock r) 2) (hΓ : Γ.IsSmooth)
    (q : Q) (τ : BookNativeMomentClock r) :
    ContDiffOn ℝ ∞ (fun z : ℝ×(E₂×ℝ) =>
      Form.inChart (actualNativeClockRelativePencil w0 β Γ z.1 ((chartAt ℝ τ).symm z.2.2)) q z.2.1)
      (univ ×ˢ ((chartAt E₂ q).target ×ˢ (chartAt ℝ τ).target)) :=
  actual_native_clock_relative_pencil_joint_smooth w0 β hw hb Γ hΓ q τ

theorem literal_compact_buffered_window [CompactSpace Q] {r : ℝ}
    (hr : 0<r) (w : SymplecticForm E₂ Q) (β : Form E₂ Q 2) (hb : β.IsSmooth)
    (Γ : Form (E₂×ℝ) (Q×BookNativeMomentClock r) 2) (hΓ : Γ.IsSmooth)
    (h0 : Form.pullback (E:=E₂) (actualNativeClockSection (bookNativeBandZero r hr)) Γ=w.form) :
    ∃ ε : ℝ,0<ε ∧ ε<r ∧ ∀ t : BookNativeMomentClock r, |t.val|<ε → ∀ s∈Icc (-1:ℝ) 2,
      (actualNativeClockRelativePencil w.form β Γ s t).IsNondegenerate :=
  exists_actual_native_clock_pencil_uniform_nondegenerate hr
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis w β hb Γ hΓ h0

omit [IsManifold 𝓘(ℝ,RealCoordinates 2) ∞ Q] in
theorem literal_exact_derivative
    {r : ℝ} (w0 β : Form E₂ Q 2) (Γ : Form (E₂×ℝ) (Q×BookNativeMomentClock r) 2)
    (α : Form E₂ Q 1) (s : ℝ) (t : BookNativeMomentClock r) (q : Q)
    (h : Form.pullback (E:=E₂) (actualNativeClockSection t) Γ-w0=Form.exteriorDerivative α) :
    HasDerivAt (fun u : ℝ => (show A₂ from actualNativeClockRelativePencil w0 β Γ u t q))
      (show A₂ from Form.exteriorDerivative α q) s :=
  actual_native_clock_pencil_derivative_exact w0 β Γ s t q α h

#print axioms literal_true_joint_chart
#print axioms literal_compact_buffered_window
#print axioms literal_exact_derivative
end IndependentGate
