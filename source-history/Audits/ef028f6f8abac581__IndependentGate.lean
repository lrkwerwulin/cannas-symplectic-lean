import CannasHarness.Chapter30ActualNativeCouplingForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
open Ch27NativePullback

variable {E M F Z : Type*} {δ : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) actualNativeRawProductChartedSpace : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

/-- In the literal original coupling model use the actual inclusion
pullback of the original symplectic form. No smoothness, closedness,
or coefficient formula for the model is supplied. -/
theorem raw_actual_original_coupling_model_smooth_closed_and_signed
    (i : ClosedSubmanifold F Z E M) (w : SymplecticForm E M)
    (α : Form F Z 1) (hα : α.IsSmooth) :
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let σ : Form (F×ℝ) N 2 := actualNativeCouplingForm β α
    σ.IsSmooth ∧ σ.IsClosed ∧
      ∀ (p : N) (u v : F×ℝ),
        Form.eval₂ σ p u v=Form.eval₂ β p.1 u.1 v.1-
          (p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative α) p.1 u.1 v.1+
          Form.eval₁ α p.1 u.1*v.2-u.2*Form.eval₁ α p.1 v.1 := by
  dsimp only
  have hB := native_pullback_smooth i.inclusion i.closedEmbedding.1.1 w.form w.isSymplectic.1
  have hBc := native_pullback_closed i.inclusion i.closedEmbedding.1.1 w.form w.isSymplectic.1
    w.isSymplectic.2.1
  have h := actual_native_coupling_form_smooth_closed (δ:=δ) _ hB hBc α hα
  exact ⟨h.1,h.2,actual_native_coupling_form_eval _ α hα⟩

#print axioms raw_actual_original_coupling_model_smooth_closed_and_signed
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
