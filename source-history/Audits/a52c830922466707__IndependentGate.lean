import CannasHarness.Chapter30ActualNativeClosedSpacetimeForm
import CannasHarness.Chapter30ActualNativeNullHomotopyTransport

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

local instance (priority := 10) rawSpacetimeProduct : ChartedSpace (E×ℝ) (M×ℝ) :=
  prodChartedSpace E M ℝ ℝ

theorem raw_actual_closed_spacetime_endpoints_and_null
    (Γ σ : Form E M 2) (hσ : σ.IsSmooth) (hc : σ.IsClosed)
    (P : Form E M 1) (hP : P.IsSmooth) (hExact : Form.exteriorDerivative P=Γ-σ)
    (p : M) (t : ℝ) (Y : E)
    (hY : ∀ v, Form.eval₂ (actualNativeCouplingAffine Γ σ (1-t)) p Y v=-Form.eval₁ P p v)
    (hSelf : Form.eval₁ P p Y=0) :
    let A := actualNativeMoserSpacetimeForm σ P
    A.IsSmooth ∧ A.IsClosed ∧
      (Form.pullback (fun q : M => (q,(0:ℝ))) A : Form E M 2)=σ ∧
      (Form.pullback (fun q : M => (q,(1:ℝ))) A : Form E M 2)=Γ ∧
      ∀ u : E×ℝ, Form.eval₂ A (p,t) (Y,1) u=0 := by
  dsimp only
  have h := actual_native_moser_spacetime_smooth_closed σ hσ hc P hP
  refine ⟨h.1,h.2,?_,?_,actual_native_moser_spacetime_null_of_signed_equation Γ σ P hP hExact p t Y hY hSelf⟩
  · rw [actual_native_moser_spacetime_slice Γ σ P hP hExact 0]
    simp [actualNativeCouplingAffine]
  · rw [actual_native_moser_spacetime_slice Γ σ P hP hExact 1]
    simp [actualNativeCouplingAffine]

theorem raw_true_native_closed_form_endpoints_equal_of_kernel_time_jet (H : M×ℝ→M)
    (hH : ContMDiff IP IE ∞ H) (A : Form E M 2) (hA : A.IsSmooth) (hc : A.IsClosed)
    (hker : ∀ p r (v : E), Form.eval₂ A (H (p,r))
      ((show (E×ℝ)→L[ℝ] E from mfderiv IP IE H (p,r)) (0,1)) v=0) :
    (Form.pullback (fun p : M => H (p,1)) A : Form E M 2)=
      Form.pullback (fun p : M => H (p,0)) A :=
  actual_native_closed_two_form_null_homotopy_transport H hH A hA hc hker

#print axioms raw_actual_closed_spacetime_endpoints_and_null
#print axioms raw_true_native_closed_form_endpoints_equal_of_kernel_time_jet
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
