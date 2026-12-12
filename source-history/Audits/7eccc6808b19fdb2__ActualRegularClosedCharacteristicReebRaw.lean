import CannasHarness.Chapter11ActualClosedCharacteristicReeb

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
open Ch11ActualReebCurveNormalization Ch11ActualClosedCharacteristicReeb
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
theorem ActualRegularClosedCharacteristicReebRaw
    (α : Form E M 1) (hα : α.IsContactForm) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ)
    {T : ℝ} (hT : 0<T) (hPer : Periodic γ T)
    (hReg : ∀ t,(mfderiv IR IE γ t (1:ℝ) : E)≠0)
    (hChar : ∀ (t : ℝ) (v : E),Form.eval₂
      (Form.exteriorDerivative α) (γ t) (mfderiv IR IE γ t (1:ℝ)) v=0) :
    ∃ (T' : ℝ) (η : ℝ→M),0<T' ∧ ContMDiff IR IE ∞ η ∧
      range η=range γ ∧ η 0=γ 0 ∧ Periodic η T' ∧
      ∀ t,mfderiv IR IE η t (1:ℝ)=R.atPoint (η t) :=
  actual_regular_closed_characteristic_is_reeb α hα R hR γ hγ hT hPer hReg hChar
#print axioms ActualRegularClosedCharacteristicReebRaw
end CannasHarness.Smooth

