import CannasHarness.Chapter11ViterboActualSmoothPeriodicUnique

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function
open scoped ContDiff
namespace CannasHarness.Smooth
open Ch11ViterboActualSmoothPeriodicUnique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem ActualViterboSmoothNonresonantOperatorRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) (hT : Periodic f T) :
    ∃! y : ℝ→E,ContDiff ℝ ∞ y ∧ (∀ t,y (t+T)=y t) ∧
      ∀ t,-J (deriv y t)+k•y t=f t :=
  actual_viterbo_smooth_operator_unique_onto J hJ k T hn f hf hT
omit [CompleteSpace E] in
theorem ActualViterboSmoothResonantNontrivialKernelRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : ∃m : ℤ,(m:ℝ)*(2*Real.pi)=k*T) (v : E) (hv : v≠0) :
    ∃ y : ℝ→E,y≠0 ∧ ContDiff ℝ ∞ y ∧ (∀ t,y (t+T)=y t) ∧
      ∀t,-J (deriv y t)+k•y t=0 := by
  obtain ⟨y,hS,hP,h0,hEq⟩ := actual_viterbo_resonant_smooth_kernel J hJ k T hn v
  refine ⟨y,?_,hS,hP,hEq⟩
  intro hy
  rw [hy] at h0
  exact hv h0.symm
#print axioms ActualViterboSmoothNonresonantOperatorRaw
#print axioms ActualViterboSmoothResonantNontrivialKernelRaw
end CannasHarness.Smooth

