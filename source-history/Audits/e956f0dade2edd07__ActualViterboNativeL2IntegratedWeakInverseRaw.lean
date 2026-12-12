import CannasHarness.Chapter11ViterboActualLpWeakDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
namespace CannasHarness.Smooth
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualLpIntegratedODE Ch11ViterboActualLpIntegratedUnique
open Ch11ViterboActualLpWeakDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem ActualViterboNativeL2IntegratedWeakInverseRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (f : Lp E (2:ℝ≥0∞) (volume.restrict (Ioc (0:ℝ) T))) :
    let x := actualViterboPeriodicInverse J k T f
    let v : ℝ→E := fun t=>J (f t)-k•J (x t)
    ContinuousOn x (Icc (0:ℝ) T) ∧ x T=x 0 ∧
      MemLp v 2 (volume.restrict (Ioc (0:ℝ) T)) ∧
      (∀ s t,0≤s→s≤t→t≤T→x t-x s=(∫ u in s..t,v u)) ∧
      (∀ t,-J (v t)+k•x t=f t) ∧
      (∀ φ : ℝ→ℝ,ContDiff ℝ 1 φ→φ T=φ 0→
        (∫ u in (0:ℝ)..T,deriv φ u•x u)= -(∫ u in (0:ℝ)..T,φ u•v u)) ∧
      ∀ y : ℝ→E,ContinuousOn y (Icc (0:ℝ) T)→y T=y 0→
        (∀ s t,0≤s→s≤t→t≤T→y t-y s=(∫ u in s..t,J (f u)-k•J (y u)))→
        EqOn y x (Icc (0:ℝ) T) := by
  obtain ⟨hx,hv,hu⟩ := actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hn f
  refine ⟨hx.1,hx.2.1,hv,hx.2.2,?_,?_,?_⟩
  · intro t
    exact actual_viterbo_integrated_velocity_operator_eq J hJ k f _ t
  · intro φ hφ hφT
    exact actual_viterbo_Lp_inverse_weak_derivative J hJ k T hT hn f φ hφ hφT
  · intro y hy hyT hyI
    exact hu y ⟨hy,hyT,hyI⟩

#print axioms ActualViterboNativeL2IntegratedWeakInverseRaw
end CannasHarness.Smooth

