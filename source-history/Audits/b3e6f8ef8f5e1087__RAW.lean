import CannasHarness.Chapter06ActualMaximalTimeFlow
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch06ActualTimeFlow

namespace RawCannasSixMaximalTime
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)

theorem raw_original_corrected_maximal_two_time_flow
    (V : ℝ → (x : M) → TangentSpace IE x)
    (hV : ∀ p : M, ContDiffOn ℝ ∞
      (fun z : ℝ×E => mfderiv IE IE (chartAt E p) ((chartAt E p).symm z.2)
        (V z.1 ((chartAt E p).symm z.2))) (univ×ˢ(chartAt E p).target)) :
    ∃ J : ℝ→M→Set ℝ, ∃ ψ : ℝ→ℝ→M→M,
      IsOpen {z : ℝ×ℝ×M | z.1∈J z.2.1 z.2.2} ∧
      ContMDiffOn I2 IE ∞ (fun z : ℝ×ℝ×M => ψ z.1 z.2.1 z.2.2)
        {z : ℝ×ℝ×M | z.1∈J z.2.1 z.2.2} ∧
      (∀ s x, IsOpen (J s x) ∧ OrdConnected (J s x) ∧ s∈J s x ∧ ψ s s x=x) ∧
      (∀ s x, ∀ t∈J s x, MDifferentiableAt IR IE (fun r => ψ r s x) t ∧
        mfderiv IR IE (fun r => ψ r s x) t (1:ℝ)=V t (ψ t s x)) ∧
      (∀ s x (I : Set ℝ), IsOpen I → OrdConnected I → s∈I → ∀ γ : ℝ→M,
        (∀ r∈I, MDifferentiableAt IR IE γ r ∧ mfderiv IR IE γ r (1:ℝ)=V r (γ r)) →
        γ s=x → I⊆J s x ∧ EqOn (fun r => ψ r s x) γ I) ∧
      (∀ s x, ∀ t∈J s x, J t (ψ t s x)=J s x ∧
         (∀ r∈J s x, ψ r t (ψ t s x)=ψ r s x) ∧ ψ s t (ψ t s x)=x) := by
  have hC := (smoothTimeField_iff_native_charts V).mpr hV
  have hJ := actualMaximalTimeFlow_open_and_jointly_smooth hC
  refine ⟨actualMaximalTimeDomain V,(fun t s x => actualMaximalTimeEval V s x t),
    hJ.1,hJ.2,?_,?_,?_,?_⟩
  · intro s x
    exact ⟨actualMaximalTimeDomain_open V s x,actualMaximalTimeDomain_ordConnected V s x,
      actualMaximalTimeDomain_initial hC s x⟩
  · intro s x
    exact (timeSolution_iff_direction V _ _).mp (actualMaximalTimeEval_solves hC s x)
  · intro s x I hO hI hs γ hγ hγs
    exact actualMaximalTimeEval_extends hC hO hI hs γ
      ((timeSolution_iff_direction V _ _).mpr hγ) hγs
  · intro s x t ht
    have hr := actualMaximalTimeDomain_recenter hC ht
    exact ⟨hr.1,fun _ hz => hr.2 hz,(actualMaximalTimeFlow_reverse hC ht).2⟩

theorem raw_maximal_fixed_time_diffeomorphism
    (V : ℝ → (x : M) → TangentSpace IE x) (hV : SmoothTimeFieldInCharts V) (t s : ℝ) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      e.source={x | t∈actualMaximalTimeDomain V s x} ∧
      e.target={x | s∈actualMaximalTimeDomain V t x} ∧
      (∀ x, e x=actualMaximalTimeEval V s x t) ∧
      (∀ x, e.invFun x=actualMaximalTimeEval V t x s) := by
  let e := actualMaximalTimeFlowPartialDiffeomorph ((smoothTimeField_iff_native_charts V).mpr hV) t s
  exact ⟨e,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

#print axioms raw_original_corrected_maximal_two_time_flow
#print axioms raw_maximal_fixed_time_diffeomorphism
end RawCannasSixMaximalTime
