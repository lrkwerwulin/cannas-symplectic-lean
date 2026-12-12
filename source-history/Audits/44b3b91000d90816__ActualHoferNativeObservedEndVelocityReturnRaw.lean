import CannasHarness.Chapter11HoferNativeObservedPositiveEndReturn

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch27NativeCompactFlow
namespace ActualHoferNativeObservedEndVelocityReturnRaw

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem literal_hofer_selected_signed_speed_error
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,∀ t : ℝ,F.a (s,t+1)=F.a (s,t))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let v := fun z : ℝ×ℝ=>mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (0,1)
    let H := fun z : ℝ×ℝ=>
      let w := reebProjection α R (F.u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u z (1,0))
      Form.eval₂ (Form.exteriorDerivative α) (F.u z) w (J (F.u z) w)
    ∃ (L : ℝ) (s : ℕ→ℝ),0<L ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun r : ℝ=>∫ t in (0:ℝ)..1,Form.eval₁ α (F.u (r,t)) (v (r,t))) atTop (𝓝 L) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,|Form.eval₁ α (F.u (s n,t)) (v (s n,t))-L|) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,Real.sqrt (H (s n,t))) atTop (𝓝 0) := by
  obtain ⟨L,s,hL,hs0,hs,hA,hV,_,_,hH⟩ :=
    actual_finite_hofer_periodic_end_selected_native_L1_velocity α hα R hR J F hJ hSeam hPer hE hEscape
  refine ⟨L,s,hL,hs0,hs,hA,hV.congr ?_,hH⟩
  intro n
  apply intervalIntegral.integral_congr
  intro t _
  have h := (F.equations (s n,t) ⟨hs0 n,mem_univ t⟩).real_s
  exact congrArg (fun r : ℝ=>|r-L|) h

theorem literal_hofer_observed_actual_period_from_given_end
    [CompactSpace M] [FirstCountableTopology M] [T2Space M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,∀ t : ℝ,F.a (s,t+1)=F.a (s,t))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t))
    (Φ : ActualNativeCompleteFlow R)
    (hΦ : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j) (hjInj : Function.Injective j)
    (hBounds : NativeObservedReebEndBounds α R J F.u Φ j) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧
      Tendsto (fun r : ℝ=>∫ t in (0:ℝ)..1,
        Form.eval₁ α (F.u (r,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) F.u (r,t) (0,1))) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=𝓘(ℝ,E)) η R.atPoint ∧
      (∀ t : ℝ,η (t+L)=η t) ∧ (∃ t,η t≠η 0) :=
  actual_finite_hofer_native_observed_positive_end_return α hα R hR J F hJ hSeam hPer hE hEscape Φ hΦ j hj hjInj hBounds

#print axioms literal_hofer_selected_signed_speed_error
#print axioms literal_hofer_observed_actual_period_from_given_end
end ActualHoferNativeObservedEndVelocityReturnRaw
