import CannasHarness.Chapter11ViterboActualCollarPrimitiveLocalConstancy
import CannasHarness.Chapter11ViterboActualOuterBallPreconnected
import CannasHarness.Chapter11ViterboActualEuclideanCollarPrimitive
import CannasHarness.Chapter11ViterboActualGlobalizedCollarProfile

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped ContDiff
open CannasHarness.Smooth
open Ch11ViterboActualCollarPrimitiveLocalConstancy Ch11ViterboActualOuterBallPreconnected
open Ch11ViterboActualEuclideanCollarPrimitive

theorem auditNormalizedActualPrimitiveOnConnectedNormBallExterior
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 1<Module.rank ℝ E) (R : ℝ) (hR : 0≤R)
    (f : E→ℝ) (hf : ContDiff ℝ ∞ f) {U : Set E} (hU : IsOpen U) (hUN : U.Nonempty)
    (hBound : U⊆closedBall (0:E) R) (hInner : ∀x∈U,f x∈Icc (0:ℝ) 1)
    (hFront : ∀ x∈frontier U,f x=0 ∨ f x=1)
    (hDiff : ∀ x∉closure U,fderiv ℝ f x=0)
    (hZero : ∃ x,f=ᶠ[𝓝 x] (fun _=>0)) (hOne : ∃x,f=ᶠ[𝓝 x] (fun _=>1)) :
    ∃ g : E→ℝ,(g=f ∨ g=(fun x=>1-f x)) ∧ ContDiff ℝ ∞ g ∧
      EqOn g (fun _=>1) ((closedBall (0:E) R)ᶜ) ∧
      (∀x,g x∈Icc (0:ℝ) 1) ∧ (∀x,g x∈Ioo (0:ℝ) 1→x∈U) ∧
      ∃x,g=ᶠ[𝓝 x] (fun _=>0) := by
  obtain ⟨hO,hON⟩ := actual_viterbo_norm_ball_exterior_preconnected (E:=E) hd R hR
  have hDisj : (closedBall (0:E) R)ᶜ⊆Uᶜ := fun x hx hxU=>hx (hBound hxU)
  obtain ⟨g,hg,_,hGout,hRange,hgU,hFlat⟩ :=
    actual_viterbo_collar_exact_primitive_orients_with_zero_outside_derivative f (hf.differentiable (by simp))
      hU hUN hInner hFront hDiff hO hON hDisj hZero hOne
  have hgSm : ContDiff ℝ ∞ g := by
    rcases hg with h|h
    · rwa [h]
    · rw [h]
      exact contDiff_const.sub hf
  exact ⟨g,hg,hgSm,hGout,hRange,hgU,hFlat⟩

#print axioms auditNormalizedActualPrimitiveOnConnectedNormBallExterior
#print axioms actual_viterbo_global_smooth_primitive_for_symmetric_covector

#print axioms Ch11ViterboActualGlobalizedCollarProfile.actual_viterbo_globalizes_collar_profile_from_derivative_support
