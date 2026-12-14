import CannasHarness.HW23ActualSurfaceMomentHessian
import Mathlib.Analysis.Normed.Module.Alternating.Curry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Topology Matrix ChartedSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.HW23ActualSurfaceMomentHessian
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

private def rawContraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp A.curryLeft

private theorem rawContraction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    rawContraction A u v = A ![u,v] := by
  let S := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) (S.apply_symm_apply (A.curryLeft u))
  exact h

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos

theorem audit_actualOriginalSurfaceMomentHessian
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction RadianCircle M]
    (p : M) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
    (hFinite : (actualSurfaceFixedSet M).Finite)
    (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)
    (e : E ≃ₗᵢ[ℝ] ℂ) (μ : M → ℝ) (Ω : M → E [⋀^Fin 2]→L[ℝ] ℝ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 μ)
    (hHam : ∀ q : M, ∀ v : E, (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ q : E →L[ℝ] ℝ) v =
      Ω q ![(show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => (t : RadianCircle) +ᵥ q) 0) 1,v])
    (hCont : ContinuousAt (fun y => ‖ordinaryChartMetric p (fun q => rawContraction (Ω q)) y -
      ordinaryChartMetric p (fun q => rawContraction (Ω q)) (extChartAt 𝓘(ℝ,E) p p)‖)
      (extChartAt 𝓘(ℝ,E) p p))
    (hGdiag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (hGinv : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent 𝓘(ℝ,E) p g v) (actualFixedTangent 𝓘(ℝ,E) p g v) = G p v v)
    (hSymm : ∀ u v : E, G p u v = G p v u)
    (hCompatible : ∀ u v : E, Ω p ![u,e.symm (Complex.I * e v)] = G p u v) :
    let c := extChartAt 𝓘(ℝ,E) p
    let f := fun y : E => μ (c.symm y)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p : E →L[ℝ] ℝ) = 0 ∧
    fderiv ℝ f (c p) = 0 ∧
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (∀ u : E, e (fderiv ℝ (fun y : E =>
        deriv (fun t : ℝ => c ((t : RadianCircle) +ᵥ c.symm y)) 0) (c p) u) =
        (n : ℂ) * Complex.I * e u) ∧
      ∀ u v : E, fderiv ℝ (fderiv ℝ f) (c p) u v = -(n : ℝ) * G p u v := by
  let A := fun q : M => rawContraction (Ω q)
  have hH (q : M) (v : E) : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ q : E →L[ℝ] ℝ) v =
      A q (actualNativeRadianField (E := E) q) v := by
    rw [show A q (actualNativeRadianField (E := E) q) v = _ from rawContraction_apply _ _ _]
    exact hHam q v
  have hSkew (u v : E) : A p u v = -A p v u := by
    rw [show A p u v = _ from rawContraction_apply _ _ _,show A p v u = _ from rawContraction_apply _ _ _]
    have hs := (Ω p).toAlternatingMap.map_swap (![v,u] : Fin 2 → E)
      (show (0 : Fin 2) ≠ 1 by decide)
    have he : (![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u,v] := by
      funext i
      fin_cases i <;> simp
    rw [he] at hs
    exact hs
  have hC (u v : E) : A p u (e.symm (Complex.I * e v)) = G p u v :=
    (rawContraction_apply _ _ _).trans (hCompatible u v)
  obtain ⟨hCrit,hOrd,n,hn,hRate,hD⟩ :=
    actualSurfaceMoment_critical_hessian p hA μ A e G hFix hFinite hFree hμ hH
      hCont (actualNorm_fromMetric p G hGdiag hGinv) hSkew hSymm hC
  refine ⟨hCrit,hOrd,n,hn,hRate,?_⟩
  intro u v
  let c := extChartAt 𝓘(ℝ,E) p
  let f : E → ℝ := fun y => μ (c.symm y)
  have hRead : ordinaryChartMoment (E := E) p μ = f := rfl
  change fderiv ℝ (fderiv ℝ f) (c p) u v = _
  have hh := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) hD.fderiv
  change fderiv ℝ (fderiv ℝ (ordinaryChartMoment (E := E) p μ)) (c p) u v =
    ((-(n : ℝ)) • G p) u v at hh
  rw [hRead] at hh
  simpa only [_root_.smul_apply,smul_eq_mul] using hh

#print axioms audit_actualOriginalSurfaceMomentHessian
