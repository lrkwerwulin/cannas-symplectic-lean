import CannasHarness.HW23ActualBoundaryTaggedLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Topology ChartedSpace
open scoped BigOperators Manifold ContDiff
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos

theorem audit_actualInnerBoundaryOrientedTaggedLimit
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction RadianCircle M]
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
    (hFinite : (actualSurfaceFixedSet M).Finite)
    (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)
    (μ : M → ℝ) (hμ : ContinuousAt μ p)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hDiag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (hInv : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent 𝓘(ℝ,E) p g v) (actualFixedTangent 𝓘(ℝ,E) p g v) = G p v v)
    (hG : ContinuousAt (fun y : E => ‖ordinaryChartMetric p G y -
      ordinaryChartMetric p G (extChartAt 𝓘(ℝ,E) p p)‖) (extChartAt 𝓘(ℝ,E) p p)) :
    let c := extChartAt 𝓘(ℝ,E) p
    let γ := fun r t : ℝ => c.symm (c p + r • e.symm (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))))
    (∀ r : ℝ, γ r (2*Real.pi) = γ r 0) ∧
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
        (∀ t : ℝ,
          let q := γ r t
          let vOut := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
            (fun s : ℝ => γ (r-s) t) 0) 1
          let vBdy := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (γ r) t) 1
          let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c q
          (e (D vOut)).re * (e (D vBdy)).im - (e (D vOut)).im * (e (D vBdy)).re = r) ∧
        ∀ (N : ℕ) (P : RadianTaggedPartition N),
          |(∑ i ∈ Finset.range N,
            let q := γ r (P.tag i)
            let X := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
              (fun t : ℝ => (t : RadianCircle) +ᵥ q) 0) 1
            let v := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (γ r) (P.tag i)) 1
            (P.point (i+1) - P.point i) * (-(μ q * (G q X v / G q X X)))) -
            (2*Real.pi)*(μ p/(n : ℝ))| < ε := by
  obtain ⟨n,hn,h⟩ :=
    actualInnerBoundary_primitiveTagged_uniform p e hA hFix hFinite hFree μ hμ G hDiag hInv hG
  refine ⟨actualClockwiseNativeCircle_endpoints p e,n,hn,?_⟩
  intro ε he
  obtain ⟨δ,hδ,hδ'⟩ := h ε he
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd
  obtain ⟨hor,hSum⟩ := hδ' r hr hrd
  refine ⟨fun t => (hor t).2.2,?_⟩
  intro N P
  have hRaw := hSum N P
  simp only [actualClockwisePrimitiveTaggedSum,actualClockwisePrimitiveCoeff,
    RadianTaggedPartition.width,actualNativeNormalizedCovector_apply] at hRaw
  exact hRaw

#print axioms audit_actualInnerBoundaryOrientedTaggedLimit
