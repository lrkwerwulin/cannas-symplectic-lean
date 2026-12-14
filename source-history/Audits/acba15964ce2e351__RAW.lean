import CannasHarness.HW23ActualExcisionHalfspace

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set ChartedSpace Metric
open scoped Manifold ContDiff
open CannasHarness.Smooth.HW23ActualExcisionHalfspace
open CannasHarness.Smooth.HW23ActualFixedPointTangent

theorem audit_actualNativeExcisionHalfspaceCharts
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction RadianCircle M] (e : E ≃ₗᵢ[ℝ] ℂ)
    (hFinite : ({p : M | ∀ g : RadianCircle, g +ᵥ p = p} : Set M).Finite) :
    let F : Set M := {p : M | ∀ g : RadianCircle, g +ᵥ p = p}
    let c := fun p : M => extChartAt 𝓘(ℝ,E) p
    let A := fun r : ℝ => (⋃ p ∈ F, (c p).symm '' ball (c p p) r)ᶜ
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
    ∀ (p : M), p ∈ F → ∀ t : ℝ,
      let q := (c p).symm (c p p + r • e.symm (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))))
      ∃ H : OpenPartialHomeomorph M (ℝ × ℝ),
        q ∈ H.source ∧ H q = (0,0) ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ × ℝ) ∞ H H.source ∧
        ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E) ∞ H.symm H.target ∧
        (let a := Complex.exp (Complex.I * ((-t : ℝ) : ℂ))
         let y := c p p + r • e.symm a
         let D : E →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ × ℝ) H q
         let K : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (c p).symm y
         D (K (e.symm a)) = (2*r,0) ∧ D (K (e.symm (Complex.I*a))) = (0,1)) ∧
        ∀ x ∈ H.source,
          (H x).1 = dist (c p x) (c p p)^2-r^2 ∧
          (H x).2 = (star (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))) *
            e (c p x-c p p)).im ∧
          (x ∈ A r ↔ 0 ≤ (H x).1) := by
  letI : ProperSpace E := e.symm.antilipschitz.properSpace e.symm.continuous e.symm.surjective
  exact actualExcision_localHalfspace hFinite e

#print axioms audit_actualNativeExcisionHalfspaceCharts
