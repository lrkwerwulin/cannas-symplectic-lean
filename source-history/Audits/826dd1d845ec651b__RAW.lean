import CannasHarness.Chapter23ActualCircleFourAdaptedOverlap
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Independent literal presentation of the same original moment
fibre, orbit projection, and signed chart transition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Function Filter Topology Manifold
open scoped Manifold

namespace CannasHarness.Ch23CircleFourAdaptedOverlapRaw
open Ch23CircleFourCoordinateReduction Ch23CircleFourNativeTangent Ch23CircleFourAdaptedOverlap

theorem literal_two_adapted_coordinates_one_original_tangent_tensor
    {E L F M G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [Group G]
    (μ : M → ℝ) [ChartedSpace L {x : M // μ x = 0}] [MulAction G {x : M // μ x = 0}]
    [ChartedSpace F (Quotient (MulAction.orbitRel G {x : M // μ x = 0}))]
    (p : {x : M // μ x = 0})
    (h k : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ
      (Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})) p)
    (w : E [⋀^Fin 2]→L[ℝ] ℝ)
    (same : h.orbit =ᶠ[𝓝 (0 : ℝ)] k.orbit)
    (ham : ∀ v : E, w ![(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) h.orbit (0 : ℝ) : ℝ →L[ℝ] E) (1 : ℝ),v] =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p.val) v) :
    let P := {x : M // μ x = 0}
    let Q := Quotient (MulAction.orbitRel G P)
    let π : P → Q := Quotient.mk (MulAction.orbitRel G P)
    let i : P → M := Subtype.val
    let di : L →L[ℝ] E := mfderiv 𝓘(ℝ,L) 𝓘(ℝ,E) i p
    let dπ : L →L[ℝ] F := mfderiv 𝓘(ℝ,L) 𝓘(ℝ,F) π p
    let eθ : Fin 2 → ℝ := ![1,0]
    let eη : Fin 2 → ℝ := ![0,1]
    let u : Fin 4 → ℝ := ![0,0,1,0]
    let v : Fin 4 → ℝ := ![0,0,0,1]
    let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      mfderiv 𝓘(ℝ,Fin 2 → ℝ) 𝓘(ℝ,Fin 2 → ℝ)
        ((k.c : Q → Fin 2 → ℝ) ∘ (h.c.symm : (Fin 2 → ℝ) → Q)) (h.c (π p))
    let d₁ := (actualCoordinateTensor μ π p h w) ![u,v]
    let d₂ := (actualCoordinateTensor μ π p k w) ![u,v]
    Surjective dπ ∧
      (∃! A : F [⋀^Fin 2]→L[ℝ] ℝ,
        A.compContinuousLinearMap dπ = w.compContinuousLinearMap di) ∧
      actualTransverseTangentTensor μ π p h w = actualTransverseTangentTensor μ π p k w ∧
      d₁ = d₂ * ((T eθ) 0 * (T eη) 1 - (T eθ) 1 * (T eη) 0) := by
  let π := Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})
  have f₀ : axis (0 : Fin 2) = ![1,0] := funext (by intro j; fin_cases j <;> rfl)
  have f₁ : axis (1 : Fin 2) = ![0,1] := funext (by intro j; fin_cases j <;> rfl)
  have f₂ : axis (2 : Fin 4) = ![0,0,1,0] := funext (by intro j; fin_cases j <;> rfl)
  have f₃ : axis (3 : Fin 4) = ![0,0,0,1] := funext (by intro j; fin_cases j <;> rfl)
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨actual_adaptedProjectionDerivative_surjective μ π p h,
    actual_adaptedTransverseTensor_existsUnique μ π p h w ham,
    two_adaptedTangentTensors_equal μ π p h k w same ham, ?_⟩
  simpa only [transverse,evaluate,signedDet₂,f₀,f₁,f₂,f₃,
    actualQuotientCoordinateTransitionDerivative] using printedD_signed_transition μ π p h k w same ham

#print axioms literal_two_adapted_coordinates_one_original_tangent_tensor

end CannasHarness.Ch23CircleFourAdaptedOverlapRaw

