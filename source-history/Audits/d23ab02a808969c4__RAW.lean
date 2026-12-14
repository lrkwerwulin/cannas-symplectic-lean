import CannasHarness.Chapter23ActualCircleFourRepresentativeCompatibility

/-! Source-literal check at two representatives of the same actual
orbit: both actual chart coefficients and target chart derivatives are
spelled out in the comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Function Filter Topology Manifold
open scoped Manifold

namespace CannasHarness.Ch23CircleFourRepresentativeCompatibilityRaw
open Ch23CircleFourCoordinateReduction Ch23CircleFourNativeTangent
open Ch23CircleFourAdaptedOverlap Ch23CircleFourRepresentativeCompatibility

theorem literal_two_representatives_one_quotient_coordinate_expression
    {E L F M G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [Group G]
    (μ : M → ℝ) [ChartedSpace L {x : M // μ x = 0}] [MulAction G {x : M // μ x = 0}]
    [ChartedSpace F (Quotient (MulAction.orbitRel G {x : M // μ x = 0}))]
    (p : {x : M // μ x = 0}) (g : G)
    (h : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ
      (Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})) p)
    (k : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ
      (Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})) (g • p))
    (m : NativeCircleRepresentativeMotionAt (E := E) (L := L) (F := F) μ
      (Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})) p g h k)
    (w : M → E [⋀^Fin 2]→L[ℝ] ℝ)
    (sympl : (w (g • p).val).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (m.ambient : M → M) p.val : E →L[ℝ] E) = w p.val)
    (ham : ∀ u : E, w p.val ![(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) h.orbit (0 : ℝ) : ℝ →L[ℝ] E) (1 : ℝ),u] =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p.val) u) :
    let Z := {x : M // μ x = 0}
    let Q := Quotient (MulAction.orbitRel G Z)
    let q : Z → Q := Quotient.mk (MulAction.orbitRel G Z)
    let r : Z := g • p
    let x : Fin 4 → ℝ := ![0,0,1,0]
    let y : Fin 4 → ℝ := ![0,0,0,1]
    let dₚ := (actualCoordinateTensor μ q p h (w p.val)) ![x,y]
    let dᵣ := (actualCoordinateTensor μ q r k (w r.val)) ![x,y]
    let Cₚ : F →L[ℝ] (Fin 2 → ℝ) := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,Fin 2 → ℝ) (h.c : Q → Fin 2 → ℝ) (q p)
    let Cᵣ : F →L[ℝ] (Fin 2 → ℝ) := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,Fin 2 → ℝ) (k.c : Q → Fin 2 → ℝ) (q r)
    q r = q p ∧
      actualTransverseTangentTensor μ q p h (w p.val) =
        actualTransverseTangentTensor μ q r k (w r.val) ∧
      ∀ U V₀ : F,
        dₚ * ((Cₚ U) 0*(Cₚ V₀) 1-(Cₚ U) 1*(Cₚ V₀) 0) =
          dᵣ * ((Cᵣ U) 0*(Cᵣ V₀) 1-(Cᵣ U) 1*(Cᵣ V₀) 0) := by
  have ex : axis (2 : Fin 4) = ![0,0,1,0] := funext (by intro j; fin_cases j <;> rfl)
  have ey : axis (3 : Fin 4) = ![0,0,0,1] := funext (by intro j; fin_cases j <;> rfl)
  let q := Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})
  have he : q (g • p) = q p := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
  refine ⟨he, actual_two_representative_coordinateTensors_equal μ q p g h k m w sympl ham, ?_⟩
  intro U V₀
  simpa only [transverse,evaluate,ex,ey,quotientChartDerivative] using
    actual_two_representative_literal_D_expression μ q p g h k m w sympl ham U V₀

#print axioms literal_two_representatives_one_quotient_coordinate_expression

end CannasHarness.Ch23CircleFourRepresentativeCompatibilityRaw

