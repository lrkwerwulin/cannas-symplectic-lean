import CannasHarness.Chapter30MarkedActualMomentLiftDifference

/-! The original tangent vector splits as the chosen horizontal
lift plus its exact remainder in the original moment kernel.
A normalized chart and its genuine inverse have exactly these
derivatives; changing a chosen lift acts by a kernel shear. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

section Projection
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual projection onto the literal derivative kernel along
the specified bounded right lift. -/
def markedMomentKernelProjection
    (D : V →L[ℝ] F) (R : F →L[ℝ] V)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) :
    V →L[ℝ] D.toLinearMap.ker :=
  (ContinuousLinearMap.id ℝ V-R.comp D).codRestrict D.toLinearMap.ker (by
    intro v
    change D (v-R (D v)) = 0
    have hV : D (R (D v)) = D v := congrArg (fun B : F →L[ℝ] F => B (D v)) hR
    rw [map_sub,hV,sub_self])

theorem marked_moment_kernel_projection_value
    (D : V →L[ℝ] F) (R : F →L[ℝ] V)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (v : V) :
    (markedMomentKernelProjection D R hR v : V) = v-R (D v) :=
  rfl

/-- The change of actual kernel projections factors through the
original moment derivative with exactly the same kernel-valued lift
difference. -/
theorem marked_moment_kernel_projection_change
    (D : V →L[ℝ] F) (R₀ R₁ : F →L[ℝ] V)
    (h₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F)
    (h₁ : D.comp R₁ = ContinuousLinearMap.id ℝ F) :
    markedMomentKernelProjection D R₁ h₁ - markedMomentKernelProjection D R₀ h₀ =
      (markedMomentLiftDifference D R₀ R₁ h₀ h₁).comp D := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change (v-R₁ (D v))-(v-R₀ (D v)) = R₀ (D v)-R₁ (D v)
  abel

end Projection

section InverseJet
variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Derivative of the actual inverse of a centered normalized chart.
The conclusion is an equality in the original ambient tangent space,
with no inverse derivative supplied. -/
theorem marked_actual_normalized_moment_chart_inverse_jet
{μ : V → F} {q : V}
    (a : OpenPartialHomeomorph V (F × K))
    (c : F)
    (hm : ∀ z ∈ a.source, μ z = c+(a z).1)
    (ha : ContDiffOn ℝ ∞ a a.source) (hi : ContDiffOn ℝ ∞ a.symm a.target)
    (hq : q ∈ a.source) (hCenter : a q = (0,0))
    (R : F →L[ℝ] V) (j : K →L[ℝ] V)
    (hK : ∀ k : K, fderiv ℝ a q (j k) = (0,k))
    (hR : ∀ w : F, fderiv ℝ a q (R w) = (w,0))
    (w : F) (k : K) :
    fderiv ℝ a.symm (0,0) (w,k) = R w+j k := by
  let J := fderiv ℝ a q
  have hJ : J (R w+j k) = (w,k) := by
    change fderiv ℝ a q (R w+j k) = (w,k)
    rw [map_add,hR,hK]
    simp
  have h := (marked_actual_product_chart_jet_at a μ c hm ha hi hq).inverseAfterForward
  have hL := congrArg (fun B : V →L[ℝ] V => B (R w+j k)) h
  change fderiv ℝ a.symm (a q) (J (R w+j k)) = R w+j k at hL
  rw [hJ,hCenter] at hL
  exact hL

end InverseJet

section Shear
variable {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The block shear determined by the actual vertical change of lift.
Its inverse subtracts that same operator. -/
def markedMomentKernelShear (Δ : F →L[ℝ] K) : (F × K) ≃L[ℝ] (F × K) := by
  let f := ContinuousLinearMap.fst ℝ F K
  let s := ContinuousLinearMap.snd ℝ F K
  let U := f.prod (s+Δ.comp f)
  let V := f.prod (s-Δ.comp f)
  have hV : LeftInverse V U := by
    rintro ⟨w,k⟩
    exact Prod.ext rfl (add_sub_cancel_right k (Δ w))
  have hU : RightInverse V U := by
    rintro ⟨w,k⟩
    exact Prod.ext rfl (sub_add_cancel k (Δ w))
  exact ContinuousLinearEquiv.equivOfInverse U V hV hU

theorem marked_moment_kernel_shear_value (Δ : F →L[ℝ] K) (w : F) (k : K) :
    markedMomentKernelShear Δ (w,k) = (w,k+Δ w) :=
  rfl

theorem marked_moment_kernel_shear_inverse_value (Δ : F →L[ℝ] K) (w : F) (k : K) :
    (markedMomentKernelShear Δ).symm (w,k) = (w,k-Δ w) :=
  rfl

theorem marked_moment_kernel_shear_reverse (Δ : F →L[ℝ] K) :
    markedMomentKernelShear (-Δ) = (markedMomentKernelShear Δ).symm := by
  ext x
  · rfl
  · change x.2 + -Δ x.1 = x.2-Δ x.1
    exact (sub_eq_add_neg _ _).symm

end Shear

end Cannas.ActualCoisotropicAffine
