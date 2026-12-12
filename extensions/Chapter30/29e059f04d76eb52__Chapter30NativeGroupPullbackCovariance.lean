import CannasHarness.Chapter30SmoothNativeGroupPullbackSection

/-! Exact native Jacobian laws for the pullback section used by the
actual Haar average. The genuine source action and original moment
invariance are differentiated, rather than assuming covariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The actual action at a fixed group element is smoothly defined. -/
theorem native_actual_action_element_smooth (ψ : SmoothAction D G E M) (g : G) :
    ContMDiff IE IE ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- Exact native change of parameter in the action pullback family:
at h·p and parameter g, the original vector is the actual derivative
of h applied to the original pullback at p and parameter g*h. -/
theorem native_action_pullback_covariance
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M) (g h : G) (p : M) :
    (show E from nativeActionPullbackSection ψ V (ψ.action h p) g)=
      (show E →L[ℝ] E from mfderiv IE IE (ψ.action h) p) (nativeActionPullbackSection ψ V p (g*h)) := by
  let x := ψ.action (g*h) p
  have hx : x=ψ.action g (ψ.action h p) := ψ.mul g h p
  have hxP : ψ.action (g*h)⁻¹ x=p :=
    (ψ.mul (g*h)⁻¹ (g*h) p).symm.trans (by rw [inv_mul_cancel,ψ.one])
  have hh : h*(g*h)⁻¹=g⁻¹ := by rw [mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  have hF : ψ.action h ∘ ψ.action (g*h)⁻¹=ψ.action g⁻¹ := by
    funext y
    exact (ψ.mul h (g*h)⁻¹ y).symm.trans (congrArg (fun a : G => ψ.action a y) hh)
  let A : E →L[ℝ] E := mfderiv IE IE (ψ.action h) p
  let A₁ : E →L[ℝ] E := mfderiv IE IE (ψ.action h) (ψ.action (g*h)⁻¹ x)
  let B : E →L[ℝ] E := mfderiv IE IE (ψ.action (g*h)⁻¹) x
  let C : E →L[ℝ] E := mfderiv IE IE (ψ.action g⁻¹) x
  have hRA : A₁=A := congrArg (fun y : M => (show E →L[ℝ] E from mfderiv IE IE (ψ.action h) y)) hxP
  have hComp : (show E →L[ℝ] E from mfderiv IE IE (ψ.action h ∘ ψ.action (g*h)⁻¹) x)=A₁.comp B :=
    mfderiv_comp x ((native_actual_action_element_smooth ψ h).mdifferentiableAt (by simp))
      ((native_actual_action_element_smooth ψ (g*h)⁻¹).mdifferentiableAt (by simp))
  have hEq : C=A.comp B :=
    (congrArg (fun f : M → M => (show E →L[ℝ] E from mfderiv IE IE f x)) hF).symm.trans
      (hComp.trans (congrArg (fun a : E →L[ℝ] E => a.comp B) hRA))
  have hX : (show E from nativeActionPullbackSection ψ V (ψ.action h p) g)=C (V.atPoint x) := by
    exact congrArg (fun y : M => (show E →L[ℝ] E from mfderiv IE IE (ψ.action g⁻¹) y)
      (V.atPoint y)) hx.symm
  calc
    _ = C (V.atPoint x) := hX
    _ = A (B (V.atPoint x)) := congrArg (fun L : E →L[ℝ] E => L (V.atPoint x)) hEq
    _ = _ := rfl

/-- The exact invariant scalar moment differential on the actual
pullback section equals its original value at the transformed point. -/
theorem native_action_pullback_moment_derivative
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M)
    (μ : M → ℝ) (hμ : ContMDiff IE 𝓘(ℝ,ℝ) ∞ μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p) (p : M) (g : G) :
    (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) (nativeActionPullbackSection ψ V p g) =
      (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ (ψ.action g p)) (V.atPoint (ψ.action g p)) := by
  let x := ψ.action g p
  let A : E →L[ℝ] ℝ := mfderiv IE 𝓘(ℝ,ℝ) μ p
  let A₁ : E →L[ℝ] ℝ := mfderiv IE 𝓘(ℝ,ℝ) μ (ψ.action g⁻¹ x)
  let B : E →L[ℝ] E := mfderiv IE IE (ψ.action g⁻¹) x
  let C : E →L[ℝ] ℝ := mfderiv IE 𝓘(ℝ,ℝ) μ x
  have hx : ψ.action g⁻¹ x=p :=
    (ψ.mul g⁻¹ g p).symm.trans (by rw [inv_mul_cancel,ψ.one])
  have hF : μ ∘ ψ.action g⁻¹=μ := funext (hInv g⁻¹)
  have hA : A₁=A := congrArg (fun y : M => (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ y)) hx
  have hD : (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) (μ ∘ ψ.action g⁻¹) x)=A₁.comp B :=
    mfderiv_comp x (hμ.mdifferentiableAt (by simp))
      ((native_actual_action_element_smooth ψ g⁻¹).mdifferentiableAt (by simp))
  have hEq : A.comp B=C :=
    (congrArg (fun a : E →L[ℝ] ℝ => a.comp B) hA).symm.trans
      (hD.symm.trans (congrArg (fun f : M → ℝ => (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) f x)) hF))
  exact congrArg (fun L : E →L[ℝ] ℝ => L (V.atPoint x)) hEq

#print axioms native_action_pullback_covariance
#print axioms native_action_pullback_moment_derivative
end CannasHarness.Smooth.Ch30ActualCircleCoupling
