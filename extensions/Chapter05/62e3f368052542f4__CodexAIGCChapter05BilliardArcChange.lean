import CannasHarness.CodexAIGCChapter05BilliardArcClock
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

section
variable (ρ : ℝ → Plane) (T : ℝ) (hT : 0 < T)
  (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ t, deriv ρ t ≠ 0)
  (hper : Function.Periodic ρ T)

local notation "A" => arclengthClock ρ
local notation "τ" => arclengthOrderIso ρ T hT hρ hreg hper

/-- The globally defined arclength inverse agrees near every point with the
genuine smooth local inverse produced by the inverse function theorem. -/
theorem arclengthOrderIso_symm_smooth :
    ContDiff ℝ ∞ ((τ).symm : ℝ → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  let t := (τ).symm s
  have ht : A t = s := (τ).apply_symm_apply s
  have hC : ContDiffAt ℝ ∞ A t := (arclengthClock_smooth ρ hρ hreg).contDiffAt
  have hN : ‖deriv ρ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t)
  have hFD := (hasDerivAt_arclengthClock ρ hρ t).hasFDerivAt_equiv hN
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph A hFD hn
  have he : s ∈ e.target := ht ▸ hC.image_mem_toOpenPartialHomeomorph_target hFD hn
  have hS := hC.to_localInverse hFD hn
  change ContDiffAt ℝ ∞ (e.symm : ℝ → ℝ) (A t) at hS
  rw [ht] at hS
  have hh : ((τ).symm : ℝ → ℝ) =ᶠ[𝓝 s] e.symm := by
    have hO : ∀ᶠ s' in 𝓝 s, s' ∈ e.target := e.open_target.mem_nhds he
    filter_upwards [hO] with s' hs'
    apply (τ).injective
    change A ((τ).symm s') = A (e.symm s')
    exact ((τ).apply_symm_apply s').trans (e.right_inv hs').symm
  exact hS.congr_of_eventuallyEq hh

theorem arclengthOrderIso_symm_hasDerivAt (s : ℝ) :
    HasDerivAt ((τ).symm : ℝ → ℝ) (‖deriv ρ ((τ).symm s)‖⁻¹) s := by
  have hC : ContinuousAt ((τ).symm : ℝ → ℝ) s :=
    (arclengthOrderIso_symm_smooth ρ T hT hρ hreg hper).continuous.continuousAt
  have hD := hasDerivAt_arclengthClock ρ hρ ((τ).symm s)
  exact hD.of_local_left_inverse hC (norm_ne_zero_iff.mpr (hreg _))
    (Filter.Eventually.of_forall fun t ↦ (τ).apply_symm_apply t)

def arclengthDiffeomorph : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := (τ).toEquiv
  contMDiff_toFun := (arclengthClock_smooth ρ hρ hreg).contMDiff
  contMDiff_invFun := (arclengthOrderIso_symm_smooth ρ T hT hρ hreg hper).contMDiff

theorem arclengthDiffeomorph_apply (t : ℝ) :
    arclengthDiffeomorph ρ T hT hρ hreg hper t = A t := rfl

theorem arclengthDiffeomorph_symm_add_zsmul (s : ℝ) (n : ℤ) :
    (τ).symm (s+n • A T) = (τ).symm s+n • T := by
  apply (τ).injective
  calc
    _ = s+n • A T := (τ).apply_symm_apply _
    _ = A ((τ).symm s + n • T) := by
      rw [arclengthClock_add_zsmul ρ T hρ hper]
      exact congrArg (· + n • A T) ((τ).apply_symm_apply s).symm
    _ = _ := rfl

theorem arclengthOrderIso_preserves_period_classes (s t : ℝ) :
    (s : AddCircle T) = (t : AddCircle T) ↔
      (τ s : AddCircle (A T)) = (τ t : AddCircle (A T)) := by
  constructor
  · rintro h
    obtain ⟨n,rfl⟩ := coe_addCircle_eq_iff_zsmul.mp h
    exact coe_addCircle_eq_iff_zsmul.mpr ⟨n,arclengthClock_add_zsmul ρ T hρ hper t n⟩
  · intro h
    obtain ⟨n,hn'⟩ := coe_addCircle_eq_iff_zsmul.mp h
    refine coe_addCircle_eq_iff_zsmul.mpr ⟨n,(τ).injective ?_⟩
    exact hn'.trans (arclengthClock_add_zsmul ρ T hρ hper t n).symm

end

end CannasHarness.Smooth.Ch05Billiard
