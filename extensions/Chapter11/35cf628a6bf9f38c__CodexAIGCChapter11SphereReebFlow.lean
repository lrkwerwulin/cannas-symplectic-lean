import CannasHarness.CodexAIGCChapter11SphereRotation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold InnerProductSpace
open Metric

namespace CannasHarness.Smooth.Ch11Sphere

variable (n : ℕ)
local notation "A₀" => ReebSphereAmbient n
local notation "S₀" => ReebUnitSphere n
local notation "M₀" => SphereModel n
local notation "I₀" => 𝓡 (2 * n + 1)
local notation "I₁" => 𝓘(ℝ,ReebSphereAmbient n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

local instance dimSphereAmbientDerivative : Fact (Module.finrank ℝ A₀ = (2 * n + 1) + 1) :=
  ⟨by simp⟩

set_option maxHeartbeats 700000 in
theorem rotate_derivative_push (t : ℝ) (p : S₀) :
    spherePush n (rotate n t p) (mfderiv Iᵣ I₀ (fun s ↦ rotate n s p) t (1 : ℝ)) =
      (2 : ℝ) • quarterTurn n (rotate n t p).val := by
  let f : ℝ → S₀ := fun s ↦ rotate n s p
  let g : S₀ → A₀ := Subtype.val
  let v : A₀ := (2 : ℝ) • quarterTurn n (g (f t))
  let F : ℝ × S₀ → S₀ := fun z ↦ rotate n z.1 z.2
  let G : ℝ → ℝ × S₀ := fun s ↦ (s,p)
  have hF : ContMDiff ((Iᵣ).prod I₀) I₀ ∞ F := rotate_contMDiff n
  have hG : ContMDiff Iᵣ ((Iᵣ).prod I₀) ∞ G := contMDiff_id.prodMk contMDiff_const
  have hf : ContMDiff Iᵣ I₀ ∞ f := by
    change ContMDiff Iᵣ I₀ ∞ (F ∘ G)
    exact ContMDiff.comp (f := G) (g := F) hF hG
  have hg : ContMDiff I₀ I₁ ∞ g := contMDiff_coe_sphere
  have h : mfderiv Iᵣ I₁ (g ∘ f) t =
      (mfderiv I₀ I₁ g (f t)).comp (mfderiv Iᵣ I₀ f t) :=
    mfderiv_comp (f := f) (g := g) t (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hder : HasDerivAt (g ∘ f) v t := ambientRotate_hasDerivAt n t p.val
  have happ : mfderiv Iᵣ I₁ (g ∘ f) t =
      (ContinuousLinearMap.id ℝ ℝ).smulRight v := by
    rw [mfderiv_eq_fderiv]
    exact hder.hasFDerivAt.fderiv
  change ((mfderiv I₀ I₁ g (f t)).comp (mfderiv Iᵣ I₀ f t)) (1 : ℝ) = v
  rw [← h, happ]
  change (1 : ℝ) • v = v
  exact one_smul ℝ v

/-- Each rotation curve is an integral curve of the genuine lifted tangent field. -/
theorem rotate_integral (t : ℝ) (p : S₀) :
    mfderiv Iᵣ I₀ (fun s ↦ rotate n s p) t (1 : ℝ) = reebTangent n (rotate n t p) := by
  apply spherePush_injective n (rotate n t p)
  rw [rotate_derivative_push, reebTangent_push]

end CannasHarness.Smooth.Ch11Sphere
