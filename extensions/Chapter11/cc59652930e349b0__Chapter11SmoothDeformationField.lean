import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # A genuine smooth vector field from a smooth deformation of the identity
The field is the actual time derivative. Smoothness follows by composing the
bundled native tangent map with the actual zero/constant sections of a product.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SmoothDeformationField
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def velocity (Phi : M × ℝ → M) (p : M) : TangentSpace IM p :=
  mfderiv ((IM).prod IR) IM Phi (p,0) (0,1)

theorem velocity_section_smooth (Phi : M × ℝ → M)
    (hPhi : ContMDiff ((IM).prod IR) IM ∞ Phi) (h0 : ∀ p, Phi (p,0) = p) :
    ContMDiff IM (IM).tangent ∞ (fun p => (⟨p,velocity Phi p⟩ : TangentBundle IM M)) := by
  let fg : M → TangentBundle IM M := fun p => TotalSpace.mk' E p 0
  have sfg : ContMDiff IM (IM).tangent ∞ fg := Bundle.contMDiff_zeroSection ℝ (TangentSpace IM : M → Type _)
  let fv : M → TangentBundle IR ℝ := fun _ => TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ)
  have sfv : ContMDiff IM (IR).tangent ∞ fv := contMDiff_const
  let F1 : M → TangentBundle IM M × TangentBundle IR ℝ := fun p => (fg p,fv p)
  have h1 : ContMDiff IM ((IM).tangent.prod (IR).tangent) ∞ F1 := sfg.prodMk sfv
  let F2 : TangentBundle IM M × TangentBundle IR ℝ → TangentBundle ((IM).prod IR) (M × ℝ) :=
    (equivTangentBundleProd IM M IR ℝ).symm
  have h2 : ContMDiff ((IM).tangent.prod (IR).tangent) ((IM).prod IR).tangent ∞ F2 :=
    contMDiff_equivTangentBundleProd_symm
  let F3 : TangentBundle ((IM).prod IR) (M × ℝ) → TangentBundle IM M := tangentMap ((IM).prod IR) IM Phi
  have h3 : ContMDiff ((IM).prod IR).tangent (IM).tangent ∞ F3 :=
    hPhi.contMDiff_tangentMap (by simp)
  have hs := (h3.comp h2).comp h1
  convert hs using 1
  funext p
  change (⟨p,velocity Phi p⟩ : TangentBundle IM M) = ⟨Phi (p,0),velocity Phi p⟩
  rw [h0 p]

def field (Phi : M × ℝ → M) (hPhi : ContMDiff ((IM).prod IR) IM ∞ Phi)
    (h0 : ∀ p, Phi (p,0) = p) : SmoothVectorField E M where
  atPoint := velocity Phi
  smooth := velocity_section_smooth Phi hPhi h0

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem velocity_eq_orbitDerivative (Phi : M × ℝ → M)
    (hPhi : ContMDiff ((IM).prod IR) IM ∞ Phi) (p : M) :
    velocity Phi p = mfderiv IR IM (fun t : ℝ => Phi (p,t)) 0 (1 : ℝ) := by
  have hslice : ContMDiff IR ((IM).prod IR) ∞ (fun t : ℝ => (p,t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hh := mfderiv_comp (0 : ℝ) (hPhi.mdifferentiableAt (by simp))
    (hslice.mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun hh (1 : ℝ)
  rw [mfderiv_prod_right] at hv
  exact hv.symm
end CannasHarness.Smooth.Ch11SmoothDeformationField
