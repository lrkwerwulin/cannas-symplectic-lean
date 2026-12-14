import CannasHarness.Chapter23ActualCircleFourNativeTangent
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Literal original moment-fibre subtype and actual orbit-quotient
projection. The smooth atlases and their genuinely adapted local chart
identities are supplied; this checks actual tangent pullbacks only. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Manifold ContDiff
open Manifold

namespace CannasHarness.Ch23CircleFourNativeTangentRaw
open Ch23CircleFourNativeTangent Ch23CircleFourCoordinateReduction

theorem literal_original_zero_orbit_native_tangent
    {E L F M G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [Group G]
    (μ : M → ℝ)
    [ChartedSpace L {x : M // μ x = 0}] [MulAction G {x : M // μ x = 0}]
    [ChartedSpace F (Quotient (MulAction.orbitRel G {x : M // μ x = 0}))]
    (p : {x : M // μ x = 0})
    (h : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ
      (Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})) p)
    (w : E [⋀^Fin 2]→L[ℝ] ℝ)
    (ham : ∀ v : E, w ![(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) h.orbit (0 : ℝ) : ℝ →L[ℝ] E) (1 : ℝ),v] =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p.val) v)
    (hn : ∀ u : E, (∀ v : E, w ![u,v] = 0) → u = 0) :
    let i : {x : M // μ x = 0} → M := Subtype.val
    let π : {x : M // μ x = 0} → Quotient (MulAction.orbitRel G {x : M // μ x = 0}) :=
      Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})
    let di : L →L[ℝ] E := mfderiv 𝓘(ℝ,L) 𝓘(ℝ,E) i p
    let dπ : L →L[ℝ] F := mfderiv 𝓘(ℝ,L) 𝓘(ℝ,F) π p
    ∃ η : F [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ u v : L, w ![di u,di v] = η ![dπ u,dπ v]) ∧
      (∀ U : F, (∀ V₀ : F, η ![U,V₀] = 0) → U = 0) := by
  let r := Quotient.mk (MulAction.orbitRel G {x : M // μ x = 0})
  let i : {x : M // μ x = 0} → M := Subtype.val
  let di : L →L[ℝ] E := mfderiv 𝓘(ℝ,L) 𝓘(ℝ,E) i p
  let dr : L →L[ℝ] F := mfderiv 𝓘(ℝ,L) 𝓘(ℝ,F) r p
  let η : F [⋀^Fin 2]→L[ℝ] ℝ := actualTransverseTangentTensor μ r p h w
  refine ⟨η,?_,actual_transverse_tensor_nondegenerate μ r p h w ham hn⟩
  intro u v
  have hNative := actual_tangent_pullbacks_equal μ r p h w ham
  have hp := congrArg (fun σ : L [⋀^Fin 2]→L[ℝ] ℝ ↦ σ ![u,v]) hNative
  change w (fun k : Fin 2 ↦ di (![u,v] k)) = η (fun k : Fin 2 ↦ dr (![u,v] k)) at hp
  have hi : (fun k : Fin 2 ↦ di (![u,v] k)) = ![di u,di v] :=
    funext (by intro k; fin_cases k <;> rfl)
  have hr : (fun k : Fin 2 ↦ dr (![u,v] k)) = ![dr u,dr v] :=
    funext (by intro k; fin_cases k <;> rfl)
  rwa [hi,hr] at hp

#print axioms literal_original_zero_orbit_native_tangent

end CannasHarness.Ch23CircleFourNativeTangentRaw

