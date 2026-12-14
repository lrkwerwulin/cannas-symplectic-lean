import CannasHarness.Chapter14ActualRealTangentPullback
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Actual manifold differential pullback and fieldwise type naturality

A pointwise field is a dependent family on the literal native tangent
complexifications. Pullback uses the actual mfderiv at every input point,
then scalar extension from ℝ to ℂ. These identities are fieldwise:
no smoothness or integrability of the fields is asserted.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Fields
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

abbrev cxNativePointAlt (k : ℕ) (x : M) := ActualAlt (Fin k) (Cx (TangentSpace 𝓘(ℝ,E) x))
abbrev cxNativeAltField (k : ℕ) := (x : M) → cxNativePointAlt E M k x
abbrev cxNativeJField := (x : M) → TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N]

def cxNativeFieldPull {k : ℕ} (g : M → N) (w : cxNativeAltField F N k) : cxNativeAltField E M k :=
  fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap (w (g x))

theorem cx_native_field_pull_eval {k : ℕ} (g : M → N) (w : cxNativeAltField F N k) (x : M)
    (v : Fin k → ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,E) x) :
    cxNativeFieldPull E M F N g w x v =
      w (g x) (fun j => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap.baseChange ℂ (v j)) := rfl

theorem cx_native_field_pull_on_pure_tensors {k : ℕ} (g : M → N) (w : cxNativeAltField F N k)
    (x : M) (a : Fin k → ℂ) (v : Fin k → TangentSpace 𝓘(ℝ,E) x) :
    cxNativeFieldPull E M F N g w x (fun j => a j ⊗ₜ[ℝ] v j) =
      w (g x) (fun j => a j ⊗ₜ[ℝ] mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (v j)) :=
  cx_alt_real_pull_tmul (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap (w (g x)) a v

end Fields

section Composition
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

theorem cx_native_field_pull_id {k : ℕ} (w : cxNativeAltField E M k) :
    cxNativeFieldPull E M E M id w = w := by
  funext x
  change cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (@id M) x).toLinearMap (w x) = w x
  rw [mfderiv_id]
  change cxAltRealPull (LinearMap.id : TangentSpace 𝓘(ℝ,E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (w x) = w x
  rw [cx_alt_real_pull_id, LinearMap.id_apply]

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N]
variable (G P : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [ChartedSpace G P]

theorem cx_native_field_pull_comp {k : ℕ} (f : M → N) (g : N → P)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) f) (hg : MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,G) g)
    (w : cxNativeAltField G P k) :
    cxNativeFieldPull E M G P (g ∘ f) w = cxNativeFieldPull E M F N f (cxNativeFieldPull F N G P g w) := by
  funext x
  change cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,G) (g ∘ f) x).toLinearMap (w (g (f x))) =
    cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).toLinearMap
      (cxAltRealPull (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,G) g (f x)).toLinearMap (w (g (f x))))
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  change cxAltRealPull ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,G) g (f x)).toLinearMap.comp
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).toLinearMap) (w (g (f x))) = _
  rw [cx_alt_real_pull_comp, LinearMap.comp_apply]

end Composition

section Projections
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

def cxNativeFieldProjection (J : cxNativeJField E M)
    (hJ : ∀ (x : M) (z : TangentSpace 𝓘(ℝ,E) x), J x (J x z) = -z)
    {k : ℕ} (p : Fin (k+1)) (w : cxNativeAltField E M k) : cxNativeAltField E M k :=
  fun x => cxNativeTypeProjection E (J x : E →L[ℝ] E) (hJ x) p (w x)

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N]

theorem cx_native_field_projection_natural (JM : cxNativeJField E M) (JN : cxNativeJField F N)
    (hJM : ∀ (x : M) (z : TangentSpace 𝓘(ℝ,E) x), JM x (JM x z) = -z)
    (hJN : ∀ (y : N) (z : TangentSpace 𝓘(ℝ,F) y), JN y (JN y z) = -z)
    (g : M → N)
    (hg : ∀ (x : M) (z : TangentSpace 𝓘(ℝ,E) x),
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (JM x z) =
        JN (g x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x z))
    {k : ℕ} (p : Fin (k+1)) (w : cxNativeAltField F N k) :
    cxNativeFieldProjection E M JM hJM p (cxNativeFieldPull E M F N g w) =
      cxNativeFieldPull E M F N g (cxNativeFieldProjection F N JN hJN p w) := by
  funext x
  let D : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x
  let A : E →L[ℝ] E := JM x
  let B : F →L[ℝ] F := JN (g x)
  exact DFunLike.congr_fun
    (cx_native_real_tangent_projection_natural E F A (hJM x) B (hJN (g x)) D (hg x) p)
    (w (g x))

end Projections

#print axioms cxNativeFieldPull
#print axioms cx_native_field_pull_eval
#print axioms cx_native_field_pull_on_pure_tensors
#print axioms cx_native_field_pull_id
#print axioms cx_native_field_pull_comp
#print axioms cxNativeFieldProjection
#print axioms cx_native_field_projection_natural

end CannasHarness.Chapter14ActualComplexification
