import CannasHarness.CodexAIGCVariation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! # The action of a path on a manifold
Cannas da Silva §19.3, physical PDF 123:b001–b004.
This uses the actual tangent bundle rather than a single coordinate model. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold
open Set Bundle

namespace CannasHarness.Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

/-- The velocity lift into the tangent bundle on the interval. -/
def velocityLift (γ : ℝ → M) (a b t : ℝ) : TangentBundle I M :=
  ⟨γ t, mfderivWithin R I γ (Icc a b) t (show ℝ from 1)⟩

private def unitAtTime (t : ℝ) : TangentBundle R ℝ := ⟨t, (show ℝ from 1)⟩

private theorem contMDiff_unitAtTime :
    ContMDiff R (R).tangent ∞ unitAtTime := by
  change ContMDiff R (R).tangent ∞
    ((tangentBundleModelSpaceDiffeomorph R (⊤ : ℕ∞)).symm ∘ fun t : ℝ ↦ (t, 1))
  apply (tangentBundleModelSpaceDiffeomorph R (⊤ : ℕ∞)).symm.contMDiff.comp
  rw [← modelWithCornersSelf_prod]
  exact (show ContDiff ℝ ∞ (fun t : ℝ ↦ (t, (1 : ℝ))) by fun_prop).contMDiff

/-- The lift is genuinely smooth on any nondegenerate closed interval. -/
theorem velocityLift_contMDiffOn (γ : ℝ → M) {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b)) :
    ContMDiffOn R (I : ModelWithCorners ℝ E E).tangent ∞ (velocityLift (E := E) γ a b) (Icc a b) := by
  have hu : UniqueMDiffOn R (Icc a b) :=
    (uniqueDiffOn_Icc hab).uniqueMDiffOn
  exact (hγ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu).comp
    contMDiff_unitAtTime.contMDiffOn (fun _ h ↦ h)

/-- The printed integral of the Lagrangian on the lifted path. -/
def manifoldAction (L : TangentBundle I M → ℝ)
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (velocityLift (E := E) γ a b t)

/-- A smooth path and a continuous Lagrangian give an integrable
action density on the time interval. -/
theorem manifoldAction_integrable (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ : ℝ → M) {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b)) :
    IntervalIntegrable (fun t ↦ L (velocityLift (E := E) γ a b t)) MeasureTheory.volume a b :=
  (hL.comp_continuousOn (velocityLift_contMDiffOn γ hab hγ).continuousOn)
    |>.intervalIntegrable_of_Icc hab.le

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- On a Euclidean model space this gives exactly the existing
coordinate action, rather than a different choice of derivative. -/
theorem manifoldAction_eq_coordinateAction (F : E × E → ℝ)
    (γ : ℝ → E) (a b : ℝ) :
    manifoldAction
      (F ∘ (tangentBundleModelSpaceDiffeomorph I (⊤ : ℕ∞))) γ a b =
        CannasHarness.Variation.action F γ a b := by
  unfold manifoldAction CannasHarness.Variation.action
  congr 1
  funext t
  change F (γ t, (show E from mfderivWithin R I γ (Icc a b) t (show ℝ from 1))) =
    F (γ t, derivWithin γ (Icc a b) t)
  rw [mfderivWithin_eq_fderivWithin]
  rfl

#print axioms manifoldAction_integrable
#print axioms manifoldAction_eq_coordinateAction
#print axioms velocityLift
#print axioms velocityLift_contMDiffOn
#print axioms manifoldAction
end CannasHarness.Variation.Ch19
