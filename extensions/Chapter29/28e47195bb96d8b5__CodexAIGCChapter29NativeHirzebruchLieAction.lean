import CannasHarness.CodexAIGCChapter29NativeHirzebruchSymplecticAction
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The original product of two Mathlib circles, with its actual
compact Lie group structure and actual smooth coordinate action. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

abbrev HirzCircleModel := EuclideanSpace ℝ (Fin 1)
abbrev HirzLieModel := HirzCircleModel × HirzCircleModel

instance hirzTorusChartedSpace : ChartedSpace HirzLieModel HirzTorus :=
  inferInstanceAs (ChartedSpace (ModelProd HirzCircleModel HirzCircleModel) HirzTorus)

local notation "I𝕋" => 𝓘(ℝ,HirzLieModel)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)
local notation "Iℂ" => 𝓘(ℝ,ℂ)

theorem hirzLie_model_prod : I𝕋 = (𝓡 1).prod (𝓡 1) :=
  modelWithCornersSelf_prod

instance hirzTorusLieGroup : LieGroup I𝕋 ∞ HirzTorus := by
  have h : LieGroup ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) :=
    Prod.instLieGroup (I := 𝓡 1) (I' := 𝓡 1)
  rw [hirzLie_model_prod]
  exact h

instance hirzTorusIsManifold : IsManifold I𝕋 ∞ HirzTorus :=
  hirzTorusLieGroup.toContMDiffMul.toIsManifold

local instance hirzComplexMul : ContMDiffMul Iℂ ∞ ℂ where
  contMDiff_mul := ((contDiff_mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1*z.2)).contMDiff).comp
    (contMDiff_fst.prodMk_space contMDiff_snd)

theorem hirzCircleCoe_contMDiff :
    ContMDiff (𝓡 1) Iℂ ∞ (fun g : Circle ↦ (g:ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

/-- Native smoothness of the action in both the torus and ambient
coordinates; each entry is the actual original weight expression. -/
theorem hirzScale_contMDiff (n : ℕ) :
    ContMDiff ((I𝕋).prod I𝔸) I𝔸 ∞ (fun x : HirzTorus × HirzAmbient ↦ hirzScale n x.1 x.2) := by
  rw [hirzLie_model_prod]
  let A : HirzTorus × HirzAmbient → ℂ := fun x ↦ (x.1.1 : ℂ)
  let B : HirzTorus × HirzAmbient → ℂ := fun x ↦ (x.1.2 : ℂ)
  let I := ((𝓡 1).prod (𝓡 1)).prod I𝔸
  have hA : ContMDiff I Iℂ ∞ A := hirzCircleCoe_contMDiff.comp
    (contMDiff_fst.comp contMDiff_fst)
  have hB : ContMDiff I Iℂ ∞ B := hirzCircleCoe_contMDiff.comp
    (contMDiff_snd.comp contMDiff_fst)
  have hU (i : Fin 2) : ContMDiff I Iℂ ∞ (fun x : HirzTorus × HirzAmbient ↦ x.2.1 i) :=
    (firstCoord i).contDiff.contMDiff.comp contMDiff_snd
  have hV (i : Fin 2) : ContMDiff I Iℂ ∞ (fun x : HirzTorus × HirzAmbient ↦ x.2.2 i) :=
    (secondCoord i).contDiff.contMDiff.comp contMDiff_snd
  have hPow : ContMDiff I Iℂ ∞ (fun x ↦ B x ^ n) := hB.pow n
  have h₁ : ContMDiff I 𝓘(ℝ,HirzPair) ∞
      (fun x : HirzTorus × HirzAmbient ↦ (hirzScale n x.1 x.2).1) := by
    apply contMDiff_pi_space.2
    intro i
    fin_cases i
    · have he : (fun x : HirzTorus × HirzAmbient ↦ (hirzScale n x.1 x.2).1 0) =
          fun x ↦ (A x * B x ^ n) * x.2.1 0 := by
        funext x
        change (((x.1.1*x.1.2^n:Circle):ℂ))*x.2.1 0 = _
        rw [Circle.coe_mul,Circle.coe_pow]
      change ContMDiff I Iℂ ∞ (fun x : HirzTorus × HirzAmbient ↦ (hirzScale n x.1 x.2).1 0)
      rw [he]
      exact (hA.mul hPow).mul (hU 0)
    · exact hA.mul (hU 1)
  have h₂ : ContMDiff I 𝓘(ℝ,HirzPair) ∞
      (fun x : HirzTorus × HirzAmbient ↦ (hirzScale n x.1 x.2).2) := by
    apply contMDiff_pi_space.2
    intro i
    fin_cases i
    · exact hB.mul (hV 0)
    · exact hB.mul (hV 1)
  exact h₁.prodMk_space h₂

/-- The compact group action required by the native moment map
interface, on exactly the same representative carrier. -/
def hirzNativeAction (n : ℕ) :
    SmoothAction HirzLieModel HirzTorus HirzAmbient HirzAmbient where
  action := hirzScale n
  one := hirzScale_one n
  mul := hirzScale_mul n
  smooth := hirzScale_contMDiff n

theorem hirzNativeAction_symplectic (n : ℕ) :
    (hirzNativeAction n).IsSymplectic hirzAmbientSymplectic :=
  hirzScale_pullback n

end CannasHarness.Delzant.Ch29Hirzebruch
