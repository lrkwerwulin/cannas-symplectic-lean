import CannasHarness.Chapter22ActualHW17LiePoissonJacobi
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Cannas HW17 (7), read from the stronger already proved identity: the
actual Jacobiator is represented by a smooth alternating trilinear form on
the actual cotangent space at every point. The individual Leibniz laws are
also checked on the actual smooth functions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch22HW17
open scoped CannasHarness.Smooth.Ch22HW17

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
local notation "D" => Hw17LieDual L

abbrev Hw17ActualTrivector := (StrongDual ℝ D) [⋀^Fin 3]→L[ℝ] ℝ

-- Give elaboration the stock operator norm on this exact induced dual type.
local instance hw17TrivectorSeminorm : SeminormedAddCommGroup (Hw17ActualTrivector L) :=
  ContinuousAlternatingMap.instSeminormedAddCommGroup
    (𝕜 := ℝ) (E := StrongDual ℝ D) (F := ℝ) (ι := Fin 3)

local instance hw17TrivectorNorm : NormedAddCommGroup (Hw17ActualTrivector L) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
    (𝕜 := ℝ) (E := StrongDual ℝ D) (F := ℝ) (ι := Fin 3)

local instance hw17TrivectorNormedSpace : NormedSpace ℝ (Hw17ActualTrivector L) :=
  ContinuousAlternatingMap.instNormedSpace
    (𝕜 := ℝ) (𝕜' := ℝ) (E := StrongDual ℝ D) (F := ℝ) (ι := Fin 3)

theorem hw17LiePoissonJacobiator_smooth {f g h : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (hw17LiePoissonJacobiator L f g h) :=
  ((hw17LiePoissonBracket_smooth L (hw17LiePoissonBracket_smooth L hf hg) hh).add
    (hw17LiePoissonBracket_smooth L (hw17LiePoissonBracket_smooth L hg hh) hf)).add
      (hw17LiePoissonBracket_smooth L (hw17LiePoissonBracket_smooth L hh hf) hg)

/-- A genuine smooth trivector field representing the Jacobiator upon
evaluation on the three actual differentials. -/
theorem homework17_7_actual_jacobiator_isTrivector :
    ∃ T : D → Hw17ActualTrivector L, ContDiff ℝ ∞ T ∧
      ∀ f g h : D → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
        ∀ ξ : D, hw17LiePoissonJacobiator L f g h ξ =
          T ξ ![fderiv ℝ f ξ,fderiv ℝ g ξ,fderiv ℝ h ξ] := by
  refine ⟨fun _ => 0,contDiff_const,?_⟩
  intro f g h hf hg hh ξ
  have he := congrFun (homework17_8_actual_liePoisson_jacobi L hf hg hh) ξ
  simpa using he

theorem homework17_7_actual_jacobiator_skew {f g h : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    hw17LiePoissonJacobiator L f g h = -hw17LiePoissonJacobiator L g f h := by
  rw [homework17_8_actual_liePoisson_jacobi L hf hg hh,
    homework17_8_actual_liePoisson_jacobi L hg hf hh,neg_zero]

private theorem hw17SmoothLinearCombination {f k : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) (a b : ℝ) :
    ContDiff ℝ ∞ (a • f + b • k) :=
  (hf.const_smul a).add (hk.const_smul b)

theorem homework17_7_actual_jacobiator_trilinear {f g h k : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hk : ContDiff ℝ ∞ k) (a b : ℝ) :
    hw17LiePoissonJacobiator L (a • f + b • k) g h =
       a • hw17LiePoissonJacobiator L f g h + b • hw17LiePoissonJacobiator L k g h ∧
    hw17LiePoissonJacobiator L f (a • g + b • k) h =
       a • hw17LiePoissonJacobiator L f g h + b • hw17LiePoissonJacobiator L f k h ∧
    hw17LiePoissonJacobiator L f g (a • h + b • k) =
       a • hw17LiePoissonJacobiator L f g h + b • hw17LiePoissonJacobiator L f g k := by
  have J {x y z : D → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :=
    homework17_8_actual_liePoisson_jacobi L hx hy hz
  simp [J hf hg hh,J hk hg hh,J hf hk hh,J hf hg hk,
    J (hw17SmoothLinearCombination L hf hk a b) hg hh,
    J hf (hw17SmoothLinearCombination L hg hk a b) hh,
    J hf hg (hw17SmoothLinearCombination L hh hk a b)]

theorem homework17_7_actual_jacobiator_derivations {f g h k : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hk : ContDiff ℝ ∞ k) :
    hw17LiePoissonJacobiator L (f*k) g h =
      f * hw17LiePoissonJacobiator L k g h + k * hw17LiePoissonJacobiator L f g h ∧
    hw17LiePoissonJacobiator L f (g*k) h =
      g * hw17LiePoissonJacobiator L f k h + k * hw17LiePoissonJacobiator L f g h ∧
    hw17LiePoissonJacobiator L f g (h*k) =
      h * hw17LiePoissonJacobiator L f g k + k * hw17LiePoissonJacobiator L f g h := by
  have J {x y z : D → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :=
    homework17_8_actual_liePoisson_jacobi L hx hy hz
  have hfk : ContDiff ℝ ∞ (f*k) := hf.mul hk
  have hgk : ContDiff ℝ ∞ (g*k) := hg.mul hk
  have hhk : ContDiff ℝ ∞ (h*k) := hh.mul hk
  rw [J hfk hg hh,J hk hg hh,J hf hg hh,J hf hgk hh,
    J hf hk hh,J hf hg hhk,J hf hg hk]
  simp

#print axioms hw17LiePoissonJacobiator_smooth
#print axioms homework17_7_actual_jacobiator_isTrivector
#print axioms homework17_7_actual_jacobiator_skew
#print axioms homework17_7_actual_jacobiator_trilinear
#print axioms homework17_7_actual_jacobiator_derivations
end CannasHarness.Smooth.Ch22HW17
