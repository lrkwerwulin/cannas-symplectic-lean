import CannasHarness.Chapter25ActualSmoothDualProper

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
open CannasHarness.Smooth.Ch25ActualSmoothDual

namespace CannasChapter25SmoothDualRaw

theorem literal_torus_smooth_dual_is_proper :
    let Q : ℝ × ℝ → Real.Angle × Real.Angle := fun z => ((z.1 : Real.Angle),(z.2 : Real.Angle))
    let A : Measure (Real.Angle × Real.Angle) :=
      Measure.map Q (volume.restrict (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi))
    CompactSpace (Real.Angle × Real.Angle) ∧
    ∃ S : Submodule ℝ C(Real.Angle × Real.Angle,ℝ),
      (∀ f, f ∈ S ↔ ContDiff ℝ ∞ (fun z => f (Q z))) ∧
      ∃ L : S →L[ℝ] ℝ, (∀ f, L f = f.val (0,0)) ∧
        ∀ (ρ : Real.Angle × Real.Angle → ℝ), Integrable ρ A →
          ¬ ∀ f, L f = ∫ p, f.val p * ρ p ∂A :=
  ⟨flatTorus_compact,SmoothTorusTests,fun _ => Iff.rfl,
    originEvaluation,originEvaluation_apply,originEvaluation_not_regular_density⟩

#print axioms literal_torus_smooth_dual_is_proper
end CannasChapter25SmoothDualRaw
