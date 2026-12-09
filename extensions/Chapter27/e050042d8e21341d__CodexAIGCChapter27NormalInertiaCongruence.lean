import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Real.Sqrt

noncomputable section

namespace CannasHarness.Chapter27NormalInertiaCongruence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Restriction of an algebraic bilinear form to a specified linear map. -/
def pullQuadratic {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : E →ₗ[ℝ] Module.Dual ℝ E) (F : U →ₗ[ℝ] E) : QuadraticForm ℝ U :=
  LinearMap.BilinMap.toQuadraticMap <|
    LinearMap.mk₂ ℝ (fun x y ↦ B (F x) (F y))
      (by intros; simp) (by intros; simp [smul_eq_mul])
      (by intros; simp) (by intros; simp [smul_eq_mul])

theorem pullQuadratic_apply {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : E →ₗ[ℝ] Module.Dual ℝ E) (F : U →ₗ[ℝ] E) (x : U) :
    pullQuadratic B F x = B (F x) (F x) := rfl

/-- The two restrictions agree under projection along the radical, as
soon as the projected map is injective and both coordinates model the
same finite-dimensional normal space. -/
theorem equivalent_along_radical [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] Module.Dual ℝ E) (K N : Submodule ℝ E)
    (hKN : IsCompl K N) (hRad : K ≤ B.ker)
    (hSym : ∀ x y, B x y = B y x) (F : N →ₗ[ℝ] E)
    (hInj : ∀ x : N, F x ∈ K → x = 0) :
    QuadraticMap.Equivalent (pullQuadratic B F) (pullQuadratic B N.subtype) := by
  let P := N.projectionOnto K hKN.symm
  let T := P.comp F
  have hTi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hInj x
    exact (Submodule.projectionOnto_apply_eq_zero_iff hKN.symm).mp hx
  let e := T.linearEquivOfInjective hTi rfl
  refine ⟨{toLinearEquiv := e, map_app' := ?_}⟩
  intro x
  change B ((P (F x) : N) : E) ((P (F x) : N) : E) = B (F x) (F x)
  let y := (P (F x) : E)
  have hDiff : F x - y ∈ K := N.sub_projection_mem hKN.symm (F x)
  have hB : B (F x - y) = 0 := hRad hDiff
  have hy : B (F x) = B y := by
    rw [map_sub] at hB
    exact sub_eq_zero.mp hB
  calc
    _ = B (F x) y := congrArg (fun L : Module.Dual ℝ E ↦ L y) hy.symm
    _ = B y (F x) := hSym _ _
    _ = B (F x) (F x) := congrArg (fun L : Module.Dual ℝ E ↦ L (F x)) hy.symm

/-- Positive scaling of a real quadratic form preserves both intrinsic
signatures, by the genuine linear homothety of ratio √s. -/
theorem equivalent_pos_smul (Q : QuadraticForm ℝ E) {s : ℝ} (hs : 0 < s) :
    QuadraticMap.Equivalent (s • Q) Q := by
  let a := Real.sqrt s
  have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hs)
  refine ⟨{toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E a ha, map_app' := ?_}⟩
  intro x
  change Q (a • x) = s • Q x
  rw [Q.map_smul]
  have hsq : a * a = s := by
    rw [← pow_two]
    exact Real.sq_sqrt hs.le
  rw [hsq]

end CannasHarness.Chapter27NormalInertiaCongruence
