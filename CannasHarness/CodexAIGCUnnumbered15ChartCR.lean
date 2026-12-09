import CannasHarness.CodexAIGCUnnumbered15ZeroComparison
import CannasHarness.CodexAIGCUnnumbered15ZeroKernel
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
open scoped ComplexConjugate

namespace CannasHarness.Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem all_smul_of_map_I (L : E →L[ℝ] ℂ)
    (h : ∀ v : E, L (Complex.I • v) = Complex.I * L v) (c : ℂ) (v : E) :
    L (c • v) = c * L v := by
  have hdecomp (z : ℂ) : (z.re : ℂ) + z.im * Complex.I = z := Complex.re_add_im z
  have hsmul : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← hdecomp c]
    rw [add_smul, mul_smul]
    rfl
  rw [hsmul, map_add, map_smul, map_smul, h]
  change (c.re : ℂ) * L v + (c.im : ℂ) * (Complex.I * L v) = c * L v
  rw [← mul_assoc, ← add_mul, hdecomp]

/-- An actual real continuous differential in a complex model space promotes
to a complex continuous differential precisely under the Cauchy–Riemann equation. -/
theorem chart_hasFDerivAt_complex_iff_CR {f : E → ℂ} {x : E} {L : E →L[ℝ] ℂ}
    (hreal : HasFDerivAt f L x) :
    DifferentiableAt ℂ f x ↔ ∀ v : E, L (Complex.I • v) = Complex.I * L v := by
  constructor
  · intro hc v
    have he := hreal.unique (hc.hasFDerivAt.restrictScalars ℝ)
    exact calc
      L (Complex.I • v) = (fderiv ℂ f x) (Complex.I • v) :=
        congrArg (fun A : E →L[ℝ] ℂ => A (Complex.I • v)) he
      _ = Complex.I * (fderiv ℂ f x) v := (fderiv ℂ f x).map_smul Complex.I v
      _ = Complex.I * L v :=
        congrArg (fun A : E →L[ℝ] ℂ => Complex.I * A v) he.symm
  · intro h
    let Lc : E →L[ℂ] ℂ :=
      { toFun := L
        map_add' := L.map_add
        map_smul' := all_smul_of_map_I L h
        cont := L.continuous }
    have he : Lc.restrictScalars ℝ = L := by ext v; rfl
    exact (hasFDerivAt_of_restrictScalars ℝ hreal he).differentiableAt

#print axioms chart_hasFDerivAt_complex_iff_CR

section ActualAtlas
open scoped ContDiff Manifold
open Set

variable {C M : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [FiniteDimensional ℝ C] [TopologicalSpace M] [ChartedSpace C M]
  [IsManifold 𝓘(ℝ, C) ∞ M]

/-- The original complex-valued zero-form with the supplied scalar value
on the empty tuple. -/
def complexFunctionZeroForm (f : M → ℂ) : ComplexForm C M 0 :=
  fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ C (Fin 0) (f p)

/-- The actual exterior derivative on a scalar zero-form is the ordinary
real coordinate derivative pulled back by the original atlas chart. -/
theorem exteriorDerivative_complexFunctionZeroForm_apply
    (f : M → ℂ) (p : M) (u : TangentSpace 𝓘(ℝ, C) p) :
    (ComplexForm.exteriorDerivative (complexFunctionZeroForm f)) p ![u] =
      fderiv ℝ (f ∘ (chartAt C p).symm) (chartAt C p p)
        (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) p u) := by
  let e := chartAt C p
  have hs : p ∈ e.source := mem_chart_source C p
  have ht : e p ∈ e.target := e.map_source hs
  have hd := e.open_target.uniqueDiffWithinAt (𝕜 := ℝ) ht
  have hcoords : ComplexForm.inChart (complexFunctionZeroForm f) p =
      (fun y : C => ContinuousAlternatingMap.constOfIsEmpty ℝ C (Fin 0) ((f ∘ e.symm) y)) := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  change ((extDerivWithin (ComplexForm.inChart (complexFunctionZeroForm f) p)
    e.target (e p)).compContinuousLinearMap (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e p)) ![u] = _
  rw [hcoords, extDerivWithin_constOfIsEmpty _ hd, fderivWithin_of_isOpen e.open_target ht]
  rfl

/-- Same-chart comparison with the actual Dolbeault zero relation. The hypotheses
record the real differentiability of the literal scalar coordinate functions
and compatibility of the given J with its real chart derivatives. -/
theorem delBar_complexFunctionZeroForm_eq_zero_iff_chartDifferentiable
    (J : AlmostComplexStructure C M) (f : M → ℂ)
    (hreal : ∀ p : M, DifferentiableAt ℝ (f ∘ (chartAt C p).symm) (chartAt C p p))
    (hJ : ∀ (p : M) (u : TangentSpace 𝓘(ℝ, C) p),
      let de : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) p
      de (J.endomorphism p u) = Complex.I • de u) :
    IsDelBar (r := 0) (s := 0) J (complexFunctionZeroForm f) 0 ↔
      ∀ p : M, DifferentiableAt ℂ (f ∘ (chartAt C p).symm) (chartAt C p p) := by
  rw [delBarZeroZero_eq_zero_iff_exteriorDerivative_commutesJ]
  constructor
  · intro h p
    apply (chart_hasFDerivAt_complex_iff_CR ((hreal p).hasFDerivAt)).mpr
    intro v
    have he : (chartAt C p).MDifferentiable 𝓘(ℝ, C) 𝓘(ℝ, C) :=
      mdifferentiable_chart (I := 𝓘(ℝ, C)) p
    obtain ⟨u, rfl⟩ := he.mfderiv_surjective (mem_chart_source C p) v
    have hp := h p u
    rw [exteriorDerivative_complexFunctionZeroForm_apply,
      exteriorDerivative_complexFunctionZeroForm_apply] at hp
    exact (congrArg (fun w => fderiv ℝ (f ∘ (chartAt C p).symm) (chartAt C p p) w)
      (hJ p u)).symm.trans hp
  · intro h p u
    rw [exteriorDerivative_complexFunctionZeroForm_apply,
      exteriorDerivative_complexFunctionZeroForm_apply]
    let D := fderiv ℝ (f ∘ (chartAt C p).symm) (chartAt C p p)
    let de : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) p
    exact (congrArg D (hJ p u)).trans
      ((chart_hasFDerivAt_complex_iff_CR ((hreal p).hasFDerivAt)).mp (h p) (de u))

#print axioms exteriorDerivative_complexFunctionZeroForm_apply
#print axioms delBar_complexFunctionZeroForm_eq_zero_iff_chartDifferentiable

end ActualAtlas
end CannasHarness.Smooth
