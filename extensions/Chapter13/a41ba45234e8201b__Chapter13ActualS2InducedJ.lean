import CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The same two actual complex charts induce an almost-complex operator on S²

The real tangent carrier belongs to the round Euclidean sphere and the exact
two charts already verified as both real and complex manifolds. Holomorphic
chart changes, after restriction of scalars, identify the same tangent operator
with multiplication by i in either chart.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter13ActualTwoSphere

open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local notation "IS2" => 𝓘(ℝ,ℂ)
local notation "IHolS2" => 𝓘(ℂ,ℂ)
local instance : IsManifold IS2 ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : IsManifold IHolS2 ∞ BookRoundSphere := bookRoundSphere_complex_isManifold

abbrev ActualS2Tangent (x : BookRoundSphere) := TangentSpace IS2 x

/-- The literal complex multiplication by i, as a continuous real-linear map. -/
def actualS2MulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

theorem actual_s2_mul_I_apply (z : ℂ) : actualS2MulI z = Complex.I * z := rfl

/-- The true real chart differentials of the transition are the restriction
of scalars of its complex derivative. The order is forward f after inverse e. -/
theorem actual_s2_real_transition_restricts_complex
    (e f : OpenPartialHomeomorph BookRoundSphere ℂ)
    (he : e ∈ atlas ℂ BookRoundSphere) (hf : f ∈ atlas ℂ BookRoundSphere)
    (x : BookRoundSphere) (hx : x ∈ e.source) (hy : x ∈ f.source) :
    ((mfderiv IS2 IS2 f x).comp (mfderiv IS2 IS2 e.symm (e x)) : ℂ →L[ℝ] ℂ) =
      (fderiv ℂ ((f : BookRoundSphere → ℂ) ∘ e.symm) (e x)).restrictScalars ℝ := by
  have er : e.MDifferentiable IS2 IS2 := mdifferentiable_of_mem_atlas he
  have fr : f.MDifferentiable IS2 IS2 := mdifferentiable_of_mem_atlas hf
  have ec : e.MDifferentiable IHolS2 IHolS2 := mdifferentiable_of_mem_atlas he
  have fc : f.MDifferentiable IHolS2 IHolS2 := mdifferentiable_of_mem_atlas hf
  have hsource : e.symm (e x) ∈ f.source := by
    simpa only [e.left_inv hx] using hy
  have hc : MDifferentiableAt IHolS2 IHolS2 ((f : BookRoundSphere → ℂ) ∘ e.symm) (e x) :=
    (fc.mdifferentiableAt hsource).comp (e x) (ec.mdifferentiableAt_symm (e.map_source hx))
  let F : BookRoundSphere → (ℂ →L[ℝ] ℂ) := fun p => mfderiv IS2 IS2 f p
  let B : ℂ →L[ℝ] ℂ := mfderiv IS2 IS2 e.symm (e x)
  have hreal : mfderiv IS2 IS2 ((f : BookRoundSphere → ℂ) ∘ e.symm) (e x) =
      (F (e.symm (e x))).comp B :=
    mfderiv_comp (e x) (fr.mdifferentiableAt hsource) (er.mdifferentiableAt_symm (e.map_source hx))
  have hEq : F (e.symm (e x)) = F x := congrArg F (e.left_inv hx)
  rw [mfderiv_eq_fderiv, hEq] at hreal
  exact hreal.symm.trans (hc.differentiableAt.fderiv_restrictScalars ℝ)

theorem actual_s2_real_transition_commutes_I
    (e f : OpenPartialHomeomorph BookRoundSphere ℂ)
    (he : e ∈ atlas ℂ BookRoundSphere) (hf : f ∈ atlas ℂ BookRoundSphere)
    (x : BookRoundSphere) (hx : x ∈ e.source) (hy : x ∈ f.source) (z : ℂ) :
    mfderiv IS2 IS2 f x (mfderiv IS2 IS2 e.symm (e x) (actualS2MulI z)) =
      actualS2MulI (mfderiv IS2 IS2 f x (mfderiv IS2 IS2 e.symm (e x) z)) := by
  let D : ℂ →L[ℝ] ℂ := (mfderiv IS2 IS2 f x).comp (mfderiv IS2 IS2 e.symm (e x))
  change D (Complex.I * z) = Complex.I * D z
  rw [show D = _ from actual_s2_real_transition_restricts_complex e f he hf x hx hy]
  exact map_smul (fderiv ℂ ((f : BookRoundSphere → ℂ) ∘ e.symm) (e x)) Complex.I z

theorem actual_s2_chart_left_inverse
    (e : OpenPartialHomeomorph BookRoundSphere ℂ) (he : e ∈ atlas ℂ BookRoundSphere)
    (x : BookRoundSphere) (hx : x ∈ e.source) (v : ActualS2Tangent x) :
    mfderiv IS2 IS2 e.symm (e x) (mfderiv IS2 IS2 e x v) = v := by
  have er : e.MDifferentiable IS2 IS2 := mdifferentiable_of_mem_atlas he
  exact DFunLike.congr_fun (er.symm_comp_deriv hx) v

theorem actual_s2_chart_right_inverse
    (e : OpenPartialHomeomorph BookRoundSphere ℂ) (he : e ∈ atlas ℂ BookRoundSphere)
    (x : BookRoundSphere) (hx : x ∈ e.source) (z : ℂ) :
    mfderiv IS2 IS2 e x (mfderiv IS2 IS2 e.symm (e x) z) = z := by
  have er : e.MDifferentiable IS2 IS2 := mdifferentiable_of_mem_atlas he
  let F : BookRoundSphere → (ℂ →L[ℝ] ℂ) := fun p => mfderiv IS2 IS2 e p
  let B : ℂ →L[ℝ] ℂ := mfderiv IS2 IS2 e.symm (e x)
  have h : (F (e.symm (e x))).comp B = ContinuousLinearMap.id ℝ ℂ :=
    er.comp_symm_deriv (e.map_source hx)
  have hEq : F (e.symm (e x)) = F x := congrArg F (e.left_inv hx)
  rw [hEq] at h
  exact DFunLike.congr_fun h z

/-- Transport literal multiplication by i through the actual chosen chart
differential of the original round sphere at each point. -/
def actualS2NativeJ (x : BookRoundSphere) : ActualS2Tangent x →L[ℝ] ActualS2Tangent x :=
  (mfderiv IS2 IS2 (chartAt ℂ x).symm ((chartAt ℂ x) x)).comp
    (actualS2MulI.comp (mfderiv IS2 IS2 (chartAt ℂ x) x))

/-- Both of the original complex charts induce this *same* native J. -/
theorem actual_s2_chart_induces_native_J
    (e : OpenPartialHomeomorph BookRoundSphere ℂ) (he : e ∈ atlas ℂ BookRoundSphere)
    (x : BookRoundSphere) (hx : x ∈ e.source) (v : ActualS2Tangent x) :
    mfderiv IS2 IS2 e x (actualS2NativeJ x v) =
      actualS2MulI (mfderiv IS2 IS2 e x v) := by
  have hh := actual_s2_real_transition_commutes_I (chartAt ℂ x) e
    (chart_mem_atlas ℂ x) he x (mem_chart_source ℂ x) hx (mfderiv IS2 IS2 (chartAt ℂ x) x v)
  have hl := actual_s2_chart_left_inverse (chartAt ℂ x) (chart_mem_atlas ℂ x) x
    (mem_chart_source ℂ x) v
  change mfderiv IS2 IS2 e x
    (mfderiv IS2 IS2 (chartAt ℂ x).symm ((chartAt ℂ x) x)
      (actualS2MulI (mfderiv IS2 IS2 (chartAt ℂ x) x v))) = _
  simpa only [hl] using hh

theorem actual_s2_native_J_square (x : BookRoundSphere) (v : ActualS2Tangent x) :
    actualS2NativeJ x (actualS2NativeJ x v) = -v := by
  let e := chartAt ℂ x
  have he : e ∈ atlas ℂ BookRoundSphere := chart_mem_atlas ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hr : e.MDifferentiable IS2 IS2 := mdifferentiable_of_mem_atlas he
  apply hr.mfderiv_injective hx
  have hSquare (z : ℂ) : actualS2MulI (actualS2MulI z) = -z := by
    rw [actual_s2_mul_I_apply, actual_s2_mul_I_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [actual_s2_chart_induces_native_J e he x hx (actualS2NativeJ x v),
      actual_s2_chart_induces_native_J e he x hx v, hSquare, map_neg]
  rfl

/-- The intrinsic operator is uniquely determined by the inducing condition
in the original charts, rather than up to an unidentified real tangent isomorphism. -/
theorem actual_s2_induced_native_J_unique
    (K : ∀ x : BookRoundSphere, ActualS2Tangent x →L[ℝ] ActualS2Tangent x)
    (hK : ∀ (e : OpenPartialHomeomorph BookRoundSphere ℂ),
      e ∈ atlas ℂ BookRoundSphere → ∀ x ∈ e.source, ∀ v : ActualS2Tangent x,
        mfderiv IS2 IS2 e x (K x v) = actualS2MulI (mfderiv IS2 IS2 e x v)) :
    K = actualS2NativeJ := by
  funext x
  ext v
  let e := chartAt ℂ x
  have he : e ∈ atlas ℂ BookRoundSphere := chart_mem_atlas ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hr : e.MDifferentiable IS2 IS2 := mdifferentiable_of_mem_atlas he
  apply hr.mfderiv_injective hx
  exact (hK e he x hx v).trans (actual_s2_chart_induces_native_J e he x hx v).symm

#print axioms actualS2MulI
#print axioms actual_s2_real_transition_restricts_complex
#print axioms actual_s2_real_transition_commutes_I
#print axioms actual_s2_chart_left_inverse
#print axioms actual_s2_chart_right_inverse
#print axioms actualS2NativeJ
#print axioms actual_s2_chart_induces_native_J
#print axioms actual_s2_native_J_square
#print axioms actual_s2_induced_native_J_unique
end CannasHarness.Chapter13ActualTwoSphere
