import CannasHarness.Chapter18ActualLocalClosedContractionFlowEquivalence

/-! Narrow realization of a scalar function as an actual smooth zero-form
with the original native exterior derivative. This is a bridge for the
legacy-compatible degree-one quotient, not a new book theorem by itself. -/

set_option autoImplicit false
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamOne
open Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeScalarPotentialZeroForm (f : M → ℝ) : Form E M 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)

omit [IsManifold IE ∞ M] in
private theorem native_scalar_potential_zero_form_inChart (f : M → ℝ) (p : M) :
    Form.inChart (nativeScalarPotentialZeroForm (E:=E) f) p =
      fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f ((chartAt E p).symm y)) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem native_scalar_potential_zero_form_isSmooth
    (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) :
    (nativeScalarPotentialZeroForm (E:=E) f).IsSmooth := by
  intro p
  rw [native_scalar_potential_zero_form_inChart]
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ContMDiffOn IE IR ∞ f (univ : Set M) := hf.contMDiffOn
  have h : ContDiffOn ℝ ∞ (f ∘ (chartAt E p).symm) (chartAt E p).target :=
    (hu.comp (contMDiffOn_chart_symm (I:=IE) (x:=p)) (fun _ _ => mem_univ _)).contDiffOn
  exact L.contDiff.comp_contDiffOn h

/-- Exactly the original exterior derivative of the original 0-form,
evaluated on every one-slot native tangent tuple. -/
theorem native_scalar_potential_zero_form_exteriorDerivative_apply
    (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (p : M) (v : Fin 1 → E) :
    Form.exteriorDerivative (nativeScalarPotentialZeroForm (E:=E) f) p v =
      mfderiv IE IR f p (v 0) := by
  let c := chartAt E p
  let y := c p
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  let B : E →L[ℝ] E := mfderiv IE IE c.symm y
  let D : E →L[ℝ] E := mfderiv IE IE c p
  let Df : M → E →L[ℝ] ℝ := fun x => mfderiv IE IR f x
  have hChain : fderivWithin ℝ (f ∘ c.symm) c.target y = (Df p).comp B := by
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy),← mfderiv_eq_fderiv]
    have hc := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt_symm hy
    have h := mfderiv_comp (f:=c.symm) (g:=f) y (hf.mdifferentiableAt (by simp)) hc
    exact h.trans (congrArg (fun L : E →L[ℝ] ℝ => L.comp B) (congrArg Df (c.left_inv hp)))
  change ((extDerivWithin (Form.inChart (nativeScalarPotentialZeroForm f) p) c.target y).compContinuousLinearMap D) v = _
  rw [native_scalar_potential_zero_form_inChart]
  rw [extDerivWithin_constOfIsEmpty (fun z => f (c.symm z))
    (c.open_target.uniqueDiffWithinAt (𝕜:=ℝ) hy)]
  change fderivWithin ℝ (f ∘ c.symm) c.target y (D (v 0)) = Df p (v 0)
  exact (DFunLike.congr_fun hChain (D (v 0))).trans
    (congrArg (fun L : E →L[ℝ] E => Df p (L (v 0))) (actual_center_chart_inverse_derivatives p))

#print axioms native_scalar_potential_zero_form_isSmooth
#print axioms native_scalar_potential_zero_form_exteriorDerivative_apply
end CannasHarness.Smooth.Ch03DeRhamOne
