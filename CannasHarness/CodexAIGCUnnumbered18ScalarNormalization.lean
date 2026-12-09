import CannasHarness.CodexAIGCUnnumbered18ExactSpan
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! §18.1, printed p.106, p000114:b009 and b013. A globally
smooth zero-form is a smooth function, and its existing coordinate
exterior differential is the same scalar one-form dH. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Actual evaluation of a zero-form on the unique empty tuple. -/
def zeroFormFunction (a : Form E M 0) (p : M) : ℝ := a p 0

/-- Rebuild a zero-form from its scalar value. -/
def functionZeroForm (H : M → ℝ) : Form E M 0 :=
  fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (H p)

@[simp] theorem zeroFormFunction_functionZeroForm (H : M → ℝ) :
    zeroFormFunction (functionZeroForm (E := E) H) = H := rfl

@[simp] theorem functionZeroForm_zeroFormFunction (a : Form E M 0) :
    functionZeroForm (zeroFormFunction a) = a := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (a p) (Subsingleton.elim 0 v)

private def emptyTupleScalar : ℝ ≃ₗᵢ[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ) :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)

private theorem inChart_functionZeroForm (H : M → ℝ) (p : M) :
    Form.inChart (functionZeroForm (E := E) H) p =
      (fun y : E => emptyTupleScalar (E := E) (H ((chartAt E p).symm y))) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Evaluate chart coefficients by the actual continuous linear empty-tuple evaluation. -/
private theorem chart_contDiffOn_zeroFormFunction {a : Form E M 0} (ha : Form.IsSmooth a) (p : M) :
    ContDiffOn ℝ ∞ (zeroFormFunction a ∘ (chartAt E p).symm) (chartAt E p).target := by
  let l := (emptyTupleScalar (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (ha p).continuousLinearMap_comp l
  refine h.congr ?_
  intro y _
  change a ((chartAt E p).symm y) 0 = Form.inChart a p y 0
  exact congrArg (a ((chartAt E p).symm y)) (Subsingleton.elim _ _)

/-- The smoothness notion of the existing zero-form model is exactly scalar smoothness. -/
theorem functionZeroForm_isSmooth_iff (H : M → ℝ) :
    Form.IsSmooth (functionZeroForm (E := E) H) ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H := by
  constructor
  · intro h
    intro p
    let e := chartAt E p
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (H ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.mpr (by simpa using chart_contDiffOn_zeroFormFunction h p)
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source := contMDiffOn_chart
    have ht : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H e.source :=
      (h1.comp h2 e.mapsTo).congr (fun y hy => by simp [Function.comp_def,e.left_inv hy])
    exact ht.contMDiffAt (e.open_source.mem_nhds (mem_chart_source E p))
  · intro h p
    rw [inChart_functionZeroForm]
    let e := chartAt E p
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := contMDiffOn_chart_symm
    have huniv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H (univ : Set M) := h.contMDiffOn
    have h2 : ContDiffOn ℝ ∞ (H ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.mp (huniv.comp h1 (mapsTo_univ _ _))
    exact h2.continuousLinearMap_comp
      (emptyTupleScalar (E := E)).toContinuousLinearEquiv.toContinuousLinearMap

/-- This is the actual coordinate exterior derivative already used by the quotient. -/
theorem exteriorDerivative_functionZeroForm (H : M → ℝ)
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) :
    Form.exteriorDerivative (functionZeroForm (E := E) H) = scalarDifferentialForm H := by
  funext p
  let e := chartAt E p
  have hs : p ∈ e.source := mem_chart_source E p
  have ht : e p ∈ e.target := e.map_source hs
  have hd := e.open_target.uniqueDiffWithinAt (𝕜 := ℝ) ht
  have he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    mdifferentiable_chart (I := 𝓘(ℝ, E)) p
  have hv : e.symm (e p) = p := e.left_inv hs
  have hc : fderivWithin ℝ (H ∘ e.symm) e.target (e p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p)) := by
    rw [fderivWithin_of_isOpen e.open_target ht, ← mfderiv_eq_fderiv]
    have hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (e.symm (e p)) :=
      hH.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e p) hh (he.mdifferentiableAt_symm ht)
    let D : M → E →L[ℝ] ℝ := fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H q
    let S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p)
    have hD : D (e.symm (e p)) = D p := congrArg D hv
    exact hcomp.trans (congrArg (fun L : E →L[ℝ] ℝ => L.comp S) hD)
  have hcoords : Form.inChart (functionZeroForm (E := E) H) p =
      (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) ((H ∘ e.symm) y)) :=
    inChart_functionZeroForm H p
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (Form.inChart (functionZeroForm (E := E) H) p) e.target (e p))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) = _
  rw [hcoords, extDerivWithin_constOfIsEmpty _ hd, hc]
  apply ContinuousAlternatingMap.ext
  intro v
  let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p
  change D ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p))
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) (v 0))) = D (v 0)
  exact congrArg D (congrArg (fun L : E →L[ℝ] E => L (v 0)) (he.symm_comp_deriv hs))

/-- The canonical contraction class vanishes iff the given vector field
has a global smooth scalar Hamiltonian. Atlas smoothness of the contraction
is explicit; the symplectic predicate used here is the book model's closedness. -/
theorem contractionDeRhamClass_eq_zero_iff_hamiltonian (w : SymplecticForm E M)
    (X : SmoothVectorField E M) (hs : Form.IsSmooth (Form.contract w.form X.atPoint))
    (hx : IsSymplecticVectorField w X) :
    contractionDeRhamClass w X hs hx = 0 ↔ ∃ H, IsHamiltonianVectorField w H X := by
  rw [contractionDeRhamClass_eq_zero_iff_exactZeroForm, exists_hamiltonian_iff_contraction_scalarExact]
  constructor
  · rintro ⟨b, hb, h⟩
    let H := zeroFormFunction b
    have hb' : Form.IsSmooth (functionZeroForm (E := E) H) := by simpa [H] using hb
    have hH := (functionZeroForm_isSmooth_iff (E := E) H).mp hb'
    refine ⟨H, hH, h.trans ?_⟩
    simpa [H] using exteriorDerivative_functionZeroForm (E := E) H hH
  · rintro ⟨H, hH, h⟩
    exact ⟨functionZeroForm H, (functionZeroForm_isSmooth_iff H).mpr hH,
      h.trans (exteriorDerivative_functionZeroForm H hH).symm⟩

theorem hamiltonian_exists_of_subsingleton_globalDeRhamOne
    [Subsingleton (DeRhamCohomology E M univ 1)]
    (w : SymplecticForm E M) (X : SmoothVectorField E M)
    (hs : Form.IsSmooth (Form.contract w.form X.atPoint)) (hx : IsSymplecticVectorField w X) :
    ∃ H, IsHamiltonianVectorField w H X :=
  (contractionDeRhamClass_eq_zero_iff_hamiltonian w X hs hx).mp (Subsingleton.elim _ _)

#print axioms functionZeroForm_isSmooth_iff
#print axioms exteriorDerivative_functionZeroForm
#print axioms contractionDeRhamClass_eq_zero_iff_hamiltonian
#print axioms hamiltonian_exists_of_subsingleton_globalDeRhamOne

end CannasHarness.Smooth
