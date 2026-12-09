import CannasHarness.CodexAIGCKahler
import CannasHarness.CodexAIGCUnnumbered15SmoothCR
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Integrability and an inducing complex atlas
Cannas da Silva, physical PDF 83:b005. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open scoped ContDiff Manifold
open Set ChartedSpace
namespace CannasHarness.Smooth.Ch13Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
abbrev ComplexModel (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable (J : AlmostComplexStructure E M) {n : ℕ}
local notation "C" => ComplexModel n
local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,C)

def IsInducingChart (e : OpenPartialHomeomorph M C) : Prop :=
  ContMDiffOn IR IC ∞ e e.source ∧
  ContMDiffOn IC IR ∞ e.symm e.target ∧
  ∀ x ∈ e.source, ∀ u : E,
    let D : E →L[ℝ] C := mfderiv IR IC e x
    D (J.endomorphism x u) = Complex.I • D u

/-- The atlas induces the original J, and its chart changes are genuinely
complex smooth in the actual Mathlib manifold structure. -/
def HasInducingComplexAtlas : Prop :=
  ∃ (n : ℕ) (A : ChartedSpace (ComplexModel n) M),
    (letI := A; IsManifold 𝓘(ℂ,ComplexModel n) ∞ M) ∧
    ∀ e ∈ A.atlas, IsInducingChart J e

private theorem chart_mdifferentiable {e : OpenPartialHomeomorph M C}
    (he : IsInducingChart J e) : e.MDifferentiable IR IC :=
  ⟨he.1.mdifferentiableOn (by simp), he.2.1.mdifferentiableOn (by simp)⟩

private theorem complex_finrank_real (n : ℕ) :
    Module.finrank ℝ (ComplexModel n) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (ComplexModel n), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

private theorem chart_dimension {e : OpenPartialHomeomorph M C} (he : IsInducingChart J e)
    {p : M} (hp : p ∈ e.source) :
    n = Module.finrank ℝ E / 2 := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ C :=
    ((chart_mdifferentiable J he).mfderiv hp).toLinearEquiv.finrank_eq
  rw [complex_finrank_real] at hd
  omega

private theorem inverse_intertwines {e : OpenPartialHomeomorph M C}
    (he : IsInducingChart J e) {y : C} (hy : y ∈ e.target) (u : C) :
    let D := mfderiv IC IR e.symm y
    D (Complex.I • u) = J.endomorphism (e.symm y) (D u) := by
  let D := mfderiv IC IR e.symm y
  let A : E →L[ℝ] C := mfderiv IR IC e (e.symm y)
  have hh : A.comp D = ContinuousLinearMap.id ℝ C :=
    (chart_mdifferentiable J he).comp_symm_deriv hy
  have hl : Function.Injective A :=
    (chart_mdifferentiable J he).mfderiv_injective (e.map_target hy)
  have hAD (u : C) : A (D u) = u := DFunLike.congr_fun hh u
  apply hl
  rw [hAD, show A (J.endomorphism (e.symm y) (D u)) = Complex.I • A (D u)
    from he.2.2 _ (e.map_target hy) _, hAD]

private theorem inducingTransition_smooth {e f : OpenPartialHomeomorph M C}
    (he : IsInducingChart J e) (hf : IsInducingChart J f) :
    ContDiffOn ℂ ∞ (e.symm.trans f) (e.symm.trans f).source := by
  let s := (e.symm.trans f).source
  let g : C → C := f ∘ e.symm
  have hS : IsOpen s := (e.symm.trans f).open_source
  have hn : ContMDiffOn IC IC ∞ g s :=
    (hf.1.comp (he.2.1.mono fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2))
  have hr : ContDiffOn ℝ ∞ g s := contMDiffOn_iff_contDiffOn.mp hn
  have hCR (y : C) (hy : y ∈ s) (u : C) :
      fderiv ℝ g y (Complex.I • u) = Complex.I • fderiv ℝ g y u := by
    have hd := mfderiv_comp y ((chart_mdifferentiable J hf).mdifferentiableAt hy.2)
      ((chart_mdifferentiable J he).mdifferentiableAt_symm hy.1)
    rw [mfderiv_eq_fderiv] at hd
    change fderiv ℝ g y = _ at hd
    let A : E →L[ℝ] C := mfderiv IR IC f (e.symm y)
    let B : C →L[ℝ] E := mfderiv IC IR e.symm y
    change fderiv ℝ g y = A.comp B at hd
    have h₁ : B (Complex.I • u) = J.endomorphism (e.symm y) (B u) :=
      inverse_intertwines J he hy.1 u
    rw [hd]
    change A (B (Complex.I • u)) = Complex.I • A (B u)
    rw [h₁]
    exact hf.2.2 _ hy.2 _
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
  have hcoords (i : Fin n) : ContDiffOn ℂ ∞ (fun y ↦ L (g y) i) s := by
    let P : C →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
    have hd : ContDiffOn ℝ ∞ (fun y ↦ L (g y) i) s :=
      (P.restrictScalars ℝ).contDiff.comp_contDiffOn hr
    apply contDiffOn_complex_of_real_CR hS hd
    intro y hy u
    have hgr := (hr.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
    have hh := (P.restrictScalars ℝ).hasFDerivAt.comp y hgr.hasFDerivAt
    change fderiv ℝ ((P.restrictScalars ℝ) ∘ g) y (Complex.I • u) =
      Complex.I * fderiv ℝ ((P.restrictScalars ℝ) ∘ g) y u
    rw [hh.fderiv]
    change P (fderiv ℝ g y (Complex.I • u)) = Complex.I * P (fderiv ℝ g y u)
    rw [hCR y hy u, map_smul]
    rfl
  exact L.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoords)

theorem hasInducingComplexAtlas_iff :
    HasInducingComplexAtlas J ↔ J.IsIntegrable := by
  constructor
  · rintro ⟨n,A,_,h⟩ p
    exact ⟨n,A.chartAt p,A.mem_chart_source p,h _ (A.chart_mem_atlas p)⟩
  · intro h
    classical
    let n := Module.finrank ℝ E / 2
    have hh (p : M) : ∃ e : OpenPartialHomeomorph M (ComplexModel n), p ∈ e.source ∧ IsInducingChart J e := by
      obtain ⟨m,e,hp,he⟩ := h p
      have hm := chart_dimension J (show IsInducingChart J e from he) hp
      cases hm
      exact ⟨e,hp,he⟩
    let A : ChartedSpace (ComplexModel n) M :=
      { atlas := {e | IsInducingChart J e}
        chartAt := fun p ↦ (hh p).choose
        mem_chart_source := fun p ↦ (hh p).choose_spec.1
        chart_mem_atlas := fun p ↦ (hh p).choose_spec.2 }
    refine ⟨n,A,?_,fun _ he ↦ he⟩
    letI := A
    apply isManifold_of_contDiffOn
    intro e f he hf
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      Function.comp_id, Function.id_comp, preimage_id, inter_univ] using
      inducingTransition_smooth J he hf

#print axioms IsInducingChart
#print axioms HasInducingComplexAtlas
#print axioms hasInducingComplexAtlas_iff
end CannasHarness.Smooth.Ch13Atlas
