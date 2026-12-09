import CannasHarness.CodexAIGCChapter01Manifold
import CannasHarness.CodexAIGCUnnumbered29SmoothAtlas
import CannasHarness.CodexAIGCUnnumbered29TransitionForm
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The global symplectic form on the actual Delzant quotient

Cannas da Silva §29.1. Assemble the constant coordinate tensors using
the chosen atlas chart at each point. The verified phase-overlap
covariance yields the standard expression in every chart, without
assuming a global two-form. Smoothness, closedness and nondegeneracy
are proved in the project's differential-form interface.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter Topology ChartedSpace CannasHarness.Smooth
open scoped ContDiff Manifold BigOperators

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Assemble a tensor field by using the chosen chart at each point. -/
def ch29FormOfConstantCoordinateTensor (eta : E [⋀^Fin 2]→L[ℝ] ℝ) : Form E M 2 :=
  fun p ↦ eta.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p)

/-- If every atlas transition preserves a tensor, the assembled field pulls
back to that tensor on the full target of every fixed atlas chart. -/
theorem ch29FormOfConstantCoordinateTensor_inAtlas
    (eta : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hω : ∀ (e f : OpenPartialHomeomorph M E), e ∈ atlas E M → f ∈ atlas E M →
      ∀ z ∈ (e.symm.trans f).source,
        eta.compContinuousLinearMap (fderiv ℝ (e.symm.trans f) z) = eta)
    (e : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (z : E) (hz : z ∈ e.target) :
    Form.pullback (E := E) (F := E) e.symm (ch29FormOfConstantCoordinateTensor (M := M) eta) z =
      eta := by
  let p := e.symm z
  let f := chartAt E p
  have hf : f ∈ atlas E M := chart_mem_atlas E p
  have hp : p ∈ f.source := mem_chart_source _ _
  have hse : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,E)) he) hz
  have hsf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) p) hp
  have h := mfderiv_comp z (hsf.mdifferentiableAt (by simp)) (hse.mdifferentiableAt (by simp))
  have hfd : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ e.symm) z : E →L[ℝ] E) =
      fderiv ℝ (f ∘ e.symm) z := by
    rw [mfderiv_eq_fderiv] <;> rfl
  have hdiff : fderiv ℝ (e.symm.trans f) z =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z) :=
    hfd.symm.trans h
  calc
    _ = eta.compContinuousLinearMap (fderiv ℝ (e.symm.trans f) z) := by
      rw [hdiff]
      rfl
    _ = eta := hω e f he hf z ⟨hz,hp⟩

end

variable {d n : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- The derivative of the literal partial-homeomorphism transition preserves
the standard tensor on its whole source. -/
theorem ch29VertexPartialTransition_preserves_stdForm
    (c e : Ch29VertexChartData v bounds) (w : Fin n → ℂ)
    (hw : w ∈ ((ch29VertexPartialHomeomorph c).symm.trans
      (ch29VertexPartialHomeomorph e)).source) :
    (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
      (fderiv ℝ ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)) w) =
        delzantCoordinateStdForm (Fin n) := by
  let t := (ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)
  let T := ch29TransitionFormula v bounds c.face e.face c.basis e.basis c.basis_spec
  have hm (q : Fin n → ℂ) (hq : q ∈ t.source) :
      q ∈ ch29TransitionDomain v bounds c.face e.face c.basis c.basis_spec ∧ t q = T q := by
    change q ∈ ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)).source at hq
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      ch29VertexPartialHomeomorph_target, ch29VertexPartialHomeomorph_source] at hq
    have hpatch : ((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm
        ⟨q,hq.1⟩).1 ∈ ch29VertexQuotientPatch v bounds e.face := by
      rw [← ch29VertexPartialHomeomorph_symm_apply c q hq.1]
      exact hq.2
    have hdom := (ch29TransitionDomain_iff_quotientPatch v bounds c.face e.face c.basis c.basis_spec
      ⟨q,hq.1⟩).mpr hpatch
    refine ⟨hdom,?_⟩
    unfold t
    rw [OpenPartialHomeomorph.trans_apply, ch29VertexPartialHomeomorph_symm_apply c q hq.1,
      ch29VertexPartialHomeomorph_apply e _ hpatch]
    have he := ch29TransitionFormula_eq_quotientChart v bounds c.face e.face c.basis e.basis
      c.basis_spec e.basis_spec q hdom
    let z : zeroLevel v bounds := ⟨ch29FillSlice v bounds c.face c.basis c.basis_spec q,
      (ch29FillSlice_positiveLevel v bounds c.face c.basis c.basis_spec q hdom.1).1⟩
    let m := Quotient.mk (ch29KernelOrbitSetoid v bounds) z
    have hclass :
        (⟨((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm
          ⟨q,hq.1⟩).1,hpatch⟩ : ch29VertexQuotientPatch v bounds e.face) =
        ⟨m,⟨z,hdom.2,rfl⟩⟩ := by
      apply Subtype.ext
      change ((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm
        ⟨q,hq.1⟩).1 = m
      rw [ch29VertexQuotientHomeomorph_symm_apply]
      rfl
    rw [hclass]
    exact he
  have hEq : (t : (Fin n → ℂ) → (Fin n → ℂ)) =ᶠ[𝓝 w] T :=
    Filter.eventuallyEq_of_mem (t.open_source.mem_nhds hw) fun q hq ↦ (hm q hq).2
  change (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap (fderiv ℝ t w) =
    delzantCoordinateStdForm (Fin n)
  rw [hEq.fderiv_eq]
  exact ch29TransitionFormula_preserves_stdForm v bounds c.face e.face c.basis e.basis
    c.basis_spec e.basis_spec w (hm w hw).1

/-- The actual global candidate field on the Delzant quotient. -/
def ch29VertexGlobalForm (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds) :
    letI := ch29VertexChartedSpace hD hF
    Form (Fin n → ℂ) (ch29KernelOrbitQuotient v bounds) 2 :=
  letI := ch29VertexChartedSpace hD hF
  ch29FormOfConstantCoordinateTensor (delzantCoordinateStdForm (Fin n))

/-- On any actual vertex chart the global field has the literal standard
coordinate expression on its entire target. -/
theorem ch29VertexGlobalForm_inAtlas (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds) (c : Ch29VertexChartData v bounds)
    (w : Fin n → ℂ) (hw : w ∈ (ch29VertexPartialHomeomorph c).target) :
    letI := ch29VertexChartedSpace hD hF
    Form.pullback (E := Fin n → ℂ) (F := Fin n → ℂ) (ch29VertexPartialHomeomorph c).symm
      (ch29VertexGlobalForm hD hF) w = delzantCoordinateStdForm (Fin n) := by
  letI := ch29VertexChartedSpace hD hF
  let _ := ch29VertexIsManifold hD hF
  apply ch29FormOfConstantCoordinateTensor_inAtlas _ _ _ _ w hw
  · intro e f he hf z hz
    obtain ⟨a,rfl⟩ := he
    obtain ⟨b,rfl⟩ := hf
    exact ch29VertexPartialTransition_preserves_stdForm a b z hz
  · exact ⟨c, rfl⟩

/-- The literal standard coordinate tensor has zero left radical. -/
theorem delzantCoordinateStdForm_nondegenerate (u : Fin n → ℂ)
    (hu : ∀ w : Fin n → ℂ, delzantCoordinateStdForm (Fin n) ![u,w] = 0) : u = 0 := by
  let w : Fin n → ℂ := fun i ↦ Complex.I * u i
  have hh := hu w
  rw [delzantCoordinateStdForm_apply] at hh
  have hsum : ∑ i : Fin n, ((u i).re ^ 2 + (u i).im ^ 2) = 0 := by
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [w, Complex.mul_re, Complex.mul_im]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) ↦ add_nonneg (sq_nonneg ((u i).re)) (sq_nonneg ((u i).im)))).mp hsum
  funext i
  have he := hz i (Finset.mem_univ i)
  apply Complex.ext
  · change (u i).re = 0
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg ((u i).re), sq_nonneg ((u i).im)])
  · change (u i).im = 0
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg ((u i).re), sq_nonneg ((u i).im)])

/-- The actual global Delzant tensor is smooth, closed and nondegenerate
in the project’s manifold differential-form interface. -/
theorem ch29VertexGlobalForm_isSymplectic (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds) :
    letI := ch29VertexChartedSpace hD hF
    Form.IsSymplectic (ch29VertexGlobalForm hD hF) := by
  letI := ch29VertexChartedSpace hD hF
  let _ := ch29VertexIsManifold hD hF
  let E := Fin n → ℂ
  let M := ch29KernelOrbitQuotient v bounds
  let eta := delzantCoordinateStdForm (Fin n)
  have hChart (p : M) (z : E) (hz : z ∈ (chartAt E p).target) :
      Form.inChart (ch29VertexGlobalForm hD hF) p z = eta := by
    have hm : chartAt E p ∈ atlas E M := chart_mem_atlas E p
    obtain ⟨c,hc⟩ := hm
    change Form.pullback (E := E) (F := E) (chartAt E p).symm
      (ch29VertexGlobalForm hD hF) z = eta
    rw [← hc]
    exact ch29VertexGlobalForm_inAtlas hD hF c z (hc.symm ▸ hz)
  refine ⟨?_,?_,?_⟩
  · intro p
    exact contDiffOn_const.congr (hChart p)
  · intro p z hz
    rw [extDerivWithin_congr' (hChart p) hz]
    simp only [extDerivWithin, fderivWithin_const]
    ext w
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · intro p u hu
    have hDchart : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := by
      have hh := mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := p)
      rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hh
      exact hh
    apply delzantCoordinateStdForm_nondegenerate
    intro w
    have h := hu w
    unfold Form.eval₂ ch29VertexGlobalForm ch29FormOfConstantCoordinateTensor at h
    rw [hDchart] at h
    exact h

/-- The actual descended quotient form, bundled with its verified
symplectic properties. -/
def ch29VertexSymplecticForm (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds) :
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexIsManifold hD hF
    SymplecticForm (Fin n → ℂ) (ch29KernelOrbitQuotient v bounds) :=
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexIsManifold hD hF
  ⟨ch29VertexGlobalForm hD hF, ch29VertexGlobalForm_isSymplectic hD hF⟩

#print axioms ch29FormOfConstantCoordinateTensor_inAtlas
#print axioms ch29VertexPartialTransition_preserves_stdForm
#print axioms ch29VertexGlobalForm_inAtlas
#print axioms ch29VertexGlobalForm_isSymplectic
#print axioms ch29VertexSymplecticForm

end CannasHarness.Delzant
