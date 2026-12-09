import CannasHarness.CodexAIGCContact
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Homework 7, physical p.69 b003–005: fiberwise projectivized cotangent
over the actual contact-element carrier. No smooth quotient atlas is asserted. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold

namespace CannasHarness.Smooth.Ch10ContactElements

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual projectivized cotangent carrier: a point and the class
of a nonzero covector up to multiplication by a nonzero real scalar. The
native tangent fiber is definitionally the model space in this atlas. -/
def ProjectiveCotangent (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  Σ _x : M, Projectivization ℝ (E →L[ℝ] ℝ)

private theorem exists_normalized (f : E →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ v, f v = 1 := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  refine ⟨(f v)⁻¹ • v, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]

private theorem equal_kernels_proportional (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (h : f.toLinearMap.ker = g.toLinearMap.ker) : ∃ c : ℝ, c • g = f := by
  obtain ⟨v,hv⟩ := exists_normalized g hg
  refine ⟨f v, ?_⟩
  ext x
  have hgx : x - (g x) • v ∈ g.toLinearMap.ker := by
    change g (x - (g x) • v) = 0
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  have hfx : f (x - (g x) • v) = 0 := by
    rw [← h] at hgx
    exact hgx
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hfx
  change f v * g x = f x
  linarith only [hfx, mul_comm (f v) (g x)]

/-- The canonical map is literally the kernel of a representative. -/
def contactElementOfProjective (z : ProjectiveCotangent E M) : ContactElement E M where
  point := z.1
  hyperplane := z.2.rep.toLinearMap.ker
  codimension_one := by
    let f := z.2.rep
    obtain ⟨v,hv⟩ := exists_normalized f z.2.rep_nonzero
    have hs : Function.Surjective f.toLinearMap := by
      intro r
      refine ⟨r • v, ?_⟩
      change f (r • v) = r
      rw [map_smul, hv, smul_eq_mul, mul_one]
    exact ((f.toLinearMap.quotKerEquivOfSurjective hs).finrank_eq).trans (Module.finrank_self ℝ)

/-- Equal representative kernels imply equality of projective points. -/
theorem projectiveCovectors_equal_of_ker (x y : Projectivization ℝ (E →L[ℝ] ℝ))
    (h : x.rep.toLinearMap.ker = y.rep.toLinearMap.ker) : x = y := by
  rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ x.rep_nonzero y.rep_nonzero).mpr
    (equal_kernels_proportional _ _ y.rep_nonzero h)

theorem contactElementOfProjective_injective :
    Function.Injective (contactElementOfProjective (E := E) (M := M)) := by
  intro ⟨x,a⟩ ⟨y,b⟩ h
  have hxy : x = y := congrArg ContactElement.point h
  subst y
  have hab : a.rep.toLinearMap.ker = b.rep.toLinearMap.ker := by
    have hhe := ContactElement.mk.inj h
    exact hhe.2
  obtain rfl := projectiveCovectors_equal_of_ker a b hab
  rfl

private theorem kernel_eq_of_projective_mk_eq (f g : E →L[ℝ] ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (h : Projectivization.mk ℝ f hf = Projectivization.mk ℝ g hg) :
    f.toLinearMap.ker = g.toLinearMap.ker := by
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ f g hf hg).mp h
  have hn : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    exact hf hc.symm
  subst f
  ext v
  change c * g v = 0 ↔ g v = 0
  simp [hn]

variable [FiniteDimensional ℝ E]

/-- Every actual tangent hyperplane is the kernel of a projective covector. -/
theorem contactElementOfProjective_surjective :
    Function.Surjective (contactElementOfProjective (E := E) (M := M)) := by
  intro z
  let K : Submodule ℝ E := z.hyperplane
  have hK : Module.finrank ℝ (E ⧸ K) = Module.finrank ℝ ℝ :=
    z.codimension_one.trans (Module.finrank_self ℝ).symm
  let e : (E ⧸ K) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ hK
  let f : E →L[ℝ] ℝ := (e.toLinearMap.comp K.mkQ).toContinuousLinearMap
  have hKf : f.toLinearMap.ker = K := by
    ext v
    change e (K.mkQ v) = 0 ↔ v ∈ K
    rw [← e.map_zero, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hf : f ≠ 0 := by
    obtain ⟨v,hv⟩ := K.mkQ_surjective (e.symm 1)
    intro hz
    have h1 : f v = 1 := by
      change e (K.mkQ v) = 1
      rw [hv, e.apply_symm_apply]
    rw [hz, zero_apply] at h1
    exact zero_ne_one h1
  let a := Projectivization.mk ℝ f hf
  refine ⟨⟨z.point, a⟩, ?_⟩
  cases z with
  | mk x χ hχ =>
    rw [contactElementOfProjective, ContactElement.mk.injEq]
    refine ⟨rfl, ?_⟩
    change a.rep.toLinearMap.ker = K
    exact (kernel_eq_of_projective_mk_eq _ _ a.rep_nonzero hf
      (Projectivization.mk_rep a)).trans hKf

/-- The natural carrier equivalence, lying over the base point identically.
This is not yet the smooth-bundle diffeomorphism of Homework 7(1). -/
def projectiveCotangentEquivContactElements :
    ProjectiveCotangent E M ≃ ContactElement E M :=
  Equiv.ofBijective contactElementOfProjective
    ⟨contactElementOfProjective_injective, contactElementOfProjective_surjective⟩

theorem projectiveCotangentEquivContactElements_over_base (z : ProjectiveCotangent E M) :
    (projectiveCotangentEquivContactElements z).point = z.1 := rfl

end CannasHarness.Smooth.Ch10ContactElements

#print axioms CannasHarness.Smooth.Ch10ContactElements.contactElementOfProjective
#print axioms CannasHarness.Smooth.Ch10ContactElements.projectiveCovectors_equal_of_ker
#print axioms CannasHarness.Smooth.Ch10ContactElements.contactElementOfProjective_injective
#print axioms CannasHarness.Smooth.Ch10ContactElements.projectiveCotangentEquivContactElements
#print axioms CannasHarness.Smooth.Ch10ContactElements.projectiveCotangentEquivContactElements_over_base
