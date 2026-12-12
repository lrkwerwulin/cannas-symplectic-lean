import CannasHarness.Chapter13ActualHomework9SymmetricMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7800000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

def bookFrameMap (A B : Matrix ι ι ℝ) : R.1 →ₗ[ℝ] V :=
  (L₀.prodEquivOfIsCompl R.1 R.2).toLinearMap.comp
    (((bookSlopeMatrix Ω L₀ h₀ R hR b).symm A).prod ((LinearMap.toMatrix b b).symm B))

theorem bookSlopeMatrix_comp (S : R.1 →ₗ[ℝ] L₀) (T : R.1 →ₗ[ℝ] R.1) :
    bookSlopeMatrix Ω L₀ h₀ R hR b (S.comp T) =
      bookSlopeMatrix Ω L₀ h₀ R hR b S * LinearMap.toMatrix b b T := by
  change LinearMap.toMatrix b b.dualBasis (bookSlopeToForm Ω L₀ h₀ R hR (S.comp T)) =
    LinearMap.toMatrix b b.dualBasis (bookSlopeToForm Ω L₀ h₀ R hR S) *
      LinearMap.toMatrix b b T
  rw [← LinearMap.toMatrix_comp b b b.dualBasis]
  rfl

theorem bookFrameSecond_surjective_iff (B : Matrix ι ι ℝ) :
    Surjective ((LinearMap.toMatrix b b).symm B) ↔ IsUnit B := by
  have hu : IsUnit B ↔ IsUnit ((LinearMap.toMatrix b b).symm B) := by
    simpa only [LinearEquiv.apply_symm_apply] using
      (LinearMap.isUnit_toMatrix_iff b (f := (LinearMap.toMatrix b b).symm B))
  rw [hu,Module.End.isUnit_iff]
  exact ⟨fun h => ⟨LinearMap.injective_iff_surjective.mpr h,h⟩,fun h => h.surjective⟩

theorem bookFrameMap_range_graph (A B : Matrix ι ι ℝ) (hB : IsUnit B) :
    LinearMap.range (bookFrameMap Ω L₀ h₀ R hR b A B) =
    bookGraphSubmodule L₀ R ((bookSlopeMatrix Ω L₀ h₀ R hR b).symm (A*B⁻¹)) := by
  let e := bookSlopeMatrix Ω L₀ h₀ R hR b
  let T := (LinearMap.toMatrix b b).symm B
  let S := e.symm (A*B⁻¹)
  have htop : S.comp T=e.symm A := by
    apply e.injective
    change bookSlopeMatrix Ω L₀ h₀ R hR b (S.comp T)=e (e.symm A)
    rw [bookSlopeMatrix_comp]
    change e (e.symm (A*B⁻¹)) * LinearMap.toMatrix b b ((LinearMap.toMatrix b b).symm B)=e (e.symm A)
    rw [Equiv.apply_symm_apply,LinearEquiv.apply_symm_apply, mul_assoc,
      Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB),mul_one,Equiv.apply_symm_apply]
  have hm : bookFrameMap Ω L₀ h₀ R hR b A B=(bookGraphVector L₀ R S).comp T := by
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun s : R.1→ₗ[ℝ]L₀ => s x) htop
    change (L₀.prodEquivOfIsCompl R.1 R.2) (e.symm A x,T x) =
      (L₀.prodEquivOfIsCompl R.1 R.2) (S (T x),T x)
    rw [←hh]
    rfl
  rw [hm, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr ((bookFrameSecond_surjective_iff L₀ R b B).mpr hB))]
  rfl

theorem bookFrameMap_isCompl_iff (A B : Matrix ι ι ℝ) :
    IsCompl L₀ (LinearMap.range (bookFrameMap Ω L₀ h₀ R hR b A B)) ↔ IsUnit B := by
  constructor
  · intro hC
    let f := bookFrameMap Ω L₀ h₀ R hR b A B
    let L : BookComplements L₀ := ⟨LinearMap.range f,hC⟩
    apply (bookFrameSecond_surjective_iff L₀ R b B).mp
    intro w
    obtain ⟨z,hz⟩ := (bookComplementReferenceProjection_bijective L₀ R L).surjective w
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp z.property
    refine ⟨x,?_⟩
    let E := L₀.prodEquivOfIsCompl R.1 R.2
    change (E.symm (z : V)).2=w at hz
    rw [←hx] at hz
    change (E.symm (E ((bookSlopeMatrix Ω L₀ h₀ R hR b).symm A x,
      (LinearMap.toMatrix b b).symm B x))).2=w at hz
    rwa [E.symm_apply_apply] at hz
  · intro h
    rw [bookFrameMap_range_graph Ω L₀ h₀ R hR b A B h]
    exact bookGraphSubmodule_isCompl L₀ R _

abbrev BookGrassmannLagrangians (Ω : LinearMap.BilinForm ℝ V) :=
  {L : Submodule ℝ V // BookLagrangian Ω L}

abbrev BookGrassmannChart (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) :=
  {L : BookGrassmannLagrangians Ω // IsCompl L₀ L.1}

abbrev BookLagFrames :=
  {F : Matrix ι ι ℝ × Matrix ι ι ℝ //
    BookLagrangian Ω (LinearMap.range (bookFrameMap Ω L₀ h₀ R hR b F.1 F.2))}

/-- The underlying Grassmann map is the actual range map, not the inverse of
a chosen graph coordinate equivalence. -/
def bookLagFrameRange (F : BookLagFrames Ω L₀ h₀ R hR b) : BookGrassmannLagrangians Ω :=
  ⟨LinearMap.range (bookFrameMap Ω L₀ h₀ R hR b F.1.1 F.1.2),F.2⟩

def bookChartTransverseEquiv : BookGrassmannChart Ω L₀ ≃ BookTransverseLagrangians Ω L₀ :=
  ⟨fun L=>⟨L.1.1,L.1.2,L.2⟩,fun L=>⟨⟨L.1,L.2.1⟩,L.2.2⟩,fun _=>rfl,fun _=>rfl⟩

#print axioms bookFrameMap_range_graph
#print axioms bookFrameMap_isCompl_iff
end CannasHarness.Smooth.HW09ActualPsi
