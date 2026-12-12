import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-! Explicit two-plane elimination for an actual alternating form.
No symplectic basis or orthogonal projection is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Function Module
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def ActualPairedKernel (B : LinearMap.BilinForm ℝ V) (e f : V) : Submodule ℝ V :=
  (B.flip f).ker ⊓ (B e).ker

theorem actual_paired_kernel_mem (B : LinearMap.BilinForm ℝ V) (e f v : V) :
    v∈ActualPairedKernel B e f ↔ B v f=0 ∧ B e v=0 := Iff.rfl

def actualPairedPlaneMap (e f : V) : (ℝ×ℝ)→ₗ[ℝ]V :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight f

@[simp] theorem actual_paired_plane_map_apply (e f : V) (a : ℝ×ℝ) :
    actualPairedPlaneMap e f a=a.1 • e+a.2 • f := rfl

private theorem actual_bilin_form_plane_coordinates (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) (e f : V) (hEF : B e f=1) (a : ℝ×ℝ) :
    B (actualPairedPlaneMap e f a) f=a.1 ∧ B e (actualPairedPlaneMap e f a)=a.2 := by
  have he : B e e=0 := hB e
  have hf : B f f=0 := hB f
  constructor
  · rw [actual_paired_plane_map_apply,B.add_left,B.smul_left,B.smul_left,hEF,hf,mul_one,mul_zero,add_zero]
  · rw [actual_paired_plane_map_apply,B.add_right,B.smul_right,B.smul_right,he,hEF,mul_zero,mul_one,zero_add]

def actualPairedPlaneSum (B : LinearMap.BilinForm ℝ V) (e f : V) :
    ((ℝ×ℝ)×ActualPairedKernel B e f)→ₗ[ℝ]V :=
  (actualPairedPlaneMap e f).coprod (ActualPairedKernel B e f).subtype

@[simp] theorem actual_paired_plane_sum_apply (B : LinearMap.BilinForm ℝ V) (e f : V)
    (u : (ℝ×ℝ)×ActualPairedKernel B e f) :
    actualPairedPlaneSum B e f u=u.1.1 • e+u.1.2 • f+↑u.2 := rfl

private theorem actual_paired_plane_sum_coordinates (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) (e f : V) (hEF : B e f=1) (u : (ℝ×ℝ)×ActualPairedKernel B e f) :
    B (actualPairedPlaneSum B e f u) f=u.1.1 ∧ B e (actualPairedPlaneSum B e f u)=u.1.2 := by
  have hu := (actual_paired_kernel_mem B e f u.2).mp u.2.property
  have h := actual_bilin_form_plane_coordinates B hB e f hEF u.1
  change B (actualPairedPlaneMap e f u.1 + ↑u.2) f = u.1.1 ∧
    B e (actualPairedPlaneMap e f u.1 + ↑u.2) = u.1.2
  rw [B.add_left,B.add_right,h.1,h.2,hu.1,hu.2,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

def actualPairedPlaneSplit (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) (e f : V) (hEF : B e f=1) :
    ((ℝ×ℝ)×ActualPairedKernel B e f) ≃ₗ[ℝ] V := by
  refine LinearEquiv.ofBijective (actualPairedPlaneSum B e f) ⟨?_,?_⟩
  · intro u v h
    have hu := actual_paired_plane_sum_coordinates B hB e f hEF u
    have hv := actual_paired_plane_sum_coordinates B hB e f hEF v
    have h1 : u.1=v.1 := Prod.ext (hu.1.symm.trans ((congrArg (fun z : V => B z f) h).trans hv.1))
      (hu.2.symm.trans ((congrArg (B e) h).trans hv.2))
    refine Prod.ext h1 (Subtype.ext ?_)
    change actualPairedPlaneMap e f u.1 + ↑u.2 = actualPairedPlaneMap e f v.1 + ↑v.2 at h
    rw [h1] at h
    exact add_left_cancel h
  · intro v
    let a : ℝ×ℝ := (B v f,B e v)
    let z : V := v-actualPairedPlaneMap e f a
    have h := actual_bilin_form_plane_coordinates B hB e f hEF a
    have hz : z∈ActualPairedKernel B e f := (actual_paired_kernel_mem B e f z).mpr (by
      change B (v-actualPairedPlaneMap e f a) f=0 ∧ B e (v-actualPairedPlaneMap e f a)=0
      rw [B.sub_left,B.sub_right,h.1,h.2]
      exact ⟨sub_self _,sub_self _⟩)
    refine ⟨(a,⟨z,hz⟩),?_⟩
    change actualPairedPlaneMap e f a + (v-actualPairedPlaneMap e f a) = v
    abel

@[simp] theorem actual_paired_plane_split_apply (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) (e f : V) (hEF : B e f=1) (u : (ℝ×ℝ)×ActualPairedKernel B e f) :
    actualPairedPlaneSplit B hB e f hEF u=u.1.1 • e+u.1.2 • f+↑u.2 := rfl

theorem actual_paired_kernel_nondegenerate (B : LinearMap.BilinForm ℝ V)
    (hAlt : B.IsAlt) (hND : ∀ u : V, (∀ v : V, B u v=0) → u=0)
    (e f : V) (hEF : B e f=1) (u : ActualPairedKernel B e f)
    (hu : ∀ v : ActualPairedKernel B e f, B u v=0) : u=0 := by
  apply Subtype.ext
  change (u:V)=0
  apply hND
  intro v
  obtain ⟨p,rfl⟩ := (actualPairedPlaneSplit B hAlt e f hEF).surjective v
  have hU := (actual_paired_kernel_mem B e f u).mp u.property
  have hE : B u e=0 := (hAlt.neg_eq e u).symm.trans (neg_eq_zero.mpr hU.2)
  rw [actual_paired_plane_split_apply,B.add_right,B.add_right,B.smul_right,B.smul_right,hE,hU.1,
    hu p.2,mul_zero,mul_zero,zero_add,zero_add]

theorem actual_paired_kernel_rank_relation [Module.Finite ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hAlt : B.IsAlt) (e f : V) (hEF : B e f=1) :
    2 + Module.finrank ℝ (ActualPairedKernel B e f) = Module.finrank ℝ V := by
  have h := (actualPairedPlaneSplit B hAlt e f hEF).finrank_eq
  simpa [Module.finrank_prod] using h

theorem actual_unit_skew_pair_exists [Module.Finite ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hND : ∀ u : V, (∀ v : V, B u v=0) → u=0)
    (hV : 0<Module.finrank ℝ V) : ∃ e f : V, B e f=1 := by
  classical
  let e := Module.finBasis ℝ V ⟨0,hV⟩
  have he : e≠0 := (Module.finBasis ℝ V).ne_zero ⟨0,hV⟩
  have hf : ∃ f : V, B e f≠0 := by
    by_contra! h
    exact he (hND e h)
  obtain ⟨f,hf⟩ := hf
  exact ⟨e,(B e f)⁻¹ • f,(B.smul_right _ _ _).trans (inv_mul_cancel₀ hf)⟩

#print axioms actual_paired_kernel_mem
#print axioms actual_paired_plane_split_apply
#print axioms actual_paired_kernel_nondegenerate
#print axioms actual_paired_kernel_rank_relation
#print axioms actual_unit_skew_pair_exists
end CannasHarness.Smooth.Ch30ActualTopWedge
