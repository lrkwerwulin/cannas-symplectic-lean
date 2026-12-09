import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
open LinearMap (BilinForm)
namespace CannasHarness.NativeTransverseShear
variable {V D : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup D] [Module ℝ D]

/-- Correction in the orbit subspace by half the transverse skew pairing. -/
def correction (B : BilinForm ℝ V) (L T : Submodule ℝ V)
    (P : L ≃ₗ[ℝ] Module.Dual ℝ T) : T →ₗ[ℝ] L :=
  (- (1/2 : ℝ)) • P.symm.toLinearMap.comp (B.restrict T)

def shear (B : BilinForm ℝ V) (L T : Submodule ℝ V)
    (P : L ≃ₗ[ℝ] Module.Dual ℝ T) : T →ₗ[ℝ] V :=
  T.subtype + L.subtype.comp (correction B L T P)

theorem correction_pairing (B : BilinForm ℝ V) (L T : Submodule ℝ V)
    (P : L ≃ₗ[ℝ] Module.Dual ℝ T) (hP : ∀ l t, P l t = B l.val t.val)
    (x y : T) :
    B (correction B L T P x).val y.val = -(1/2 : ℝ) * B x.val y.val := by
  rw [← hP]
  change (P ((-(1/2 : ℝ)) • P.symm ((B.restrict T) x))) y = _
  rw [map_smul, P.apply_symm_apply]
  rfl

/-- The graph of the correction is isotropic. -/
theorem shear_isotropic (B : BilinForm ℝ V) (ha : B.IsAlt) (L T : Submodule ℝ V)
    (hL : L ≤ B.orthogonal L) (P : L ≃ₗ[ℝ] Module.Dual ℝ T)
    (hP : ∀ l t, P l t = B l.val t.val) (x y : T) :
    B (shear B L T P x) (shear B L T P y) = 0 := by
  let a := correction B L T P x
  let b := correction B L T P y
  change B (x.val + a.val) (y.val + b.val) = 0
  have h0 : B a.val b.val = 0 := hL b.property _ a.property
  have h1 : B a.val y.val = -(1/2 : ℝ) * B x.val y.val :=
    correction_pairing B L T P hP x y
  have h2 : B b.val x.val = -(1/2 : ℝ) * B y.val x.val :=
    correction_pairing B L T P hP y x
  have hs : B y.val x.val = -B x.val y.val := (ha.neg_eq _ _).symm
  have ht : B x.val b.val = -B b.val x.val := (ha.neg_eq _ _).symm
  simp only [map_add, LinearMap.add_apply, h0, h1, ht, h2, hs]
  ring

/-- The transverse momentum derivative is unaffected by the shear. -/
theorem shear_preserves_differential (B : BilinForm ℝ V) (L T : Submodule ℝ V)
    (P : L ≃ₗ[ℝ] Module.Dual ℝ T) (d : V →ₗ[ℝ] D) (hL : L ≤ d.ker) (x : T) :
    d (shear B L T P x) = d x.val := by
  change d (x.val + (correction B L T P x).val) = d x.val
  rw [map_add, show d (correction B L T P x).val = 0 from
    hL (correction B L T P x).property,add_zero]

/-- The graph still annihilates the symplectic slice. -/
theorem shear_preserves_slice_orthogonality (B : BilinForm ℝ V) (L T W : Submodule ℝ V)
    (hL : L ≤ B.orthogonal W) (hT : T ≤ B.orthogonal W)
    (P : L ≃ₗ[ℝ] Module.Dual ℝ T) (x : T) :
    shear B L T P x ∈ B.orthogonal W :=
  (B.orthogonal W).add_mem (hT x.property) (hL (correction B L T P x).property)

/-- Shearing along K preserves an actual complementary subspace to K. -/
theorem shear_range_isCompl (B : BilinForm ℝ V) (L T K : Submodule ℝ V)
    (P : L ≃ₗ[ℝ] Module.Dual ℝ T) (hL : L ≤ K) (hTK : IsCompl T K) :
    IsCompl (shear B L T P).range K := by
  refine IsCompl.of_eq ?_ ?_
  · rw [← disjoint_iff,Submodule.disjoint_def]
    rintro z ⟨x,rfl⟩ hx
    have ha : (correction B L T P x).val ∈ K := hL (correction B L T P x).property
    have hsum : x.val + (correction B L T P x).val ∈ K := hx
    have ht : x.val ∈ K := by simpa using K.sub_mem hsum ha
    have hz : x.val = 0 := Submodule.disjoint_def.mp hTK.disjoint _ x.property ht
    have hz' : x = 0 := Subtype.ext hz
    rw [hz',map_zero]
  · apply top_unique
    intro z _
    have hz : z ∈ T ⊔ K := hTK.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    let x' : T := ⟨x,hx⟩
    let a := (correction B L T P x').val
    refine Submodule.mem_sup.mpr ⟨shear B L T P x',⟨x',rfl⟩,y-a,
      K.sub_mem hy (hL (correction B L T P x').property),?_⟩
    change x + a + (y-a) = x+y
    abel

end CannasHarness.NativeTransverseShear
