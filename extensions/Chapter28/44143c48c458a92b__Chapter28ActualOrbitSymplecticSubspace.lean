import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Order.ModularLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualOrbitSymplecticSubspace

variable {E:Type} [AddCommGroup E] [Module ℝ E]
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U

def actualSymplecticSliceSubspace (B:BilinForm ℝ E) (U V:Submodule ℝ E) : Submodule ℝ E :=
  V⊓Uᵒ[B]

/-- The literal right-orthogonal, already in the lower-level stock
sesquilinear API. Separating covectors for the actual subspace
give its exact double orthogonal without a dimension convention. -/
theorem actualSymplecticOrtho_double [FiniteDimensional ℝ E] (B:BilinForm ℝ E)
    (hb:B.Nondegenerate) (hr:B.IsRefl) (U:Submodule ℝ E) :
    (Uᵒ[B])ᵒ[B]=U := by
  apply le_antisymm
  · intro x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
    intro f hf
    let y := (B.toDual hb).symm f
    have hY : B.toDual hb y=f := (B.toDual hb).apply_symm_apply f
    have hy : y∈Uᵒ[B] := by
      intro u hu
      have hz : B y u=0 := by
        change (B.toDual hb y) u=0
        rw [hY]
        exact (Submodule.mem_dualAnnihilator f).mp hf u hu
      exact hr y u hz
    have h := hx y hy
    change (B.toDual hb y) x=0 at h
    rwa [hY] at h
  · intro x hx y hy
    exact hr x y (hy x hx)

/-- A fixed isotropic subspace U and a genuine complement V split
U's actual orthogonal by its intersection with V. No replacement
linear space or symplectic slice is an input. -/
theorem actualSymplecticSliceSubspace_split (B:BilinForm ℝ E)
    (U V:Submodule ℝ E) (hUV:IsCompl U V) (hIso:U≤Uᵒ[B]) :
    U⊔actualSymplecticSliceSubspace B U V=Uᵒ[B] ∧
      Disjoint U (actualSymplecticSliceSubspace B U V) := by
  constructor
  · change U⊔(V⊓Uᵒ[B])=Uᵒ[B]
    rw [←sup_inf_assoc_of_le V hIso,hUV.sup_eq_top,top_inf_eq]
  · exact hUV.disjoint.mono_right inf_le_left

/-- The restriction of the very same alternating form to the
actual slice subspace has zero radical. The double orthogonal
identifies the only possible ambient radical vector with U. -/
theorem actualSymplecticSliceSubspace_nondegenerate [FiniteDimensional ℝ E]
    (B:BilinForm ℝ E) (hb:B.Nondegenerate) (hr:B.IsRefl)
    (U V:Submodule ℝ E) (hUV:IsCompl U V) (hIso:U≤Uᵒ[B]) :
    (B.restrict (actualSymplecticSliceSubspace B U V)).Nondegenerate := by
  let W := actualSymplecticSliceSubspace B U V
  obtain ⟨hSum,hDisj⟩ := actualSymplecticSliceSubspace_split B U V hUV hIso
  change (B.restrict W).Nondegenerate
  apply LinearMap.nondegenerate_restrict_of_disjoint_orthogonal hr
  apply Submodule.disjoint_def.mpr
  intro x hx hWx
  have hxU : x∈Uᵒ[B] := hx.2
  have hDD : x∈(Uᵒ[B])ᵒ[B] := by
    intro z hz
    rw [←hSum] at hz
    obtain ⟨a,ha,b,hbW,rfl⟩ := Submodule.mem_sup.mp hz
    change B (a+b) x=0
    rw [map_add,LinearMap.add_apply,show B a x=0 from hxU a ha,
      show B b x=0 from hWx b hbW,add_zero]
  rw [actualSymplecticOrtho_double B hb hr] at hDD
  exact (Submodule.disjoint_def.mp hDisj) x hDD hx

/-- A motion preserving the pairing, the chosen complement, and
fixing the original isotropic subspace pointwise preserves the
literal intersection slice. -/
theorem actualSymplecticSliceSubspace_invariant (B:BilinForm ℝ E)
    (U V:Submodule ℝ E) (A:E→E) (hB:∀x y:E,B (A x) (A y)=B x y)
    (hU:∀u∈U,A u=u) (hV:∀v∈V,A v∈V) {w:E}
    (hw:w∈actualSymplecticSliceSubspace B U V) :
    A w∈actualSymplecticSliceSubspace B U V := by
  refine ⟨hV w hw.1,?_⟩
  intro u hu
  change B u (A w)=0
  rw [←hU u hu,hB]
  exact hw.2 u hu

/-- An actual nondegenerate summand and its orthogonal form an
exact direct complement, via the true dual of the restricted
bilinear form. No supplied splitting or dimension estimate. -/
theorem actualSymplecticSummand_isCompl_ortho [FiniteDimensional ℝ E]
    (B:BilinForm ℝ E) (hr:B.IsRefl) (W:Submodule ℝ E)
    (hW:(B.restrict W).Nondegenerate) : IsCompl W (Wᵒ[B]) := by
  have hD : Disjoint W (Wᵒ[B]) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hxo
    have h1 : (⟨x,hx⟩:W)=0 := hW.1 _ (fun w↦hr w.val x (hxo w.val w.property))
    exact congrArg (fun v:W↦v.val) h1
  apply IsCompl.of_eq hD.eq_bot
  apply eq_top_iff.mpr
  intro x _
  let f : Module.Dual ℝ W := W.dualRestrict (B x)
  let w : W := ((B.restrict W).toDual hW).symm f
  have he : (B.restrict W).toDual hW w=f := ((B.restrict W).toDual hW).apply_symm_apply f
  have hw (v:W) : B w.val v.val=B x v.val :=
    congrArg (fun F:Module.Dual ℝ W↦F v) he
  have hxw : x-w.val∈Wᵒ[B] := by
    intro v hv
    apply hr (x-w.val) v
    change B (x-w.val) v=0
    rw [map_sub,LinearMap.sub_apply,hw ⟨v,hv⟩,sub_self]
  exact Submodule.mem_sup.mpr ⟨w.val,w.property,x-w.val,hxw,by
    rw [add_comm,sub_add_cancel]⟩

#print axioms actualSymplecticOrtho_double
#print axioms actualSymplecticSliceSubspace_split
#print axioms actualSymplecticSliceSubspace_nondegenerate
#print axioms actualSymplecticSliceSubspace_invariant
#print axioms actualSymplecticSummand_isCompl_ortho
end CannasHarness.Chapter28ActualOrbitSymplecticSubspace
