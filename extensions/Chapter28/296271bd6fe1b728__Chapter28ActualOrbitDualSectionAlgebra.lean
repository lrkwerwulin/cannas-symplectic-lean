import CannasHarness.Chapter28ActualOrbitSymplecticSubspace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U

/-- The literal pairing sends an original ambient subspace to the
continuous dual of U, retaining the original order B(z,u). -/
def actualOrbitDualRead (B:BilinForm ℝ E) (U Z:Submodule ℝ E) : Z→L[ℝ](U→L[ℝ]ℝ) := by
  let L (z:Z) : U→L[ℝ]ℝ := (U.dualRestrict (B z.val)).toContinuousLinearMap
  let e : Z→ₗ[ℝ](U→L[ℝ]ℝ) :=
    { toFun := L
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro u
        change B (x.val+y.val) u.val=B x.val u.val+B y.val u.val
        rw [map_add,LinearMap.add_apply]
      map_smul' := by
        intro a x
        apply ContinuousLinearMap.ext
        intro u
        change B (a • x.val) u.val=a * B x.val u.val
        rw [map_smul,LinearMap.smul_apply,smul_eq_mul] }
  exact e.toContinuousLinearMap

theorem actualOrbitDualRead_eval (B:BilinForm ℝ E) (U Z:Submodule ℝ E) (z:Z) (u:U) :
    actualOrbitDualRead B U Z z u=B z.val u.val := rfl

/-- Every true continuous covector of U is represented by a vector
of the exact orthogonal W^ω. Extend it to E, use the actual
nondegenerate B-identification, and discard only the W component,
which pairs trivially with U. -/
theorem actualOrbitDualRead_surjective (B:BilinForm ℝ E) (hB:B.Nondegenerate) (hr:B.IsRefl)
    (U W:Submodule ℝ E) (hWU:W≤Uᵒ[B]) (hW:IsCompl W (Wᵒ[B])) :
    Surjective (actualOrbitDualRead B U (Wᵒ[B])) := by
  intro f
  obtain ⟨F,hF⟩ := Subspace.dualRestrict_surjective (W:=U) f.toLinearMap
  let x := (B.toDual hB).symm F
  have hx (u:U) : B x u.val=f u := by
    have hh := congrArg (fun g:Module.Dual ℝ E↦ U.dualRestrict g u) ((B.toDual hB).apply_symm_apply F)
    exact hh.trans (congrArg (fun g:Module.Dual ℝ U↦g u) hF)
  have hxSum : x∈W⊔Wᵒ[B] := hW.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp hxSum
  refine ⟨⟨z,hz⟩,?_⟩
  apply ContinuousLinearMap.ext
  intro u
  change B z u.val=f u
  have hZero : B w u.val=0 := hr u.val w (hWU hw u.val u.property)
  have h := hx u
  rwa [←he,map_add,LinearMap.add_apply,hZero,zero_add] at h

/-- On W^ω the kernel of the same native dual readout is precisely
the actual original orbit tangent U, as an ambient subspace. -/
theorem actualOrbitDualRead_kernel (B:BilinForm ℝ E) (hB:B.Nondegenerate) (hr:B.IsRefl)
    (U W:Submodule ℝ E) (hIso:U≤Uᵒ[B]) (hSum:U⊔W=Uᵒ[B])
    (z:Wᵒ[B]) :
    actualOrbitDualRead B U (Wᵒ[B]) z=0 ↔ z.val∈U := by
  constructor
  · intro h
    have hU (u:E) (hu:u∈U) : B u z.val=0 := by
      have h1 := congrArg (fun a:U→L[ℝ]ℝ↦a ⟨u,hu⟩) h
      exact hr z.val u h1
    have hZ : z.val∈(Uᵒ[B])ᵒ[B] := by
      intro y hy
      rw [←hSum] at hy
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      change B (u+w) z.val=0
      rw [map_add,LinearMap.add_apply,hU u hu,show B w z.val=0 from z.property w hw,add_zero]
    rwa [actualSymplecticOrtho_double B hB hr] at hZ
  · intro hz
    apply ContinuousLinearMap.ext
    intro u
    change B z.val u.val=0
    exact hIso u.property z.val hz

omit [FiniteDimensional ℝ E] in
/-- If a pairing-preserving map has its true inverse preserving W,
then the forward map preserves W's exact symplectic orthogonal. -/
theorem actualOrbitOrtho_invariant_of_inverse (B:BilinForm ℝ E) (W:Submodule ℝ E)
    (ρ σ:E→E) (hρ:∀x y:E,B (ρ x) (ρ y)=B x y)
    (hRight:∀x:E,ρ (σ x)=x) (hW:∀w∈W,σ w∈W) {x:E} (hx:x∈Wᵒ[B]) :
    ρ x∈Wᵒ[B] := by
  intro w hw
  change B w (ρ x)=0
  calc
    B w (ρ x)=B (ρ (σ w)) (ρ x) := congrArg (fun y:E↦B y (ρ x)) (hRight w).symm
    _=B (σ w) x := hρ (σ w) x
    _=0 := hx (σ w) (hW w hw)

/-- The image of a right inverse to the exact dual readout is the
desired ambient supplement when its kernel is U and W is
nondegenerate. This preserves the stated ambient subspaces. -/
theorem actualOrbitDualSection_split (B:BilinForm ℝ E) (U W:Submodule ℝ E)
    (hWU:W≤Uᵒ[B]) (hr:B.IsRefl) (hW:IsCompl W (Wᵒ[B]))
    (hKer:∀z:Wᵒ[B],actualOrbitDualRead B U (Wᵒ[B]) z=0 ↔ z.val∈U)
    (S:(U→L[ℝ]ℝ)→ₗ[ℝ](Wᵒ[B])) (hS:∀f,actualOrbitDualRead B U (Wᵒ[B]) (S f)=f) :
    let Y := ((Wᵒ[B]).subtype.comp S).range
    Y≤Wᵒ[B] ∧ Disjoint Y W ∧ IsCompl U (Y⊔W) := by
  let Z := Wᵒ[B]
  let Y := (Z.subtype.comp S).range
  let A := actualOrbitDualRead B U Z
  have hY : Y≤Z := by
    rintro y ⟨f,rfl⟩
    exact (S f).property
  have hU : U≤Z := by
    intro u hu w hw
    exact hr u w (hWU hw u hu)
  have hDisj : Disjoint U (Y⊔W) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hm
    obtain ⟨y,hy,w,hw,hxy⟩ := Submodule.mem_sup.mp hm
    have hwZ : w∈Z := by
      have h : x-y=w := by rw [←hxy,add_sub_cancel_left]
      rw [←h]
      exact Z.sub_mem (hU hx) (hY hy)
    have hw0 : w=0 := Submodule.disjoint_def.mp hW.disjoint w hw hwZ
    rw [hw0,add_zero] at hxy
    obtain ⟨f,hYf⟩ := hy
    change (S f).val=y at hYf
    have hU0 : (S f).val∈U := (hYf.trans hxy).symm ▸ hx
    have hf : f=0 := (hS f).symm.trans ((hKer (S f)).mpr hU0)
    have he := hYf.trans hxy
    rw [hf,map_zero] at he
    exact he.symm
  refine ⟨hY,hW.disjoint.symm.mono_left hY,IsCompl.of_eq hDisj.eq_bot ?_⟩
  apply eq_top_iff.mpr
  intro x _
  have hx : x∈W⊔Z := hW.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨w,hw,z,hz,hEq⟩ := Submodule.mem_sup.mp hx
  let q:Z := ⟨z,hz⟩
  let f := A q
  have hUq : (q-S f).val∈U := (hKer (q-S f)).mp (by
    change A (q-S f)=0
    rw [map_sub,show A (S f)=f from hS f]
    exact sub_self _)
  have hy : (S f).val∈Y := ⟨f,rfl⟩
  exact Submodule.mem_sup.mpr ⟨(q-S f).val,hUq,(S f).val+w,
    Submodule.mem_sup.mpr ⟨(S f).val,hy,w,hw,rfl⟩,by
      change (z-(S f).val)+((S f).val+w)=x
      rw [←hEq]
      abel⟩

#print axioms actualOrbitDualRead_surjective
#print axioms actualOrbitDualRead_kernel
#print axioms actualOrbitOrtho_invariant_of_inverse
#print axioms actualOrbitDualSection_split
end CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
