import CannasHarness.Chapter28ActualStockFreeComplementTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockFreeAngleShearDiffeomorph
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockFreeComplementTransition

variable {I J I' J' Y:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "L" => (J→Circle)
local notation "L'" => (J'→Circle)
local notation "D" => CircleProductModel J
local notation "D'" => CircleProductModel J'
local notation "V" => (Y×(I→ℂ))
local notation "V'" => (Y×(I'→ℂ))
local notation "X" => L×V
local notation "X'" => L'×V'
local notation "Iₓ" => 𝓘(ℝ,D×V)
local notation "Iₓ'" => 𝓘(ℝ,D'×V')
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᴸ'" => 𝓘(ℝ,D')
local notation "Iᵃ'" => 𝓘(ℝ,CircleProductModel I')
local instance newFreeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance oldFreeAtlas : ChartedSpace D' L' := standardCircleProductChartedSpace J'
local instance oldActiveAtlas : ChartedSpace (CircleProductModel I') (I'→Circle) :=
  standardCircleProductChartedSpace I'
local instance oldActiveLie : LieGroup Iᵃ' ∞ (I'→Circle) := standardCircleProductLieGroup I'
local instance newMixedAtlas : ChartedSpace (D×V) X := prodChartedSpace D L V V
local instance oldMixedAtlas : ChartedSpace (D'×V') X' := prodChartedSpace D' L' V' V'

def actualStockFreeAngleShear (f:L≃*L') (g:L→*(I'→Circle)) (e:I'≃I) (x:X) : X' :=
  (f x.1,x.2.1,fun i'↦(g x.1 i':ℂ)*x.2.2 (e i'))

def actualStockFreeAngleUnshear (f:L≃*L') (g:L→*(I'→Circle)) (e:I'≃I) (x:X') : X :=
  (f.symm x.1,x.2.1,fun i↦((g (f.symm x.1))⁻¹ (e.symm i):ℂ)*x.2.2 (e.symm i))

/-- The free angles and the compensating active phases define a
genuine smooth change of the entire mixed product, including all
collapsed axes. No division by any slice coordinate occurs. -/
def actualStockFreeAngleShearDiffeomorph
    (f:L≃*L') (g:L→*(I'→Circle)) (e:I'≃I)
    (hf:ContMDiff Iᴸ Iᴸ' ∞ f) (hb:ContMDiff Iᴸ' Iᴸ ∞ f.symm) (hg:ContMDiff Iᴸ Iᵃ' ∞ g) :
    Diffeomorph Iₓ Iₓ' X X' ∞ where
  toEquiv := {
    toFun := actualStockFreeAngleShear f g e
    invFun := actualStockFreeAngleUnshear f g e
    left_inv := by
      intro x
      change (f.symm (f x.1),x.2.1,fun i↦
        ((g (f.symm (f x.1)))⁻¹ (e.symm i):ℂ)*
          ((g x.1 (e.symm i):ℂ)*x.2.2 (e (e.symm i))))=x
      rw [f.symm_apply_apply]
      refine Prod.ext rfl (Prod.ext rfl (funext fun i↦?_))
      change (((g x.1)⁻¹ (e.symm i):Circle):ℂ) *
        ((g x.1 (e.symm i):ℂ)*x.2.2 (e (e.symm i)))=x.2.2 i
      rw [e.apply_symm_apply,Pi.inv_apply,Circle.coe_inv,←mul_assoc,
        inv_mul_cancel₀ (Circle.coe_ne_zero _),one_mul]
    right_inv := by
      intro x
      change (f (f.symm x.1),x.2.1,fun i'↦
        (g (f.symm x.1) i':ℂ)*
          (((g (f.symm x.1))⁻¹ (e.symm (e i')):ℂ)*x.2.2 (e.symm (e i'))))=x
      rw [f.apply_symm_apply]
      refine Prod.ext rfl (Prod.ext rfl (funext fun i'↦?_))
      change (g (f.symm x.1) i':ℂ)*
        ((((g (f.symm x.1))⁻¹ (e.symm (e i')):Circle):ℂ)*x.2.2 (e.symm (e i')))=x.2.2 i'
      rw [e.symm_apply_apply,Pi.inv_apply,Circle.coe_inv,←mul_assoc,
        mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul] }
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod (E:=D) (F:=V),modelWithCornersSelf_prod (E:=D') (F:=V')]
    let h₁ : X→L' := fun x↦f x.1
    let h₂ : X→Y := fun x↦x.2.1
    let h₃ : X→(I'→ℂ) := fun x i'↦(g x.1 i':ℂ)*x.2.2 (e i')
    have hsf : ContMDiff (Iᴸ.prod 𝓘(ℝ,V)) Iᴸ' ∞ h₁ := hf.comp contMDiff_fst
    have hsy : ContMDiff (Iᴸ.prod 𝓘(ℝ,V)) 𝓘(ℝ,Y) ∞ h₂ :=
      (ContinuousLinearMap.fst ℝ Y (I→ℂ)).contDiff.contMDiff.comp contMDiff_snd
    have hsw : ContMDiff (Iᴸ.prod 𝓘(ℝ,V)) 𝓘(ℝ,I'→ℂ) ∞ h₃ := by
      apply contMDiff_pi_space.mpr
      intro i'
      have hsa := (standardCircleProduct_complex_coe_contMDiff I').comp
        (hg.comp (contMDiff_fst : ContMDiff (Iᴸ.prod 𝓘(ℝ,V)) Iᴸ ∞ (Prod.fst:X→L)))
      have hs' : ContMDiff (Iᴸ.prod 𝓘(ℝ,V)) 𝓘(ℝ,I→ℂ) ∞ (fun x:X↦x.2.2) :=
        (ContinuousLinearMap.snd ℝ Y (I→ℂ)).contDiff.contMDiff.comp contMDiff_snd
      have hprod : ContMDiff (Iᴸ.prod 𝓘(ℝ,V)) 𝓘(ℝ,ℂ) ∞ (fun x:X↦(g x.1 i':ℂ)) :=
        ((ContinuousLinearMap.proj _ : (I'→ℂ)→L[ℝ]ℂ).contDiff.contMDiff).comp hsa
      exact (contDiff_mul : ContDiff ℝ ∞ (fun z : (ℂ × ℂ) ↦ z.1 * z.2)).contMDiff.comp
        (hprod.prodMk_space ((ContinuousLinearMap.proj (e i') :
          (I→ℂ)→L[ℝ]ℂ).contDiff.contMDiff.comp hs'))
    exact hsf.prodMk (hsy.prodMk_space hsw)
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod (E:=D') (F:=V'),modelWithCornersSelf_prod (E:=D) (F:=V)]
    let h₁ : X'→L := fun x↦f.symm x.1
    let h₂ : X'→Y := fun x↦x.2.1
    let h₃ : X'→(I→ℂ) := fun x i↦((g (f.symm x.1))⁻¹ (e.symm i):ℂ)*x.2.2 (e.symm i)
    have hsf : ContMDiff (Iᴸ'.prod 𝓘(ℝ,V')) Iᴸ ∞ h₁ := hb.comp contMDiff_fst
    have hsy : ContMDiff (Iᴸ'.prod 𝓘(ℝ,V')) 𝓘(ℝ,Y) ∞ h₂ :=
      (ContinuousLinearMap.fst ℝ Y (I'→ℂ)).contDiff.contMDiff.comp contMDiff_snd
    have hsw : ContMDiff (Iᴸ'.prod 𝓘(ℝ,V')) 𝓘(ℝ,I→ℂ) ∞ h₃ := by
      apply contMDiff_pi_space.mpr
      intro i
      have hsa := (standardCircleProduct_complex_coe_contMDiff I').comp ((hg.comp hsf).inv)
      have hs' : ContMDiff (Iᴸ'.prod 𝓘(ℝ,V')) 𝓘(ℝ,I'→ℂ) ∞ (fun x:X'↦x.2.2) :=
        (ContinuousLinearMap.snd ℝ Y (I'→ℂ)).contDiff.contMDiff.comp contMDiff_snd
      have hprod : ContMDiff (Iᴸ'.prod 𝓘(ℝ,V')) 𝓘(ℝ,ℂ) ∞
          (fun x:X'↦((g (f.symm x.1))⁻¹ (e.symm i):ℂ)) := ((ContinuousLinearMap.proj _ : (I'→ℂ)→L[ℝ]ℂ).contDiff.contMDiff).comp hsa
      exact (contDiff_mul : ContDiff ℝ ∞ (fun z : (ℂ × ℂ) ↦ z.1 * z.2)).contMDiff.comp
        (hprod.prodMk_space ((ContinuousLinearMap.proj (e.symm i) :
          (I'→ℂ)→L[ℝ]ℂ).contDiff.contMDiff.comp hs'))
    exact hsf.prodMk (hsy.prodMk_space hsw)

omit [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] [NormedSpace ℝ Y] in
theorem actualStockFreeAngleShear_axis (f:L≃*L') (g:L→*(I'→Circle)) (e:I'≃I) (l:L) :
    actualStockFreeAngleShear (Y:=Y) f g e (l,(0:V))=(f l,(0:V')) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i'↦?_))
  change (g l i':ℂ)*0=0
  rw [mul_zero]

#print axioms actualStockFreeAngleShearDiffeomorph
#print axioms actualStockFreeAngleShear_axis
end CannasHarness.Chapter28ActualStockFreeAngleShearDiffeomorph
