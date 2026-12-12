import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter28ActualMarkedCenterHalfSkew
open LinearMap

variable {A B S : Type}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup S] [Module ℝ S]

abbrev CenterTangent (A B S : Type) := A×(B×S)
local notation "X" => CenterTangent A B S

def centerAngle (u:A) : X := (u,0,0)
def centerBase (r:B) : X := (0,r,0)
def centerSlice (w:S) : X := (0,0,w)
def centerFlip (x:X) : X := (x.1,x.2.1,-x.2.2)

/-- The free momentum plane inside the original marked tangent product. -/
def centerBaseLinear : B→ₗ[ℝ]X where
  toFun := centerBase
  map_add' x y := by simp [centerBase]
  map_smul' c x := by simp [centerBase]

def centerResidual (ω₀ ω₁ : LinearMap.BilinForm ℝ X) : LinearMap.BilinForm ℝ B :=
  LinearMap.BilinForm.comp (ω₁-ω₀) centerBaseLinear centerBaseLinear

/-- If the original chart tensors agree on the Hamiltonian
angular contractions and the true slice, and both are invariant under the
same pure phase flip, the only possible mismatch is an alternating
tensor on the free momentum plane. Mixed free/slice terms vanish
by the actual phase flip, not a stipulated orthogonality. -/
theorem actualCenterTensorDifference_is_freeBase
    (ω₀ ω₁ : LinearMap.BilinForm ℝ X) (h₀:ω₀.IsAlt) (h₁:ω₁.IsAlt)
    (hAngle : ∀a:A,∀v:X,ω₀ (centerAngle a) v=ω₁ (centerAngle a) v)
    (hSlice : ∀v w:S,ω₀ (centerSlice v) (centerSlice w)=ω₁ (centerSlice v) (centerSlice w))
    (hFlip₀ : ∀v w:X,ω₀ (centerFlip v) (centerFlip w)=ω₀ v w)
    (hFlip₁ : ∀v w:X,ω₁ (centerFlip v) (centerFlip w)=ω₁ v w) :
    ∀v w:X,ω₁ v w-ω₀ v w=centerResidual ω₀ ω₁ v.2.1 w.2.1 := by
  let δ : LinearMap.BilinForm ℝ X := ω₁-ω₀
  have hδ : δ.IsAlt := by
    intro x
    change ω₁ x x-ω₀ x x=0
    rw [h₀ x,h₁ x,sub_self]
  have ha (a:A) (v:X) : δ (centerAngle a) v=0 := by
    change ω₁ (centerAngle a) v-ω₀ (centerAngle a) v=0
    rw [hAngle,sub_self]
  have har (a:A) (v:X) : δ v (centerAngle a)=0 := by
    rw [←hδ.neg_eq (centerAngle a) v,ha,neg_zero]
  have hww (v w:S) : δ (centerSlice v) (centerSlice w)=0 := by
    change ω₁ (centerSlice v) (centerSlice w)-ω₀ (centerSlice v) (centerSlice w)=0
    rw [hSlice,sub_self]
  have hm (r:B) (w:S) : δ (centerBase r) (centerSlice w)=0 := by
    have h : δ (centerFlip (centerBase r)) (centerFlip (centerSlice w))=
        δ (centerBase r) (centerSlice w) := by
      change ω₁ _ _-ω₀ _ _=ω₁ _ _-ω₀ _ _
      rw [hFlip₁,hFlip₀]
    have hBaseFlip : centerFlip (centerBase (A:=A) (S:=S) r)=centerBase r := by
      simp [centerFlip,centerBase]
    have hSliceFlip : centerFlip (centerSlice (A:=A) (B:=B) w)=-(centerSlice w) := by
      simp [centerFlip,centerSlice]
    rw [hBaseFlip,hSliceFlip,map_neg] at h
    linarith
  have hmr (r:B) (w:S) : δ (centerSlice w) (centerBase r)=0 := by
    rw [←hδ.neg_eq (centerBase r) (centerSlice w),hm,neg_zero]
  have hSplit (v:X) : centerAngle v.1+centerBase v.2.1+centerSlice v.2.2=v := by
    obtain ⟨a,b,w⟩ := v
    simp [centerAngle,centerBase,centerSlice]
  intro v w
  change δ v w=δ (centerBase v.2.1) (centerBase w.2.1)
  calc
    δ v w=δ (centerAngle v.1+centerBase v.2.1+centerSlice v.2.2)
      (centerAngle w.1+centerBase w.2.1+centerSlice w.2.2) := by rw [hSplit,hSplit]
    _=_ := by simp only [map_add,LinearMap.add_apply,ha,har,hww,hm,hmr,zero_add,add_zero]

/-- The canonical half-skew angular slope using the actual
free-period/Hamiltonian dual pairing. -/
def centerHalfSlope (P : A≃ₗ[ℝ](B→ₗ[ℝ]ℝ)) (β : LinearMap.BilinForm ℝ B) : B→ₗ[ℝ]A :=
  P.symm.toLinearMap.comp ((1/2:ℝ) • β)

theorem centerHalfSlope_eval
    (P:A≃ₗ[ℝ](B→ₗ[ℝ]ℝ)) (β : LinearMap.BilinForm ℝ B) (r t:B) :
    P (centerHalfSlope P β r) t=(1/2:ℝ)*β r t := by
  change P (P.symm ((1/2:ℝ) • β r)) t=_
  simp [smul_eq_mul]

/-- A true linear automorphism of the entire marked tangent space,
fixing the free and complex moment directions and changing only the
angular derivative. The inverse explicitly subtracts the slope. -/
def actualCenterHalfShear (g:B→ₗ[ℝ]A) : X≃ₗ[ℝ]X where
  toFun x := (x.1+g x.2.1,x.2)
  invFun x := (x.1-g x.2.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    refine Prod.ext ?_ rfl
    change x.1+y.1+g (x.2.1+y.2.1)=x.1+g x.2.1+(y.1+g y.2.1)
    simp only [map_add]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ rfl
    change c • x.1+g (c • x.2.1)=c • (x.1+g x.2.1)
    rw [map_smul,smul_add]

/-- Explicit half-skew tangent gauge removes the entire identity
center defect. The orientation is pullback of the first form equals
the second, with no isotropic free-coordinate choice or separate
whole-center equality assumed. This is the actual linear first jet,
not yet its lifting to a native torus-valued smooth comparison. -/
theorem actualCenterHalfShear_pulls_two_tensors
    (ω₀ ω₁ : LinearMap.BilinForm ℝ X) (h₀:ω₀.IsAlt) (h₁:ω₁.IsAlt)
    (P : A≃ₗ[ℝ](B→ₗ[ℝ]ℝ))
    (hPair₀ : ∀a:A,∀v:X,ω₀ (centerAngle a) v=P a v.2.1)
    (hPair₁ : ∀a:A,∀v:X,ω₁ (centerAngle a) v=P a v.2.1)
    (hSlice : ∀v w:S,ω₀ (centerSlice v) (centerSlice w)=ω₁ (centerSlice v) (centerSlice w))
    (hFlip₀ : ∀v w:X,ω₀ (centerFlip v) (centerFlip w)=ω₀ v w)
    (hFlip₁ : ∀v w:X,ω₁ (centerFlip v) (centerFlip w)=ω₁ v w) :
    let g := centerHalfSlope P (centerResidual ω₀ ω₁)
    ∀v w:X,ω₀ (actualCenterHalfShear g v) (actualCenterHalfShear g w)=ω₁ v w := by
  let β := centerResidual ω₀ ω₁
  let g := centerHalfSlope P β
  have hb : β.IsAlt := by
    intro x
    change ω₁ (centerBase x) (centerBase x)-ω₀ (centerBase x) (centerBase x)=0
    rw [h₀,h₁,sub_self]
  have hD := actualCenterTensorDifference_is_freeBase ω₀ ω₁ h₀ h₁
    (fun a v↦(hPair₀ a v).trans (hPair₁ a v).symm) hSlice hFlip₀ hFlip₁
  have hVal (v:X) : actualCenterHalfShear g v=v+centerAngle (g v.2.1) := by
    refine Prod.ext rfl ?_
    change v.2=(v.2.1+0,v.2.2+0)
    simp
  have hSwap (v:X) (u:A) : ω₀ v (centerAngle u)= -P u v.2.1 := by
    rw [←h₀.neg_eq (centerAngle u) v,hPair₀]
  change ∀v w:X,ω₀ (actualCenterHalfShear g v) (actualCenterHalfShear g w)=ω₁ v w
  intro v w
  calc
    ω₀ (actualCenterHalfShear g v) (actualCenterHalfShear g w)=
        ω₀ v w+P (g v.2.1) w.2.1-P (g w.2.1) v.2.1 := by
      rw [hVal v,hVal w]
      simp only [map_add,LinearMap.add_apply,hPair₀,hSwap]
      change ω₀ v w+P (g v.2.1) w.2.1+(-P (g w.2.1) v.2.1+P (g v.2.1) 0)=_
      rw [map_zero]
      ring
    _=ω₀ v w+β v.2.1 w.2.1 := by
      change ω₀ v w+P (centerHalfSlope P β v.2.1) w.2.1-P (centerHalfSlope P β w.2.1) v.2.1=_
      rw [centerHalfSlope_eval,centerHalfSlope_eval,←hb.neg_eq v.2.1 w.2.1]
      ring
    _=ω₁ v w := by
      have h := hD v w
      change ω₁ v w-ω₀ v w=β v.2.1 w.2.1 at h
      linarith

end CannasHarness.Chapter28ActualMarkedCenterHalfSkew

