import CannasHarness.Chapter28ActualOrbitIsotropicDualSection
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.RawActualOrbitIsotropicDualSection
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualOrbitIsotropicDualSection

private abbrev A := ℝ × ℝ
private abbrev X := A × A
private def U : Submodule ℝ X := (LinearMap.snd ℝ A A).ker
private def Z : Submodule ℝ X := ⊤
private abbrev F := U→L[ℝ]ℝ
private def u₁ : U := ⟨((1,0),0),rfl⟩
private def u₂ : U := ⟨((0,1),0),rfl⟩
private def f₁ : F :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ A A)).comp U.subtypeL
private def f₂ : F :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ A A)).comp U.subtypeL

private def value (x y:X) : ℝ :=
  x.2.1*y.1.1+x.2.2*y.1.2-(y.2.1*x.1.1+y.2.2*x.1.2)
private def B : BilinForm ℝ X := LinearMap.mk₂ ℝ value
  (by intro a b c; simp [value]; ring)
  (by intro a b c; simp [value,smul_eq_mul]; ring)
  (by intro a b c; simp [value]; ring)
  (by intro a b c; simp [value,smul_eq_mul]; ring)
private theorem hAlt : B.IsAlt := by
  intro x
  change value x x=0
  unfold value
  ring
private theorem hU : U≤U.orthogonalBilin B := by
  intro x hx y hy
  change x.2=0 at hx
  change y.2=0 at hy
  change value y x=0
  simp [value,hx,hy]
private theorem hUZ : U≤Z := le_top

private def lift (f:F) : X := ((f u₂,0),(f u₁,f u₂))
private def S : F→ₗ[ℝ]Z where
  toFun f := ⟨lift f,Submodule.mem_top⟩
  map_add' f g := by
    apply Subtype.ext
    change lift (f+g)=lift f+lift g
    simp [lift]
  map_smul' t f := by
    apply Subtype.ext
    change lift (t • f)=t • lift f
    simp [lift]

private theorem hRead (f:F) : actualOrbitDualRead B U Z (S f)=f := by
  apply ContinuousLinearMap.ext
  intro u
  have hTail : u.val.2=0 := u.property
  have hEq : u.val.1.1 • u₁+u.val.1.2 • u₂=u := by
    apply Subtype.ext
    change u.val.1.1 • u₁.val+u.val.1.2 • u₂.val=u.val
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [u₁,u₂,smul_eq_mul]
    · simp [u₁,u₂,smul_eq_mul]
    · simp [u₁,u₂,hTail]
  have h := congrArg (fun u:U↦f u) hEq
  simp only [map_add,map_smul,smul_eq_mul] at h
  change value (lift f) u.val=f u
  simp only [value,lift,hTail,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,sub_zero]
  rw [←h]
  ring

/-- Two genuinely skew original section vectors pair to one.
The actual half correction preserves the independent readouts,
makes that pairing vanish, and has opposite signed half slopes
on exchanging the two covectors. -/
theorem raw_nontrivial_half_skew_isotropic_correction :
    let C := actualOrbitIsotropicCorrection B U Z hUZ S
    B (S f₁).val (S f₂).val=1 ∧
    actualOrbitDualRead B U Z (C f₁)=f₁ ∧ actualOrbitDualRead B U Z (C f₂)=f₂ ∧
    B (C f₁).val (C f₂).val=0 ∧
    f₂ (actualOrbitSectionHalfSlope B U Z S f₁)=1/2 ∧
    f₁ (actualOrbitSectionHalfSlope B U Z S f₂)= -(1/2:ℝ) := by
  have hDefect : B (S f₁).val (S f₂).val=1 := by
    change value ((0,0),(1,0)) ((1,0),(0,1))=1
    norm_num [value]
  have hDefect' : B (S f₂).val (S f₁).val= -1 := by
    rw [←hAlt.neg_eq (S f₁).val (S f₂).val,hDefect]
  obtain ⟨hP,hIso⟩ := actualOrbitIsotropicCorrection_spec B hAlt U Z hU hUZ S hRead
  refine ⟨hDefect,hP f₁,hP f₂,hIso f₁ f₂,?_,?_⟩
  · rw [actualOrbitSectionHalfSlope_eval,hDefect,mul_one]
  · rw [actualOrbitSectionHalfSlope_eval,hDefect',mul_neg,mul_one]

#print axioms raw_nontrivial_half_skew_isotropic_correction
end CannasHarness.RawActualOrbitIsotropicDualSection
