import CannasHarness.Chapter13ActualHomework9SignedMatrixBasics

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

section Algebra

variable {A B : Type u} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

def bookProductBlockEnd
    (F₁₁ : A→ₗ[ℝ]A) (F₁₂ : B→ₗ[ℝ]A) (F₂₁ : A→ₗ[ℝ]B) (F₂₂ : B→ₗ[ℝ]B) :
    Module.End ℝ (A×B) :=
  ((F₁₁.comp (LinearMap.fst ℝ A B))+(F₁₂.comp (LinearMap.snd ℝ A B))).prod
    ((F₂₁.comp (LinearMap.fst ℝ A B))+(F₂₂.comp (LinearMap.snd ℝ A B)))

theorem bookProductBlockEnd_toMatrix (a : Basis ι ℝ A) (b : Basis ι ℝ B)
    (F₁₁ : A→ₗ[ℝ]A) (F₁₂ : B→ₗ[ℝ]A) (F₂₁ : A→ₗ[ℝ]B) (F₂₂ : B→ₗ[ℝ]B) :
    LinearMap.toMatrix (a.prod b) (a.prod b) (bookProductBlockEnd F₁₁ F₁₂ F₂₁ F₂₂) =
      Matrix.fromBlocks (LinearMap.toMatrix a a F₁₁) (LinearMap.toMatrix b a F₁₂)
        (LinearMap.toMatrix a b F₂₁) (LinearMap.toMatrix b b F₂₂) := by
  ext i j
  cases i <;> cases j <;> simp [bookProductBlockEnd,LinearMap.toMatrix_apply]

end Algebra

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

def bookOperatorMatrix (J : Module.End ℝ V) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  LinearMap.toMatrix (bookFixedSymplecticOperatorBasis Ω L₀ h₀ R hR b)
    (bookFixedSymplecticOperatorBasis Ω L₀ h₀ R hR b) J

theorem bookOperatorMatrix_product (J : Module.End ℝ V) :
    let e := L₀.prodEquivOfIsCompl R.1 R.2
    let d := (bookDualLagrangianBasis Ω L₀ h₀ R hR b).prod b
    bookOperatorMatrix Ω L₀ h₀ R hR b J =
      LinearMap.toMatrix d d (e.symm.toLinearMap.comp (J.comp e.toLinearMap)) := by
  ext i j
  rw [bookOperatorMatrix,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  rfl

theorem bookReconstructedOperator_matrix (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (S : BookSymmetricGraphSlopes Ω L₀ R) (G : BookPositiveMetrics L₀) :
    let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
    let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
    let s := LinearMap.toMatrix b b₀ S.1
    let c := LinearMap.toMatrix b₀ b C.toLinearMap
    let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR S
    bookOperatorMatrix Ω L₀ h₀ R hR b (bookHomework9PsiInverse Ω alt L₀ h₀ L G).1 =
      Matrix.fromBlocks (s*c) (-c⁻¹-s*c*s) c (-c*s) := by
  let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
  let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
  let s := LinearMap.toMatrix b b₀ S.1
  let c := LinearMap.toMatrix b₀ b C.toLinearMap
  let L := bookLagrangianGraphEquiv Ω alt hN L₀ h₀ R hR S
  let J := (bookHomework9PsiInverse Ω alt L₀ h₀ L G).1
  let e := L₀.prodEquivOfIsCompl R.1 R.2
  let F₁₁ := S.1.comp C.toLinearMap
  let F₁₂ := -C.symm.toLinearMap-S.1.comp (C.toLinearMap.comp S.1)
  let F₂₁ := C.toLinearMap
  let F₂₂ := -(C.toLinearMap.comp S.1)
  have he : e.symm.toLinearMap.comp (J.comp e.toLinearMap)=bookProductBlockEnd F₁₁ F₁₂ F₂₁ F₂₂ := by
    apply LinearMap.ext
    intro p
    have h := bookActualPsiInverse_fixed_blocks Ω alt hN L₀ h₀ R hR S G p.1 p.2
    change J (e (p.1,p.2))=e (-C.symm p.2+S.1 (C (p.1-S.1 p.2)),C (p.1-S.1 p.2)) at h
    change e.symm (J (e (p.1,p.2)))=(bookProductBlockEnd F₁₁ F₁₂ F₂₁ F₂₂) p
    rw [h,e.symm_apply_apply]
    apply Prod.ext
    · change -C.symm p.2+S.1 (C (p.1-S.1 p.2))=
        S.1 (C p.1)+(-C.symm p.2-S.1 (C (S.1 p.2)))
      simp only [map_sub]
      abel
    · change C (p.1-S.1 p.2)=C p.1+ -(C (S.1 p.2))
      rw [map_sub,sub_eq_add_neg]
  dsimp only
  change bookOperatorMatrix Ω L₀ h₀ R hR b J=Matrix.fromBlocks (s*c) (-c⁻¹-s*c*s) c (-c*s)
  rw [bookOperatorMatrix_product]
  change LinearMap.toMatrix (b₀.prod b) (b₀.prod b)
    (e.symm.toLinearMap.comp (J.comp e.toLinearMap))=_
  rw [he,bookProductBlockEnd_toMatrix]
  have h1 : LinearMap.toMatrix b₀ b₀ F₁₁=s*c := LinearMap.toMatrix_comp b₀ b b₀ _ _
  have h2 : LinearMap.toMatrix b b₀ F₁₂= -c⁻¹-s*c*s := by
    change LinearMap.toMatrix b b₀ (-C.symm.toLinearMap-S.1.comp (C.toLinearMap.comp S.1))=_
    rw [map_sub,map_neg,←bookLinearEquiv_matrix_inv b₀ b C,LinearMap.toMatrix_comp b b b₀,
      LinearMap.toMatrix_comp b b₀ b]
    change (-c⁻¹-s*(c*s))=(-c⁻¹-s*c*s)
    rw [mul_assoc]
  have h4 : LinearMap.toMatrix b b F₂₂=(-c)*s := by
    change LinearMap.toMatrix b b (-(C.toLinearMap.comp S.1))=_
    rw [map_neg,LinearMap.toMatrix_comp b b₀ b]
    change -(c*s)=(-c)*s
    rw [neg_mul]
  rw [h1,h2,h4]

#print axioms bookProductBlockEnd_toMatrix
#print axioms bookOperatorMatrix_product
#print axioms bookReconstructedOperator_matrix
end CannasHarness.Smooth.HW09ActualPsi
