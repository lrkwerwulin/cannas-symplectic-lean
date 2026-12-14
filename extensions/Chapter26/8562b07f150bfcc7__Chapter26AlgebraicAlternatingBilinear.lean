import CannasHarness.Chapter26AlgebraicH1Abelianization
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! Actual equivalence between real alternating two-cochains and alternating
bilinear forms in the sense used in the author's degree-two paragraph. -/

namespace CannasHarness.Chapter26AlgebraicCE

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The literal real bilinear forms vanishing on the diagonal. -/
def AlternatingBilinForms (𝔤 : Type*) [AddCommGroup 𝔤] [Module ℝ 𝔤] :
    Submodule ℝ (LinearMap.BilinForm ℝ 𝔤) where
  carrier := {B | ∀ x, B x x = 0}
  zero_mem' _ := rfl
  add_mem' := by
    intro B C hB hC x
    change B x x + C x x = 0
    rw [hB x, hC x, add_zero]
  smul_mem' := by
    intro r B hB x
    change r * B x x = 0
    rw [hB x, mul_zero]

/-- The stock submodule additive group, exposed without searching through
the nested bilinear-map synonym. -/
noncomputable instance altBilinAddCommGroup : AddCommGroup ↥(AlternatingBilinForms 𝔤) :=
  @Submodule.addCommGroup ℝ (LinearMap.BilinForm ℝ 𝔤) _ _ _ (AlternatingBilinForms 𝔤)

noncomputable def bilinOfCochain (c : Cochain 𝔤 2) : AlternatingBilinForms 𝔤 :=
  ⟨cochainOneCovector.toLinearMap.comp c.curryLeft, by
    intro x
    change c (twoArgs x x) = 0
    exact c.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one⟩

@[simp] theorem bilinOfCochain_apply (c : Cochain 𝔤 2) (x y : 𝔤) :
    (bilinOfCochain c).1 x y = c (twoArgs x y) := rfl

noncomputable def cochainOfBilin (B : AlternatingBilinForms 𝔤) : Cochain 𝔤 2 := by
  let f : 𝔤 →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin 1 => 𝔤) ℝ :=
    AlternatingMap.toMultilinearMapLM.comp (cochainOneCovector.symm.toLinearMap.comp B.1)
  exact { f.uncurryLeft with
    map_eq_zero_of_eq' := by
      intro v i j hij hne
      change B.1 (v 0) (v 1) = 0
      have e : v 0 = v 1 := by
        fin_cases i <;> fin_cases j <;> simp_all
      rw [e]
      exact B.2 _ }

@[simp] theorem cochainOfBilin_apply (B : AlternatingBilinForms 𝔤) (v : Fin 2 → 𝔤) :
    cochainOfBilin B v = B.1 (v 0) (v 1) := rfl

noncomputable def cochainTwoAlternatingBilin : Cochain 𝔤 2 ≃ₗ[ℝ] AlternatingBilinForms 𝔤 where
  toFun := bilinOfCochain
  invFun := cochainOfBilin
  left_inv c := by
    apply AlternatingMap.ext
    intro v
    rw [cochainOfBilin_apply, bilinOfCochain_apply, twoArgs_surjective]
  right_inv B := by
    apply Subtype.ext
    exact LinearMap.ext (fun x => LinearMap.ext (fun y => rfl))
  map_add' c d := by
    apply Subtype.ext
    exact LinearMap.ext (fun x => LinearMap.ext (fun y => rfl))
  map_smul' r c := by
    apply Subtype.ext
    exact LinearMap.ext (fun x => LinearMap.ext (fun y => rfl))

@[simp] theorem cochainTwoAlternatingBilin_apply (c : Cochain 𝔤 2) (x y : 𝔤) :
    (cochainTwoAlternatingBilin c).1 x y = c (twoArgs x y) := rfl

@[simp] theorem cochainTwoAlternatingBilin_symm_apply
    (B : AlternatingBilinForms 𝔤) (v : Fin 2 → 𝔤) :
    cochainTwoAlternatingBilin.symm B v = B.1 (v 0) (v 1) := rfl

end CannasHarness.Chapter26AlgebraicCE
