import CannasHarness.Chapter30ActualNativeVectorCouplingForm
import CannasHarness.Chapter30ActualVectorZeroMixedPencil
import CannasHarness.Chapter30ActualParametricPencilNondegeneracy

/-! Exact comparison of the original pulled symplectic tensor and
the literal signed finite-coordinate model on the actual whole zero
slice, permitting a real pure-normal discrepancy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativePullback

section ZeroSlice
variable {F Y Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z] [ChartedSpace F Z] {A : Opens Y}
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "N" => Z×A

def actualNativeVectorZeroInclusion (t₀ : A) (z : Z) : N := (z,t₀)

theorem actual_native_vector_zero_inclusion_smooth (t₀ : A) :
    ContMDiff IF IH ∞ (actualNativeVectorZeroInclusion (Z:=Z) t₀) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

/-- The initial leaf form is the true native pullback of the whole
original form along the literal zero inclusion. -/
def actualNativeVectorZeroLevelForm (σ : Form (F×Y) N 2) (t₀ : A) : Form F Z 2 :=
  Form.pullback (E:=F) (actualNativeVectorZeroInclusion t₀) σ

theorem actual_native_vector_zero_level_form_eval
    (σ : Form (F×Y) N 2) (t₀ : A) (z : Z) (u v : F) :
    Form.eval₂ (actualNativeVectorZeroLevelForm σ t₀) z u v=Form.eval₂ σ (z,t₀) (u,0) (v,0) := by
  let j := actualNativeVectorZeroInclusion (Z:=Z) t₀
  let D : F→L[ℝ](F×Y) := mfderiv IF IH j z
  have hD : D=ContinuousLinearMap.inl ℝ F Y := by
    change (show F→L[ℝ](F×Y) from mfderiv IF IH (fun z : Z => (z,t₀)) z)=_
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  change Form.eval₂ (Form.pullback (E:=F) j σ) z u v=_
  rw [actual_native_form_eval₂_pullback]
  change Form.eval₂ σ (z,t₀) (D u) (D v)=_
  rw [hD]
  rfl

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance actualZeroVectorProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IY) ∞ N := IsManifold.prod (I:=IF) (I':=IY) Z A
  rwa [modelWithCornersSelf_prod]

theorem actual_native_vector_zero_level_form_smooth_closed
    (σ : Form (F×Y) N 2) (hσ : σ.IsSmooth) (hσc : σ.IsClosed) (t₀ : A) :
    (actualNativeVectorZeroLevelForm σ t₀).IsSmooth ∧ (actualNativeVectorZeroLevelForm σ t₀).IsClosed :=
  ⟨native_pullback_smooth _ (actual_native_vector_zero_inclusion_smooth t₀) σ hσ,
    native_pullback_closed _ (actual_native_vector_zero_inclusion_smooth t₀) σ hσ hσc⟩

end ZeroSlice

section Pairing
variable {I F Z : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [IsManifold 𝓘(ℝ,F) ∞ Z] {A : Opens (I→ℝ)}
local notation "Y" => I→ℝ
local notation "N" => Z×A

/-- The actual model has exactly the same true moment-coordinate
contractions on the whole given product. -/
theorem actual_native_vector_coupling_hamiltonian
    (σ : Form (F×Y) N 2) (t₀ : A) (X : I→Z→F)
    (hHam : ∀ (p : N) (v : F×Y) (i : I), Form.eval₂ σ p (X i p.1,0) v=v.2 i)
    (α : I→Form F Z 1) (hα : ∀ i, (α i).IsSmooth)
    (hNorm : ∀ j i z, Form.eval₁ (α j) z (X i z)=(Pi.single j (1:ℝ) : Y) i)
    (hCurv : ∀ j i z (v : F), Form.eval₂ (Form.exteriorDerivative (α j)) z (X i z) v=0)
    (p : N) (v : F×Y) (i : I) :
    Form.eval₂ (actualNativeVectorCouplingForm (A:=A) (actualNativeVectorZeroLevelForm σ t₀) α)
      p (X i p.1,0) v=v.2 i := by
  rw [actual_native_vector_coupling_form_eval _ _ hα,actual_native_vector_zero_level_form_eval]
  have hβ : Form.eval₂ σ (p.1,t₀) (X i p.1,0) (v.1,0) = 0 := hHam (p.1,t₀) (v.1,0) i
  rw [hβ,zero_add]
  simp only [hCurv,hNorm,zero_mul,mul_zero,sub_zero,Pi.zero_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj.symm]
  · simp

/-- Agreement on the full pair whenever its first argument is
level-tangent. No equality of the pure normal block is needed. -/
theorem actual_native_vector_coupling_matches_tangent_zero
    (σ : Form (F×Y) N 2) (t₀ : A) (ht : (t₀:Y)=0)
    (α : I→Form F Z 1) (hα : ∀ i, (α i).IsSmooth)
    (hMix : ∀ j z (u : F), Form.eval₁ (α j) z u=
      Form.eval₂ σ (z,t₀) (u,0) (0,Pi.single j (1:ℝ)))
    (z : Z) (u : F) (v : F×Y) :
    Form.eval₂ (actualNativeVectorCouplingForm (A:=A) (actualNativeVectorZeroLevelForm σ t₀) α)
      (z,t₀) (u,0) v=Form.eval₂ σ (z,t₀) (u,0) v := by
  rw [actual_native_vector_coupling_form_eval _ _ hα,actual_native_vector_zero_level_form_eval]
  have hExp : Form.eval₂ σ (z,t₀) (u,0) v=Form.eval₂ σ (z,t₀) (u,0) (v.1,0)+
      ∑ i, v.2 i*Form.eval₂ σ (z,t₀) (u,0) (0,Pi.single i (1:ℝ)) := by
    cases v with
    | mk v₁ v₂ => exact actual_vector_zero_mixed_pairing_expands (σ (z,t₀)) u v₁ v₂
  change Form.eval₂ σ (z,t₀) (u,0) (v.1,0)+
    (∑ i, (Form.eval₁ (α i) z u*v.2 i-(0:Y) i*Form.eval₁ (α i) z v.1-
      (t₀:Y) i*Form.eval₂ (Form.exteriorDerivative (α i)) z u v.1))=_
  rw [hExp]
  simp only [ht,hMix,zero_mul,sub_zero,Pi.zero_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The TRUE coupling form and the same actual original pullback,
not two supplied algebraic tensors, are nondegenerate for all real
affine parameters on the original zero slice. -/
theorem actual_native_vector_coupling_zero_pencil
    (σ : Form (F×Y) N 2) (hσ : σ.IsNondegenerate) (t₀ : A) (ht : (t₀:Y)=0)
    (X : I→Z→F)
    (hHam : ∀ (p : N) (v : F×Y) (i : I), Form.eval₂ σ p (X i p.1,0) v=v.2 i)
    (α : I→Form F Z 1) (hα : ∀ i, (α i).IsSmooth)
    (hMix : ∀ j z (u : F), Form.eval₁ (α j) z u=
      Form.eval₂ σ (z,t₀) (u,0) (0,Pi.single j (1:ℝ)))
    (z : Z) (s : ℝ) :
    actualNativeLeftNondegenerate
      (show (F×Y) [⋀^Fin 2]→L[ℝ]ℝ from
        actualNativeCouplingAffine σ (actualNativeVectorCouplingForm (A:=A)
          (actualNativeVectorZeroLevelForm σ t₀) α) s (z,t₀)) := by
  let S : (F×Y) [⋀^Fin 2]→L[ℝ]ℝ := σ (z,t₀)
  let Q : (F×Y) [⋀^Fin 2]→L[ℝ]ℝ :=
    actualNativeVectorCouplingForm (A:=A) (actualNativeVectorZeroLevelForm σ t₀) α (z,t₀)
  intro u hu
  exact actual_vector_zero_mixed_pencil_left_nondegenerate S Q (fun i => X i z)
    (fun w => hσ (z,t₀) w) (fun i v => hHam (z,t₀) v i)
    (fun w v => actual_native_vector_coupling_matches_tangent_zero σ t₀ ht α hα hMix z w v)
    s u hu

end Pairing

#print axioms actual_native_vector_zero_inclusion_smooth
#print axioms actual_native_vector_zero_level_form_eval
#print axioms actual_native_vector_zero_level_form_smooth_closed
#print axioms actual_native_vector_coupling_hamiltonian
#print axioms actual_native_vector_coupling_matches_tangent_zero
#print axioms actual_native_vector_coupling_zero_pencil
end CannasHarness.Smooth.Ch30BookCircle
