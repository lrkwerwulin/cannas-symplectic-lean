import CannasHarness.CodexAIGCChapter24NativeRegularSliceChart

/-! In contrast to the previous average onto the pointwise fixed orbit
subspace, this genuine Reynolds retraction commutes with the nontrivial
derivative action on the actual transverse kernel. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff BigOperators
open Set
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

section Average

variable {H V W : Type*} [Group H] [Fintype H]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The conjugation average of a true linear retraction on an invariant
subspace. Here the target action can be nontrivial. -/
def reynoldsEquivariantRetraction (A : H → V →ₗ[ℝ] V) (B : H → W →ₗ[ℝ] W)
    (P : V →ₗ[ℝ] W) : V →ₗ[ℝ] W :=
  (Fintype.card H : ℝ)⁻¹ • ∑ g : H, (B g⁻¹).comp (P.comp (A g))

theorem reynoldsEquivariantRetraction_apply
    (A : H → V →ₗ[ℝ] V) (B : H → W →ₗ[ℝ] W) (P : V →ₗ[ℝ] W) (x : V) :
    reynoldsEquivariantRetraction A B P x =
      (Fintype.card H : ℝ)⁻¹ • ∑ g : H, B g⁻¹ (P (A g x)) := by
  simp [reynoldsEquivariantRetraction,LinearMap.sum_apply]

theorem reynoldsEquivariantRetraction_equivariant
    (A : H → V →ₗ[ℝ] V) (B : H → W →ₗ[ℝ] W) (P : V →ₗ[ℝ] W)
    (hA : ∀ g h x, A (g*h) x = A g (A h x))
    (hB : ∀ g h x, B (g*h) x = B g (B h x))
    (h : H) (x : V) :
    reynoldsEquivariantRetraction A B P (A h x) =
      B h (reynoldsEquivariantRetraction A B P x) := by
  rw [reynoldsEquivariantRetraction_apply,reynoldsEquivariantRetraction_apply,map_smul,map_sum]
  simp only [← hA,← hB]
  have hs := Equiv.sum_comp (Equiv.mulRight h) (fun g ↦ B (h*g⁻¹) (P (A g x)))
  apply congrArg ((Fintype.card H : ℝ)⁻¹ • ·)
  convert hs using 1
  apply Finset.sum_congr rfl
  intro g _
  change B g⁻¹ (P (A (g*h) x)) = B (h * (g*h)⁻¹) (P (A (g*h) x))
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

theorem reynoldsEquivariantRetraction_is_retraction
    (A : H → V →ₗ[ℝ] V) (B : H → W →ₗ[ℝ] W) (P : V →ₗ[ℝ] W)
    (j : W →ₗ[ℝ] V)
    (hP : ∀ w, P (j w) = w)
    (hJ : ∀ g w, A g (j w) = j (B g w))
    (hB1 : ∀ w, B 1 w = w) (hB : ∀ g h w, B (g*h) w = B g (B h w)) (w : W) :
    reynoldsEquivariantRetraction A B P (j w) = w := by
  rw [reynoldsEquivariantRetraction_apply]
  simp only [hJ,hP,← hB,inv_mul_cancel,hB1,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

end Average

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "F" => (D →L[ℝ] ℝ)

/-- The actual derivative of the group action restricted to the exact
normal kernel, rather than any abstractly isomorphic representation. -/
def momentCutTangent (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (hPA : ∀ (g : ψ.stabilizer p) (v : E), P (stabilizerTangent ψ p g v) = P v)
    (g : ψ.stabilizer p) : momentCutKernel μ p P →L[ℝ] momentCutKernel μ p P :=
  (LinearMap.codRestrict (momentCutKernel μ p P)
    ((stabilizerTangent ψ p g).toLinearMap.comp (momentCutKernel μ p P).subtype) (fun v ↦ by
      have hv : (momentLinear (E := E) μ p v.val,P v.val) = (0,0) := v.property
      change (momentLinear (E := E) μ p (stabilizerTangent ψ p g v.val),
        P (stabilizerTangent ψ p g v.val)) = (0,0)
      rw [stabilizerTangent_preserves_momentDifferential ψ η μ hμ, hPA]
      exact hv)).toContinuousLinearMap

theorem momentCutTangent_coe (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (hPA : ∀ (g : ψ.stabilizer p) (v : E), P (stabilizerTangent ψ p g v) = P v)
    (g : ψ.stabilizer p) (v : momentCutKernel μ p P) :
    (momentCutTangent ψ η μ hμ p P hPA g v).val = stabilizerTangent ψ p g v.val := rfl

theorem momentCutTangent_one (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (hPA : ∀ (g : ψ.stabilizer p) (v : E), P (stabilizerTangent ψ p g v) = P v)
    (v : momentCutKernel μ p P) :
    momentCutTangent ψ η μ hμ p P hPA 1 v = v :=
  Subtype.ext (stabilizerTangent_one ψ p v.val)

theorem momentCutTangent_mul (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (hPA : ∀ (g : ψ.stabilizer p) (v : E), P (stabilizerTangent ψ p g v) = P v)
    (g h : ψ.stabilizer p) (v : momentCutKernel μ p P) :
    momentCutTangent ψ η μ hμ p P hPA (g*h) v =
      momentCutTangent ψ η μ hμ p P hPA g (momentCutTangent ψ η μ hμ p P hPA h v) :=
  Subtype.ext (stabilizerTangent_mul ψ p g h v.val)

/-- A norm-continuous retraction onto the actual transverse submodule
which commutes with the actual stabilizer actions on both sides. -/
theorem exists_nativeEquivariantCutRetraction
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → F)
    (hμ : IsMomentMap ψ η μ) (p : M) {O : Submodule ℝ E} (P : E →L[ℝ] O)
    (hPA : ∀ (g : ψ.stabilizer p) (v : E), P (stabilizerTangent ψ p g v) = P v)
    [Fintype ↥(ψ.stabilizer p)] :
    let K := momentCutKernel μ p P
    ∃ R : E →L[ℝ] K, (∀ v : K, R v.val = v) ∧
      ∀ g : ψ.stabilizer p, ∀ v : E,
        R (stabilizerTangent ψ p g v) = momentCutTangent ψ η μ hμ p P hPA g (R v) := by
  let K := momentCutKernel μ p P
  obtain ⟨Q,hQ⟩ := K.exists_isCompl
  let A := fun g : ψ.stabilizer p ↦ (stabilizerTangent ψ p g).toLinearMap
  let B := fun g : ψ.stabilizer p ↦ (momentCutTangent ψ η μ hμ p P hPA g).toLinearMap
  let R₀ := K.projectionOnto Q hQ
  let R := reynoldsEquivariantRetraction A B R₀
  refine ⟨R.toContinuousLinearMap,?_,?_⟩
  · exact reynoldsEquivariantRetraction_is_retraction A B R₀ K.subtype
      (Submodule.projectionOnto_apply_left hQ)
      (fun _ _ ↦ rfl) (momentCutTangent_one ψ η μ hμ p P hPA)
      (momentCutTangent_mul ψ η μ hμ p P hPA)
  · exact reynoldsEquivariantRetraction_equivariant A B R₀
      (stabilizerTangent_mul ψ p) (momentCutTangent_mul ψ η μ hμ p P hPA)

end CannasHarness.Smooth.Ch24FiniteSlice
