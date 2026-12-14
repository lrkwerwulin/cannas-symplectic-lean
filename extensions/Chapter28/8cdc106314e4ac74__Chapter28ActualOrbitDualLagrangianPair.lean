import CannasHarness.Chapter28ActualOrbitIsotropicDualSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualOrbitDualLagrangianPair
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualOrbitIsotropicDualSection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inside the actual orthogonal carrier Z, an isotropic section of
the true dual readout gives two complementary Lagrangians. Both are
proved equal to their own actual restricted symplectic orthogonals,
not just to have half dimension. The readout order is B(z,u). -/
theorem actualOrbitDualSection_lagrangian_pair
    (B : BilinForm ℝ E) (hRef : B.IsRefl)
    (U Z : Submodule ℝ E) (hIso : U ≤ Submodule.orthogonalBilin B U) (hUZ : U ≤ Z)
    (hKer : ∀ z : Z, actualOrbitDualRead B U Z z = 0 ↔ z.val ∈ U)
    (C : (U →L[ℝ] ℝ) →ₗ[ℝ] Z)
    (hC : ∀ f, actualOrbitDualRead B U Z (C f) = f)
    (hCY : ∀ f g, B (C f).val (C g).val = 0) :
    let U₀ := U.comap Z.subtype
    let Y₀ := C.range
    IsCompl U₀ Y₀ ∧ Submodule.orthogonalBilin (B.restrict Z) U₀ = U₀ ∧
      Submodule.orthogonalBilin (B.restrict Z) Y₀ = Y₀ := by
  let U₀ := U.comap Z.subtype
  let Y₀ := C.range
  let A := actualOrbitDualRead B U Z
  have hDiff (z : Z) : z-C (A z) ∈ U₀ := by
    change (z-C (A z)).val ∈ U
    apply (hKer (z-C (A z))).mp
    change A (z-C (A z)) = 0
    rw [map_sub,show A (C (A z)) = A z from hC (A z),sub_self]
  have hPair (f : U →L[ℝ] ℝ) (u : U) : B (C f).val u.val = f u :=
    congrArg (fun L : U →L[ℝ] ℝ ↦ L u) (hC f)
  change IsCompl U₀ Y₀ ∧ Submodule.orthogonalBilin (B.restrict Z) U₀ = U₀ ∧
    Submodule.orthogonalBilin (B.restrict Z) Y₀ = Y₀
  refine ⟨?_,?_,?_⟩
  · apply IsCompl.of_eq
    · apply Disjoint.eq_bot
      apply Submodule.disjoint_def.mpr
      intro z hz hY
      obtain ⟨f,rfl⟩ := hY
      have hf : f = 0 := (hC f).symm.trans ((hKer (C f)).mpr hz)
      rw [hf,map_zero]
    · apply eq_top_iff.mpr
      intro z _
      exact Submodule.mem_sup.mpr ⟨z-C (A z),hDiff z,C (A z),⟨A z,rfl⟩,sub_add_cancel _ _⟩
  · apply le_antisymm
    · intro z hz
      apply (hKer z).mp
      apply ContinuousLinearMap.ext
      intro u
      let v : Z := ⟨u.val,hUZ u.property⟩
      have hv : v ∈ U₀ := u.property
      have hb : B u.val z.val = 0 := hz v hv
      exact hRef u.val z.val hb
    · intro z hz v hv
      exact hIso (show z.val ∈ U from hz) v.val (show v.val ∈ U from hv)
  · apply le_antisymm
    · intro z hz
      let r := z-C (A z)
      let u : U := ⟨r.val,hDiff z⟩
      have hu (f : U →L[ℝ] ℝ) : f u = 0 := by
        rw [← hPair]
        change B (C f).val (z.val-(C (A z)).val) = 0
        have h0 : B (C f).val z.val = 0 := hz (C f) ⟨f,rfl⟩
        rw [map_sub,h0,hCY,sub_self]
      have hu0 : u = 0 := by
        apply (actualOrbitContinuousDualEvaluation U).injective
        apply LinearMap.ext
        intro f
        simp only [actualOrbitContinuousDualEvaluation_eval,hu,map_zero,LinearMap.zero_apply]
      have hVal : r.val = (0:Z).val := congrArg (fun q : U ↦ q.val) hu0
      have hr : r = 0 := Subtype.ext hVal
      exact ⟨A z,(sub_eq_zero.mp hr).symm⟩
    · intro z hz v hv
      obtain ⟨g,rfl⟩ := hz
      obtain ⟨f,rfl⟩ := hv
      exact hCY f g

#print axioms actualOrbitDualSection_lagrangian_pair
end CannasHarness.Chapter28ActualOrbitDualLagrangianPair
