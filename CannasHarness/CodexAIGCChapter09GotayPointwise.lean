import CannasHarness.CodexAIGCChapter09EmbeddingTypes

/-!
# The linear form at the zero section of the characteristic-dual model
Cannas da Silva §9.2, PDF61:b002. This is a fiberwise model only:
no smooth vector bundle or neighborhood existence theorem is asserted.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch09EmbeddingTypes

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

variable (α : Form F N 2) (p : N)

abbrev CharacteristicDualFiber := Module.Dual ℝ (characteristicFiber α p)

abbrev CharacteristicDualModel := TangentSpace 𝓘(ℝ,F) p × CharacteristicDualFiber α p

variable (P : TangentSpace 𝓘(ℝ,F) p →ₗ[ℝ] characteristicFiber α p)

private def crossPairing : LinearMap.BilinForm ℝ (CharacteristicDualModel α p) where
  toFun x := (x.2.comp P).comp (LinearMap.fst ℝ _ _)
  map_add' u v := by apply LinearMap.ext; intro z; rfl
  map_smul' c u := by apply LinearMap.ext; intro z; rfl

private def basePairing : LinearMap.BilinForm ℝ (CharacteristicDualModel α p) where
  toFun x := (fiberPairing α p x.1).comp (LinearMap.fst ℝ _ _)
  map_add' u v := by apply LinearMap.ext; intro z; simp
  map_smul' c u := by apply LinearMap.ext; intro z; simp

/-- The source's characteristic dual is used literally. This zero-section
pairing adds the two mixed evaluation terms to the presymplectic value. -/
def gotayPointwiseForm : LinearMap.BilinForm ℝ (CharacteristicDualModel α p) :=
  basePairing α p + crossPairing α p P - (crossPairing α p P).flip

theorem gotayPointwiseForm_eval (x y : CharacteristicDualModel α p) :
    gotayPointwiseForm α p P x y = fiberPairing α p x.1 y.1 + x.2 (P y.1) - y.2 (P x.1) := rfl

theorem gotayPointwiseForm_skew (x y : CharacteristicDualModel α p) :
    gotayPointwiseForm α p P x y = -gotayPointwiseForm α p P y x := by
  rw [gotayPointwiseForm_eval, gotayPointwiseForm_eval, fiberPairing_skew α p x.1 y.1]
  ring

variable (hP : ∀ v : characteristicFiber α p, P v.val = v)

include hP in
/-- The zero-section model is nondegenerate; the proof detects its vertical
part by pairing against characteristic vectors, and its horizontal part
first by the original form and then by the actual characteristic dual. -/
theorem gotayPointwiseForm_nondegenerate :
    (gotayPointwiseForm α p P).Nondegenerate := by
  have hleft : ∀ x : CharacteristicDualModel α p,
      (∀ y, gotayPointwiseForm α p P x y = 0) → x = 0 := by
    rintro ⟨u, ξ⟩ h
    have hξ : ξ = 0 := by
      ext z
      have he := h (z.val, 0)
      rw [gotayPointwiseForm_eval] at he
      have hz := (mem_characteristicFiber α p z.val).mp z.property u
      have hh : fiberPairing α p u z.val = 0 := by
        rw [fiberPairing_skew α p u z.val, fiberPairing_eval, hz, neg_zero]
      change fiberPairing α p u z.val + ξ (P z.val) -
        (0 : CharacteristicDualFiber α p) (P u) = 0 at he
      rw [hh, hP z] at he
      simpa using he
    have hu : u ∈ characteristicFiber α p := by
      apply (mem_characteristicFiber α p u).mpr
      intro v
      have he := h (v, 0)
      rw [gotayPointwiseForm_eval] at he
      simpa [hξ, fiberPairing_eval] using he
    have hPu : P u = 0 := by
      apply Module.eval_apply_injective ℝ
      ext η
      have he := h (0, η)
      rw [gotayPointwiseForm_eval] at he
      simpa using he
    have h0 : u = 0 := by
      have hh : (⟨u, hu⟩ : characteristicFiber α p) = 0 :=
        (hP ⟨u, hu⟩).symm.trans hPu
      exact congrArg Subtype.val hh
    exact Prod.ext h0 hξ
  refine ⟨hleft, ?_⟩
  intro x h
  apply hleft x
  intro y
  rw [gotayPointwiseForm_skew, h y, neg_zero]

/-- The zero-section pointwise pullback agrees exactly with the given form. -/
theorem gotayPointwiseForm_zeroSection (u v : TangentSpace 𝓘(ℝ,F) p) :
    gotayPointwiseForm α p P (u, 0) (v, 0) = Form.eval₂ α p u v := by
  rw [gotayPointwiseForm_eval]
  simp [fiberPairing_eval]

include hP in
/-- The zero-section annihilator is precisely the original characteristic
kernel inside the horizontal tangent space. -/
theorem gotayPointwiseForm_orthogonal_zeroSection_iff (x : CharacteristicDualModel α p) :
    (∀ v : TangentSpace 𝓘(ℝ,F) p, gotayPointwiseForm α p P x (v, 0) = 0) ↔
      x.1 ∈ characteristicFiber α p ∧ x.2 = 0 := by
  constructor
  · intro h
    have hξ : x.2 = 0 := by
      ext z
      have he := h z.val
      rw [gotayPointwiseForm_eval] at he
      have hz := (mem_characteristicFiber α p z.val).mp z.property x.1
      have hh : fiberPairing α p x.1 z.val = 0 := by
        rw [fiberPairing_skew α p x.1 z.val, fiberPairing_eval, hz, neg_zero]
      change fiberPairing α p x.1 z.val + x.2 (P z.val) -
        (0 : CharacteristicDualFiber α p) (P x.1) = 0 at he
      rw [hh, hP z] at he
      simpa using he
    refine ⟨(mem_characteristicFiber α p x.1).mpr (fun v ↦ ?_), hξ⟩
    have he := h v
    rw [gotayPointwiseForm_eval] at he
    simpa [hξ, fiberPairing_eval] using he
  · rintro ⟨h, hξ⟩ v
    rw [gotayPointwiseForm_eval]
    simp [hξ, fiberPairing_eval, (mem_characteristicFiber α p x.1).mp h v]

/-- The pointwise model has an actual projection, obtained from a
complement to the characteristic subspace. No smooth global projection
is claimed at this step. -/
theorem exists_characteristicProjection :
    ∃ P : TangentSpace 𝓘(ℝ,F) p →ₗ[ℝ] characteristicFiber α p,
      ∀ v : characteristicFiber α p, P v.val = v := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (characteristicFiber α p)
  exact ⟨(characteristicFiber α p).projectionOnto Q hQ,
    (characteristicFiber α p).projectionOnto_apply_left hQ⟩

end CannasHarness.Smooth.Ch09EmbeddingTypes
