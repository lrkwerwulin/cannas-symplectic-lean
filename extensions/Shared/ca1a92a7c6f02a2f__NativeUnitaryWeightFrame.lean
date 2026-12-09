import CannasHarness.NativeActualLatticeEquivalence
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped InnerProductSpace BigOperators
open Submodule

namespace CannasHarness.NativeDelzant

variable {G V : Type*} [Monoid G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- In full weight count, the actual nonzero joint scalar labels index an orthonormal
eigenframe, and every common weight space is exactly the line of its frame vector. -/
theorem unitary_joint_weights_frame
    (ρ : G →* (V →ₗ[ℂ] V)) [Fintype (nonzeroJointScalarLabels ρ)]
    (h : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y)
    (hcard : Fintype.card (nonzeroJointScalarLabels ρ) = Module.finrank ℂ V) :
    ∃ b : OrthonormalBasis (nonzeroJointScalarLabels ρ) ℂ V,
      (∀ χ t, ρ t (b χ) = χ.val t • b χ) ∧
      ∀ χ (v : V), (∀ t, ρ t v = χ.val t • v) ↔ ∃ c : ℂ, c • b χ = v := by
  classical
  let I := nonzeroJointScalarLabels ρ
  have H (χ : I) : ∃ x : V, x ≠ 0 ∧ ∀ t, ρ t x = χ.val t • x := χ.property
  choose x hx hxχ using H
  let u (χ : I) : V := ((‖x χ‖⁻¹ : ℝ) : ℂ) • x χ
  have hu (χ : I) (t : G) : ρ t (u χ) = χ.val t • u χ := by
    simp only [u, map_smul, hxχ, smul_comm (χ.val t)]
  have hnorm (χ : I) : ‖u χ‖ = 1 := by
    rw [show u χ = ((‖x χ‖⁻¹ : ℝ) : ℂ) • x χ from rfl, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx χ))
  have ho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro χ ψ
    by_cases he : χ = ψ
    · subst ψ
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    · rw [if_neg he]
      exact unitary_distinct_jointLabels_inner_zero ρ h _ _
        (fun hv => he (Subtype.ext hv)) _ _ (hu χ) (hu ψ)
  have hs : ⊤ ≤ span ℂ (Set.range u) :=
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let b := OrthonormalBasis.mk ho hs
  have hb (χ : I) : b χ = u χ := congrFun (OrthonormalBasis.coe_mk ho hs) χ
  have hbe (χ : I) (t : G) : ρ t (b χ) = χ.val t • b χ := by
    rw [hb]
    exact hu χ t
  refine ⟨b, hbe, ?_⟩
  intro χ v
  constructor
  · intro hv
    have hzero (ψ : I) (hne : ψ ≠ χ) : inner ℂ (b ψ) v = 0 :=
      unitary_distinct_jointLabels_inner_zero ρ h _ _
        (fun he => hne (Subtype.ext he)) _ _ (hbe ψ) hv
    refine ⟨inner ℂ (b χ) v, ?_⟩
    have hsum := b.sum_repr' v
    rw [Finset.sum_eq_single χ (fun ψ _ hne => by rw [hzero ψ hne, zero_smul])
      (fun ht => (ht (Finset.mem_univ χ)).elim)] at hsum
    exact hsum
  · rintro ⟨c, rfl⟩ t
    rw [map_smul, hbe, smul_comm c (χ.val t)]

end CannasHarness.NativeDelzant
