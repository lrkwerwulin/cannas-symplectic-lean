import CannasHarness.NativeUnitaryEigencharacter

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module.End Submodule

namespace CannasHarness.NativeDelzant

variable {G V : Type*} [Monoid G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem unitary_distinct_jointLabels_inner_zero
    (ρ : G →* (V →ₗ[ℂ] V))
    (h : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y)
    (χ ψ : G → ℂ) (hne : χ ≠ ψ) (x y : V)
    (hx : ∀ t, ρ t x = χ t • x) (hy : ∀ t, ρ t y = ψ t • y) :
    inner ℂ x y = 0 := by
  by_contra hn
  have hx0 : x ≠ 0 := by
    intro hh
    apply hn
    simp [hh]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
  have hxnorm := unitary_norm_apply ρ h t x
  rw [hx, norm_smul] at hxnorm
  have hχ : ‖χ t‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hx0) (hxnorm.trans (one_mul _).symm)
  have hcχ : conj (χ t) * χ t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ]
    norm_num
  have hnχ : conj (χ t) ≠ 0 := by
    intro hzero
    simp [hzero] at hcχ
  have he := h t x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at he
  have hh : conj (χ t) * ψ t = 1 := mul_right_cancel₀ hn (he.trans (one_mul _).symm)
  exact ht (mul_left_cancel₀ hnχ (hcχ.trans hh.symm))

def nonzeroJointScalarLabels {H W : Type*} [Monoid H] [AddCommGroup W] [Module ℂ W]
    (ρ : H →* (W →ₗ[ℂ] W)) : Type _ :=
  {χ : H → ℂ // ∃ x : W, x ≠ 0 ∧ ∀ t, ρ t x = χ t • x}

theorem finite_nonzeroJointScalarLabels [FiniteDimensional ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V))
    (h : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y) :
    Finite (nonzeroJointScalarLabels ρ) ∧
      Nat.card (nonzeroJointScalarLabels ρ) ≤ Module.finrank ℂ V := by
  classical
  have H (χ : nonzeroJointScalarLabels ρ) : ∃ x : V, x ≠ 0 ∧ ∀ t, ρ t x = χ.val t • x :=
    χ.property
  choose x hx hxχ using H
  have horth : Pairwise (fun χ ψ => inner ℂ (x χ) (x ψ) = 0) := by
    intro χ ψ hne
    exact unitary_distinct_jointLabels_inner_zero ρ h χ.val ψ.val
      (fun he => hne (Subtype.ext he)) (x χ) (x ψ) (hxχ χ) (hxχ ψ)
  have hlin : LinearIndependent ℂ x :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hx horth
  letI : Finite (nonzeroJointScalarLabels ρ) := hlin.finite
  letI : Fintype (nonzeroJointScalarLabels ρ) := Fintype.ofFinite _
  exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card]; exact hlin.fintype_card_le_finrank⟩

end CannasHarness.NativeDelzant
