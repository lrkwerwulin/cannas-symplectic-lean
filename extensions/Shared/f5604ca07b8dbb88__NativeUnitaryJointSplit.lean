import CannasHarness.NativeJointSymmetricSplit
import Mathlib.Tactic.Module

noncomputable section
open scoped InnerProductSpace
open Module.End Submodule

namespace CannasHarness.NativeDelzant

variable {G V : Type*} [CommGroup G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def unitarySymmetricParts (ρ : G →* (V →ₗ[ℂ] V)) : G × Bool → V →ₗ[ℂ] V
  | (t, false) => ρ t + ρ t⁻¹
  | (t, true) => Complex.I • (ρ t - ρ t⁻¹)

theorem unitary_inverse_inner (ρ : G →* (V →ₗ[ℂ] V))
    (u : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y)
    (t : G) (x y : V) :
    inner ℂ (ρ t x) y = inner ℂ x (ρ t⁻¹ y) := by
  have h : ρ t (ρ t⁻¹ y) = y := by
    change ((ρ t * ρ t⁻¹) y) = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  simpa only [h] using u t x (ρ t⁻¹ y)

theorem unitarySymmetricParts_symmetric (ρ : G →* (V →ₗ[ℂ] V))
    (u : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y) :
    ∀ j, (unitarySymmetricParts ρ j).IsSymmetric := by
  rintro ⟨t, b⟩ x y
  cases b
  · simp only [unitarySymmetricParts, LinearMap.add_apply, inner_add_left, inner_add_right,
      unitary_inverse_inner ρ u, inv_inv]
    ac_rfl
  · simp only [unitarySymmetricParts, LinearMap.smul_apply, LinearMap.sub_apply,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      unitary_inverse_inner ρ u, inv_inv, Complex.conj_I]
    ring

theorem unitarySymmetricParts_commute (ρ : G →* (V →ₗ[ℂ] V)) :
    ∀ i j, Commute (unitarySymmetricParts ρ i) (unitarySymmetricParts ρ j) := by
  have h (s t : G) : Commute (ρ s) (ρ t) := by
    show ρ s * ρ t = ρ t * ρ s
    rw [← map_mul, ← map_mul, mul_comm s t]
  have h' (s : G) (j : G × Bool) : Commute (ρ s) (unitarySymmetricParts ρ j) := by
    obtain ⟨t, b⟩ := j
    cases b
    · exact (h s t).add_right (h s t⁻¹)
    · exact ((h s t).sub_right (h s t⁻¹)).smul_right Complex.I
  rintro ⟨s,b⟩ j
  cases b
  · exact (h' s j).add_left (h' s⁻¹ j)
  · exact ((h' s j).sub_left (h' s⁻¹ j)).smul_left Complex.I

variable [FiniteDimensional ℂ V]

theorem unitary_jointSpan (ρ : G →* (V →ₗ[ℂ] V))
    (u : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y) :
    (⨆ χ : G → ℂ, ⨅ t, Module.End.eigenspace (ρ t) (χ t)) = ⊤ := by
  refine top_unique ?_
  rw [← commutingSymmetric_jointSpan (unitarySymmetricParts ρ)
    (unitarySymmetricParts_symmetric ρ u) (unitarySymmetricParts_commute ρ)]
  apply iSup_le
  intro ψ
  let χ : G → ℂ := fun t => (2 : ℂ)⁻¹ * ψ (t,false) - ((2 : ℂ)⁻¹ * Complex.I) * ψ (t,true)
  refine le_trans ?_ (le_iSup (fun a : G → ℂ => ⨅ t, Module.End.eigenspace (ρ t) (a t)) χ)
  intro x hx
  rw [Submodule.mem_iInf]
  intro t
  have ha := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx (t,false))
  have hb := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx (t,true))
  change ρ t x + ρ t⁻¹ x = ψ (t,false) • x at ha
  change Complex.I • (ρ t x - ρ t⁻¹ x) = ψ (t,true) • x at hb
  apply Module.End.mem_eigenspace_iff.mpr
  calc
    ρ t x = (2 : ℂ)⁻¹ • (ρ t x + ρ t⁻¹ x)
        - ((2 : ℂ)⁻¹ * Complex.I) • (Complex.I • (ρ t x - ρ t⁻¹ x)) := by
      match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
    _ = χ t • x := by rw [ha, hb]; simp only [χ, sub_smul, mul_smul]

end CannasHarness.NativeDelzant
