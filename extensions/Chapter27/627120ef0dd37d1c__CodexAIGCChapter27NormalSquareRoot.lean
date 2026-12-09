import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

namespace CannasHarness.Chapter27NormalSquareRoot

open Filter Set
open scoped Topology ContDiff ENat RightActions

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Squaring on the full real normed algebra, not just the self-adjoint subspace. -/
def square (x : A) : A := x * x

private def twoEquiv : A ≃L[ℝ] A :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := A) (Units.mk0 (2 : ℝ) (by norm_num))

theorem square_smooth : ContDiff ℝ ∞ (square : A → A) :=
  contDiff_id.mul contDiff_id

theorem square_deriv_one :
    HasFDerivAt (square : A → A) ((twoEquiv (A := A)) : A →L[ℝ] A) 1 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (1 : A)).mul' (hasFDerivAt_id (𝕜 := ℝ) (1 : A))
  change HasFDerivAt square
    ((1 : A) • ContinuousLinearMap.id ℝ A + ContinuousLinearMap.id ℝ A <• (1 : A)) 1 at h
  have htwo : (twoEquiv (A := A) : A →L[ℝ] A) =
      (1 : A) • ContinuousLinearMap.id ℝ A + ContinuousLinearMap.id ℝ A <• (1 : A) := by
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearEquiv.coe_coe, twoEquiv, ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_def, Units.val_mk0, add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    simp [two_smul, MulOpposite.op_one]
  rw [htwo]
  exact h

variable [CompleteSpace A]

/-- A smooth local right inverse of squaring with the self-adjointness condition
imposed by local uniqueness. The order-reversing operation need only be continuous
at the identity and preserve squares. -/
theorem local_square_root (adj : A → A) (hcont : ContinuousAt adj 1)
    (hadjOne : adj 1 = 1) (hadjSq : ∀ a, adj (square a) = square (adj a)) :
    ∃ root : A → A, root 1 = 1 ∧ ContDiffAt ℝ ∞ root 1 ∧
      ∀ᶠ a in 𝓝 (1 : A), square (root a) = a ∧
        (adj a = a → adj (root a) = root a) := by
  let h : ContDiffAt ℝ ∞ (square : A → A) (1 : A) := square_smooth.contDiffAt
  let hp : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph square square_deriv_one hp
  have hsource : (1 : A) ∈ e.source := h.mem_toOpenPartialHomeomorph_source square_deriv_one hp
  have hsquare : square (1 : A) = 1 := one_mul _
  have htarget : (1 : A) ∈ e.target := by
    simpa only [hsquare] using h.image_mem_toOpenPartialHomeomorph_target square_deriv_one hp
  have hroot : e.symm 1 = 1 := by
    change h.localInverse square_deriv_one hp 1 = 1
    simpa only [hsquare] using h.localInverse_apply_image square_deriv_one hp
  have hsm : ContDiffAt ℝ ∞ e.symm (1 : A) := by
    change ContDiffAt ℝ ∞ (h.localInverse square_deriv_one hp) 1
    simpa only [hsquare] using h.to_localInverse square_deriv_one hp
  refine ⟨e.symm, hroot, hsm, ?_⟩
  have hnear : ∀ᶠ a in 𝓝 (1 : A), a ∈ e.target :=
    e.open_target.mem_nhds htarget
  have hnearAdj : ∀ᶠ a in 𝓝 (1 : A), adj (e.symm a) ∈ e.source := by
    have hc : ContinuousAt (adj ∘ e.symm) (1 : A) :=
      ContinuousAt.comp (by simpa only [hroot] using hcont) (hsm.continuousAt)
    apply hc.tendsto.eventually
    change e.source ∈ 𝓝 ((adj ∘ e.symm) 1)
    simpa only [Function.comp_apply, hroot, hadjOne] using
      (e.open_source.mem_nhds hsource)
  filter_upwards [hnear, hnearAdj] with a ha hAdj
  have hRight : square (e.symm a) = a := e.right_inv ha
  refine ⟨hRight, fun hfix => e.injOn hAdj (e.map_target ha) ?_⟩
  change square (adj (e.symm a)) = square (e.symm a)
  rw [← hadjSq, hRight, hfix]

end CannasHarness.Chapter27NormalSquareRoot
