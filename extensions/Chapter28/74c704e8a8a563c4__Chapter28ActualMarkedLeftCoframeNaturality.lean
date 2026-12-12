import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.Basic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMarkedLeftCoframeNaturality

variable {E D L G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group L] [Group G] [TopologicalSpace L] [TopologicalSpace G]
  [ChartedSpace E L] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,E) ∞ L] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "Iᴸ" => 𝓘(ℝ,E)
local notation "Iᴳ" => 𝓘(ℝ,D)

/-- Native original left-translation derivative pulls back through the
literal smooth marking homomorphism. In particular the normalized
minimal-coupling coefficient can be evaluated on the derivative of
the true complementary circle period map, not on a guessed coframe. -/
theorem actualMarkedLeftCoframe_natural (f : L→*G) (hf : ContMDiff Iᴸ Iᴳ ∞ f) (g : L) :
    (mfderiv Iᴳ Iᴳ (fun y : G↦(f g)⁻¹*y) (f g) : D→L[ℝ]D).comp
      (mfderiv Iᴸ Iᴳ f g : E→L[ℝ]D) =
    (mfderiv Iᴸ Iᴳ f 1 : E→L[ℝ]D).comp
      (mfderiv Iᴸ Iᴸ (fun y : L↦g⁻¹*y) g : E→L[ℝ]E) := by
  let a : G→G := fun y↦(f g)⁻¹*y
  let b : L→L := fun y↦g⁻¹*y
  have ha : ContMDiff Iᴳ Iᴳ ∞ a := contMDiff_const.mul contMDiff_id
  have hb : ContMDiff Iᴸ Iᴸ ∞ b := contMDiff_const.mul contMDiff_id
  have he : a ∘ f=f ∘ b := by
    funext y
    change (f g)⁻¹*f y=f (g⁻¹*y)
    rw [map_mul,map_inv]
  have h₁ := mfderiv_comp g (ha.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp g (hf.mdifferentiableAt (x:=b g) (by simp)) (hb.mdifferentiableAt (by simp))
  change (mfderiv Iᴸ Iᴳ (a∘f) g : E→L[ℝ]D)=
    (mfderiv Iᴳ Iᴳ a (f g) : D→L[ℝ]D).comp (mfderiv Iᴸ Iᴳ f g : E→L[ℝ]D) at h₁
  change (mfderiv Iᴸ Iᴳ (f∘b) g : E→L[ℝ]D)=
    (mfderiv Iᴸ Iᴳ f (b g) : E→L[ℝ]D).comp (mfderiv Iᴸ Iᴸ b g : E→L[ℝ]E) at h₂
  have h : b g=1 := inv_mul_cancel g
  rw [he] at h₁
  rw [h] at h₂
  exact h₁.symm.trans h₂

end CannasHarness.Chapter28ActualMarkedLeftCoframeNaturality
