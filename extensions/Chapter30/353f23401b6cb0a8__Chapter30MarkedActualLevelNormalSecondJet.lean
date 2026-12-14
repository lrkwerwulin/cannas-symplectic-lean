import CannasHarness.Chapter30MarkedActualNormalizedLevelGerm
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! The actual second derivative of a regular level decoder has a
canonical normal class in the literal tangent-space quotient. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

section Normal
variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The actual derivative descends continuously through its literal
linear kernel. This is a pointwise tangent quotient, not an orbit quotient. -/
def markedMomentNormalMap (D : V →L[ℝ] F) : (V ⧸ D.toLinearMap.ker) →L[ℝ] F :=
  D.toLinearMap.ker.liftQL D le_rfl

theorem marked_moment_normal_map_value (D : V →L[ℝ] F) (x : V) :
    markedMomentNormalMap D (D.toLinearMap.ker.mkQ x) = D x := rfl

theorem marked_moment_normal_map_injective (D : V →L[ℝ] F) :
    Function.Injective (markedMomentNormalMap D) := by
  intro x y
  refine Submodule.Quotient.induction_on _ x (fun a => ?_)
  refine Submodule.Quotient.induction_on _ y (fun b => ?_)
  intro h
  change D a = D b at h
  exact (Submodule.Quotient.eq D.toLinearMap.ker).mpr
    (show D (a-b) = 0 by rw [map_sub,h,sub_self])

/-- The literal normal quotient has the induced forward derivative
with continuous inverse once the actual regular right lift is supplied. -/
def markedMomentNormalEquiv (D : V →L[ℝ] F) (R : F →L[ℝ] V)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) : (V ⧸ D.toLinearMap.ker) ≃L[ℝ] F :=
  let L := markedMomentNormalMap D
  let T := D.toLinearMap.ker.mkQL.comp R
  let hT : RightInverse T L := fun w =>
    congrArg (fun J : F →L[ℝ] F => J w) hR
  let hL : LeftInverse T L := fun k => marked_moment_normal_map_injective D (hT (L k))
  ContinuousLinearEquiv.equivOfInverse L T hL hT

/-- The actual acceleration of a true centered level parametrization,
taken modulo the tangent kernel, is detected by the negative Hessian
of the original moment map restricted to literal tangent vectors. -/
theorem marked_actual_level_germ_normal_acceleration
    {μ : V → F} {q : V} {γ : K → V} {j : K →L[ℝ] V}
    (G : MarkedActualLevelParametrizationGerm μ q γ j) (k l : K) :
    fderiv ℝ μ q (markedAffineSecondJet γ 0 k l) =
      -markedAffineSecondJet μ q (j k) (j l) := by
  have hm := G.momentSmoothAt
  rw [← G.center] at hm
  have h := marked_affine_second_chain G.smoothAt hm k l
  rw [marked_affine_second_of_constant_germ G.actualLevel,G.center,G.jet.fderiv] at h
  change 0 = _ at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm

end Normal

section Actual
variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c₀ c₁ : F} {q : X}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}
local notation "Kq" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (fderiv ℝ μ₀ q)))

/-- The physical second derivatives of two actual original, centered
regular-level maps can differ, but their difference lies in the
literal original tangent kernel. Their true quotient class agrees
and is calibrated by the same original moment-map second derivative. -/
theorem marked_actual_native_chart_choice_normal_acceleration
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) (k l : Kq) :
    let D := fderiv ℝ μ₀ q
    let U := markedAffineSecondJet (markedActualNativeLevelDecode C₀ hq₀) 0 k l
    let V := markedAffineSecondJet (markedActualNativeLevelDecode C₁ hq₁) 0 k l
    U-V ∈ D.toLinearMap.ker ∧
      D.toLinearMap.ker.mkQ U = D.toLinearMap.ker.mkQ V ∧
      markedMomentNormalMap D (D.toLinearMap.ker.mkQ U) =
        -markedAffineSecondJet μ₀ q (k : X) (l : X) := by
  have h₀ := marked_actual_level_germ_normal_acceleration
    (marked_actual_native_level_decode_germ C₀ hq₀) k l
  have h₁ := marked_actual_level_germ_normal_acceleration
    (marked_actual_native_level_decode_germ C₁ hq₁) k l
  have h := h₀.trans h₁.symm
  refine ⟨?_,marked_moment_normal_map_injective (fderiv ℝ μ₀ q) h,h₀⟩
  change fderiv ℝ μ₀ q (_-_) = 0
  rw [map_sub,h,sub_self]

end Actual

end Cannas.ActualCoisotropicAffine
