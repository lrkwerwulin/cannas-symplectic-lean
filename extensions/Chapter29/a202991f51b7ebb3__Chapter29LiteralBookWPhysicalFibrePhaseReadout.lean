import CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology Complex
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap

variable {K I : Type} [Fintype K] (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "βr" => bookWPhysicalNormalRow normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows
local notation "Zq" => BookWPhysicalLevelOver normal bound rows
local notation "πq" => bookWPhysicalFibreProject normal bound rows
local notation "H" => literalBookActivePhaseSubgroup normal bound rows
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows
local notation "Φ" => bookWPhysicalFibrePhaseMap normal bound rows

theorem bookWPhysicalLevelOver_norm (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) (i : D) : ‖z.val.val i‖ = ‖w.val i‖ := by
  have he : μ hβ (πw z.val) (βr i) = μ hβ (πw w) (βr i) :=
    congrArg (fun x : (K → ℝ) →L[ℝ] ℝ => x (βr i)) z.property
  rw [bookWPhysicalQuotientMoment_project_row,bookWPhysicalQuotientMoment_project_row] at he
  have hsq : Complex.normSq (z.val.val i) = Complex.normSq (w.val i) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith only [he]
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hsq
  simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

theorem bookWPhysicalFibreRatio_norm (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) (i : D) (hi : w.val i ≠ 0) :
    ‖z.val.val i / w.val i‖ = 1 := by
  rw [norm_div,bookWPhysicalLevelOver_norm normal bound rows hβ w z i,
    div_self (norm_ne_zero_iff.mpr hi)]

/-- Literal physical ratios only on nonzero slots. On every active
slot the chosen lift is the identity, so zero is never a denominator. -/
def bookWPhysicalFibrePhaseRatio (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) : S := by
  classical
  exact fun i => if hi : w.val i ≠ 0 then
    literalBookAddCircleGeometricHomeo.symm
      (bookPhasePoint (z.val.val i / w.val i) (bookWPhysicalFibreRatio_norm normal bound rows hβ w z i hi))
    else 0

local notation "rat" => bookWPhysicalFibrePhaseRatio normal bound rows

theorem bookWPhysicalFibrePhaseRatio_nonzero (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) (i : D) (hi : w.val i ≠ 0) :
    (literalBookAddCircleGeometricHomeo (rat hβ w z i)).val = z.val.val i / w.val i := by
  classical
  rw [bookWPhysicalFibrePhaseRatio,dif_pos hi,literalBookAddCircleGeometricHomeo.apply_symm_apply]
  rfl

theorem bookWPhysicalFibrePhaseRatio_active (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) (i : D) (hi : μ hβ (πw w) (βr i) = bound i.val) :
    rat hβ w z i = 0 := by
  classical
  unfold bookWPhysicalFibrePhaseRatio
  have hz := (bookWPhysicalQuotientMoment_project_active normal bound rows hβ w i).mp hi
  exact dif_neg (not_not_intro hz)

theorem bookWPhysicalFibrePhaseRatio_rotation (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) : R (rat hβ w z) w = z.val := by
  apply Subtype.ext
  funext i
  rw [bookWPhysicalLevelRotation_eq]
  by_cases h : w.val i = 0
  · have hz : z.val.val i = 0 := norm_eq_zero.mp
      ((bookWPhysicalLevelOver_norm normal bound rows hβ w z i).trans (by rw [h,norm_zero]))
    rw [h,mul_zero,hz]
  · rw [bookWPhysicalFibrePhaseRatio_nonzero normal bound rows hβ w z i h,div_mul_cancel₀ _ h]

theorem bookWPhysicalFibrePhaseRatio_continuous (hβ : Surjective β) (w : Z) :
    Continuous (rat hβ w) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : w.val i ≠ 0
  · let u (z : Zq hβ (μ hβ (πw w))) : BookUnitPhase :=
      bookPhasePoint (z.val.val i / w.val i) (bookWPhysicalFibreRatio_norm normal bound rows hβ w z i hi)
    have hu : Continuous u := by
      apply Continuous.subtype_mk
      exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).div_const _)
    have he : (fun z => rat hβ w z i) = fun z => literalBookAddCircleGeometricHomeo.symm (u z) := by
      funext z
      unfold bookWPhysicalFibrePhaseRatio
      exact dif_pos hi
    rw [he]
    exact literalBookAddCircleGeometricHomeo.symm.continuous.comp hu
  · have he : (fun z => rat hβ w z i) = fun _ => 0 := by
      funext z
      unfold bookWPhysicalFibrePhaseRatio
      exact dif_neg hi
    rw [he]
    exact continuous_const

omit [Fintype K] in
theorem bookWPhysicalPhaseNormal_continuous : Continuous b := by
  apply continuous_pi
  intro k
  simp only [bookWPhysicalPhaseNormal_apply]
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).const_smul (normal i.val k)

def bookWPhysicalFibrePhaseEquiv (hβ : Surjective β) (x : Q) :
    Qt (μ hβ x) ≃ Y hβ (μ hβ x) :=
  Equiv.ofBijective (Φ hβ x) (bookWPhysicalFibrePhaseMap_bijective normal bound rows hβ x)

local notation "e" => bookWPhysicalFibrePhaseEquiv normal bound rows

theorem bookWPhysicalFibrePhaseEquiv_inverse_project (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) :
    (e hβ (πw w)).symm (πq hβ (μ hβ (πw w)) z) =
      QuotientAddGroup.mk' (H (μ hβ (πw w))) (b (rat hβ w z)) := by
  apply (e hβ (πw w)).injective
  rw [(e hβ (πw w)).apply_symm_apply]
  apply Subtype.ext
  change πw z.val = res hβ (b (rat hβ w z)) (πw w)
  rw [bookWPhysicalResidualRotation_project,bookWPhysicalFibrePhaseRatio_rotation]

theorem bookWPhysicalFibrePhaseEquiv_inverse_continuous (hβ : Surjective β) (x : Q) :
    Continuous (e hβ x).symm := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  let q := μ hβ (πw w)
  let m := QuotientAddGroup.mk' (H q)
  have hπ := (bookWPhysicalFibreProject_isOpenQuotientMap normal bound rows hβ q).isQuotientMap
  apply hπ.continuous_iff.mpr
  have he : ((e hβ (πw w)).symm : Y hβ q → Qt q) ∘ πq hβ q =
      m ∘ b ∘ rat hβ w := by
    funext z
    exact bookWPhysicalFibrePhaseEquiv_inverse_project normal bound rows hβ w z
  rw [he]
  exact (QuotientAddGroup.isOpenQuotientMap_mk (N := H q)).continuous.comp
    ((bookWPhysicalPhaseNormal_continuous normal rows).comp (bookWPhysicalFibrePhaseRatio_continuous normal bound rows hβ w))

/-- The same inherited physical fibre is homeomorphic to its actual
stabilizer quotient by the genuine orbit map. This is not a
homeomorphism to an abstract choice of torus. -/
def bookWPhysicalFibrePhaseHomeo (hβ : Surjective β) (x : Q) :
    Qt (μ hβ x) ≃ₜ Y hβ (μ hβ x) where
  toEquiv := e hβ x
  continuous_toFun := bookWPhysicalFibrePhaseMap_continuous normal bound rows hβ x
  continuous_invFun := bookWPhysicalFibrePhaseEquiv_inverse_continuous normal bound rows hβ x

local notation "ψ" => bookWPhysicalFibrePhaseHomeo normal bound rows

theorem bookWPhysicalFibrePhaseHomeo_apply (hβ : Surjective β) (x : Q) (a : T) :
    ψ hβ x (QuotientAddGroup.mk' (H (μ hβ x)) a) =
      bookWPhysicalFibreOrbit normal bound rows hβ x a := rfl

theorem bookWPhysicalFibrePhaseHomeo_inverse_project (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) :
    (ψ hβ (πw w)).symm (πq hβ (μ hβ (πw w)) z) =
      QuotientAddGroup.mk' (H (μ hβ (πw w))) (b (rat hβ w z)) :=
  bookWPhysicalFibrePhaseEquiv_inverse_project normal bound rows hβ w z

#print axioms bookWPhysicalLevelOver_norm
#print axioms bookWPhysicalFibreRatio_norm
#print axioms bookWPhysicalFibrePhaseRatio_nonzero
#print axioms bookWPhysicalFibrePhaseRatio_active
#print axioms bookWPhysicalFibrePhaseRatio_rotation
#print axioms bookWPhysicalFibrePhaseRatio_continuous
#print axioms bookWPhysicalPhaseNormal_continuous
#print axioms bookWPhysicalFibrePhaseEquiv_inverse_project
#print axioms bookWPhysicalFibrePhaseEquiv_inverse_continuous
#print axioms bookWPhysicalFibrePhaseHomeo_apply
#print axioms bookWPhysicalFibrePhaseHomeo_inverse_project
end CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
