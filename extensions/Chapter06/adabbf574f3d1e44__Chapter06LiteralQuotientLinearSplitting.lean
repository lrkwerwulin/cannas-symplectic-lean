import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Quotient coordinates from a fixed left inverse at one base point.
The varying derivative is eliminated by a genuine nearby inverse.
No smooth metric or previously given normal atlas is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2150000
noncomputable section
open Function Module
namespace CannasHarness.Ch06NormalQuotient

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev QuotientModel (E F : Type*)
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E-finrank ℝ F))

structure LinearSplit (D₀ : F→L[ℝ] E) where
  P : E→L[ℝ] F
  left : P.comp D₀ = ContinuousLinearMap.id ℝ F

def leftInverseForInjective (D₀ : F→L[ℝ] E) (hD₀ : Injective D₀) : LinearSplit D₀ := by
  let h := D₀.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hD₀)
  let P := Classical.choose h
  have hP := Classical.choose_spec h
  exact ⟨⟨P, P.continuous_of_finiteDimensional⟩, ContinuousLinearMap.ext
    (fun u => DFunLike.congr_fun hP u)⟩

variable {D₀ : F→L[ℝ] E} (s : LinearSplit D₀)
abbrev LinearSplit.K := s.P.toLinearMap.ker
local notation "Q" => QuotientModel E F
local notation "KE" => s.K

omit [FiniteDimensional ℝ E] in
theorem LinearSplit.left_apply (u : F) : s.P (D₀ u)=u :=
  DFunLike.congr_fun s.left u

theorem LinearSplit.rank_K : finrank ℝ KE=finrank ℝ E-finrank ℝ F := by
  have hsur : Surjective s.P := fun u=>⟨D₀ u,s.left_apply u⟩
  have hr := s.P.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top] at hr
  change finrank ℝ F + finrank ℝ KE=finrank ℝ E at hr
  omega

def LinearSplit.modelEquiv : KE ≃L[ℝ] Q :=
  ContinuousLinearEquiv.ofFinrankEq (by simpa using s.rank_K)

def LinearSplit.baseRetract : E→L[ℝ] KE :=
  (ContinuousLinearMap.id ℝ E - D₀.comp s.P).codRestrict KE (by
    intro v
    change s.P (v-D₀ (s.P v))=0
    rw [map_sub,s.left_apply,sub_self])

def LinearSplit.residual (D : F→L[ℝ] E) : E→L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - D.comp ((s.P.comp D).inverse.comp s.P)

def LinearSplit.out (D : F→L[ℝ] E) : E→L[ℝ] Q :=
  s.modelEquiv.toContinuousLinearMap.comp (s.baseRetract.comp (s.residual D))

def LinearSplit.inc : Q→L[ℝ] E := ContinuousLinearMap.comp (Submodule.subtypeL s.K) s.modelEquiv.symm.toContinuousLinearMap

variable {D : F→L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem LinearSplit.residual_mem_K
    (hD : (s.P.comp D).IsInvertible) (v : E) : s.residual D v ∈ KE := by
  have h := DFunLike.congr_fun hD.self_comp_inverse (s.P v)
  change s.P (D ((s.P.comp D).inverse (s.P v)))=s.P v at h
  change s.P (v-D ((s.P.comp D).inverse (s.P v)))=0
  rw [map_sub,h,sub_self]

omit [FiniteDimensional ℝ E] in
theorem LinearSplit.residual_on_K {v : E} (hv : v∈KE) : s.residual D v=v := by
  change s.P v=0 at hv
  change v-D ((s.P.comp D).inverse (s.P v))=v
  rw [hv,map_zero,map_zero,sub_zero]

omit [FiniteDimensional ℝ E] in
theorem LinearSplit.residual_kills_range (hD : (s.P.comp D).IsInvertible) (u : F) :
    s.residual D (D u)=0 := by
  have h := DFunLike.congr_fun hD.inverse_comp_self u
  change (s.P.comp D).inverse (s.P (D u))=u at h
  change D u-D ((s.P.comp D).inverse (s.P (D u)))=0
  rw [h,sub_self]

theorem LinearSplit.inc_injective : Injective s.inc := by
  intro x y h
  apply s.modelEquiv.symm.injective
  apply Subtype.ext
  exact h

theorem LinearSplit.inc_mem_K (a : Q) : s.inc a∈KE :=
  (s.modelEquiv.symm a).property

theorem LinearSplit.inc_out_eq_residual (hD : (s.P.comp D).IsInvertible) (v : E) :
    s.inc (s.out D v)=s.residual D v := by
  have hk := s.residual_mem_K hD v
  change s.P (s.residual D v)=0 at hk
  change ((s.modelEquiv.symm (s.modelEquiv (s.baseRetract (s.residual D v)))) : E)
      = s.residual D v
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change s.residual D v-D₀ (s.P (s.residual D v))=s.residual D v
  rw [hk,map_zero,sub_zero]

theorem LinearSplit.out_inc (hD : (s.P.comp D).IsInvertible) (a : Q) :
    s.out D (s.inc a)=a :=
  s.inc_injective ((s.inc_out_eq_residual hD (s.inc a)).trans (s.residual_on_K (s.inc_mem_K a)))

theorem LinearSplit.out_surjective (hD : (s.P.comp D).IsInvertible) : Surjective (s.out D) :=
  fun a=>⟨s.inc a,s.out_inc hD a⟩

theorem LinearSplit.out_ker (hD : (s.P.comp D).IsInvertible) :
    (s.out D).toLinearMap.ker=D.toLinearMap.range := by
  ext v
  change s.out D v=0 ↔ ∃ u : F,D u=v
  constructor
  · intro hv
    have hr := s.inc_out_eq_residual hD v
    rw [hv,map_zero] at hr
    change 0=v-D ((s.P.comp D).inverse (s.P v)) at hr
    exact ⟨_,(sub_eq_zero.mp hr.symm).symm⟩
  · rintro ⟨u,rfl⟩
    apply s.inc_injective
    rw [s.inc_out_eq_residual hD,map_zero,s.residual_kills_range hD]

def LinearSplit.quotientCoordinates (hD : (s.P.comp D).IsInvertible) :
    (E ⧸ D.toLinearMap.range) ≃L[ℝ] Q := by
  letI : IsClosed (D.toLinearMap.range : Set E) :=
    Submodule.closed_of_finiteDimensional _
  exact ((Submodule.quotEquivOfEq D.toLinearMap.range (s.out D).toLinearMap.ker
    (s.out_ker hD).symm).trans
      (LinearMap.quotKerEquivOfSurjective (s.out D).toLinearMap
        (s.out_surjective hD))).toContinuousLinearEquiv

theorem LinearSplit.quotientCoordinates_mk (hD : (s.P.comp D).IsInvertible) (v : E) :
    s.quotientCoordinates hD (Submodule.Quotient.mk v)=s.out D v := by
  change ((Submodule.quotEquivOfEq D.toLinearMap.range (s.out D).toLinearMap.ker
    (s.out_ker hD).symm).trans
      (LinearMap.quotKerEquivOfSurjective (s.out D).toLinearMap
        (s.out_surjective hD))) (Submodule.Quotient.mk v)=s.out D v
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem LinearSplit.quotientCoordinates_symm (hD : (s.P.comp D).IsInvertible) (a : Q) :
    (s.quotientCoordinates hD).symm a=Submodule.Quotient.mk (s.inc a) := by
  apply (s.quotientCoordinates hD).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,s.quotientCoordinates_mk,s.out_inc hD]

#print axioms leftInverseForInjective
#print axioms LinearSplit.out_ker
#print axioms LinearSplit.quotientCoordinates
#print axioms LinearSplit.quotientCoordinates_symm
end CannasHarness.Ch06NormalQuotient
