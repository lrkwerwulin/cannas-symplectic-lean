import CannasHarness.Chapter26ActualSpRealCoordinateCompact
import CannasHarness.Chapter26ActualCompactSymplecticAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FinCases

/-! The faithful left-regular action of the actual quaternion matrix ring on
its standard finite real coordinate space, reflecting genuine ring units.
The stock Banach operator inverse gives smoothness on the true domain. No
quaternion norm, determinant, or auxiliary quaternion inverse is postulated. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Matrix Set Function Filter Topology
open scoped Matrix Quaternion ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

local notation "H" => ℍ[ℝ]

def quaternionRealTupleHomeo : H ≃ₜ (Fin 4 → ℝ) where
  toEquiv := (QuaternionAlgebra.linearEquivTuple (-1:ℝ) 0 (-1)).toEquiv
  continuous_toFun := by
    apply continuous_pi
    intro t
    fin_cases t
    · exact quaternion_coord_re_continuous
    · exact quaternion_coord_imI_continuous
    · exact quaternion_coord_imJ_continuous
    · exact quaternion_coord_imK_continuous
  continuous_invFun := by
    have hw : Continuous (fun a : Fin 4 → ℝ => (a 0,a 1,a 2,a 3)) :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk
        ((continuous_apply 2).prodMk (continuous_apply 3)))
    exact quaternionRealCoordHomeo.symm.continuous.comp hw

abbrev SpRealMatrixCoordinates (n : Type*) := n → n → Fin 4 → ℝ

def spRealCoordinateLin (n : Type*) : Matrix n n H ≃ₗ[ℝ] SpRealMatrixCoordinates n :=
  LinearEquiv.piCongrRight fun _ => LinearEquiv.piCongrRight fun _ =>
    QuaternionAlgebra.linearEquivTuple (-1:ℝ) 0 (-1)

def spRealCoordinateHomeo (n : Type*) : Matrix n n H ≃ₜ SpRealMatrixCoordinates n :=
  Homeomorph.piCongrRight fun _ => Homeomorph.piCongrRight fun _ => quaternionRealTupleHomeo

theorem spRealCoordinateHomeo_eq_lin {n : Type*} (A : Matrix n n H) :
    spRealCoordinateHomeo n A = spRealCoordinateLin n A := rfl

theorem spRealCoordinateLin_apply {n : Type*} (A : Matrix n n H) (i j : n) :
    spRealCoordinateLin n A i j = ![(A i j).re,(A i j).imI,(A i j).imJ,(A i j).imK] := rfl

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n H
local notation "E" => SpRealMatrixCoordinates n
local notation "L" => E →L[ℝ] E
local notation "c" => spRealCoordinateLin n

def spRealLeftCLM (A : Mat) : L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E => c (A*(c).symm x)
      map_add' := fun x y => by rw [map_add,mul_add,map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, map_smul, quaternion_mat_mul_real_smul] }

@[simp] theorem spRealLeftCLM_apply (A : Mat) (x : E) :
    spRealLeftCLM A x = c (A*(c).symm x) := rfl

def spRealLeftRep : Mat →+* L where
  toFun := spRealLeftCLM
  map_one' := by ext x; simp
  map_zero' := by ext x; simp
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro x
    change spRealLeftCLM (A*B) x = spRealLeftCLM A (spRealLeftCLM B x)
    simp [mul_assoc]
  map_add' A B := by ext x; simp [add_mul]

@[simp] theorem spRealLeftRep_apply (A B : Mat) : spRealLeftRep A (c B) = c (A*B) := by
  change spRealLeftCLM A (c B) = _
  rw [spRealLeftCLM_apply,LinearEquiv.symm_apply_apply]

theorem spRealLeftRep_injective : Function.Injective (spRealLeftRep (n := n)) := by
  intro A B h
  have he := congrArg (fun f : L => f (c (1:Mat))) h
  exact (c).injective (by simpa only [spRealLeftRep_apply, mul_one] using he)

theorem spRealLeftRep_isUnit_iff (A : Mat) : IsUnit (spRealLeftRep A) ↔ IsUnit A := by
  refine ⟨?_, fun h => h.map spRealLeftRep⟩
  intro h
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp h
  obtain ⟨x,hx⟩ := hb.surjective (c (1:Mat))
  let B : Mat := (c).symm x
  have hAB : A*B = 1 := by
    apply (c).injective
    change spRealLeftCLM A x = c (1:Mat)
    exact hx
  have hBA : B*A = 1 := by
    apply (c).injective
    apply hb.injective
    rw [spRealLeftRep_apply,spRealLeftRep_apply,mul_one,← mul_assoc,hAB,one_mul]
  exact ⟨⟨A,B,hAB,hBA⟩,rfl⟩

def spRealLeftCoordinateCLM : E →L[ℝ] L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E => spRealLeftRep ((c).symm x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun a x => by
        apply ContinuousLinearMap.ext
        intro y
        change spRealLeftCLM ((c).symm (a • x)) y = a • spRealLeftCLM ((c).symm x) y
        rw [spRealLeftCLM_apply,spRealLeftCLM_apply,map_smul,
          quaternion_mat_real_smul_mul,map_smul] }

@[simp] theorem spRealLeftCoordinateCLM_apply (x : E) :
    spRealLeftCoordinateCLM x = spRealLeftRep ((c).symm x) := rfl

/-- True unit locus of quaternion matrices, with the original inherited
four-real-coordinate ambient topology. -/
theorem spRealUnitLocus_open : IsOpen {A : Mat | IsUnit A} := by
  have hc : Continuous (fun A : Mat => spRealLeftCoordinateCLM (c A)) :=
    spRealLeftCoordinateCLM.continuous.comp (spRealCoordinateHomeo n).continuous
  have he : {A : Mat | IsUnit A} =
      (fun A : Mat => spRealLeftCoordinateCLM (c A)) ⁻¹' {f : L | IsUnit f} := by
    ext A
    simp only [mem_setOf_eq,mem_preimage,spRealLeftCoordinateCLM_apply,
      LinearEquiv.symm_apply_apply,spRealLeftRep_isUnit_iff]
  rw [he]
  exact Units.isOpen.preimage hc

def spRealCoordinateInv (x : E) : E := c (Ring.inverse ((c).symm x))

/-- The genuine two-sided matrix inverse in quaternion coordinates is
read by evaluating the inverse real left-regular operator at the identity. -/
theorem spRealCoordinateInv_eq_regular_inverse (x : E) :
    spRealCoordinateInv x = Ring.inverse (spRealLeftCoordinateCLM x) (c (1:Mat)) := by
  set A := (c).symm x with hA
  rw [spRealLeftCoordinateCLM_apply,← hA]
  change c (Ring.inverse A) = Ring.inverse (spRealLeftRep A) (c (1:Mat))
  by_cases hu : IsUnit A
  · obtain ⟨u,hu⟩ := hu
    rw [← hu]
    let v : Lˣ := Units.map (spRealLeftRep (n := n)).toMonoidHom u
    change c (Ring.inverse (u : Mat)) = Ring.inverse (v : L) (c (1:Mat))
    rw [Ring.inverse_unit u,Ring.inverse_unit v]
    change c (↑u⁻¹ : Mat) = spRealLeftRep (↑u⁻¹ : Mat) (c (1:Mat))
    rw [spRealLeftRep_apply,mul_one]
  · rw [Ring.inverse_non_unit _ hu,
      Ring.inverse_non_unit _ (mt (spRealLeftRep_isUnit_iff A).mp hu), map_zero]
    rfl

theorem spRealCoordinateInv_smoothAt (x : E) (h : IsUnit ((c).symm x)) :
    ContDiffAt ℝ ∞ (spRealCoordinateInv (n := n)) x := by
  have hu : IsUnit (spRealLeftCoordinateCLM x) := by
    rw [spRealLeftCoordinateCLM_apply,spRealLeftRep_isUnit_iff]
    exact h
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : L → L) (spRealLeftCoordinateCLM x) := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hc : ContDiffAt ℝ ∞ (spRealLeftCoordinateCLM (n := n)) x :=
    (spRealLeftCoordinateCLM (n := n)).contDiff.contDiffAt
  have hf := hi.comp x hc
  have hfe : ContDiffAt ℝ ∞
      (fun y : E => Ring.inverse (spRealLeftCoordinateCLM y) (c (1:Mat))) x :=
    hf.clm_apply contDiffAt_const
  rwa [show (fun y : E => Ring.inverse (spRealLeftCoordinateCLM y) (c (1:Mat))) =
    spRealCoordinateInv from funext fun y => (spRealCoordinateInv_eq_regular_inverse y).symm] at hfe

theorem spRealCoordinateMul_smooth :
    ContDiff ℝ ∞ (fun (p : E × E) => c ((c).symm p.1 * (c).symm p.2)) := by
  have hL : ContDiff ℝ ∞ (spRealLeftCoordinateCLM (n := n)) :=
    (spRealLeftCoordinateCLM (n := n)).contDiff
  exact (hL.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : E × E → E))).clm_apply
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : E × E → E))

#print axioms spRealCoordinateHomeo_eq_lin
#print axioms spRealLeftRep_injective
#print axioms spRealLeftRep_isUnit_iff
#print axioms spRealUnitLocus_open
#print axioms spRealCoordinateInv_eq_regular_inverse
#print axioms spRealCoordinateInv_smoothAt
#print axioms spRealCoordinateMul_smooth

end
end CannasHarness.Smooth.Ch26CompactSymplectic
