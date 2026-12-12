import CannasHarness.Chapter26ActualHW20GrassmannQuotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module
open scoped Matrix Matrix.Norms.Operator
namespace CannasHomework20Independent
open CannasHarness.Smooth.Ch26HW20
open CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth.Ch25HW19Rectangular
open scoped CannasHarness.Smooth.Ch25HW19Unitary

theorem raw_book_hw20_1_zero_level (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℂ) :
    (traceDual (correctedRectGram A) = 0 ↔ A * Aᴴ = (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
    (traceDual (printedRectGram A) = 0 ↔ A * Aᴴ = (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  ⟨correctedRectCovector_zero_iff A, printedRectCovector_zero_iff A⟩

theorem raw_book_hw20_1_ambient_action (k n : ℕ)
    (g : Matrix.unitaryGroup (Fin k) ℂ) (a : ActualMomentZero (Fin k) (Fin n)) :
    ((g • a : ActualMomentZero (Fin k) (Fin n)) : Matrix (Fin k) (Fin n) ℂ) =
      (g : Matrix (Fin k) (Fin k) ℂ) * (a : Matrix (Fin k) (Fin n) ℂ) :=
  momentZero_smul_eq_actual g a

theorem raw_book_hw20_1_all_actual_planes (k n : ℕ) :
    ∃ e : (MulAction.orbitRel.Quotient (Matrix.unitaryGroup (Fin k) ℂ)
        (ActualMomentZero (Fin k) (Fin n))) ≃ₜ ActualComplexPlanes (Fin n) (Fintype.card (Fin k)),
      (∀ a : ActualMomentZero (Fin k) (Fin n), (e (Quotient.mk (MulAction.orbitRel (Matrix.unitaryGroup (Fin k) ℂ) (ActualMomentZero (Fin k) (Fin n))) a)).1 =
        LinearMap.range ((a : Matrix (Fin k) (Fin n) ℂ)ᴴ.toEuclideanLin)) ∧
      (∀ z, finrank ℂ (e z).1 = k) ∧
      (∀ L : Submodule ℂ (EuclideanSpace ℂ (Fin n)), finrank ℂ L = k →
        ∃ a : ActualMomentZero (Fin k) (Fin n), (e (Quotient.mk (MulAction.orbitRel (Matrix.unitaryGroup (Fin k) ℂ) (ActualMomentZero (Fin k) (Fin n))) a)).1 = L) := by
  let e := homework20_1_complex_grassmannian (ι := Fin k) (κ := Fin n)
  refine ⟨e,homework20_1_grassmannian_range,?_,?_⟩
  · intro z
    exact (e z).property.trans (Fintype.card_fin k)
  · intro L hL
    let V : ActualComplexPlanes (Fin n) (Fintype.card (Fin k)) :=
      ⟨L,hL.trans (Fintype.card_fin k).symm⟩
    obtain ⟨a,ha⟩ := (momentZeroPlane_isQuotientMap (ι := Fin k) (κ := Fin n)).surjective V
    exact ⟨a,congrArg Subtype.val ha⟩

#print axioms raw_book_hw20_1_zero_level
#print axioms raw_book_hw20_1_ambient_action
#print axioms raw_book_hw20_1_all_actual_planes
end CannasHomework20Independent
