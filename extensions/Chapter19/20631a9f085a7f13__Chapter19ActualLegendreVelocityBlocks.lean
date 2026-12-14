import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The two differentiated blocks of the original chart momentum are the
actual real mixed and velocity second differentials. The derivative of the
inverse is not inferred from arbitrary pointwise choices. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function ContinuousLinearMap
open scoped ContDiff
namespace CannasHarness.Smooth.Ch19ActualLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Phase (E : Type*) := E × E
abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def momentum (F : Phase E → ℝ) (z : Phase E) : Covector E :=
  fderiv ℝ (fun w : E => F (z.1, w)) z.2

def position (F : Phase E → ℝ) (z : Phase E) : Covector E :=
  fderiv ℝ (fun x : E => F (x, z.2)) z.1

def velocityBlock (F : Phase E → ℝ) (z : Phase E) : E →L[ℝ] Covector E :=
  fderiv ℝ (fun w : E => momentum F (z.1, w)) z.2

def mixedBlock (F : Phase E → ℝ) (z : Phase E) : E →L[ℝ] Covector E :=
  fderiv ℝ (fun x : E => momentum F (x, z.2)) z.1

theorem momentum_eq_comp_inr {F : Phase E → ℝ} {z : Phase E}
    (hF : DifferentiableAt ℝ F z) :
    momentum F z = (fderiv ℝ F z).comp (inr ℝ E E) := by
  exact (hF.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

theorem position_eq_comp_inl {F : Phase E → ℝ} {z : Phase E}
    (hF : DifferentiableAt ℝ F z) :
    position F z = (fderiv ℝ F z).comp (inl ℝ E E) := by
  exact (hF.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv

theorem momentum_contDiffOn {F : Phase E → ℝ} {S : Set (Phase E)}
    (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞ (momentum F) S := by
  refine ((hF.fderiv_of_isOpen hS (by simp)).clm_comp (contDiffOn_const (c := inr ℝ E E))).congr ?_
  intro z hz
  exact momentum_eq_comp_inr ((hF z hz).contDiffAt (hS.mem_nhds hz) |>.differentiableAt (by simp))

theorem position_contDiffOn {F : Phase E → ℝ} {S : Set (Phase E)}
    (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞ (position F) S := by
  refine ((hF.fderiv_of_isOpen hS (by simp)).clm_comp (contDiffOn_const (c := inl ℝ E E))).congr ?_
  intro z hz
  exact position_eq_comp_inl ((hF z hz).contDiffAt (hS.mem_nhds hz) |>.differentiableAt (by simp))

theorem velocityBlock_eq_comp_inr {F : Phase E → ℝ} {z : Phase E}
    (hF : DifferentiableAt ℝ (momentum F) z) :
    velocityBlock F z = (fderiv ℝ (momentum F) z).comp (inr ℝ E E) := by
  have h : HasFDerivAt (momentum F) (fderiv ℝ (momentum F) z) (z.1, z.2) := hF.hasFDerivAt
  exact (h.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv

theorem mixedBlock_eq_comp_inl {F : Phase E → ℝ} {z : Phase E}
    (hF : DifferentiableAt ℝ (momentum F) z) :
    mixedBlock F z = (fderiv ℝ (momentum F) z).comp (inl ℝ E E) := by
  have h : HasFDerivAt (momentum F) (fderiv ℝ (momentum F) z) (z.1, z.2) := hF.hasFDerivAt
  exact (h.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv

theorem velocityBlock_contDiffOn {F : Phase E → ℝ} {S : Set (Phase E)}
    (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞ (velocityBlock F) S := by
  have hM := momentum_contDiffOn hS hF
  refine ((hM.fderiv_of_isOpen hS (by simp)).clm_comp (contDiffOn_const (c := inr ℝ E E))).congr ?_
  intro z hz
  exact velocityBlock_eq_comp_inr ((hM z hz).contDiffAt (hS.mem_nhds hz) |>.differentiableAt (by simp))

theorem mixedBlock_contDiffOn {F : Phase E → ℝ} {S : Set (Phase E)}
    (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞ (mixedBlock F) S := by
  have hM := momentum_contDiffOn hS hF
  refine ((hM.fderiv_of_isOpen hS (by simp)).clm_comp (contDiffOn_const (c := inl ℝ E E))).congr ?_
  intro z hz
  exact mixedBlock_eq_comp_inl ((hM z hz).contDiffAt (hS.mem_nhds hz) |>.differentiableAt (by simp))

theorem momentum_fderiv_apply {F : Phase E → ℝ} {z : Phase E}
    (hF : DifferentiableAt ℝ (momentum F) z) (u a : E) :
    fderiv ℝ (momentum F) z (u,a) = mixedBlock F z u + velocityBlock F z a := by
  rw [mixedBlock_eq_comp_inl hF, velocityBlock_eq_comp_inr hF]
  let D := fderiv ℝ (momentum F) z
  change D (u,a) = D (u,0) + D (0,a)
  rw [← map_add]
  simp

def acceleration (F : Phase E → ℝ) (z : Phase E) : E :=
  (velocityBlock F z).inverse (position F z - mixedBlock F z z.2)

/-- This is the actual Legendre condition, not a strict convexity premise. -/
def Nonsingular (F : Phase E → ℝ) (S : Set (Phase E)) : Prop :=
  ∀ z ∈ S, Bijective (velocityBlock F z)

theorem invertible_of_bijective [FiniteDimensional ℝ E]
    {B : E →L[ℝ] Covector E} (hB : Bijective B) : B.IsInvertible := by
  let e := LinearEquiv.ofBijective B.toLinearMap hB
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext u
  rfl

theorem acceleration_contDiffOn [FiniteDimensional ℝ E]
    {F : Phase E → ℝ} {S : Set (Phase E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hB : Nonsingular F S) :
    ContDiffOn ℝ ∞ (acceleration F) S := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hV := velocityBlock_contDiffOn hS hF
  have hi : ContDiffOn ℝ ∞ (fun z : Phase E => (velocityBlock F z).inverse) S := by
    intro z hz
    exact (invertible_of_bijective (hB z hz)).contDiffAt_map_inverse.comp_contDiffWithinAt z (hV z hz)
  exact hi.clm_apply ((position_contDiffOn hS hF).sub
    ((mixedBlock_contDiffOn hS hF).clm_apply contDiffOn_snd))

#print axioms momentum_contDiffOn
#print axioms momentum_fderiv_apply
#print axioms invertible_of_bijective
#print axioms acceleration_contDiffOn

end CannasHarness.Smooth.Ch19ActualLegendre
