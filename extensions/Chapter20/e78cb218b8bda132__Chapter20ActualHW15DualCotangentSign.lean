import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The two canonical one-forms in the actual global product coordinates
V × V* of Homework 15 (7). The second uses the evaluation map into the
continuous double dual. Their exterior derivatives use Lean's native d. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)

def hw15Pairing (z : P) : ℝ := z.2 z.1

def hw15FirstTautologicalLinear : P →L[ℝ] (P →L[ℝ] ℝ) :=
  ((compL ℝ P V ℝ).flip (fst ℝ V D)).comp (snd ℝ V D)

def hw15SecondTautologicalLinear : P →L[ℝ] (P →L[ℝ] ℝ) :=
  (((compL ℝ P D ℝ).flip (snd ℝ V D)).comp (ContinuousLinearMap.apply ℝ ℝ)).comp (fst ℝ V D)

def hw15TautologicalOneEquiv : (P →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (P [⋀^Fin 1]→L[ℝ] ℝ) :=
  ofSubsingletonLIE (0 : Fin 1)

def hw15FirstTautological (z : P) : P [⋀^Fin 1]→L[ℝ] ℝ :=
  hw15TautologicalOneEquiv V (hw15FirstTautologicalLinear V z)

def hw15SecondTautological (z : P) : P [⋀^Fin 1]→L[ℝ] ℝ :=
  hw15TautologicalOneEquiv V (hw15SecondTautologicalLinear V z)

def hw15PairingZeroForm (z : P) : P [⋀^Fin 0]→L[ℝ] ℝ :=
  constOfIsEmpty ℝ P (Fin 0) (hw15Pairing V z)

theorem hw15FirstTautological_eval (z : P) (w : Fin 1 → P) :
    hw15FirstTautological V z w = z.2 (w 0).1 := rfl

theorem hw15SecondTautological_eval (z : P) (w : Fin 1 → P) :
    hw15SecondTautological V z w = (w 0).2 z.1 := rfl

theorem hw15Pairing_fderiv (z : P) :
    fderiv ℝ (hw15Pairing V) z =
      hw15FirstTautologicalLinear V z + hw15SecondTautologicalLinear V z := by
  have h := (snd ℝ V D).hasFDerivAt.clm_apply (fst ℝ V D).hasFDerivAt (x := z)
  have he := h.fderiv
  apply ContinuousLinearMap.ext
  intro w
  change fderiv ℝ (hw15Pairing V) z w = z.2 w.1 + w.2 z.1
  change fderiv ℝ (hw15Pairing V) z = _ at he
  rw [he]
  rfl

theorem hw15PairingZeroForm_smooth : ContDiff ℝ ∞ (hw15PairingZeroForm V) :=
  (constOfIsEmptyLIE ℝ P ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((snd ℝ V D).contDiff.clm_apply (fst ℝ V D).contDiff)

theorem hw15FirstTautological_smooth : ContDiff ℝ ∞ (hw15FirstTautological V) := by
  let L := (hw15TautologicalOneEquiv V).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiff ℝ ∞ (L ∘ hw15FirstTautologicalLinear V)
  have hh : ContDiff ℝ ∞ (hw15FirstTautologicalLinear V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P) (F := P →L[ℝ] ℝ) (hw15FirstTautologicalLinear V)
  have hL : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P →L[ℝ] ℝ) (F := P [⋀^Fin 1]→L[ℝ] ℝ) L
  exact hL.comp hh

theorem hw15SecondTautological_smooth : ContDiff ℝ ∞ (hw15SecondTautological V) := by
  let L := (hw15TautologicalOneEquiv V).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiff ℝ ∞ (L ∘ hw15SecondTautologicalLinear V)
  have hh : ContDiff ℝ ∞ (hw15SecondTautologicalLinear V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P) (F := P →L[ℝ] ℝ) (hw15SecondTautologicalLinear V)
  have hL : ContDiff ℝ ∞ L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P →L[ℝ] ℝ) (F := P [⋀^Fin 1]→L[ℝ] ℝ) L
  exact hL.comp hh

theorem hw15_extDeriv_pairing_eq_sum :
    extDeriv (hw15PairingZeroForm V) = hw15FirstTautological V + hw15SecondTautological V := by
  funext z
  change extDeriv (fun x => constOfIsEmpty ℝ P (Fin 0) (hw15Pairing V x)) z = _
  rw [extDeriv_constOfIsEmpty,hw15Pairing_fderiv]
  exact (hw15TautologicalOneEquiv V).map_add _ _

theorem homework15_7_first_tautological_eq_dPairing_sub_second :
    hw15FirstTautological V = extDeriv (hw15PairingZeroForm V) - hw15SecondTautological V := by
  rw [hw15_extDeriv_pairing_eq_sum,add_sub_cancel_right]

def hw15FirstCanonicalForm : P → P [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (hw15FirstTautological V)

def hw15SecondCanonicalForm : P → P [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (hw15SecondTautological V)

theorem homework15_7_first_canonical_eq_neg_second :
    hw15FirstCanonicalForm V = -hw15SecondCanonicalForm V := by
  funext z
  have h := extDeriv_add ((hw15FirstTautological_smooth V).differentiable (by simp) z)
    ((hw15SecondTautological_smooth V).differentiable (by simp) z)
  rw [← hw15_extDeriv_pairing_eq_sum V] at h
  have hN : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  rw [extDeriv_extDeriv_apply (hw15PairingZeroForm_smooth V).contDiffAt hN] at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm

/-- The canonical map into the continuous double dual, bundled as an actual
equivalence in finite dimension, with no arbitrary basis or pairing. -/
def hw15BidualEquiv [FiniteDimensional ℝ V] : V ≃L[ℝ] (D →L[ℝ] ℝ) := by
  let C : Module.Dual ℝ V ≃ₗ[ℝ] D := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ D := C.finiteDimensional
  let Q : Module.Dual ℝ D ≃ₗ[ℝ] (D →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ (D →L[ℝ] ℝ) := Q.finiteDimensional
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := V) (F := D →L[ℝ] ℝ)
    (((Module.evalEquiv ℝ V).trans C.symm.dualMap).trans Q)

theorem hw15BidualEquiv_eval [FiniteDimensional ℝ V] (p : V) (ℓ : D) :
    hw15BidualEquiv V p ℓ = ℓ p := rfl

def hw15DualCotangentSwitch [FiniteDimensional ℝ V] : P ≃L[ℝ] (D × (D →L[ℝ] ℝ)) :=
  (ContinuousLinearEquiv.prodComm ℝ V D).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ D) (hw15BidualEquiv V))

theorem hw15SecondTautological_is_actual_dual_pullback [FiniteDimensional ℝ V] (z : P)
    (w : Fin 1 → P) :
    hw15SecondTautological V z w =
      hw15FirstTautological D (hw15DualCotangentSwitch V z)
        (fun i => hw15DualCotangentSwitch V (w i)) := by
  rw [hw15SecondTautological_eval,hw15FirstTautological_eval]
  change (w 0).2 z.1 = hw15BidualEquiv V z.1 (w 0).2
  exact (hw15BidualEquiv_eval V z.1 (w 0).2).symm

#print axioms hw15SecondTautological_is_actual_dual_pullback
#print axioms hw15FirstTautological_eval
#print axioms hw15SecondTautological_eval
#print axioms homework15_7_first_tautological_eq_dPairing_sub_second
#print axioms homework15_7_first_canonical_eq_neg_second
end CannasHarness.Legendre.Ch20
