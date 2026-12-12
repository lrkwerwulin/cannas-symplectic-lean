import CannasHarness.Chapter13BundleMetricConstruction
import CannasHarness.Chapter13RawTwoFormPairing
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! # Literal continuous alternation of a fiber metric pairing -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundleAlternation
open Ch13BundleMetricConstruction Ch13RawTwoFormPairing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous alternation of the literal continuous bilinear pairing. -/
def alternateBilin : BilinModel V →L[ℝ] TwoForm V :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).comp
    (ContinuousLinearMap.compL ℝ V (StrongDual ℝ V) (V [⋀^Fin 1]→L[ℝ] ℝ)
      (unbundleOne (E := V)).symm.toContinuousLinearMap)

theorem alternateBilin_apply (b : BilinModel V) (u v : V) :
    alternateBilin b ![u,v] = b u v - b v u := by
  have hOne (l : StrongDual ℝ V) (z : V) :
      ((unbundleOne (E := V)).symm l) ![z] = l z := by
    rw [← unbundleOne_apply,ContinuousLinearEquiv.apply_symm_apply]
  change ContinuousAlternatingMap.alternatizeUncurryFin
    ((unbundleOne (E := V)).symm.toContinuousLinearMap.comp b) ![u,v] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth (![u,v] : Fin 2 → V) = ![v] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h1 : (1 : Fin 2).removeNth (![u,v] : Fin 2 → V) = ![u] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [h0,h1]
  change (-1 : ℤ) ^ (0 : ℕ) • (((unbundleOne (E := V)).symm (b u)) ![v]) +
    (-1 : ℤ) ^ (1 : ℕ) • (((unbundleOne (E := V)).symm (b v)) ![u]) = _
  rw [hOne,hOne]
  simp only [pow_zero,pow_one,one_zsmul,neg_zsmul,sub_eq_add_neg]

theorem alternateBilin_pullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : BilinModel V) (L : W →L[ℝ] V) :
    (alternateBilin b).compContinuousLinearMap L = alternateBilin (b.bilinearComp L L) := by
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z = ![z 0,z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : L ∘ (![z 0,z 1] : Fin 2 → W) = ![L (z 0),L (z 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he,alternateBilin_apply,alternateBilin_apply]
  rfl


end CannasHarness.Smooth.Ch13BundleAlternation
