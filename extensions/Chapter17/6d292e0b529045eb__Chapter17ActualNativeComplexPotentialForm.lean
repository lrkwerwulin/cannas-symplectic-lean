import CannasHarness.Chapter17ActualNativeRealPotentialScalar
import CannasHarness.Chapter14ActualNativeDolbeaultOneCochainPullback

/-! The literal printed (i/2) ∂∂bar of a real smooth function, in
the exactly same native typed complex. Its negative-i/2 ∂ primitive
makes the genuine Dolbeault class zero; no nonzero claim is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1570000
noncomputable section
open ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Chapter17ActualKahlerGlobal
open Chapter14ActualComplexification

section PotentialForm
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

local notation "C" => (Complex.I / 2)
local notation "Ω00" => cxActualNativeSmoothBidegree E M 0 0
local notation "Ω10" => cxActualNativeSmoothBidegree E M 1 0
local notation "Ω01" => cxActualNativeSmoothBidegree E M 0 1
local notation "Ω11" => cxActualNativeSmoothBidegree E M 1 1

def cxNativeRealPotentialPartial (ρ : cxNativeRealPotential E M) : Ω10 :=
  cxActualNativePartialLinear E M (0 : Fin 1) (cxNativeRealPotentialAsZero E M ρ)

def cxNativeRealPotentialBar (ρ : cxNativeRealPotential E M) : Ω01 :=
  cxActualNativeDolbeaultDifferential E M 0 0 (cxNativeRealPotentialAsZero E M ρ)

def cxNativeKahlerPotentialForm (ρ : cxNativeRealPotential E M) : Ω11 :=
  C • cxActualNativePartialLinear E M (0 : Fin 2) (cxNativeRealPotentialBar E M ρ)

def cxNativeKahlerPotentialPrimitive (ρ : cxNativeRealPotential E M) : Ω10 :=
  (-C) • cxNativeRealPotentialPartial E M ρ

theorem cx_native_kahler_potential_primitive_exact (ρ : cxNativeRealPotential E M) :
    cxActualNativeDolbeaultDifferential E M 1 0 (cxNativeKahlerPotentialPrimitive E M ρ) =
      cxNativeKahlerPotentialForm E M ρ := by
  let A : Ω11 := cxActualNativeDolbeaultDifferential E M 1 0 (cxNativeRealPotentialPartial E M ρ)
  let B : Ω11 := cxActualNativePartialLinear E M (0 : Fin 2) (cxNativeRealPotentialBar E M ρ)
  have hmix := (cx_actual_native_dolbeault_identities_apply E M (0 : Fin 1)
    (cxNativeRealPotentialAsZero E M ρ)).2.1
  have hAB : A + B = 0 := by
    apply Subtype.ext
    change (cxActualNativeMixedDolbeaultLinear E M (0 : Fin 1)
      (cxNativeRealPotentialAsZero E M ρ)).val = _
    exact congrArg Subtype.val hmix
  have hs : -A = B := by
    calc
      -A = -A + 0 := (add_zero _).symm
      _ = -A + (A+B) := congrArg (fun z : Ω11 => -A+z) hAB.symm
      _ = B := neg_add_cancel_left A B
  rw [cxNativeKahlerPotentialPrimitive,map_smul]
  change (-C) • A = C • B
  calc
    (-C) • A = -(C • A) := neg_smul C A
    _ = C • (-A) := (smul_neg C A).symm
    _ = C • B := congrArg (fun z : Ω11 => C • z) hs

theorem cx_native_kahler_potential_bar_closed (ρ : cxNativeRealPotential E M) :
    cxActualNativeDolbeaultDifferential E M 1 1 (cxNativeKahlerPotentialForm E M ρ) = 0 := by
  rw [← cx_native_kahler_potential_primitive_exact E M ρ]
  exact DFunLike.congr_fun (cx_actual_native_dolbeault_differential_square_zero E M 1 0)
    (cxNativeKahlerPotentialPrimitive E M ρ)

theorem cx_native_kahler_potential_partial_closed (ρ : cxNativeRealPotential E M) :
    cxActualNativePartialLinear E M (1 : Fin 3) (cxNativeKahlerPotentialForm E M ρ) = 0 := by
  let b := cxNativeRealPotentialBar E M ρ
  have hp := (cx_actual_native_dolbeault_identities_apply E M (0 : Fin 2) b).2.2
  let L : Ω11 →ₗ[ℂ] cxActualNativeSmoothBidegree E M 2 1 :=
    cxActualNativePartialLinear E M (1 : Fin 3)
  let v : Ω11 := cxActualNativePartialLinear E M (0 : Fin 2) b
  change L (C • v) = 0
  calc
    L (C • v) = C • L v := map_smul L C v
    _ = C • 0 := congrArg (C • ·) (show L v = 0 from hp)
    _ = 0 := smul_zero C

theorem cx_native_kahler_potential_d_closed (ρ : cxNativeRealPotential E M) :
    cxActualNativeExteriorLinear E M 2
      (cxActualNativeTypeInclusionLinear E M (1 : Fin 3) (cxNativeKahlerPotentialForm E M ρ)) = 0 := by
  let b := cxNativeKahlerPotentialForm E M ρ
  have hs := cx_actual_native_linear_exterior_pure_split E M (1 : Fin 3) b
  have hB : cxActualNativeBarPartialLinear E M (1 : Fin 3) b = 0 :=
    cx_native_kahler_potential_bar_closed E M ρ
  have hP : cxActualNativePartialLinear E M (1 : Fin 3) b = 0 :=
    cx_native_kahler_potential_partial_closed E M ρ
  rw [hB,hP,map_zero,map_zero,zero_add] at hs
  exact hs

def cxNativeKahlerPotentialCycle (ρ : cxNativeRealPotential E M) :
    cxActualNativeDolbeaultCycles E M 1 1 :=
  ⟨cxNativeKahlerPotentialForm E M ρ,cx_native_kahler_potential_bar_closed E M ρ⟩

theorem cx_native_kahler_potential_class_zero (ρ : cxNativeRealPotential E M) :
    cxActualNativeDolbeaultClass E M 1 1 (cxNativeKahlerPotentialCycle E M ρ) = 0 :=
  (cx_actual_native_dolbeault_succ_class_zero_iff E M (cxNativeKahlerPotentialCycle E M ρ)).2
    ⟨cxNativeKahlerPotentialPrimitive E M ρ,cx_native_kahler_potential_primitive_exact E M ρ⟩

end PotentialForm

section Covariance
variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F] [CompleteSpace F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

theorem cx_native_real_potential_bar_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ω g) (ρ : cxNativeRealPotential F N) :
    cxNativeRealPotentialBar E M (cxNativeRealPotentialPullback E M F N g hg ρ) =
      cxActualNativePullbackOneType E M F N g (hg.of_le le_top) (0 : Fin 2)
        (cxNativeRealPotentialBar F N ρ) :=
  (congrArg (cxActualNativeDolbeaultDifferential E M 0 0)
    (cx_native_real_potential_pullback_zero E M F N g hg ρ)).trans
    (cx_actual_native_h01_incoming_pullback E M F N g (hg.of_le le_top)
      (cxNativeRealPotentialAsZero F N ρ))

theorem cx_native_kahler_potential_form_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ω g) (ρ : cxNativeRealPotential F N) :
    cxNativeKahlerPotentialForm E M (cxNativeRealPotentialPullback E M F N g hg ρ) =
      cxActualNativePullbackTwoType E M F N g (hg.of_le le_top) (1 : Fin 3)
        (cxNativeKahlerPotentialForm F N ρ) := by
  let q := cxNativeRealPotentialBar F N ρ
  let P := cxActualNativePullbackTwoType E M F N g (hg.of_le le_top) (1 : Fin 3)
  let Q := cxActualNativePullbackOneType E M F N g (hg.of_le le_top) (0 : Fin 2)
  have h₁ := cx_native_real_potential_bar_pullback E M F N g hg ρ
  have h₂ : cxActualNativePartialLinear E M (0 : Fin 2) (Q q) =
      P (cxActualNativePartialLinear F N (0 : Fin 2) q) :=
    (cx_actual_native_d_one_typed_pullback_two_bundled E M F N g (hg.of_le le_top) (0 : Fin 2) q).1
  calc
    _ = (Complex.I / 2) • cxActualNativePartialLinear E M (0 : Fin 2) (Q q) :=
      congrArg (fun t : cxActualNativeSmoothBidegree E M 0 1 =>
        (Complex.I/2) • cxActualNativePartialLinear E M (0 : Fin 2) t) h₁
    _ = (Complex.I/2) • P (cxActualNativePartialLinear F N (0 : Fin 2) q) :=
      congrArg ((Complex.I/2) • ·) h₂
    _ = _ := (map_smul P (Complex.I/2) (cxActualNativePartialLinear F N (0 : Fin 2) q)).symm

end Covariance

#print axioms cxNativeKahlerPotentialForm
#print axioms cxNativeKahlerPotentialPrimitive
#print axioms cx_native_kahler_potential_primitive_exact
#print axioms cx_native_kahler_potential_bar_closed
#print axioms cx_native_kahler_potential_partial_closed
#print axioms cx_native_kahler_potential_d_closed
#print axioms cx_native_kahler_potential_class_zero
#print axioms cx_native_real_potential_bar_pullback
#print axioms cx_native_kahler_potential_form_pullback

end CannasHarness.Chapter17ActualKahlerGlobal
