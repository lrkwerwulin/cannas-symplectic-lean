import CannasHarness.Chapter16ActualHW12ChartPotentialPullback
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Tactic.FinCases

/-! The printed affine FS form as the actual continuous alternating
map, with the original scale. Its genuine pullback uses the actual
Fréchet derivative on the full real chart tangent, not just the
equality of the two scalar-potential expressions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1550000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology BigOperators

namespace CannasHarness.Ch16HW12Log
open Ch16ActualPotential Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "U" => hw12NonzeroFirst n
local notation "P" => hw12OriginalAffineTransition (n:=n)
local notation "ρ" => hw12OriginalAffinePotential (n:=n)
local notation "Cov" => V →L[ℝ] ℝ
local notation "AltOne" => V [⋀^Fin 1]→L[ℝ] ℝ
local notation "AltTwo" => V [⋀^Fin 2]→L[ℝ] ℝ

def hw12CovectorToAltOne : Cov →L[ℝ] AltOne :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ)
    (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap

def hw12ActualPotentialOne (f : V → ℝ) (z : V) : AltOne :=
  hw12CovectorToAltOne (potentialTrueDC f z)

/-- The actual smooth-chart potential two-form: a continuous
alternating two-form built by the signed exterior derivative of
the actual dᶜ one-form, multiplied by the printed factor 1/4. -/
def hw12ActualPotentialAltTwo (f : V → ℝ) (z : V) : AltTwo :=
  (1/4 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (hw12ActualPotentialOne f) z)

theorem hw12ActualPotentialAltTwo_smooth {W : Set V} {f : V → ℝ}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (hw12ActualPotentialAltTwo f) W := by
  let Q : (V →L[ℝ] AltOne) →L[ℝ] AltTwo :=
    (1/4 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ V ℝ
  have h1 : ContDiffOn ℝ ∞ (hw12ActualPotentialOne f) W :=
    (hw12CovectorToAltOne (n:=n)).contDiff.comp_contDiffOn (potentialTrueDC_smooth hW hf)
  exact Q.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hW).mp h1).2

theorem hw12ActualPotentialOne_fderiv_slots {W : Set V} {f : V → ℝ}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {z : V} (hz : z ∈ W) (u v : V) :
    fderiv ℝ (hw12ActualPotentialOne f) z u ![v] = fderiv ℝ (potentialTrueDC f) z u v := by
  have hd := (((potentialTrueDC_smooth hW hf) z hz).contDiffAt (hW.mem_nhds hz))
    |>.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hc := (hw12CovectorToAltOne (n:=n)).hasFDerivAt.comp z hd.hasFDerivAt
  change HasFDerivAt (hw12ActualPotentialOne f)
    (hw12CovectorToAltOne.comp (fderiv ℝ (potentialTrueDC f) z)) z at hc
  rw [hc.fderiv]
  rfl

theorem hw12ActualPotentialAltTwo_readout {W : Set V} {f : V → ℝ}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {z : V} (hz : z ∈ W) (u v : V) :
    hw12ActualPotentialAltTwo f z ![u,v] = potentialTrueRealTwoForm f z u v := by
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  rw [hw12ActualPotentialAltTwo,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,
    potentialTrueRealTwoForm_value]
  norm_num [h0,h1,hw12ActualPotentialOne_fderiv_slots hW hf hz]
  ring

def hw12ActualAmbientFS : V → AltTwo := hw12ActualPotentialAltTwo ρ

theorem hw12ActualAmbientFS_smooth : ContDiff ℝ ∞ (hw12ActualAmbientFS (n:=n)) :=
  contDiffOn_univ.mp <| hw12ActualPotentialAltTwo_smooth isOpen_univ
    hw12OriginalAffinePotential_smooth.contDiffOn

theorem hw12ActualAmbientFS_original_normalization (z u v : V) :
    (hw12ActualAmbientFS z ![u,v] : ℂ) =
      (Complex.I / 2) * potentialTruePartialDbarValue ρ z u v := by
  change (hw12ActualPotentialAltTwo ρ z ![u,v] : ℂ) = _
  rw [hw12ActualPotentialAltTwo_readout isOpen_univ
    hw12OriginalAffinePotential_smooth.contDiffOn (mem_univ _) u v]
  exact (potentialTruePartialDbar_normalization isOpen_univ
    hw12OriginalAffinePotential_smooth.contDiffOn (mem_univ z) u v).symm

theorem hw12ActualPotentialAltTwo_composed_is_genuine_pullback
    (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (z : V) (hz : z ∈ U) :
    hw12ActualPotentialAltTwo (f ∘ P) z =
      (hw12ActualPotentialAltTwo f (P z)).compContinuousLinearMap (fderiv ℝ P z) := by
  have hF : ContDiffOn ℝ ∞ (f ∘ P) U :=
    hf.comp_contDiffOn hw12OriginalTransition_real_smooth
  apply ContinuousAlternatingMap.ext
  intro w
  let u := w 0
  let v := w 1
  have hslots : (![u,v] : Fin 2 → V) = w := by
    funext j
    fin_cases j <;> rfl
  have hDslots : (fderiv ℝ P z ∘ ![u,v]) =
      (![fderiv ℝ P z u, fderiv ℝ P z v] : Fin 2 → V) := by
    funext j
    fin_cases j <;> rfl
  rw [← hslots,ContinuousAlternatingMap.compContinuousLinearMap_apply,hDslots,
    hw12ActualPotentialAltTwo_readout hw12NonzeroFirst_open hF hz,
    hw12ActualPotentialAltTwo_readout isOpen_univ hf.contDiffOn (mem_univ (P z))]
  exact hw12OriginalPotentialTwo_real_pullback f hf z u v hz

theorem hw12ActualAmbientFS_is_preserved_on_original_domain (z : V) (hz : z ∈ U) :
    (hw12ActualAmbientFS (P z)).compContinuousLinearMap (fderiv ℝ P z) =
      hw12ActualAmbientFS z := by
  change (hw12ActualPotentialAltTwo ρ (P z)).compContinuousLinearMap (fderiv ℝ P z) =
    hw12ActualPotentialAltTwo ρ z
  rw [← hw12ActualPotentialAltTwo_composed_is_genuine_pullback ρ hw12OriginalAffinePotential_smooth z hz]
  have hF : ContDiffOn ℝ ∞ (ρ ∘ P) U :=
    hw12OriginalAffinePotential_smooth.comp_contDiffOn hw12OriginalTransition_real_smooth
  apply ContinuousAlternatingMap.ext
  intro w
  let u := w 0
  let v := w 1
  have hw : (![u,v] : Fin 2 → V) = w := by
    funext j
    fin_cases j <;> rfl
  rw [← hw,
    hw12ActualPotentialAltTwo_readout hw12NonzeroFirst_open hF hz,
    hw12ActualPotentialAltTwo_readout isOpen_univ
      hw12OriginalAffinePotential_smooth.contDiffOn (mem_univ z)]
  exact congrArg (fun B : RealPairing V => B u v) (hw12OriginalAffineRealPotentialTensor_equal z hz)

#print axioms hw12ActualPotentialAltTwo_smooth
#print axioms hw12ActualPotentialOne_fderiv_slots
#print axioms hw12ActualPotentialAltTwo_readout
#print axioms hw12ActualAmbientFS_smooth
#print axioms hw12ActualAmbientFS_original_normalization
#print axioms hw12ActualPotentialAltTwo_composed_is_genuine_pullback
#print axioms hw12ActualAmbientFS_is_preserved_on_original_domain

end CannasHarness.Ch16HW12Log
