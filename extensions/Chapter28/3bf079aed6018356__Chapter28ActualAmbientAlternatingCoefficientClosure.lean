import CannasHarness.Chapter28ClockAlternatingTwoSmoothCalibration
import CannasHarness.Chapter28NativeCyclicBilinearChartTransport
import CannasHarness.Chapter16ActualFSAlternatingCyclicBridge
import CannasHarness.Chapter30ActualReducedSignedExteriorChart
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold Matrix ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAmbientAlternatingCoefficientClosure
open Cannas.ActualBookNearbyFree
open CannasHarness.Ch16HW12Log
open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Chapter28ClockOrbitExactDescentBridge
open CannasHarness.Chapter28ClockAlternatingTwoSmoothCalibration
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "Alt" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The signed three-slot exterior coefficient of the same alternating
field vanishes if the literal cyclic derivative of its curried slots
vanishes. The already verified degree-two signed bridge is used, with
the skew sign of an actual alternating derivative in the middle term. -/
theorem clockAlternatingTwo_exterior_zero_of_cyclic
    (A : E → Alt) (B : E → Bilin) (x : E) (hA : DifferentiableAt ℝ A x)
    (hEq : (fun y => hw12ActualAltTwoAsPairingL E (A y)) = B)
    (hCl : ∀ u v w : E, fderiv ℝ B x u v w + fderiv ℝ B x v w u + fderiv ℝ B x w u v = 0) :
    bookActualRealTwoExterior A x = 0 := by
  let L : Alt →L[ℝ] Bilin := hw12ActualAltTwoAsPairingL E
  have hL : HasFDerivAt (L : Alt → Bilin) L (A x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=Alt) (F:=Bilin) (x:=A x) L
  have hComp : HasFDerivAt (fun y => L (A y)) (L.comp (fderiv ℝ A x)) x :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=E) (F:=Alt) (G:=Bilin) (f:=A) (g:=(L : Alt → Bilin))
      x hL hA.hasFDerivAt
  have hDL : fderiv ℝ B x = L.comp (fderiv ℝ A x) := by
    rw [←hEq]
    exact hComp.fderiv
  have hSk (a b c : E) : fderiv ℝ B x a b c = -fderiv ℝ B x a c b := by
    have hV (a b c : E) : fderiv ℝ B x a b c = L (fderiv ℝ A x a) b c :=
      congrArg (fun J : E →L[ℝ] Bilin => J a b c) hDL
    exact (hV a b c).trans ((hw12ActualAltTwoAsPairingL_skew (fderiv ℝ A x a) b c).trans
      (congrArg Neg.neg (hV a c b).symm))
  have hEval (u v w : E) : bookActualRealTwoExterior A x ![u,v,w] = 0 := by
    have he := hw12ActualAltTwoAsPairingL_cyclic_exterior A x u v w hA
    rw [hEq] at he
    change chartCyclicExterior B x u v w = bookActualRealTwoExterior A x ![u,v,w] at he
    have hz : chartCyclicExterior B x u v w = 0 := by
      change fderiv ℝ B x u v w - fderiv ℝ B x v u w + fderiv ℝ B x w u v = 0
      linarith only [hCl u v w,hSk v u w]
    exact he.symm.trans hz
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0,v 1,v 2] : Fin 3 → E) = v := by
    funext i
    fin_cases i <;> rfl
  change bookActualRealTwoExterior A x v = 0
  rw [←hv]
  exact hEval (v 0) (v 1) (v 2)

/-- The ambient original form read as the continuous alternating
degree-two map without changing either physical tangent slot. -/
def actualAmbientClockAlternatingTwo (Ω : M → Bilin) (hAlt : ∀ p u, Ω p u u = 0) :
    BookNativeTwoForm E M :=
  fun p => clockPairingAlternatingTwo (Ω p) (hAlt p)

theorem actualAmbientClockAlternatingTwo_pair (Ω : M → Bilin) (hAlt : ∀ p u, Ω p u u = 0)
    (p : M) (u v : E) :
    actualAmbientClockAlternatingTwo Ω hAlt p ![u,v] = Ω p u v := rfl

variable [TopologicalSpace M] [ChartedSpace E M]

/-- The original native ambient coefficients in the original chart,
now as degree-two alternating coefficients. This equality is true
at the actual smooth chart points and does not change the global
tensor outside those points either. -/
theorem actualAmbientClockAlternatingTwo_chart_coeff (Ω : M → Bilin) (hAlt : ∀ p u, Ω p u u = 0)
    (p : M) (x : E) :
    bookActualNativeTwoInChart (actualAmbientClockAlternatingTwo Ω hAlt) p x =
      clockPairingAlternatingTwoL E (cyclicNativeBilinearInChart Ω (chartAt E p) x) := by
  let c := chartAt E p
  let B := cyclicNativeBilinearInChart Ω c x
  let J : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm x
  have h : ∀ u, B u u = 0 := fun u => hAlt (c.symm x) (J u)
  rw [clockPairingAlternatingTwoL_eq B h]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem actualAmbientClockAlternatingTwo_chart_smooth (Ω : M → Bilin) (hAlt : ∀ p u, Ω p u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) :
    BookNativeTwoSmoothInCharts (actualAmbientClockAlternatingTwo Ω hAlt) := by
  intro p
  have hC : ContDiff ℝ ∞ (clockPairingAlternatingTwoL E : Bilin → Alt) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=∞) (E:=Bilin) (F:=Alt) (clockPairingAlternatingTwoL E)
  have hs := hC.comp_contDiffOn (hSmooth p)
  exact hs.congr fun x _ => actualAmbientClockAlternatingTwo_chart_coeff Ω hAlt p x

/-- Exact readout of the original curried coefficients through the
old bounded two-slot evaluation, in the genuine preferred chart. -/
theorem actualAmbientClockAlternatingTwo_chart_pairing (Ω : M → Bilin) (hAlt : ∀ p u, Ω p u u = 0)
    (p : M) :
    (fun x => hw12ActualAltTwoAsPairingL E (bookActualNativeTwoInChart (actualAmbientClockAlternatingTwo Ω hAlt) p x)) =
      cyclicNativeBilinearInChart Ω (chartAt E p) := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact hw12ActualAltTwoAsPairingL_eval
    (bookActualNativeTwoInChart (actualAmbientClockAlternatingTwo Ω hAlt) p x) u v

/-- Cyclic closure at this actual chart center implies literal zero
of the degree-two signed exterior there. No extra assumptions about
any other point of this chart or a replacement atlas are required. -/
theorem actualAmbientClockAlternatingTwo_chart_center_closed (Ω : M → Bilin) (hAlt : ∀ p u, Ω p u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (p : M)
    (hCl : let c := chartAt E p; let x := c p; let B := cyclicNativeBilinearInChart Ω c
      ∀ u v w : E, fderiv ℝ B x u v w + fderiv ℝ B x v w u + fderiv ℝ B x w u v = 0) :
    bookActualRealTwoExterior (bookActualNativeTwoInChart (actualAmbientClockAlternatingTwo Ω hAlt) p)
      (chartAt E p p) = 0 := by
  let c := chartAt E p
  let x := c p
  have hx : x ∈ c.target := c.map_source (mem_chart_source E p)
  have hA := ((actualAmbientClockAlternatingTwo_chart_smooth Ω hAlt hSmooth p).contDiffAt
    (c.open_target.mem_nhds hx)).differentiableAt (by simp)
  exact clockAlternatingTwo_exterior_zero_of_cyclic _ _ x hA
    (actualAmbientClockAlternatingTwo_chart_pairing Ω hAlt p) hCl

#print axioms clockAlternatingTwo_exterior_zero_of_cyclic
#print axioms actualAmbientClockAlternatingTwo_pair
#print axioms actualAmbientClockAlternatingTwo_chart_coeff
#print axioms actualAmbientClockAlternatingTwo_chart_smooth
#print axioms actualAmbientClockAlternatingTwo_chart_pairing
#print axioms actualAmbientClockAlternatingTwo_chart_center_closed
end CannasHarness.Chapter28ActualAmbientAlternatingCoefficientClosure
