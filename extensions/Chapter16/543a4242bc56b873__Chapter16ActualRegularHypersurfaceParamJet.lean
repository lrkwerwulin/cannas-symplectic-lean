import CannasHarness.Chapter16ActualNativeRegularProjectiveHypersurface
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The same immersed zero-slice parameters that were defined using
the complex IFT chart. The genuine native tangent derivatives of the
forward chart and local inverse cancel on the actual inverse window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "W" => fun n : ℕ => V n × ℂ
@[reducible] local instance instHypersurfaceParamJetAtlas (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d
local instance instHypersurfaceParamJetManifold (d : ℕ) : IsManifold 𝓘(ℂ,V d) ω (Q d) :=
  actualOrdinaryProjective_isManifold d

def complexZeroSliceInsert (n : ℕ) : V n →L[ℂ] W n :=
  (ContinuousLinearMap.id ℂ (V n)).prod (0 : V n →L[ℂ] ℂ)

theorem complexZeroSliceInsert_apply (n : ℕ) (x : V n) :
    complexZeroSliceInsert n x = (x,0) := rfl

namespace NativeRegularProjectiveZeroWindow
variable {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p)
local notation "I" => 𝓘(ℂ,V (n+1))
local notation "J" => 𝓘(ℂ,W n)
local notation "H" => 𝓘(ℂ,V n)

theorem forward_mdifferentiableAt {q : Q (n+1)} (hq : q ∈ A.chart.source) :
    MDifferentiableAt I J A.chart q :=
  ((A.forward_analytic q hq).contMDiffAt (A.chart.open_source.mem_nhds hq)).mdifferentiableAt (by simp)

theorem inverse_mdifferentiableAt {y : W n} (hy : y ∈ A.inverse_window) :
    MDifferentiableAt J I A.chart.symm y :=
  ((A.inverse_analytic y hy).contMDiffAt (A.inverse_open.mem_nhds hy)).mdifferentiableAt (by simp)

theorem forward_comp_inverse_mfderiv {y : W n} (hy : y ∈ A.inverse_window) :
    (mfderiv I J A.chart (A.chart.symm y)).comp (mfderiv J I A.chart.symm y) =
      ContinuousLinearMap.id ℂ (W n) := by
  have ht : y ∈ A.chart.target := A.inverse_sub hy
  have hf := A.forward_mdifferentiableAt (A.chart.map_target ht)
  have hb := A.inverse_mdifferentiableAt hy
  have h := hf.hasMFDerivAt.comp y hb.hasMFDerivAt
  have he : (id : W n → W n) =ᶠ[𝓝 y] (A.chart : Q (n+1) → W n) ∘ A.chart.symm :=
    Filter.mem_of_superset (A.chart.open_target.mem_nhds ht) (fun _ hq => (A.chart.right_inv hq).symm)
  exact (h.congr_of_eventuallyEq he).mfderiv.symm.trans mfderiv_id

theorem inverse_comp_forward_mfderiv {y : W n} (hy : y ∈ A.inverse_window) :
    (mfderiv J I A.chart.symm y).comp
        (mfderiv I J A.chart (A.chart.symm y)) = ContinuousLinearMap.id ℂ (V (n+1)) := by
  let q := A.chart.symm y
  have ht : y ∈ A.chart.target := A.inverse_sub hy
  have hs : q ∈ A.chart.source := A.chart.map_target ht
  have he : A.chart q = y := A.chart.right_inv ht
  have hf := A.forward_mdifferentiableAt hs
  have hb : HasMFDerivAt J I A.chart.symm (A.chart q) (mfderiv J I A.chart.symm y) := by
    rw [he]
    exact (A.inverse_mdifferentiableAt hy).hasMFDerivAt
  have h := hb.comp q hf.hasMFDerivAt
  have heq : (id : Q (n+1) → Q (n+1)) =ᶠ[𝓝 q] (A.chart.symm : W n → Q (n+1)) ∘ A.chart :=
    Filter.mem_of_superset (A.chart.open_source.mem_nhds hs) (fun _ hz => (A.chart.left_inv hz).symm)
  exact (h.congr_of_eventuallyEq heq).mfderiv.symm.trans mfderiv_id

theorem localParam_hasMFDerivAt {x : V n} (hx : x ∈ A.slice) :
    HasMFDerivAt H I A.localParam x
      ((mfderiv J I A.chart.symm (x,0)).comp (complexZeroSliceInsert n)) := by
  have h := (A.inverse_mdifferentiableAt (y := (x,0)) hx).hasMFDerivAt
  exact h.comp x (complexZeroSliceInsert n).hasFDerivAt.hasMFDerivAt

theorem localParam_mfderiv {x : V n} (hx : x ∈ A.slice) :
    mfderiv H I A.localParam x =
      (mfderiv J I A.chart.symm (x,0)).comp (complexZeroSliceInsert n) :=
  (A.localParam_hasMFDerivAt hx).mfderiv

/-- The actual native chart sends the original parameter derivative
to the literal tangent inclusion v ↦ (v,0). -/
theorem localParam_forward_jet {x : V n} (hx : x ∈ A.slice) (u : V n) :
    mfderiv I J A.chart (A.localParam x) (mfderiv H I A.localParam x u) = (u,0) := by
  have hP := DFunLike.congr_fun (A.localParam_mfderiv hx) u
  have hQ := DFunLike.congr_fun
    (A.forward_comp_inverse_mfderiv (y := (x,0)) hx) (complexZeroSliceInsert n u)
  exact (congrArg (mfderiv I J A.chart (A.localParam x)) hP).trans hQ

theorem localParam_mfderiv_injective {x : V n} (hx : x ∈ A.slice) :
    Injective (mfderiv H I A.localParam x) := by
  intro u v h
  have h' : ((u,0) : W n) = (v,0) := (A.localParam_forward_jet hx u).symm.trans
    ((congrArg (mfderiv I J A.chart (A.localParam x)) h).trans (A.localParam_forward_jet hx v))
  exact congrArg Prod.fst h'

theorem localParam_mfderiv_range_iff_chart_snd {x : V n} (hx : x ∈ A.slice)
    (u : TangentSpace I (A.localParam x)) :
    u ∈ Set.range (mfderiv H I A.localParam x) ↔
      (mfderiv I J A.chart (A.localParam x) u).2 = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact congrArg Prod.snd (A.localParam_forward_jet hx v)
  · intro hu
    let z := mfderiv I J A.chart (A.localParam x) u
    have hz : z = (z.1,0) := Prod.ext rfl hu
    let L := mfderiv J I A.chart.symm (x,0)
    refine ⟨z.1,?_⟩
    have hP := DFunLike.congr_fun (A.localParam_mfderiv hx) z.1
    have hQ : L z = u := DFunLike.congr_fun (A.inverse_comp_forward_mfderiv (y := (x,0)) hx) u
    exact hP.trans ((congrArg L hz).symm.trans hQ)

end NativeRegularProjectiveZeroWindow

#print axioms NativeRegularProjectiveZeroWindow.forward_comp_inverse_mfderiv
#print axioms NativeRegularProjectiveZeroWindow.inverse_comp_forward_mfderiv
#print axioms NativeRegularProjectiveZeroWindow.localParam_hasMFDerivAt
#print axioms NativeRegularProjectiveZeroWindow.localParam_mfderiv
#print axioms NativeRegularProjectiveZeroWindow.localParam_forward_jet
#print axioms NativeRegularProjectiveZeroWindow.localParam_mfderiv_injective
#print axioms NativeRegularProjectiveZeroWindow.localParam_mfderiv_range_iff_chart_snd
end CannasHarness.Ch16RegularProjectiveHypersurface
