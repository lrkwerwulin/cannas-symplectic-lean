import CannasHarness.Chapter14ActualNativeDolbeaultTwoCochainLink

/-! Literal signed coefficient readouts for both links, on the genuine
open cross-chart domain. The moving tuple uses the actual real
derivative of the genuine holomorphic chart representative; the
composition is zero for these same signed coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1430000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section Charts
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem chart_read_pull_on_domain {k : ℕ} (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (v : cxNativeAltField F N k) (a : M) (b : N) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g v))
      (fun z => cxAltRealPull (fderiv ℝ G z).toLinearMap
        (cxActualAtlasFormInChart F N b v (G z)))
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  let x := (chartAt E a).symm z
  have ha : x ∈ (chartAt E a).source := (chartAt E a).map_target hz.1
  have hb : g x ∈ (chartAt F b).source := hz.2
  have hza : chartAt E a x = z := (chartAt E a).right_inv hz.1
  have hzb : chartAt F b (g x) = G z := rfl
  have H := cx_actual_native_pullback_in_charts E M F N g hg v a x b ha hb
  rw [hza,hzb] at H
  exact H

theorem cx_actual_native_h02_chart_incoming (BE : Basis κ ℂ (Cx E))
    (BF : Basis ν ℂ (Cx F)) (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 0 1) (a : M) (b : N) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (fun z => (cxActualChartExteriorTypeComponents E M BE (0 : Fin 2) a
      (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) u) z).1.val)
      (fun z => cxAltRealPull (fderiv ℝ G z).toLinearMap
        (cxActualChartExteriorTypeComponents F N BF (0 : Fin 2) b u (G z)).1.val)
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hE := (cx_actual_native_typed_exterior_pair_true_chart E M BE a
    (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) u) z hz.1).2
  have hF := (cx_actual_native_typed_exterior_pair_true_chart F N BF b u (G z) ht).2
  have hLink := congrArg
    (fun β : cxActualNativeSmoothBidegree E M 0 2 => cxActualAtlasFormInChart E M a β.val z)
    (cx_actual_native_h01_outgoing_pullback E M F N g hg u)
  have hPull := chart_read_pull_on_domain E M F N g hg
    (cxActualNativeDolbeaultDifferential F N 0 1 u).val a b hz
  have hTail := congrArg (cxAltRealPull (ι := Fin 2) (fderiv ℝ G z).toLinearMap) hF
  exact hE.symm.trans (hLink.trans (hPull.trans hTail))

theorem cx_actual_native_h02_chart_outgoing (BE : Basis κ ℂ (Cx E))
    (BF : Basis ν ℂ (Cx F)) (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 2) (a : M) (b : N) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (fun z => (cxActualChartExteriorTypeComponents E M BE (0 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) w) z).1.val)
      (fun z => cxAltRealPull (fderiv ℝ G z).toLinearMap
        (cxActualChartExteriorTypeComponents F N BF (0 : Fin 3) b w (G z)).1.val)
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hE := (cx_actual_native_typed_exterior_pair_true_chart E M BE a
    (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) w) z hz.1).2
  have hF := (cx_actual_native_typed_exterior_pair_true_chart F N BF b w (G z) ht).2
  have hLink := congrArg
    (fun β : cxActualNativeSmoothBidegree E M 0 3 => cxActualAtlasFormInChart E M a β.val z)
    (cx_actual_native_h02_outgoing_pullback E M F N g hg w)
  have hPull := chart_read_pull_on_domain E M F N g hg
    (cxActualNativeDolbeaultDifferential F N 0 2 w).val a b hz
  have hTail := congrArg (cxAltRealPull (ι := Fin 3) (fderiv ℝ G z).toLinearMap) hF
  exact hE.symm.trans (hLink.trans (hPull.trans hTail))

theorem cx_actual_native_h02_chart_mixed_composite_zero (BE : Basis κ ℂ (Cx E))
    (BF : Basis ν ℂ (Cx F)) (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 0 1) (a : M) (b : N) :
    EqOn (fun z => (cxActualChartExteriorTypeComponents E M BE (0 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)
        (cxActualNativeDolbeaultDifferential F N 0 1 u)) z).1.val)
      (fun _ => 0) (cxActualMapChartDomain E M F N g a b) := by
  intro z hz
  let G := cxActualMapInCharts E M F N g a b
  let w := cxActualNativeDolbeaultDifferential F N 0 1 u
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have H := cx_actual_native_h02_chart_outgoing E M F N BE BF g hg w a b hz
  change (cxActualChartExteriorTypeComponents E M BE (0 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) w) z).1.val =
    cxAltRealPull (fderiv ℝ G z).toLinearMap
      (cxActualChartExteriorTypeComponents F N BF (0 : Fin 3) b w (G z)).1.val at H
  change (cxActualChartExteriorTypeComponents E M BE (0 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) w) z).1.val = 0
  have hF := (cx_actual_native_typed_exterior_pair_true_chart F N BF b w (G z) ht).2
  have hzero : cxActualNativeDolbeaultDifferential F N 0 2 w = 0 :=
    DFunLike.congr_fun (cx_actual_native_dolbeault_differential_square_zero F N 0 1) u
  have hx : cxActualAtlasFormInChart F N b (0 : cxNativeAltField F N 3) (G z) = 0 :=
    map_zero (cxActualNativeChartReadLinear F N b (G z))
  have hRead : cxActualAtlasFormInChart F N b
      (cxActualNativeDolbeaultDifferential F N 0 2 w).val (G z) = 0 :=
    (congrArg (fun β : cxActualNativeSmoothBidegree F N 0 3 =>
      cxActualAtlasFormInChart F N b β.val (G z)) hzero).trans hx
  let L := cxAltRealPull (ι := Fin 3) (fderiv ℝ G z).toLinearMap
  exact H.trans ((congrArg L (hF.symm.trans hRead)).trans (map_zero L))

end Charts

#print axioms cx_actual_native_h02_chart_incoming
#print axioms cx_actual_native_h02_chart_outgoing
#print axioms cx_actual_native_h02_chart_mixed_composite_zero

end CannasHarness.Chapter14ActualComplexification
