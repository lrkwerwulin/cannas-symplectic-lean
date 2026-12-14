import CannasHarness.Chapter14ActualNativeDolbeaultElevenCochainLink

/-! The same mixed type (positive count one) in the genuine independent
complex charts. The incoming and outgoing signed chart components are
tested on the actual real-lift slots and true moving DG. The mixed
composite itself vanishes as an actual alternating complex chart value. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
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

theorem cx_actual_native_h11_chart_incoming_slots (BE : Basis κ ℂ (Cx E))
    (BF : Basis ν ℂ (Cx F)) (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 1 0) (a : M) (b : N) (v : Fin 2 → E) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (fun z => (cxActualChartExteriorTypeComponents E M BE (1 : Fin 2) a
      (cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u) z).1.val
        (fun i => realLift E (v i)))
      (fun z => (cxActualChartExteriorTypeComponents F N BF (1 : Fin 2) b u (G z)).1.val
        (fun i => realLift F (fderiv ℝ G z (v i))))
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  let vE := fun i => realLift E (v i)
  let vF := fun i => realLift F (fderiv ℝ G z (v i))
  have hE := congrArg (fun A : ActualAlt (Fin 2) (Cx E) => A vE)
    (cx_actual_native_typed_exterior_pair_true_chart E M BE a
      (cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u) z hz.1).2
  have hF := congrArg (fun A : ActualAlt (Fin 2) (Cx F) => A vF)
    (cx_actual_native_typed_exterior_pair_true_chart F N BF b u (G z) ht).2
  have hLink := congrArg
    (fun β : cxActualNativeSmoothBidegree E M 1 1 => cxActualAtlasFormInChart E M a β.val z vE)
    (cx_actual_native_h10_outgoing_pullback E M F N g hg u)
  have hPull := cx_actual_native_two_pull_chart_eqOn_real E M F N g hg
    (cxActualNativeDolbeaultDifferential F N 1 0 u).val a b v hz
  exact hE.symm.trans (hLink.trans (hPull.trans hF))

theorem cx_actual_native_h11_chart_outgoing_slots (BE : Basis κ ℂ (Cx E))
    (BF : Basis ν ℂ (Cx F)) (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 1 1) (a : M) (b : N) (v : Fin 3 → E) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (fun z => (cxActualChartExteriorTypeComponents E M BE (1 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3) u) z).1.val
        (fun i => realLift E (v i)))
      (fun z => (cxActualChartExteriorTypeComponents F N BF (1 : Fin 3) b u (G z)).1.val
        (fun i => realLift F (fderiv ℝ G z (v i))))
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  let vE := fun i => realLift E (v i)
  let vF := fun i => realLift F (fderiv ℝ G z (v i))
  have hE := congrArg (fun A : ActualAlt (Fin 3) (Cx E) => A vE)
    (cx_actual_native_typed_exterior_pair_true_chart E M BE a
      (cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3) u) z hz.1).2
  have hF := congrArg (fun A : ActualAlt (Fin 3) (Cx F) => A vF)
    (cx_actual_native_typed_exterior_pair_true_chart F N BF b u (G z) ht).2
  have hLink := congrArg
    (fun β : cxActualNativeSmoothBidegree E M 1 2 => cxActualAtlasFormInChart E M a β.val z vE)
    (cx_actual_native_h11_outgoing_pullback E M F N g hg u)
  have hPull := cx_actual_native_three_pull_chart_eqOn_real E M F N g hg
    (cxActualNativeDolbeaultDifferential F N 1 1 u).val a b v hz
  exact hE.symm.trans (hLink.trans (hPull.trans hF))

theorem cx_actual_native_h11_chart_mixed_composite_zero (BE : Basis κ ℂ (Cx E))
    (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 1 0) (a : M) (b : N) :
    EqOn (fun z => (cxActualChartExteriorTypeComponents E M BE (1 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3)
        (cxActualNativeDolbeaultDifferential F N 1 0 u)) z).1.val)
      (fun _ => 0) (cxActualMapChartDomain E M F N g a b) := by
  intro z hz
  have h := DFunLike.congr_fun (cx_actual_native_h11_cross_complex_composite_zero E M F N g hg) u
  have hRead := congrArg
    (fun β : cxActualNativeSmoothBidegree E M 1 2 => cxActualAtlasFormInChart E M a β.val z) h
  have hE := (cx_actual_native_typed_exterior_pair_true_chart E M BE a
    (cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3)
      (cxActualNativeDolbeaultDifferential F N 1 0 u)) z hz.1).2
  have h0 : cxActualAtlasFormInChart E M a (0 : cxNativeAltField E M 3) z = 0 :=
    map_zero (cxActualNativeChartReadLinear E M a z)
  exact hE.symm.trans (hRead.trans h0)

end Charts

#print axioms cx_actual_native_h11_chart_incoming_slots
#print axioms cx_actual_native_h11_chart_outgoing_slots
#print axioms cx_actual_native_h11_chart_mixed_composite_zero

end CannasHarness.Chapter14ActualComplexification
