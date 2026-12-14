import CannasHarness.Chapter16ActualKahlerTopAtlasOrientation

/-! Independent check at any true overlap point in any finite
complex dimension, using its actual real tangent and Kähler tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

noncomputable section
open Function Module
open scoped Manifold ContDiff
open CannasHarness.Ch16KahlerOverlap CannasHarness.Ch16KahlerTop
open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Ch17ActualKahlerChart
open CannasHarness.Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
local notation "V" => Fin n → ℂ

theorem raw_book_actual_complex_orientation_top_compatibility
    [IsManifold 𝓘(ℂ,V) 1 M] (K : NativeKahlerTensor V M)
    (a b p : M) (ha : p ∈ (chartAt V a).source) (hb : p ∈ (chartAt V b).source) :
    let g : V → V := ((chartAt V a).symm.trans (chartAt V b) : V → V)
    let L := fderiv ℝ g (chartAt V a p)
    let C := kahlerChartComplexOrientationBasis n
    (L.toLinearMap.det = Complex.normSq (fderiv ℂ g (chartAt V a p)).toLinearMap.det) ∧
    (0 < L.toLinearMap.det) ∧
    (∀ u : (Fin n × Bool) → V, nativeKahlerRealTopExterior K a (chartAt V a p) u =
      nativeKahlerRealTopExterior K b (chartAt V b p) (L ∘ u)) ∧
    ((nativeBookHermitian K a (chartAt V a p)).det.re =
      L.toLinearMap.det * (nativeBookHermitian K b (chartAt V b p)).det.re) ∧
    (∀ u : (Fin n × Bool) → TangentSpace 𝓘(ℝ,V) p,
      0 < nativeKahlerRealTopExterior K a (chartAt V a p) (cxRealChartD V M a p ∘ u) ↔
      0 < C.det (cxRealChartD V M b p ∘ u)) :=
  ⟨kahlerActualOverlap_det_formula a b p ha hb,kahlerActualOverlap_det_pos a b p ha hb,
    nativeKahlerRealTopExterior_actual_overlap K a b p ha hb,
    nativeKahlerTop_actual_overlap_density K a b p ha hb,
    nativeKahlerTop_same_actual_orientation K a b p ha hb⟩

#print axioms raw_book_actual_complex_orientation_top_compatibility
