import CannasHarness.Chapter17ActualKahlerSplitHermitian

/-! The natural Hermitian pairing in a genuine chart: the original two
tangent slots are the actual inverse chart derivative, which commutes with
the chart complex structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1150000

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace CannasHarness.Ch17ActualKahlerChart
open Ch17ActualKahlerProduct

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IR" => 𝓘(ℝ,E)

def nativeChartHermitian (K : NativeKahlerTensor E M) (a : M) (z u v : E) : ℂ :=
  ⟨nativeChartPairing K.gram a z u v,nativeChartPairing K.omega a z u v⟩

theorem nativeChartHermitian_tangent (K : NativeKahlerTensor E M) (a : M) (z u v : E) :
    let C := chartAt E a
    let D : E →L[ℝ] E := mfderiv IR IR C.symm z
    nativeChartHermitian K a z u v = K.hermitian (C.symm z) (D u) (D v) := rfl

theorem nativeChart_inverse_J_and_injective [CompleteSpace E] (K : NativeKahlerTensor E M)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) :
    let C := chartAt E a
    let D : E →L[ℝ] E := mfderiv IR IR C.symm z
    Injective D ∧ ∀ w : E, D (Complex.I • w) = tangentJ (C.symm z) (D w) := by
  letI : IsManifold 𝓘(ℂ,E) ω M := K.complexAtlas
  letI : IsManifold IR ∞ M := nativeRealManifoldOfComplex
  let C := chartAt E a
  let p := C.symm z
  let D : E →L[ℝ] E := mfderiv IR IR C.symm z
  let R : E →L[ℝ] E := mfderiv IR IR C p
  have hc := mdifferentiable_chart (I:=IR) a
  have hRD : R.comp D = ContinuousLinearMap.id ℝ E := hc.comp_symm_deriv hz
  have hInv (w : E) : R (D w) = w := congrArg (fun L : E →L[ℝ] E => L w) hRD
  have hp : p ∈ C.source := C.map_target hz
  have hRi : Injective R := hc.mfderiv_injective hp
  change Injective D ∧ ∀ w : E, D (Complex.I • w) = tangentJ p (D w)
  constructor
  · intro u v hu
    have he := congrArg R hu
    simpa only [hInv] using he
  · intro w
    apply hRi
    have hj : R (tangentJ p (D w)) = modelJ E (R (D w)) :=
      tangentJ_actual_chart (ChartedSpace.chart_mem_atlas a) hp (D w)
    rw [hInv,hj,hInv]
    exact (modelJ_apply w).symm

theorem nativeChartHermitian_conj (K : NativeKahlerTensor E M) (a : M) (z u v : E) :
    conj (nativeChartHermitian K a z v u) = nativeChartHermitian K a z u v := by
  rw [nativeChartHermitian_tangent,nativeChartHermitian_tangent]
  exact K.hermitian_conj _ _ _

theorem nativeChartHermitian_add_right (K : NativeKahlerTensor E M) (a : M) (z u v w : E) :
    nativeChartHermitian K a z u (v+w) =
      nativeChartHermitian K a z u v + nativeChartHermitian K a z u w := by
  apply Complex.ext <;> simp [nativeChartHermitian]

theorem nativeChartHermitian_real_smul_right (K : NativeKahlerTensor E M) (a : M)
    (z u v : E) (b : ℝ) :
    nativeChartHermitian K a z u (b • v) = b • nativeChartHermitian K a z u v := by
  apply Complex.ext <;> simp [nativeChartHermitian]

theorem nativeChartHermitian_I_smul_right [CompleteSpace E] (K : NativeKahlerTensor E M) (a : M)
    (z : E) (hz : z ∈ (chartAt E a).target) (u v : E) :
    nativeChartHermitian K a z u (Complex.I • v) =
      Complex.I * nativeChartHermitian K a z u v := by
  rw [nativeChartHermitian_tangent,nativeChartHermitian_tangent,
    (nativeChart_inverse_J_and_injective K a z hz).2 v]
  exact (K.hermitian_J _ _ _).2

theorem nativeChartHermitian_complex_smul_right [CompleteSpace E] (K : NativeKahlerTensor E M)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) (u v : E) (b : ℂ) :
    nativeChartHermitian K a z u (b • v) = b * nativeChartHermitian K a z u v := by
  have h (r : ℝ) (w : E) : (r : ℂ) • w = r • w := by
    change (algebraMap ℝ ℂ r) • w = r • w
    exact algebraMap_smul ℂ r w
  have hb : b • v = b.re • v + b.im • (Complex.I • v) := calc
    b • v = ((b.re : ℂ) + b.im * Complex.I) • v :=
      congrArg (fun c : ℂ => c • v) (Complex.re_add_im b).symm
    _ = _ := by rw [add_smul,mul_smul,h,h]
  rw [hb,nativeChartHermitian_add_right,nativeChartHermitian_real_smul_right,
    nativeChartHermitian_real_smul_right,nativeChartHermitian_I_smul_right K a z hz,
    Complex.real_smul,Complex.real_smul]
  let t := nativeChartHermitian K a z u v
  change (b.re : ℂ) * t + (b.im : ℂ) * (Complex.I * t) = b * t
  calc
    _ = ((b.re : ℂ) + b.im * Complex.I) * t := by ring
    _ = _ := by rw [Complex.re_add_im]

theorem nativeChartHermitian_positive [CompleteSpace E] (K : NativeKahlerTensor E M)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) (u : E) (hu : u ≠ 0) :
    0 < (nativeChartHermitian K a z u u).re := by
  let D : E →L[ℝ] E := mfderiv IR IR (chartAt E a).symm z
  have hDi : Injective D := (nativeChart_inverse_J_and_injective K a z hz).1
  have hD : D u ≠ 0 := fun h => hu (hDi (by simpa only [map_zero] using h))
  rw [nativeChartHermitian_tangent]
  exact K.gram_positive _ _ hD

def nativeChartBilinearReadout (u v : E) : RealPairing E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)

theorem nativeChartHermitian_smooth [CompleteSpace E] (K : NativeKahlerTensor E M) (a : M)
    (u v : E) : ContDiffOn ℝ ∞ (fun z => nativeChartHermitian K a z u v) (chartAt E a).target := by
  let P := Complex.ofRealCLM.comp (nativeChartBilinearReadout u v)
  let Q := (modelJ ℂ).comp P
  have hP : ContDiff ℝ ∞ (P : RealPairing E → ℂ) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=RealPairing E) (F:=ℂ) (n:=∞) P
  have hQ : ContDiff ℝ ∞ (Q : RealPairing E → ℂ) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=RealPairing E) (F:=ℂ) (n:=∞) Q
  have hg := ContDiff.comp_contDiffOn hP (K.gram_smooth a)
  have hw := ContDiff.comp_contDiffOn hQ (K.smooth a)
  refine (hg.add hw).congr (fun z _ => ?_)
  apply Complex.ext <;> simp [nativeChartHermitian,P,Q,nativeChartBilinearReadout,
    modelJ_apply,Complex.mul_re,Complex.mul_im,smul_eq_mul]

#print axioms nativeChartHermitian_tangent
#print axioms nativeChart_inverse_J_and_injective
#print axioms nativeChartHermitian_conj
#print axioms nativeChartHermitian_add_right
#print axioms nativeChartHermitian_real_smul_right
#print axioms nativeChartHermitian_I_smul_right
#print axioms nativeChartHermitian_complex_smul_right
#print axioms nativeChartHermitian_positive
#print axioms nativeChartHermitian_smooth

end CannasHarness.Ch17ActualKahlerChart
