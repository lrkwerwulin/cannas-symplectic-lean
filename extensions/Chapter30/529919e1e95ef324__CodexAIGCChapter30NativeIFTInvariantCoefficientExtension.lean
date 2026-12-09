import CannasHarness.CodexAIGCChapter30NativeIFTChartLocalCoefficients
import CannasHarness.CodexAIGCChapter30NativeIFTWeightedExcisionLimit

/-! Actual chart-pullback invariance and smooth invariant model germs.
A compact radial cutoff extends the coefficient tensors without ever
asserting that such an extension preserves Cartan closedness. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module Metric
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M} {p : M} {m k : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem inverse_translate_derivative (g : Circle) {z : Model (m+1)} (hz : z ∈ C.chart.target) :
    (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,E) C.chart.symm ((blockAction C.weights).act g z) :
      Model (m+1) →L[ℝ] E).comp ((blockAction C.weights).translateD g z) =
    (a.translateD g (C.chart.symm z)).comp
      (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,E) C.chart.symm z) := by
  let H := Model (m+1)
  let b := blockAction C.weights
  have hnear : C.chart.symm ∘ b.act g =ᶠ[𝓝 z] a.act g ∘ C.chart.symm := by
    filter_upwards [C.chart.open_target.mem_nhds hz] with y hy
    exact C.inverse_equivariant g hy
  have hG : b.act g z ∈ C.chart.target := C.stable_target g hz
  have h₁ := mfderiv_comp z
    (((C.smooth_inv _ hG).contMDiffAt (C.chart.open_target.mem_nhds hG)).mdifferentiableAt (by simp))
    ((b.translate_smooth g z).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp z ((a.translate_smooth g (C.chart.symm z)).mdifferentiableAt (by simp))
    (((C.smooth_inv _ hz).contMDiffAt (C.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  exact h₁.symm.trans ((hnear.mfderiv_eq (I := 𝓘(ℝ,H)) (I' := 𝓘(ℝ,E))).trans h₂)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartInverse_form_invariantOn {A : Form E M k} (hA : a.Invariant A)
    (g : Circle) {z : Model (m+1)} (hz : z ∈ C.chart.target) :
    (Form.pullback (E := Model (m+1)) ((blockAction C.weights).act g)
      (Form.pullback (E := Model (m+1)) C.chart.symm A)) z =
      Form.pullback (E := Model (m+1)) C.chart.symm A z := by
  let H := Model (m+1)
  let b := blockAction C.weights
  let e := C.chart.symm
  let L : H → H →L[ℝ] E := fun y => mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) e y
  have hbase : e (b.act g z) = a.act g (e z) := C.inverse_equivariant g hz
  have hD : (L (b.act g z)).comp (b.translateD g z) = (a.translateD g (e z)).comp (L z) :=
    C.inverse_translate_derivative g hz
  have hα := congrFun (hA g) (e z)
  change (show NativeAlt E k from A (a.act g (e z))).compContinuousLinearMap
      (a.translateD g (e z)) = A (e z) at hα
  change ((show NativeAlt E k from A (e (b.act g z))).compContinuousLinearMap
    (L (b.act g z))).compContinuousLinearMap (b.translateD g z) =
      (A (e z)).compContinuousLinearMap (L z)
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hv (i : Fin k) : L (b.act g z) (b.translateD g z (v i)) =
      a.translateD g (e z) (L z (v i)) :=
    congrArg (fun D : H →L[ℝ] E => D (v i)) hD
  rw [hbase]
  have hh := congrArg (fun D : NativeAlt E k => D (fun i => L z (v i))) hα
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hh
  change (A (a.act g (e z))) (fun i => L (b.act g z) (b.translateD g z (v i))) =
    (A (e z)) (fun i => L z (v i))
  simp only [hv]
  exact hh

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem weightedRadialCoefficientExtension_form_invariant {A : Form E M k}
    (hA : a.Invariant A) {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    (blockAction C.weights).Invariant
      (show Form (Model (m+1)) (Model (m+1)) k from weightedRadialCoefficientExtension (m := m) ε
        (show Model (m+1) → NativeAlt (Model (m+1)) k from Form.pullback (E := Model (m+1)) C.chart.symm A)) := by
  let H := Model (m+1)
  let b := blockAction C.weights
  let F : H → NativeAlt H k := Form.pullback (E := H) C.chart.symm A
  let G : H → NativeAlt H k := weightedRadialCoefficientExtension ε F
  intro g
  funext z
  have hn : ‖b.act g z‖ ^ 2 = ‖z‖ ^ 2 := blockRotate_norm_sq C.weights g z
  have hw : flatWeightedShellCutoff ε (b.act g z) = flatWeightedShellCutoff ε z := by
    change flatSquaredScaledCutoff ε (‖b.act g z‖ ^ 2) =
      flatSquaredScaledCutoff ε (‖z‖ ^ 2)
    rw [hn]
  by_cases hz : z ∈ C.chart.target
  · have he := C.chartInverse_form_invariantOn hA g hz
    change (show NativeAlt H k from F (b.act g z)).compContinuousLinearMap (b.translateD g z) =
      F z at he
    change (G (b.act g z)).compContinuousLinearMap (b.translateD g z) = G z
    ext v
    have hv := congrArg (fun D : NativeAlt H k => D v) he
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hv
    simp only [G, weightedRadialCoefficientExtension, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, hw, hv]
  · have hz' : z ∉ closedBall (0 : H) (2*ε) := fun h => hz (hball h)
    have hn' : ‖b.act g z‖ = ‖z‖ := by
      nlinarith [norm_nonneg (b.act g z),norm_nonneg z]
    have hgz : b.act g z ∉ closedBall (0 : H) (2*ε) := by
      simpa only [mem_closedBall,dist_zero_right,hn'] using hz'
    change (G (b.act g z)).compContinuousLinearMap (b.translateD g z) = G z
    have h₁ : G (b.act g z) = 0 := weightedRadialCoefficientExtension_eq_outside hε F hgz
    have h₂ : G z = 0 := weightedRadialCoefficientExtension_eq_outside hε F hz'
    rw [h₁,h₂]
    ext v
    rfl

theorem ambientForm_isSmooth_of_contDiff
    {F : Form (Model (m+1)) (Model (m+1)) k}
    (hF : ContDiff ℝ ∞ (show Model (m+1) → NativeAlt (Model (m+1)) k from F)) : F.IsSmooth := by
  intro z
  have he : Form.inChart F z = F := by
    funext y
    unfold Form.inChart Form.pullback
    rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
    change (F y).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,Model (m+1)) id y) = F y
    rw [mfderiv_id]
    rfl
  rw [he]
  exact hF.contDiffOn

/-- Extend true pulled-back coefficients of the invariant original form
with one common radial scale. Every model coefficient is actually
smooth, invariant and equal to the pullback on the smaller closed ball. -/
def invariantCoefficientModel (A : nativeInvariantSmoothForms a k)
    {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    nativeInvariantSmoothForms (blockAction C.weights) k := by
  let F : Model (m+1) → NativeAlt (Model (m+1)) k := Form.pullback (E := Model (m+1)) C.chart.symm A.val
  let G : Model (m+1) → NativeAlt (Model (m+1)) k := weightedRadialCoefficientExtension ε F
  have hG : ContDiff ℝ ∞ G := weightedRadialCoefficientExtension_contDiff hε C.chart.open_target
    hball (C.pullbackCoefficients_contDiffOn A.val A.property.1)
  exact ⟨G,ambientForm_isSmooth_of_contDiff hG,
    C.weightedRadialCoefficientExtension_form_invariant A.property.2 hε hball⟩

theorem invariantCoefficientModel_eq (A : nativeInvariantSmoothForms a k)
    {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    EqOn (show Model (m+1) → NativeAlt (Model (m+1)) k from (C.invariantCoefficientModel A hε hball).val)
      (show Model (m+1) → NativeAlt (Model (m+1)) k from Form.pullback (E := Model (m+1)) C.chart.symm A.val)
      (closedBall 0 ε) :=
  weightedRadialCoefficientExtension_eq_inside hε _

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart
