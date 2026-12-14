import CannasHarness.HW23NativeExteriorPullbackGerm
import CannasHarness.HW23ChartGermAllDegreeSmooth

/-! Exterior differentiation commutes with genuine native manifold
pullback across different model spaces. The calculation is made in
actual charts and uses the stock alternating-form extDeriv_pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 26000
noncomputable section
open Set Function Topology Manifold Filter ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hw23CrossMapInCharts_smoothAt (f : M → N) (hf : ContMDiff IM IN 2 f)
    (x : M) (y : N) {v : E} (hv : v ∈ (extChartAt IM x).target)
    (hw : f ((extChartAt IM x).symm v) ∈ (extChartAt IN y).source) :
    ContDiffAt ℝ 2 (extChartAt IN y ∘ f ∘ (extChartAt IM x).symm) v := by
  let a := extChartAt IM x
  let b := extChartAt IN y
  have hA : ContMDiffAt IM IM 2 a.symm v :=
    (contMDiffOn_extChartAt_symm (I:=IM) (n:=2) x).contMDiffAt
      ((standardExtChartTarget_open M x).mem_nhds hv)
  have hwy : f (a.symm v) ∈ (chartAt F y).source := by
    simpa only [a,extChartAt_source] using hw
  have hB : ContMDiffAt IN IN 2 b (f (a.symm v)) :=
    contMDiffAt_extChartAt' (I:=IN) hwy
  exact (hB.comp v ((hf (a.symm v)).comp v hA)).contDiffAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hw23CrossChartReverse_derivatives
    (f : M → N) (hf : ContMDiff IM IN 2 f) (x : M) (y : N) {v : E}
    (hv : v ∈ (extChartAt IM x).target)
    (hw : f ((extChartAt IM x).symm v) ∈ (extChartAt IN y).source) :
    let a := extChartAt IM x
    let b := extChartAt IN y
    let g : E → F := b ∘ f ∘ a.symm
    (mfderiv IM IN f (a.symm v)).comp (mfderiv IM IM a.symm v) =
      (mfderiv IN IN b.symm (g v)).comp (fderiv ℝ g v) := by
  let a := extChartAt IM x
  let b := extChartAt IN y
  let g : E → F := b ∘ f ∘ a.symm
  have hdG : MDifferentiableAt IM IN g v := (mdifferentiableAt_iff_differentiableAt).2
    ((hw23CrossMapInCharts_smoothAt f hf x y hv hw).differentiableAt (by simp))
  have hdA : MDifferentiableAt IM IM a.symm v := by
    simpa [a,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I:=IM) hv
  have hdB : MDifferentiableAt IN IN b.symm (g v) := by
    have ht : g v ∈ b.target := b.map_source hw
    simpa [b,modelWithCornersSelf_coe,range_id,mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I:=IN) ht
  have hdF : MDifferentiableAt IM IN f (a.symm v) := (hf (a.symm v)).mdifferentiableAt (by simp)
  have he : b.symm ∘ g =ᶠ[𝓝 v] f ∘ a.symm := by
    have hc : ContinuousAt (f ∘ a.symm) v :=
      hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' (I:=IM) hv)
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds' hw)] with q hq
    exact b.left_inv hq
  have h := he.mfderiv_eq (I:=IM) (I':=IN)
  rw [mfderiv_comp v hdB hdG,mfderiv_comp v hdF hdA,mfderiv_eq_fderiv] at h
  exact h.symm

theorem hw23CrossChartAlternatingPullback_germ
    (n : ℕ) (f : M → N) (hf : ContMDiff IM IN 2 f) (a : Sections IN N)
    (x p : M) (y : N) (hx : p ∈ (extChartAt IM x).source) (hy : f p ∈ (extChartAt IN y).source) :
    chartNativeAlternating M n x (hw23ActualExteriorPullback (E:=E) (F:=F) f a)
      =ᶠ[𝓝 (extChartAt IM x p)] (fun q =>
        let g : E → F := extChartAt IN y ∘ f ∘ (extChartAt IM x).symm
        (chartNativeAlternating N n y a (g q)).compContinuousLinearMap (fderiv ℝ g q)) := by
  let c := extChartAt IM x
  let b := extChartAt IN y
  let g : E → F := b ∘ f ∘ c.symm
  have hn : c.target ∈ 𝓝 (c p) := (standardExtChartTarget_open M x).mem_nhds (c.map_source hx)
  have hC : ContinuousAt (f ∘ c.symm) (c p) :=
    hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm' (I:=IM) hx)
  have hN : b.source ∈ 𝓝 ((f ∘ c.symm) (c p)) := by
    change b.source ∈ 𝓝 (f (c.symm (c p)))
    rw [c.left_inv hx]
    exact extChartAt_source_mem_nhds' hy
  filter_upwards [hn,hC.preimage_mem_nhds hN] with q hq hqy
  have hDy := hw23CrossChartReverse_derivatives f hf x y hq hqy
  have hi : b.symm (g q) = f (c.symm q) := b.left_inv hqy
  let A : E →ₗ[ℝ] E := (mfderiv IM IM c.symm q).toLinearMap
  let B : E →ₗ[ℝ] F := (fderiv ℝ g q).toLinearMap
  let C : F →ₗ[ℝ] F := (mfderiv IN IN b.symm (g q)).toLinearMap
  let L : E →ₗ[ℝ] F := (mfderiv IM IN f (c.symm q)).toLinearMap
  apply ContinuousAlternatingMap.ext
  intro u
  change evaluateExteriorTuple n u (ExteriorAlgebra.map A.dualMap
    (ExteriorAlgebra.map L.dualMap (a (f (c.symm q))))) =
      evaluateExteriorTuple n (B ∘ u) (ExteriorAlgebra.map C.dualMap (a (b.symm (g q))))
  simp only [evaluateExteriorTuple_natural]
  have hU : L ∘ (A ∘ u) = C ∘ (B ∘ u) := by
    funext i
    exact congrArg (fun P : E →L[ℝ] F => P (u i)) hDy
  rw [hU,hi]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hw23CrossChartForward_derivatives
    (f : M → N) (hf : ContMDiff IM IN 2 f) (x p : M) (y : N)
    (hx : p ∈ (extChartAt IM x).source) (hy : f p ∈ (extChartAt IN y).source) :
    let c := extChartAt IM x
    let b := extChartAt IN y
    let g : E → F := b ∘ f ∘ c.symm
    (fderiv ℝ g (c p)).comp (mfderiv IM IM c p) =
      (mfderiv IN IN b (f p)).comp (mfderiv IM IN f p) := by
  let c := extChartAt IM x
  let b := extChartAt IN y
  let g : E → F := b ∘ f ∘ c.symm
  have hY : f (c.symm (c p)) ∈ b.source := by rwa [c.left_inv hx]
  have hG : MDifferentiableAt IM IN g (c p) := (mdifferentiableAt_iff_differentiableAt).2
    ((hw23CrossMapInCharts_smoothAt f hf x y (c.map_source hx) hY).differentiableAt (by simp))
  have hC : MDifferentiableAt IM IM c p :=
    mdifferentiableAt_extChartAt (I:=IM) (by simpa [extChartAt_source] using hx)
  have hB : MDifferentiableAt IN IN b (f p) :=
    mdifferentiableAt_extChartAt (I:=IN) (by simpa [extChartAt_source] using hy)
  have hF : MDifferentiableAt IM IN f p := (hf p).mdifferentiableAt (by simp)
  have hEq : g ∘ c =ᶠ[𝓝 p] b ∘ f := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with u hu
    change b (f (c.symm (c u))) = b (f u)
    rw [c.left_inv hu]
  have h := hEq.mfderiv_eq (I:=IM) (I':=IN)
  rw [mfderiv_comp p hG hC,mfderiv_comp p hB hF,mfderiv_eq_fderiv] at h
  exact h

theorem hw23NativeExteriorDerivative_truePullback
    (n : ℕ) (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (s : Sections IN N) (hS : ∀ y, s ∈ germAlgebra IN N y) :
    nativeExteriorDerivative M n (hw23ActualExteriorPullback (E:=E) (F:=F) f s) =
      hw23ActualExteriorPullback (E:=E) (F:=F) f (nativeExteriorDerivative N n s) := by
  funext p
  let x := p
  let y := f p
  let c := extChartAt IM x
  let b := extChartAt IN y
  let g : E → F := b ∘ f ∘ c.symm
  have hx : p ∈ c.source := mem_extChartAt_source p
  have hy : f p ∈ b.source := mem_extChartAt_source (f p)
  have he : g (c p) = b (f p) := by
    change b (f (c.symm (c p))) = _
    rw [c.left_inv hx]
  have hn : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hf' : ContMDiff IM IN 2 f := hf.of_le hn
  have hY : f (c.symm (c p)) ∈ b.source := by rwa [c.left_inv hx]
  have hG : ContDiffAt ℝ 2 g (c p) :=
    hw23CrossMapInCharts_smoothAt f hf' x y (c.map_source hx) hY
  have hDiff : DifferentiableAt ℝ (chartNativeAlternating N n y s) (b (f p)) :=
    (chartNativeAlternating_smoothAt_of_germ N n y (f p) hy s (hS (f p))).differentiableAt (by simp)
  have hDiff' : DifferentiableAt ℝ (chartNativeAlternating N n y s) (g (c p)) := he.symm ▸ hDiff
  have hAlt := (hw23CrossChartAlternatingPullback_germ n f hf' s x p y hx hy).extDeriv_eq
  have hPull : extDeriv (fun q => (chartNativeAlternating N n y s (g q)).compContinuousLinearMap
        (fderiv ℝ g q)) (c p) =
      (extDeriv (chartNativeAlternating N n y s) (g (c p))).compContinuousLinearMap
        (fderiv ℝ g (c p)) := extDeriv_pullback hDiff' hG (by simp)
  change nativeExteriorDerivativeAtChart M n x p (hw23ActualExteriorPullback (E:=E) (F:=F) f s) =
    ExteriorAlgebra.map (mfderiv IM IN f p).toLinearMap.dualMap
      (nativeExteriorDerivativeAtChart N n y (f p) s)
  unfold nativeExteriorDerivativeAtChart
  rw [hAlt,hPull,he,realizeAlternatingExterior_natural]
  let A : E →ₗ[ℝ] E := chartOutLinear M x p
  let B : E →ₗ[ℝ] F := (fderiv ℝ g (c p)).toLinearMap
  let C : F →ₗ[ℝ] F := chartOutLinear N y (f p)
  let L : E →ₗ[ℝ] F := (mfderiv IM IN f p).toLinearMap
  let z := realizeAlternatingExterior (n+1) (extDeriv (chartNativeAlternating N n y s) (b (f p)))
  have hLC : B.comp A = C.comp L :=
    congrArg (fun v : E →L[ℝ] F => v.toLinearMap) (hw23CrossChartForward_derivatives f hf' x p y hx hy)
  change (ExteriorAlgebra.map A.dualMap |>.comp (ExteriorAlgebra.map B.dualMap)) z =
    (ExteriorAlgebra.map L.dualMap |>.comp (ExteriorAlgebra.map C.dualMap)) z
  simp only [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,hLC]

#print axioms hw23CrossMapInCharts_smoothAt
#print axioms hw23CrossChartReverse_derivatives
#print axioms hw23CrossChartAlternatingPullback_germ
#print axioms hw23CrossChartForward_derivatives
#print axioms hw23NativeExteriorDerivative_truePullback

end CannasHarness.HW23
