import CannasHarness.Chapter30ActualReducedNativeChartPullback
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Degree-two signed exterior calculus on actual real chart
targets. It uses the genuine Fréchet derivative of the full
alternating coefficient and exactly the original signed
alternatization; no separate smoothness or derivative field
is postulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology ContinuousAlternatingMap
open scoped ContDiff Manifold

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Literal signed derivative: no factorial normalization. -/
def bookActualRealTwoExterior (A : E → E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    E [⋀^Fin 3]→L[ℝ] ℝ :=
  alternatizeUncurryFin (fderiv ℝ A x)

/-- At a true open coordinate target, the usual within-chart signed
differential is this same exterior derivative, not a derivative of
an arbitrarily chosen outside extension. -/
theorem book_actual_real_two_exterior_within_open
    (A : E → E [⋀^Fin 2]→L[ℝ] ℝ) (W : Set E) (hW : IsOpen W) {x : E} (hx : x ∈ W) :
    alternatizeUncurryFin (fderivWithin ℝ A W x) = bookActualRealTwoExterior A x := by
  rw [bookActualRealTwoExterior,fderivWithin_of_mem_nhds (hW.mem_nhds hx)]

/-- Exterior naturality for a true chart pullback. The second
derivative contribution vanishes by actual Hessian symmetry. -/
theorem book_actual_real_two_exterior_pullback
    {f : E → F} {A : F → F [⋀^Fin 2]→L[ℝ] ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hA : DifferentiableAt ℝ A (f x)) :
    bookActualRealTwoExterior
      (fun z => (A (f z)).compContinuousLinearMap (fderiv ℝ f z)) x =
      (bookActualRealTwoExterior A (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hdJ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hdAf : DifferentiableAt ℝ (fun z => A (f z)) x := hA.comp x hdf
  have hH : alternatizeUncurryFin
      ((A (f x)).fderivCompContinuousLinearMap (fderiv ℝ f x) ∘L
        fderiv ℝ (fderiv ℝ f) x) = 0 :=
    alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero (A (f x)) _
      (hf.isSymmSndFDerivAt (by simp))
  unfold bookActualRealTwoExterior
  rw [fderiv_continuousAlternatingMapCompContinuousLinearMap hdAf hdJ,
    alternatizeUncurryFin_add,hH,add_zero,fderiv_fun_comp x hA hdf]
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

section ModelSource
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

/-- Vanishing of the true degree-two exterior derivative on every
target of the literal chart atlas. Because the targets are open,
ordinary Fréchet derivatives are the actual within-chart
derivatives at the stated points. -/
def BookNativeTwoClosedInCharts (Ω : BookNativeTwoForm F Y) : Prop :=
  ∀ (q : Y) (y : F), y ∈ (chartAt F q).target →
    bookActualRealTwoExterior (bookActualNativeTwoInChart Ω q) y = 0

variable [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- Actual local pullback of a genuinely smooth closed ambient
tensor has zero signed exterior, by the literal model formula
on a neighborhood. -/
theorem book_actual_native_two_model_pullback_closed_at
    (Ω : BookNativeTwoForm F Y) (hΩ : BookNativeTwoSmoothInCharts Ω)
    (hΩd : BookNativeTwoClosedInCharts Ω)
    (f : E → Y) (U : Set E) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (x : E) (hx : x ∈ U) :
    bookActualRealTwoExterior (bookNativeTwoPullback (E:=E) (F:=F) f Ω) x = 0 := by
  let b := f x
  let c := chartAt F b
  let K : E → F := (c : Y → F) ∘ f
  let A := bookActualNativeTwoInChart Ω b
  obtain ⟨hKx,hK,hEq⟩ := book_actual_native_two_model_pullback_coordinates Ω f U hU hf x hx
    b (mem_chart_source F b)
  have hA : DifferentiableAt ℝ A (K x) :=
    ((hΩ b).contDiffAt (c.open_target.mem_nhds hKx)).differentiableAt (by simp)
  have hK2 : ContDiffAt ℝ 2 K x := contDiffAt_infty.1 hK 2
  have hD : bookActualRealTwoExterior A (K x) = 0 := hΩd b (K x) hKx
  have hE : bookActualRealTwoExterior (bookNativeTwoPullback (E:=E) (F:=F) f Ω) x =
      bookActualRealTwoExterior (fun z => (A (K z)).compContinuousLinearMap (fderiv ℝ K z)) x :=
    congrArg (alternatizeUncurryFin (𝕜:=ℝ) (E:=E) (F:=ℝ)) hEq.fderiv_eq
  rw [hE,book_actual_real_two_exterior_pullback hK2 hA,hD]
  ext v
  rfl

end ModelSource
end Cannas.ActualBookNearbyFree
