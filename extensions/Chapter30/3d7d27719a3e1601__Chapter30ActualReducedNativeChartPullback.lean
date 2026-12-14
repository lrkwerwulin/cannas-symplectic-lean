import CannasHarness.Chapter30ActualReducedCoefficientSmoothCalculus
import CannasHarness.Chapter30ActualFixedOrbitProjectionCalculus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Native degree-two coordinate pullback on the actual chart
domains. The local model map is the actual map in the target
chart, and the formula holds on a real neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology
open scoped ContDiff Manifold

section Native
variable {E F H X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace H Z]

/-- Pointwise pullback composition for genuine differentiable germs.
The maps need not be differentiable outside their relevant open
coordinate domains. -/
theorem book_actual_native_two_pullback_comp_at
    (f : X → Y) (g : Y → Z) (Ω : BookNativeTwoForm H Z) (x : X)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,H) g (f x)) :
    bookNativeTwoPullback (E:=E) (F:=H) (g ∘ f) Ω x =
      bookNativeTwoPullback (E:=E) (F:=F) f (bookNativeTwoPullback (E:=F) (F:=H) g Ω) x := by
  ext u
  rw [bookNativeTwoPullback,bookNativeTwoPullback,bookNativeTwoPullback,mfderiv_comp x hg hf]
  rfl

theorem book_actual_native_two_pullback_congr_germ
    (f g : X → Y) (Ω : BookNativeTwoForm F Y) (x : X) (h : f =ᶠ[𝓝 x] g) :
    bookNativeTwoPullback (E:=E) (F:=F) f Ω x = bookNativeTwoPullback (E:=E) (F:=F) g Ω x := by
  unfold bookNativeTwoPullback
  rw [h.eq_of_nhds,h.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,F))]

variable (Ω : BookNativeTwoForm F Y) (b : Y)

/-- The actual coordinate coefficient is the original tensor
pulled back by the native chart inverse; the two axes retain
their order. -/
def bookActualNativeTwoInChart : F → (F [⋀^Fin 2]→L[ℝ] ℝ) :=
  bookNativeTwoPullback (E:=F) (F:=F) ((chartAt F b).symm : F → Y) Ω

/-- The full alternating coefficient on every actual chart target
is smooth. This does not demand smoothness of the untrivialized
array of mfderiv tangent representatives. -/
def BookNativeTwoSmoothInCharts : Prop :=
  ∀ q : Y, ContDiffOn ℝ ∞ (bookActualNativeTwoInChart Ω q) (chartAt F q).target

end Native

section ModelSource
variable {E F Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- On a genuine neighborhood where the given smooth map lands
in its actual chart, the native pullback is the real Euclidean
coefficient composed with the Fréchet derivative in that chart. -/
theorem book_actual_native_two_model_pullback_coordinates
    (Ω : BookNativeTwoForm F Y) (f : E → Y) (U : Set E) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U)
    (x : E) (hx : x ∈ U) (b : Y) (hb : f x ∈ (chartAt F b).source) :
    let c := chartAt F b
    let K := (c : Y → F) ∘ f
    K x ∈ c.target ∧ ContDiffAt ℝ ∞ K x ∧
      bookNativeTwoPullback (E:=E) (F:=F) f Ω =ᶠ[𝓝 x] fun z =>
        (bookActualNativeTwoInChart Ω b (K z)).compContinuousLinearMap (fderiv ℝ K z) := by
  let c := chartAt F b
  let K : E → F := (c : Y → F) ∘ f
  have hf0 := (hf x hx).contMDiffAt (hU.mem_nhds hx)
  have hC0 := (contMDiffOn_chart (I:=𝓘(ℝ,F)) (n:=∞) (x:=b)).contMDiffAt (c.open_source.mem_nhds hb)
  refine ⟨c.map_source hb,(hC0.comp x hf0).contDiffAt,?_⟩
  have hxV : f ⁻¹' c.source ∈ 𝓝 x :=
    hf0.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hb)
  filter_upwards [hU.mem_nhds hx,hxV] with z hz hz'
  have hzF := (hf z hz).contMDiffAt (hU.mem_nhds hz)
  have hzC := (contMDiffOn_chart (I:=𝓘(ℝ,F)) (n:=∞) (x:=b)).contMDiffAt
    (c.open_source.mem_nhds hz')
  have hzK : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ K z := hzC.comp z hzF
  have hCInv := (contMDiffOn_chart_symm (I:=𝓘(ℝ,F)) (n:=∞) (x:=b)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hz'))
  have hEq : ((c.symm : F → Y) ∘ K) =ᶠ[𝓝 z] f := by
    filter_upwards [hzF.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz')] with a ha
    exact c.left_inv ha
  calc
    bookNativeTwoPullback (E:=E) (F:=F) f Ω z =
        bookNativeTwoPullback (E:=E) (F:=F) ((c.symm : F → Y) ∘ K) Ω z :=
      (book_actual_native_two_pullback_congr_germ _ _ Ω z hEq).symm
    _ = bookNativeTwoPullback (E:=E) (F:=F) K (bookActualNativeTwoInChart Ω b) z :=
      book_actual_native_two_pullback_comp_at K (c.symm : F → Y) Ω z
        (hzK.mdifferentiableAt (by simp)) (hCInv.mdifferentiableAt (by simp))
    _ = _ := by rw [bookNativeTwoPullback,mfderiv_eq_fderiv]

theorem book_actual_native_two_model_pullback_smooth_at
    (Ω : BookNativeTwoForm F Y) (hΩ : BookNativeTwoSmoothInCharts Ω)
    (f : E → Y) (U : Set E) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U) (x : E) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (bookNativeTwoPullback (E:=E) (F:=F) f Ω) x := by
  let b := f x
  let c := chartAt F b
  let K : E → F := (c : Y → F) ∘ f
  obtain ⟨hKx,hK,hEq⟩ := book_actual_native_two_model_pullback_coordinates Ω f U hU hf x hx
    b (mem_chart_source F b)
  have hA : ContDiffAt ℝ ∞ ((bookActualNativeTwoInChart Ω b) ∘ K) x :=
    ((hΩ b).contDiffAt (c.open_target.mem_nhds hKx)).comp x hK
  have hJ : ContDiffAt ℝ ∞ (fderiv ℝ K) x := hK.fderiv_right (by simp)
  exact (book_actual_reduced_coeff_pullback_contDiffAt hA hJ).congr_of_eventuallyEq hEq

end ModelSource
end Cannas.ActualBookNearbyFree
