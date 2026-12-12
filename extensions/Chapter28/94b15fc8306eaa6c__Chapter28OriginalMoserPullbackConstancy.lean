import CannasHarness.Chapter28NativeMoserCancellation
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual native symplectic pullback constancy on the whole two-sided
unit-time window, including both original endpoints. Every input to
Cartan cancellation is derived from the original constructed package. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalMoserPullbackConstancy
open CannasHarness.Smooth
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28AlternatingPrimitiveBridge
open CannasHarness.Chapter28InvariantRadialPrimitive
open CannasHarness.Chapter28NativeInvariantMoserField
open CannasHarness.Chapter28OriginalInvariantMoserPackage
open CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Chapter28OriginalEquivariantMoserFlow
open CannasHarness.Chapter28ActualFlowTwoFormVariation
open CannasHarness.Chapter28NativeMoserCancellation
open CannasHarness.Smooth.Ch10GrayCoordinateVariationRepair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Literal affine path of actual native alternating forms. -/
def pencilForm (W : E → Alt2) (q : ℝ × E) : Alt2 := (1-q.1) • W 0 + q.1 • W q.2

@[simp] theorem twoToBilin_pencilForm (W : E → Alt2) (q : ℝ × E) :
    twoToBilin (pencilForm W q) = pencilFlat W q := by
  simp only [pencilForm,pencilFlat,map_add,map_smul]

theorem pencilForm_smooth {U : Set E} (W : E → Alt2) (hW : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (pencilForm W) (univ ×ˢ U) := by
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ W q.2) (univ ×ˢ U) :=
    hW.comp contDiff_snd.contDiffOn (fun q (hq : q ∈ univ ×ˢ U) ↦ hq.2)
  exact ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul contDiffOn_const).add
    (contDiff_fst.contDiffOn.smul hB)

theorem pencilForm_closed (W : E → Alt2) (t : ℝ) (y : E)
    (hW : DifferentiableAt ℝ W y) (hc : extDeriv W y = 0) :
    extDeriv (fun z : E ↦ pencilForm W (t,z)) y = 0 := by
  change extDeriv ((1-t) • (fun _ : E ↦ W 0) + t • W) y = 0
  have h0 : DifferentiableAt ℝ ((1-t) • (fun _ : E ↦ W 0)) y := differentiableAt_const ((1-t) • W 0)
  have hz : extDeriv (fun _ : E ↦ W 0) y = 0 := by
    rw [extDeriv]
    erw [fderiv_const_apply (𝕜 := ℝ) (x := y) (W 0)]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [extDeriv_add h0 (hW.const_smul t),
    extDeriv_smul,extDeriv_smul,hc,hz]
  simp

/-- Actual time derivative of the literal pencil, with no assumed
path-derivative or Lie derivative formula. -/
theorem pencilFlat_time_pair (W : E → Alt2) (t : ℝ) (y a b : E)
    (hP : DifferentiableAt ℝ (pencilFlat W) (t,y)) :
    fderiv ℝ (pencilFlat W) (t,y) (1,0) a b =
      twoToBilin (W y) a b - twoToBilin (W 0) a b := by
  have hI : HasDerivAt (fun s : ℝ ↦ (s,y)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hD : HasDerivAt (fun s : ℝ ↦ pencilFlat W (s,y))
      (fderiv ℝ (pencilFlat W) (t,y) (1,0)) t :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × E) (E := BilinearForm E)
      (l := pencilFlat W) (l' := fderiv ℝ (pencilFlat W) (t,y)) (f := fun s : ℝ ↦ (s,y)) t hP.hasFDerivAt hI
  have hEval : HasDerivAt (fun s : ℝ ↦ pencilFlat W (s,y) a b)
      (fderiv ℝ (pencilFlat W) (t,y) (1,0) a b) t := by
    simpa only [map_zero,add_zero,add_apply,zero_apply] using
      (hD.clm_apply (hasDerivAt_const t a)).clm_apply (hasDerivAt_const t b)
  have hScalar := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (twoToBilin (W 0) a b)).add
    ((hasDerivAt_id t).mul_const (twoToBilin (W y) a b))
  have hS : HasDerivAt (fun s : ℝ ↦ pencilFlat W (s,y) a b)
      (twoToBilin (W y) a b - twoToBilin (W 0) a b) t := by
    have he : (fun s : ℝ ↦ pencilFlat W (s,y) a b) =
        (fun s : ℝ ↦ (1-s)*twoToBilin (W 0) a b + s*twoToBilin (W y) a b) := by
      funext s
      simp [pencilFlat,smul_apply,add_apply,smul_eq_mul]
    rw [he]
    simpa [sub_eq_add_neg,add_comm] using! hScalar
  exact hEval.unique hS

section Original
variable {D G : Type} {E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Genuine native evaluated pullback has derivative ZERO, from the
actual constructed primitive and actual integrated Moser field. No
pullback constancy or variational identity is a further hypothesis. -/
theorem actual_original_moser_pullback_hasDerivAt_zero
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (C : ActualOriginalEquivariantMoserFlow ψ η p hp)
    {t : ℝ} (ht : t ∈ openWindow) {x : E} (hx : x ∈ C.localFlow.domain) (a b : E) :
    HasDerivAt (fun s : ℝ ↦ actualTwoFormPullback C.localFlow (pencilForm (modelCoefficient C.package.model)) s x ![a,b])
      0 t := by
  let P := C.package
  let W := modelCoefficient P.model
  let X := nativeMoserVector W
  let y := actualTimeMap C.localFlow (t,x)
  have hy : y ∈ P.domain := actualTimeMap_stays C.localFlow t ht x hx
  have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htReg : t ∈ Icc (-1 : ℝ) 2 := ⟨ht'.1.le,ht'.2.le⟩
  have hW : ContDiffOn ℝ ∞ W P.domain := P.model.coefficient_smooth.mono P.subset_chart
  have hWy := ((hW y hy).contDiffAt (P.domain_open.mem_nhds hy)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (pencilForm W) (t,y) :=
    (((pencilForm_smooth W hW) (t,y) ⟨mem_univ _,hy⟩).contDiffAt
      ((isOpen_univ.prod P.domain_open).mem_nhds ⟨mem_univ _,hy⟩)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ X (t,y) :=
    ((P.vector_smooth (t,y) ⟨ht',hy⟩).contDiffAt
      ((isOpen_Ioo.prod P.domain_open).mem_nhds ⟨ht',hy⟩)).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ (invariantPrimitive W) y :=
    ((P.primitive_smooth y hy).contDiffAt (P.domain_open.mem_nhds hy)).differentiableAt (by simp)
  have hClosed : extDeriv (fun z : E ↦ pencilForm W (t,z)) y = 0 :=
    pencilForm_closed W t y hWy (P.model.coefficient_closed y (P.subset_chart hy))
  have hContraction : (fun z : E ↦ twoToBilin (pencilForm W (t,z)) (X (t,z))) =ᶠ[𝓝 y]
      fun z ↦ -invariantPrimitive W z := by
    filter_upwards [P.domain_open.mem_nhds hy] with z hz
    rw [twoToBilin_pencilForm]
    exact nativeMoserVector_equation W (t,z) (P.regular (t,z) ⟨htReg,hz⟩)
  have hBeq : (fun z : ℝ × E ↦ twoToBilin (pencilForm W z)) = pencilFlat W :=
    funext (twoToBilin_pencilForm W)
  have hP : DifferentiableAt ℝ (pencilFlat W) (t,y) :=
    (((pencilFlat_smooth W hW) (t,y) ⟨mem_univ _,hy⟩).contDiffAt
      ((isOpen_univ.prod P.domain_open).mem_nhds ⟨mem_univ _,hy⟩)).differentiableAt (by simp)
  have hTime (u v : E) : fderiv ℝ (fun z : ℝ × E ↦ twoToBilin (pencilForm W z)) (t,y) (1,0) u v =
      fderiv ℝ (invariantPrimitive W) y u v - fderiv ℝ (invariantPrimitive W) y v u := by
    rw [hBeq,pencilFlat_time_pair W t y u v hP]
    simpa only [twoToBilin_apply] using (P.primitive_exterior y hy u v).symm
  have H := actual_native_twoForm_pullback_hasDerivAt C.localFlow (pencilForm W) ht hx hA hX a b
  have hCancel := actual_moser_cancellation (pencilForm W) (invariantPrimitive W) X t y hA hα hX
    hClosed hContraction hTime (dx (actualTimeMap C.localFlow) (t,x) a)
    (dx (actualTimeMap C.localFlow) (t,x) b)
  exact H.congr_deriv hCancel

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Actual native symplectic transport, including both original unit
endpoints, not merely its formal infinitesimal contraction equation. -/
theorem actual_original_moser_pullback_constant
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (C : ActualOriginalEquivariantMoserFlow ψ η p hp)
    {t : ℝ} (ht : t ∈ openWindow) {x : E} (hx : x ∈ C.localFlow.domain) (a b : E) :
    actualTwoFormPullback C.localFlow (pencilForm (modelCoefficient C.package.model)) t x ![a,b] =
      modelCoefficient C.package.model 0 ![a,b] := by
  let f : ℝ → ℝ := fun s ↦ actualTwoFormPullback C.localFlow (pencilForm (modelCoefficient C.package.model)) s x ![a,b]
  have hDer (s : ℝ) (hs : s ∈ openWindow) : HasDerivAt f 0 s :=
    actual_original_moser_pullback_hasDerivAt_zero C hs hx a b
  have he : f t = f 0 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1/4 : ℝ) (5/4)).isPreconnected
    (fun s hs ↦ (hDer s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hDer s hs).deriv) ht (show (0 : ℝ) ∈ openWindow from ⟨by norm_num,by norm_num⟩)
  change actualTwoFormPullback C.localFlow (pencilForm (modelCoefficient C.package.model)) t x ![a,b] = f 0 at he
  rw [he]
  dsimp only [f]
  rw [actualTwoFormPullback_pair,
    dx_eq_slice (actualTimeMap C.localFlow) (actualTimeMap_smooth C.localFlow),
    dx_eq_slice (actualTimeMap C.localFlow) (actualTimeMap_smooth C.localFlow)]
  have hId : (fun y : E ↦ actualTimeMap C.localFlow (0,y)) = id :=
    funext (actualTimeMap_initial C.localFlow)
  rw [hId,fderiv_id]
  simp [pencilForm,actualTimeMap_initial,twoToBilin_apply]
end Original
end CannasHarness.Chapter28OriginalMoserPullbackConstancy
