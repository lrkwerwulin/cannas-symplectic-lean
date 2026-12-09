import CannasHarness.CodexAIGCChapter30NativeIFTInvariantCoefficientExtension
import CannasHarness.CodexAIGCChapter30NativeIFTConnectionGluing
import CannasHarness.CodexAIGCChapter30NativeWeightedPrimitiveGluing

/-! Literal differential transport on the actual computed charts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter Metric
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {a : NativeCircleAction E M} {p : M}
  {m : ℕ} {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

theorem chart_derivative_rightInverse {z : Model (m+1)} (hz : z ∈ C.chart.target) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model (m+1)) C.chart (C.chart.symm z) : E →L[ℝ] Model (m+1)).comp
      (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,E) C.chart.symm z) =
      ContinuousLinearMap.id ℝ (Model (m+1)) := by
  let H := Model (m+1)
  let x := C.chart.symm z
  have hx : x ∈ C.chart.source := C.chart.map_target hz
  have hnear : C.chart ∘ C.chart.symm =ᶠ[𝓝 z] (id : H → H) := by
    filter_upwards [C.chart.open_target.mem_nhds hz] with y hy
    exact C.chart.right_inv hy
  have hr := mfderiv_comp z
    (((C.smooth x hx).contMDiffAt (C.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    (((C.smooth_inv z hz).contMDiffAt (C.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  exact hr.symm.trans ((hnear.mfderiv_eq (I := 𝓘(ℝ,H)) (I' := 𝓘(ℝ,H))).trans (mfderiv_id))

variable [T2Space M]

theorem movingTarget_derivative (x : C.movingDomain) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model (m+1)) C.movingTarget x : E →L[ℝ] Model (m+1)) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model (m+1)) C.chart x.val.val := by
  let J := 𝓘(ℝ,E)
  let H := Model (m+1)
  let K := 𝓘(ℝ,H)
  let f := C.movingTarget
  let j : C.movingDomain → a.movingLocus := Subtype.val
  let i : a.movingLocus → M := Subtype.val
  let u : Moving C.weights → H := Subtype.val
  have hj : ContMDiff J J ∞ j := contMDiff_subtype_val
  have hi : ContMDiff J J ∞ i := contMDiff_subtype_val
  have hu : ContMDiff K K ∞ u := contMDiff_subtype_val
  have hf : ContMDiff J K ∞ f := C.movingTarget_smooth
  have hc := ((C.smooth x.val.val x.property).contMDiffAt
    (C.chart.open_source.mem_nhds x.property)).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp x ((hu (f x)).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp x hc (((hi.comp hj) x).mdifferentiableAt (by simp))
  have h₃ := mfderiv_comp x ((hi (j x)).mdifferentiableAt (by simp)) ((hj x).mdifferentiableAt (by simp))
  have he : u ∘ f = C.chart ∘ (i ∘ j) := rfl
  rw [he] at h₁
  have H' := h₁.symm.trans h₂
  change (show H →L[ℝ] H from mfderiv K K u (f x)).comp
      (show E →L[ℝ] H from mfderiv J K f x) =
    (show E →L[ℝ] H from mfderiv J K C.chart x.val.val).comp
      (show E →L[ℝ] E from mfderiv J J (i ∘ j) x) at H'
  rw [h₃,nativeOpenInclusion_mfderiv,nativeOpenInclusion_mfderiv,nativeOpenInclusion_mfderiv,
    id_comp] at H'
  change (mfderiv J K f x : E →L[ℝ] H) =
    (mfderiv J K C.chart x.val.val : E →L[ℝ] H).comp
      ((ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E)) at H'
  exact H'.trans (by rfl)

theorem inverse_moving {z : Model (m+1)} (hz : z ∈ C.chart.target) (hn : z ≠ 0) :
    C.chart.symm z ∈ a.movingLocus := by
  intro h
  apply hn
  apply (blockAction_fixed_iff_zero C.weights C.nonzero_weights _).mp
  intro g
  have he := C.equivariant g (C.chart.symm z) (C.chart.map_target hz)
  rw [h g,C.chart.right_inv hz] at he
  exact he.symm

omit [T2Space M] in
theorem inverse_zero : C.chart.symm (0 : Model (m+1)) = p := by
  rw [← C.center_zero,C.chart.left_inv C.center_mem]

/-- A comparison of true forms on the moving chart pushes to the
actual inverse IFT pullback. At the center both literal zero extensions
are zero, rather than assigned a noncanonical primitive value. -/
theorem inverse_zeroExtension_matches {k : ℕ}
    (B : Form E a.movingLocus k) (V : Form (Model (m+1)) (Moving C.weights) k)
    {z : Model (m+1)} (hz : z ∈ C.chart.target)
    (hm : ∀ x : C.movingDomain, x.val.val = C.chart.symm z →
      Form.pullback (E := E) (Subtype.val : C.movingDomain → a.movingLocus) B x =
        Form.pullback (E := E) C.movingTarget V x) :
    Form.pullback (E := Model (m+1)) C.chart.symm (nativeOpenFormExtend a.movingLocus B) z =
      nativeOpenFormExtend (Moving C.weights) V z := by
  let H := Model (m+1)
  let J := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,H)
  let D : H →L[ℝ] E := mfderiv K J C.chart.symm z
  by_cases hn : z = 0
  · subst z
    have hp : C.chart.symm (0 : H) ∉ a.movingLocus := by
      rw [C.inverse_zero]
      exact fun h => h C.center_fixed
    have hy : (0 : H) ∉ Moving C.weights := fun h => h
      ((blockAction_fixed_iff_zero C.weights C.nonzero_weights _).mpr rfl)
    change (show NativeAlt E k from nativeOpenFormExtend a.movingLocus B (C.chart.symm 0)).compContinuousLinearMap
      (mfderiv K J C.chart.symm (0 : H)) = nativeOpenFormExtend (Moving C.weights) V 0
    rw [nativeOpenFormExtend_off _ _ hp,nativeOpenFormExtend_off _ _ hy]
    rfl
  · let x : a.movingLocus := ⟨C.chart.symm z,C.inverse_moving hz hn⟩
    let w : C.movingDomain := ⟨x,C.chart.map_target hz⟩
    let u := C.movingTarget w
    let A : E →L[ℝ] H := mfderiv J K C.chart w.val.val
    have hu : u.val = z := C.chart.right_inv hz
    have HE : A.comp D = ContinuousLinearMap.id ℝ H := C.chart_derivative_rightInverse hz
    have h := hm w rfl
    rw [nativeOpenPullback_eval] at h
    change B x = (show NativeAlt H k from V u).compContinuousLinearMap
      (mfderiv J K C.movingTarget w) at h
    rw [C.movingTarget_derivative] at h
    change B x = (V u).compContinuousLinearMap A at h
    change (show NativeAlt E k from nativeOpenFormExtend a.movingLocus B x.val).compContinuousLinearMap D =
      nativeOpenFormExtend (Moving C.weights) V z
    rw [nativeOpenFormExtend_apply,← hu,nativeOpenFormExtend_apply,h]
    apply ContinuousAlternatingMap.ext
    intro v
    change V u (fun i => A (D (v i))) = V u v
    have H' : (fun i => A (D (v i))) = v := funext fun i => DFunLike.congr_fun HE (v i)
    rw [H']

/-- True comparison of original coefficients on the moving chart.
The only input is equality of the model extension to the original
inverse pullback at the specified point, not any derivative identity
for the extension. -/
theorem moving_originalCoefficients_match [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ} (A : nativeInvariantSmoothForms a k)
    (W : nativeInvariantSmoothForms (blockAction C.weights) k) (x : C.movingDomain)
    (hW : W.val (C.movingTarget x).val =
      Form.pullback (E := Model (m+1)) C.chart.symm A.val (C.chart x.val.val)) :
    Form.pullback (E := E) (Subtype.val : C.movingDomain → a.movingLocus)
        (a.movingRestrict A).val x =
      Form.pullback (E := E) C.movingTarget ((blockAction C.weights).movingRestrict W).val x := by
  let H := Model (m+1)
  let J := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,H)
  let z := C.chart x.val.val
  let L : E →L[ℝ] H := mfderiv J K C.chart x.val.val
  let D : H →L[ℝ] E := mfderiv K J C.chart.symm z
  have hz : z ∈ C.chart.target := C.chart.map_source x.property
  have hi : C.chart.symm z = x.val.val := C.chart.left_inv x.property
  have Hder : D.comp L = ContinuousLinearMap.id ℝ E := by
    have hh : C.chart.symm ∘ C.chart =ᶠ[𝓝 x.val.val] (id : M → M) := by
      filter_upwards [C.chart.open_source.mem_nhds x.property] with y hy
      exact C.chart.left_inv hy
    have hs := mfderiv_comp x.val.val
      (((C.smooth_inv z hz).contMDiffAt (C.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
      (((C.smooth _ x.property).contMDiffAt (C.chart.open_source.mem_nhds x.property)).mdifferentiableAt (by simp))
    exact hs.symm.trans ((hh.mfderiv_eq (I := J) (I' := J)).trans mfderiv_id)
  rw [nativeOpenPullback_eval]
  change Form.pullback (E := E) (Subtype.val : a.movingLocus → M) A.val x.val =
    (show NativeAlt H k from Form.pullback (E := H) (Subtype.val : Moving C.weights → H)
      W.val (C.movingTarget x)).compContinuousLinearMap (mfderiv J K C.movingTarget x)
  rw [nativeOpenPullback_eval,nativeOpenPullback_eval,C.movingTarget_derivative,hW]
  change A.val x.val.val = ((show NativeAlt E k from A.val (C.chart.symm z)).compContinuousLinearMap D).compContinuousLinearMap L
  rw [hi]
  apply ContinuousAlternatingMap.ext
  intro v
  change A.val x.val.val v = A.val x.val.val (fun i => D (L (v i)))
  have H' : (fun i => D (L (v i))) = v := funext fun i => DFunLike.congr_fun Hder (v i)
  rw [H']

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart
