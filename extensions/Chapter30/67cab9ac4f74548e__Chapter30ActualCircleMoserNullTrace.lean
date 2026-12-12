import CannasHarness.Chapter30ActualCircleMoserNarrowFlow
import CannasHarness.Chapter30ActualNativeClosedSpacetimeForm
import CannasHarness.Chapter30ActualNativeNullHomotopyTransport

/-! The actual jointly smooth comparison flow supplies a genuine
native null homotopy for the closed spacetime form. No time-jet,
cutoff plateau, kernel or endpoint pullback is assumed in this
application of the already proved true homotopy formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow Ch27NativePullback

variable {δ ε c : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F] [T2Space Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "D" => (F×ℝ)×ℝ
local notation "IP" => 𝓘(ℝ,D)
local notation "IU" => ModelWithCorners.prod IP IR
local notation "N" => Z×nativeMomentInterval δ
local notation "S" => Z×nativeMomentInterval c
local notation "L" => N×ℝ
local notation "W" => S×ℝ

local instance (priority := 10) actualNullTraceBase (d : ℝ) : ChartedSpace (F×ℝ) (Z×nativeMomentInterval d) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval d)
local instance (priority := 10) actualNullTraceSpacetime (d : ℝ) :
    ChartedSpace D ((Z×nativeMomentInterval d)×ℝ) :=
  prodChartedSpace (F×ℝ) (Z×nativeMomentInterval d) ℝ ℝ
local instance actualNullTraceBaseMani (d : ℝ) : IsManifold IH ∞ (Z×nativeMomentInterval d) := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ (Z×nativeMomentInterval d) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance actualNullTraceSpacetimeMani (d : ℝ) :
    IsManifold IP ∞ ((Z×nativeMomentInterval d)×ℝ) := by
  have h : IsManifold IK ∞ ((Z×nativeMomentInterval d)×ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [FiniteDimensional ℝ F] [T2Space Z] in
def actualNativeCircleMoserFlatNarrowTrace
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W×ℝ) : W :=
  actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc ((q.1.1,0),Real.smoothTransition q.2)

omit [FiniteDimensional ℝ F] [T2Space Z] in
theorem actual_native_circle_moser_flat_narrow_trace_smooth
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) :
    ContMDiff IU IP ∞ (actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc) := by
  let J : W→W := fun p => (p.1,(0:ℝ))
  have hJ : ContMDiff IP IP ∞ J := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk contMDiff_const
  have hθ : ContMDiff IR IR ∞ Real.smoothTransition := Real.smoothTransition.contDiff.contMDiff
  exact (actual_native_circle_moser_narrow_eval_smooth φ Γ σ P t₀ h Φ hc hΦ).comp
    ((hJ.comp contMDiff_fst).prodMk (hθ.comp contMDiff_snd))

omit [FiniteDimensional ℝ F] [T2Space Z] in
theorem actual_native_circle_moser_flat_trace_original
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W) (r : ℝ) :
    actualNativeCircleMoserNarrowSpaceIncl hc (actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc (q,r)) =
      Φ.eval (actualNativeCircleMoserNarrowSpaceIncl hc (q.1,0),Real.smoothTransition r) :=
  actual_native_circle_moser_narrow_eval_incl φ Γ σ P t₀ h Φ hc _

omit [FiniteDimensional ℝ F] [T2Space Z] in
/-- The actual homotopy time jet is a multiple of the true
suspension vector, via the original all-time ODE. -/
theorem actual_native_moser_flat_trace_original_time_jet
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) (q : W) (r : ℝ) :
    let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
    let H := actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc
    let p := Φ.eval (J (q.1,0),Real.smoothTransition r)
    let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
    (show D from mfderiv IP IP J (H (q,r))
      ((show (D×ℝ)→L[ℝ] D from mfderiv IU IP H (q,r)) (0,1)))=
      deriv Real.smoothTransition r • (show D from V.atPoint p) := by
  dsimp only
  let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
  let H := actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc
  let a := Real.smoothTransition r
  let seed := J (q.1,0)
  let p := Φ.eval (seed,a)
  let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
  let T : (D×ℝ)→L[ℝ] D := mfderiv IU IP H (q,r)
  let C : D→L[ℝ] D := mfderiv IP IP J (H (q,r))
  let j : ℝ→W×ℝ := fun u => (q,u)
  let Rj := ContinuousLinearMap.inr ℝ D ℝ
  have hj : HasMFDerivAt IR IU j r Rj :=
    (hasMFDerivAt_const (I:=IR) (I':=IP) q r).prodMk (hasMFDerivAt_id (I:=IR) r)
  have hT : HasMFDerivAt IU IP H (q,r) T :=
    ((actual_native_circle_moser_flat_narrow_trace_smooth φ Γ σ P t₀ h Φ hc hΦ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hC : HasMFDerivAt IP IP J (H (q,r)) C :=
    ((actual_native_circle_moser_narrow_space_incl_smooth hc).mdifferentiableAt (by simp)).hasMFDerivAt
  have hMap := hC.comp r (hT.comp r hj)
  have hEq : J ∘ (H ∘ j)=fun u => Φ.eval (seed,Real.smoothTransition u) :=
    funext (actual_native_circle_moser_flat_trace_original φ Γ σ P t₀ h Φ hc q)
  change HasMFDerivAt IR IP (J ∘ (H ∘ j)) r (C.comp (T.comp Rj)) at hMap
  rw [hEq] at hMap
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hθ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition r) r :=
    (hCD.differentiable (by simp) r).hasDerivAt
  have hFr : HasFDerivAt Real.smoothTransition
      ((1:ℝ→L[ℝ] ℝ).smulRight (deriv Real.smoothTransition r)) r := hθ.hasFDerivAt
  have hPhi := (Φ.derivative seed a).comp r hFr.hasMFDerivAt
  have hD := congrArg (fun A : ℝ→L[ℝ] D => A 1) (hMap.mfderiv.symm.trans hPhi.mfderiv)
  let X : D := V.atPoint p
  let L₁ : ℝ→L[ℝ] D := (1:ℝ→L[ℝ] ℝ).smulRight X
  let L₂ : ℝ→L[ℝ] ℝ := (1:ℝ→L[ℝ] ℝ).smulRight (deriv Real.smoothTransition r)
  have hD₀ : (C.comp (T.comp Rj)) 1=(L₁.comp L₂) 1 := hD
  have h₂ : L₂ 1=deriv Real.smoothTransition r := by
    change (1:ℝ) • deriv Real.smoothTransition r=deriv Real.smoothTransition r
    exact one_smul _ _
  change C (T (0,1))=deriv Real.smoothTransition r • X
  calc
    C (T (0,1))=L₁ (L₂ 1) := hD₀
    _=L₁ (deriv Real.smoothTransition r) := congrArg L₁ h₂
    _=deriv Real.smoothTransition r • X := rfl

omit [T2Space Z] in
theorem actual_native_circle_moser_flat_trace_kernel
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (hcε : c≤ε/4)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) (q : W) (r : ℝ) (v : D) :
    let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
    let H := actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc
    let Ξ : Form D W 2 := Form.pullback J (actualNativeMoserSpacetimeForm σ P)
    Form.eval₂ Ξ (H (q,r)) ((show (D×ℝ)→L[ℝ] D from mfderiv IU IP H (q,r)) (0,1)) v=0 := by
  dsimp only
  let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
  let H := actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc
  let a := Real.smoothTransition r
  let p := Φ.eval (J (q.1,0),a)
  let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
  let A : Form D L 2 := actualNativeMoserSpacetimeForm σ P
  let C : D→L[ℝ] D := mfderiv IP IP J (H (q,r))
  let T : (D×ℝ)→L[ℝ] D := mfderiv IU IP H (q,r)
  have hp : J (H (q,r))=p := actual_native_circle_moser_flat_trace_original φ Γ σ P t₀ h Φ hc q r
  have ha : a∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hsm : |(p.1.2:ℝ)|≤ε/4 := by
    change |((Φ.eval (J (q.1,0),a)).1.2:ℝ)|≤ε/4
    rw [actual_native_circle_moser_complete_flow_preserves_moment φ Γ σ P t₀ h Φ]
    exact (abs_lt.mpr q.1.2.2).le.trans hcε
  have hj0 : (J (q.1,0)).2=(0:ℝ) := rfl
  have hjIn : (J (q.1,0)).2∈Ioo (-1/4:ℝ) (5/4) := by rw [hj0]; norm_num
  have hjTime : (J (q.1,0)).2+a∈Ioo (-1/4:ℝ) (5/4) := by
    rw [hj0,zero_add]
    exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hm : p.2=a := by
    have hc0 := actual_native_circle_moser_complete_flow_clock_translation φ Γ σ P t₀ h Φ
      (J (q.1,0)) ((abs_lt.mpr q.1.2.2).le.trans hcε) hjIn a hjTime
    change p.2=(J (q.1,0)).2+a at hc0
    rwa [hj0,zero_add] at hc0
  have ht : p.2∈Icc (-1:ℝ) 2 := ⟨by linarith [hm,ha.1],by linarith [hm,ha.2]⟩
  have ht' : p.2∈Icc (-1/4:ℝ) (5/4) := ⟨by linarith [hm,ha.1],by linarith [hm,ha.2]⟩
  have hε : |(p.1.2:ℝ)|<ε := by linarith [h.radius_pos]
  let Y := actualNativeOriginalRelativeMoserField Γ σ P p.2 p.1
  have hV : (show D from V.atPoint p)=(Y,1) := by
    change actualNativeCircleMoserWeight h.radius_pos p • ((Y,1):D)=(Y,1)
    rw [actual_native_circle_moser_weight_one h.radius_pos p hsm ht',one_smul]
  let B : D [⋀^Fin 2]→L[ℝ] ℝ := A p
  have hk : B ![(show D from V.atPoint p),C v]=0 := by
    rw [hV]
    exact actual_native_moser_spacetime_null_of_signed_equation Γ σ P h.primitive_smooth
      h.exact_native p.1 p.2 Y (h.field_sign p.2 ht p.1 hε) (h.field_zero_self_pair p.2 ht p.1 hε) (C v)
  have hJet : C (T (0,1))=deriv Real.smoothTransition r • (show D from V.atPoint p) :=
    actual_native_moser_flat_trace_original_time_jet φ Γ σ P t₀ h Φ hc hΦ q r
  rw [actual_native_form_eval₂_pullback]
  change (show D [⋀^Fin 2]→L[ℝ] ℝ from A (J (H (q,r)))) ![C (T (0,1)),C v]=0
  rw [hJet,hp]
  change B ![deriv Real.smoothTransition r • (show D from V.atPoint p),C v]=0
  rw [← nativePairContraction_eval,map_smul,smul_apply,nativePairContraction_eval,hk,smul_zero]

omit [T2Space Z] in
theorem actual_native_circle_moser_flat_trace_endpoints
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (hcε : c≤ε/4)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) :
    let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
    let H := actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc
    let Ξ : Form D W 2 := Form.pullback J (actualNativeMoserSpacetimeForm σ P)
    (Form.pullback (fun q : W => H (q,(1:ℝ))) Ξ : Form D W 2)=
      Form.pullback (fun q : W => H (q,(0:ℝ))) Ξ := by
  dsimp only
  let J := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
  let A : Form D L 2 := actualNativeMoserSpacetimeForm σ P
  have ha := actual_native_moser_spacetime_smooth_closed σ h.model_smooth h.model_closed P h.primitive_smooth
  have hj : ContMDiff IP IP ∞ J := actual_native_circle_moser_narrow_space_incl_smooth (Z:=Z) (F:=F) hc
  exact actual_native_closed_two_form_null_homotopy_transport
    (actualNativeCircleMoserFlatNarrowTrace φ Γ σ P t₀ h Φ hc)
    (actual_native_circle_moser_flat_narrow_trace_smooth φ Γ σ P t₀ h Φ hc hΦ)
    (Form.pullback J A) (native_pullback_smooth J hj A ha.1) (native_pullback_closed J hj A ha.1 ha.2)
    (actual_native_circle_moser_flat_trace_kernel φ Γ σ P t₀ h Φ hc hcε hΦ)

#print axioms actual_native_circle_moser_flat_narrow_trace_smooth
#print axioms actual_native_moser_flat_trace_original_time_jet
#print axioms actual_native_circle_moser_flat_trace_kernel
#print axioms actual_native_circle_moser_flat_trace_endpoints
end CannasHarness.Smooth.Ch30ActualCircleCoupling
