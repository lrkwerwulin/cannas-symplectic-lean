import CannasHarness.Chapter06NativeHomotopyAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch06RelativePoincareComplete
open Ch06RelativeHomotopy Ch06NativeHomotopyCharts Ch06NativeHomotopyAssembly
open Ch06CylinderCalculus Ch10GrayNativeAtlasRepair Ch06PullbackCalculus Ch06NativeCartan
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local notation "IMR" => ModelWithCorners.prod IE IR
variable {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem homotopy_slice_derivative (H : M×ℝ → M) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ)) {q : M} (hq : q∈U) (t : ℝ) :
    (show E →L[ℝ] E from mfderiv IE IE (fun x : M => H (x,t)) q)=
      (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H (q,t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hJ : MDifferentiableAt IE IMR (fun x : M => (x,t)) q :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h := mfderiv_comp q ((homotopy_smoothAt H hU hH hq t).mdifferentiableAt (by simp)) hJ
  rw [mfderiv_prod_left] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem endpoint_one (H : M×ℝ → M) (w : Form E M (k+1)) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (hOne : ∀ q∈U, H (q,1)=q) (p : M) {y : E} (hy : y∈chartPatch (E := E) p U) :
    cylinderHorizontal (chartPullback H w p) 1 y=w.inChart p y := by
  let q := (chartAt E p).symm y
  have hEq : (fun x : M => H (x,1)) =ᶠ[𝓝 q] (id : M → M) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy.2) (fun x hx => hOne x hx)
  have hd' : (show E →L[ℝ] E from mfderiv IE IE (fun x : M => H (x,1)) q)=
      ContinuousLinearMap.id ℝ E := by
    have hh := hEq.mfderiv_eq (I := IE) (I' := IE)
    rw [mfderiv_id] at hh
    exact hh
  have hd := (homotopy_slice_derivative H hU hH (q := q) hy.2 1).symm.trans hd'
  apply ContinuousAlternatingMap.ext
  intro vs
  change w (H (q,1)) (fun i => (show (ℝ×E) →L[ℝ] E from
      mfderiv IP IE (chartHomotopy (E := E) H p) (1,y)) (0,vs i))=
    w q (fun i => chartInverseDerivative p y (vs i))
  rw [hOne q hy.2]
  apply congrArg (w q)
  funext i
  exact (chartHomotopy_space H hU hH p 1 hy (vs i)).trans
    (congrArg (fun L : E →L[ℝ] E => L (chartInverseDerivative p y (vs i))) hd)

omit [FiniteDimensional ℝ E] in
theorem endpoint_zero (S : ClosedSubmanifold F N E M) (H : M×ℝ → M) (r : M → N)
    (w : Form E M (k+1)) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ)) (hr : ContMDiffOn IE IF ∞ r U)
    (hZero : ∀ q∈U, H (q,0)=S.inclusion (r q))
    (hRestr : (Form.pullback (E := F) (F := E) S.inclusion w : Form F N (k+1))=0)
    (p : M) {y : E} (hy : y∈chartPatch (E := E) p U) :
    cylinderHorizontal (chartPullback H w p) 0 y=0 := by
  let q := (chartAt E p).symm y
  have hEq : (fun x : M => H (x,0)) =ᶠ[𝓝 q] (S.inclusion ∘ r) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy.2) (fun x hx => hZero x hx)
  have hS : ContMDiff IF IE ∞ S.inclusion := S.closedEmbedding.1.1
  have hrAt := (hr q hy.2).contMDiffAt (hU.mem_nhds hy.2)
  have hd' : (show E →L[ℝ] E from mfderiv IE IE (fun x : M => H (x,0)) q)=
      (show F →L[ℝ] E from mfderiv IF IE S.inclusion (r q)).comp
        (show E →L[ℝ] F from mfderiv IE IF r q) :=
    (hEq.mfderiv_eq (I := IE) (I' := IE)).trans
      (mfderiv_comp q (hS.mdifferentiableAt (by simp)) (hrAt.mdifferentiableAt (by simp)))
  have hd := (homotopy_slice_derivative H hU hH (q := q) hy.2 0).symm.trans hd'
  apply ContinuousAlternatingMap.ext
  intro vs
  calc
    (cylinderHorizontal (chartPullback H w p) 0 y) vs=
        (Form.pullback (E := F) (F := E) S.inclusion w) (r q)
          (fun i => (show E →L[ℝ] F from mfderiv IE IF r q) (chartInverseDerivative p y (vs i))) := by
      change w (H (q,0)) (fun i => (show (ℝ×E) →L[ℝ] E from
          mfderiv IP IE (chartHomotopy (E := E) H p) (0,y)) (0,vs i))=
        w (S.inclusion (r q)) (fun i => (show F →L[ℝ] E from mfderiv IF IE S.inclusion (r q))
          ((show E →L[ℝ] F from mfderiv IE IF r q) (chartInverseDerivative p y (vs i))))
      rw [hZero q hy.2]
      apply congrArg (w (S.inclusion (r q)))
      funext i
      exact (chartHomotopy_space H hU hH p 0 hy (vs i)).trans
        (congrArg (fun L : E →L[ℝ] E => L (chartInverseDerivative p y (vs i))) hd)
    _=0 := by rw [hRestr]; rfl

/-- The actual intrinsic integral primitive has exterior derivative w
on U, not merely in one chart or modulo an unproved overlap equation. -/
theorem nativePrimitive_exterior (S : ClosedSubmanifold F N E M) {U : Set M} (hU : IsOpen U)
    (C : OpenTimeContraction S U) (w : Form E M (k+1)) (hw : Form.IsSmoothOn w U)
    (hc : ∀ x∈U, w.exteriorDerivative x=0)
    (hRestr : (Form.pullback (E := F) (F := E) S.inclusion w : Form F N (k+1))=0)
    (p : M) (hp : p∈U) :
    (nativePrimitive C.homotopy w).exteriorDerivative p=w p := by
  let y := chartAt E p p
  have hy : y∈chartPatch (E := E) p U := chartPatch_base p hp
  have hEq : (nativePrimitive C.homotopy w).inChart p =ᶠ[𝓝 y] chartPrimitive C.homotopy w p := by
    filter_upwards [(chartPatch_open p hU).mem_nhds hy] with z hz
    exact nativePrimitive_inChart C.homotopy w hU C.homotopy_smooth C.stays hw p hz
  rw [exterior_at_base,hEq.extDeriv_eq,
    chartPrimitive_exterior C.homotopy w hU C.homotopy_smooth C.stays hw hc p hy,
    endpoint_one C.homotopy w hU C.homotopy_smooth C.at_one p hy,
    endpoint_zero S C.homotopy C.retraction w hU C.homotopy_smooth C.retraction_smooth
      C.at_zero hRestr p hy,sub_zero]
  exact inChart_base w p

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Fixing a point for every time kills the time tangent itself,
hence the ENTIRE ambient k-form fibre of the primitive at that point. -/
theorem nativePrimitive_zero_on_fixed (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U) (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (p : M) (hp : p∈U) (hFixed : ∀ t : ℝ, H (p,t)=p) :
    nativePrimitive H w p=0 := by
  have hI (t : ℝ) : nativeIntegrand H w p t=0 := by
    have hJ : MDifferentiableAt IR IMR (fun s : ℝ => (p,s)) t :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := mfderiv_comp t ((homotopy_smoothAt H hU hH hp t).mdifferentiableAt (by simp)) hJ
    rw [mfderiv_prod_right] at h
    have hConst : H ∘ Prod.mk p=(fun _ : ℝ => p) := funext hFixed
    rw [hConst,mfderiv_const] at h
    have hVelocity : (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H (p,t)) (0,1)=0 :=
      (congrArg (fun L : ℝ →L[ℝ] E => L 1) h).symm
    unfold nativeIntegrand
    dsimp only
    rw [hVelocity]
    apply ContinuousAlternatingMap.ext
    intro vs
    simp
  change (∫ t in (0 : ℝ)..1, nativeIntegrand H w p t)=0
  simp only [hI,intervalIntegral.integral_zero]

/-- Exact native archived Proposition6.8 for EVERY positive degree,
using ONLY the original actual closed-strip contraction, local smoothness,
native closedness and zero restriction. No primitive, variation identity
or stronger open-time homotopy is left as an extra premise. -/
theorem proposition_6_8 (S : ClosedSubmanifold F N E M) (U : Set M)
    (w : Form E M (k+1)) : relativePoincareStatement S U w := by
  intro hR hw hc hRestr
  let C : OpenTimeContraction S U := Classical.choice (exists_open_time_contraction S hR)
  refine ⟨nativePrimitive C.homotopy w,?_,?_,?_⟩
  · exact nativePrimitive_smoothOn C.homotopy w hR.1 C.homotopy_smooth C.stays hw
  · intro p hp
    exact nativePrimitive_exterior S hR.1 C w hw hc hRestr p hp
  · intro q
    exact nativePrimitive_zero_on_fixed C.homotopy w hR.1 C.homotopy_smooth
      (S.inclusion q) (hR.2.1 (mem_range_self q)) (C.fixes q)

#print axioms endpoint_one
#print axioms endpoint_zero
#print axioms nativePrimitive_exterior
#print axioms nativePrimitive_zero_on_fixed
#print axioms proposition_6_8
end CannasHarness.Smooth.Ch06RelativePoincareComplete
