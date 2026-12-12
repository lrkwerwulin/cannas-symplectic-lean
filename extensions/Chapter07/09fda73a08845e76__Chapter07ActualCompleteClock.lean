import CannasHarness.CodexAIGCChapter06GrayTimeCutoff
import CannasHarness.Chapter18NativeLocalFlowGermRepair
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07ActualCompleteClock
open Ch06GrayTimeCutoff Ch06CompactFlowUniformization Ch06SuspendedFlowReadout
open Ch18NativeLocalFlowGermRepair
local notation "IR" => 𝓘(ℝ,ℝ)

theorem clock_smooth : ContDiff ℝ ∞ clockCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem clock_eq_one {t : ℝ} (ht : t∈Ioo (-1 : ℝ) 2) : clockCutoff t=1 := by
  unfold clockCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [ht.2]),one_mul]

theorem clock_zero {t : ℝ} (ht : t∉Icc (-2 : ℝ) 3) : clockCutoff t=0 := by
  unfold clockCutoff
  by_cases h : t< -2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),zero_mul]
  · have h' : 3<t := lt_of_not_ge (fun hz=>ht ⟨le_of_not_gt h,hz⟩)
    have h3 : 3-t≤0 := by linarith only [h']
    rw [Real.smoothTransition.zero_of_nonpos h3,mul_zero]

theorem clock_native_smooth : ContMDiff IR (IR).tangent ∞
    (fun t : ℝ=>(⟨t,clockCutoff t⟩ : TangentBundle IR ℝ)) := by
  change ContMDiff IR (IR).tangent ∞
    ((tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).symm ∘ fun t : ℝ=>(t,clockCutoff t))
  apply (tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).symm.contMDiff.comp
  rw [←modelWithCornersSelf_prod]
  exact (contDiff_id.prodMk clock_smooth).contMDiff

/-- The scalar cutoff clock flow is ACTUALLY constructed by the native
ODE solver and compact-support globalization, not supplied. -/
theorem exists_actual_complete_clock :
    ∃ C : Isotopy ℝ ℝ,
      (∀ u : ℝ,IsMIntegralCurve (I := IR) (fun t=>C.atTime t u) clockCutoff) ∧
      ∀ s t u : ℝ,C.atTime (s+t) u=C.atTime s (C.atTime t u) := by
  let V : SmoothVectorField ℝ ℝ := ⟨clockCutoff,clock_native_smooth⟩
  exact globalSmoothFlow_of_compactSupport clockCutoff (clock_native_smooth.of_le (by simp))
    (Icc (-2 : ℝ) 3) isCompact_Icc (fun _ ht=>clock_zero ht)
    (fun u=>exists_localFlowGerm V u)

theorem clock_flow_stationary (C : Isotopy ℝ ℝ)
    (hC : ∀ u : ℝ,IsMIntegralCurve (I := IR) (fun t=>C.atTime t u) clockCutoff)
    (u : ℝ) (hu : u∉Icc (-2 : ℝ) 3) (s : ℝ) : C.atTime s u=u := by
  have hConst := isMIntegralCurve_const (I := IR) (clock_zero hu)
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (clock_native_smooth.of_le (by simp)) (hC u) hConst (C.starts u)
  exact congrFun heq s

theorem clock_flow_from_zero_real (C : Isotopy ℝ ℝ)
    (hC : ∀ u : ℝ,IsMIntegralCurve (I := IR) (fun t=>C.atTime t u) clockCutoff)
    (t : ℝ) (ht : t∈Ioo (-1 : ℝ) 2) : C.atTime t 0=t := by
  have hId : IsMIntegralCurveOn (I := IR) (id : ℝ→ℝ) clockCutoff (Ioo (-1 : ℝ) 2) := by
    intro s hs
    have h := (hasMFDerivAt_id (I := IR) (x := s)).hasMFDerivWithinAt (s := Ioo (-1 : ℝ) 2)
    apply h.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change (show ℝ from a)=(show ℝ from a)*clockCutoff s
    rw [clock_eq_one hs,mul_one]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ)∈Ioo (-1 : ℝ) 2 from ⟨by norm_num,by norm_num⟩)
    (clock_native_smooth.of_le (by simp)) ((hC 0).isMIntegralCurveOn (Ioo (-1 : ℝ) 2)) hId
    (C.starts 0) ht

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

omit [IsManifold IE ∞ M] in
/-- At a genuine all-time zero of the spatial field, the actual product
trajectory is the complete clock trajectory with spatial point fixed. -/
theorem clock_product_curve (C : Isotopy ℝ ℝ)
    (hC : ∀ u : ℝ,IsMIntegralCurve (I := IR) (fun t=>C.atTime t u) clockCutoff)
    (W : ℝ→(x : M)→TangentSpace IE x) (x : M) (hx : ∀ t : ℝ,W t x=0) (u : ℝ) :
    IsMIntegralCurve (I := IP) (fun s : ℝ=>(C.atTime s u,x)) (suspended clockCutoff W) := by
  intro s
  have hconst : HasMFDerivAt IR IE (fun _ : ℝ=>x) s 0 := hasMFDerivAt_const x s
  have h := (hC u s).prodMk hconst
  rw [←modelWithCornersSelf_prod] at h
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ((show ℝ from a)•clockCutoff (C.atTime s u),(0 : E))=
    ((show ℝ from a)•clockCutoff (C.atTime s u),(show ℝ from a)•(show E from W (C.atTime s u) x))
  rw [hx (C.atTime s u),smul_zero]

omit [IsManifold IE ∞ M] in
theorem clock_background_smooth (C : Isotopy ℝ ℝ) :
    ContMDiff ((IR).prod IP) IP ∞
      (fun q : ℝ×(ℝ×M)=>(C.atTime q.1 q.2.1,q.2.2)) := by
  rw [modelWithCornersSelf_prod]
  have hJ : ContMDiff ((IR).prod ((IR).prod IE)) ((IR).prod IR) ∞
      (fun q : ℝ×(ℝ×M)=>(q.2.1,q.1)) :=
    contMDiff_snd.fst.prodMk contMDiff_fst
  exact (C.smooth.comp hJ).prodMk contMDiff_snd.snd

#print axioms clock_eq_one
#print axioms clock_zero
#print axioms clock_native_smooth
#print axioms exists_actual_complete_clock
#print axioms clock_flow_stationary
#print axioms clock_flow_from_zero_real
#print axioms clock_product_curve
#print axioms clock_background_smooth
end CannasHarness.Smooth.Ch07ActualCompleteClock
