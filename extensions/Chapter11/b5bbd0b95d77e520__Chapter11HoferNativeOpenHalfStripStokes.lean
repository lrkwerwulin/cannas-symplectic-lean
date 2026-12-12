import CannasHarness.Chapter11HoferNativePeriodicStripFlux
import CannasHarness.Chapter11HoferNativeFiniteHalfCylinderTails
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! True localized Stokes on positive periodic strips. The actual
native form is unchanged on a neighborhood of the closed rectangle.
Only its coefficient section is cut off; the manifold map need not
extend smoothly across the open half-plane boundary. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_open_halfPlane_oneForm_period_stokes (B : PlaneOneCoefficients)
    (hB : ContDiffOn ℝ ∞ B hoferOpenHalfPlane)
    (s₀ s₁ : ℝ) (h₀ : 0<s₀) (hs : s₀≤s₁)
    (hseam : ∀ s>0, nativePlaneCoefficient B domainS (s,1)=nativePlaneCoefficient B domainS (s,0)) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1),
       Form.eval₂ (Form.exteriorDerivative B) z domainS domainT ∂(volume.prod volume)) =
      ∫ t in (0:ℝ)..1,
        nativePlaneCoefficient B domainT (s₁,t)-nativePlaneCoefficient B domainT (s₀,t) := by
  let c := (s₀+s₁)/2
  let b : ContDiffBump c := ⟨(s₁-s₀)/2+s₀/4,(s₁-s₀)/2+s₀/2,by linarith,by linarith⟩
  let B' : PlaneOneCoefficients := fun z=>b z.1 • B z
  have hb : ContDiff ℝ ∞ (fun z : P=>b z.1) := b.contDiff.comp contDiff_fst
  have hb0 (s : ℝ) (h : s<s₀/2) : b s=0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    dsimp [b,c]
    have hneg := neg_le_abs (s-(s₀+s₁)/2)
    linarith
  have B'cont : ContDiff ℝ ∞ B' := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : 0<z.1
    · have hz' : z∈hoferOpenHalfPlane := ⟨hz,mem_univ _⟩
      exact hb.contDiffAt.smul ((hB z hz').contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz'))
    · have H : {w : P | w.1<s₀/2}∈𝓝 z :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (lt_of_le_of_lt (le_of_not_gt hz) (half_pos h₀))
      exact (contDiffAt_const (c:=(0 : P [⋀^Fin 1]→L[ℝ]ℝ))).congr_of_eventuallyEq
        (mem_of_superset H (fun w hw=>by change b w.1 • B w=0; rw [hb0 _ hw,zero_smul]))
  have heq {z : P} (hz : z.1∈Icc s₀ s₁) : B'=ᶠ[𝓝 z] B := by
    have hball : z.1∈Metric.ball c b.rIn := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [b,c]
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have he0 := (b.eventuallyEq_one_of_mem_ball hball).comp_tendsto continuous_fst.continuousAt
    exact he0.mono (fun w hw=>by change b w.1 • B w=B w; change b w.1=1 at hw; rw [hw,one_smul])
  have hSeam' (s : ℝ) : nativePlaneCoefficient B' domainS (s,1)=nativePlaneCoefficient B' domainS (s,0) := by
    by_cases hs' : 0<s
    · have h := hseam s hs'
      change B (s,1) ![domainS]=B (s,0) ![domainS] at h
      change (b s • B (s,1)) ![domainS]=(b s • B (s,0)) ![domainS]
      simpa only [ContinuousAlternatingMap.smul_apply] using congrArg (fun x : ℝ=>b s • x) h
    · have h := hb0 s ((le_of_not_gt hs').trans_lt (half_pos h₀))
      change (b s • B (s,1)) ![domainS]=(b s • B (s,0)) ![domainS]
      simp [h]
  have hd {z : P} (hz : z.1∈Icc s₀ s₁) :
      Form.exteriorDerivative B' z=Form.exteriorDerivative B z := by
    rw [exteriorDerivative_model,exteriorDerivative_model]
    unfold extDeriv
    rw [(heq hz).fderiv_eq (𝕜:=ℝ)]
  have hSt := actual_plane_period_strip_stokes B' B'cont s₀ s₁ hs hSeam'
  have hI :
      (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1),
        Form.eval₂ (Form.exteriorDerivative B') z domainS domainT ∂(volume.prod volume)) =
       ∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1),
        Form.eval₂ (Form.exteriorDerivative B) z domainS domainT ∂(volume.prod volume) := by
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) (fun z hz=>?_ )
    change Form.exteriorDerivative B' z ![domainS,domainT]=Form.exteriorDerivative B z ![domainS,domainT]
    rw [hd (Ioc_subset_Icc_self hz.1)]
  rw [hI] at hSt
  refine hSt.trans (intervalIntegral.integral_congr (fun t _=>?_))
  change B' (s₁,t) ![domainT]-B' (s₀,t) ![domainT]=B (s₁,t) ![domainT]-B (s₀,t) ![domainT]
  rw [(heq (right_mem_Icc.mpr hs : (s₁,t).1∈Icc s₀ s₁)).eq_of_nhds,
    (heq (left_mem_Icc.mpr hs : (s₀,t).1∈Icc s₀ s₁)).eq_of_nhds]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private theorem cutoff_pullback_halfPlane_smoothOn
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane)
    (a : P→ℝ) (ha : ContDiffOn ℝ ∞ a hoferOpenHalfPlane) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (show PlaneOneCoefficients from actualCutoffPullback α u a φ) hoferOpenHalfPlane := by
  intro z hz
  have hB := actual_local_pullback_contDiffAt α hα u hoferOpenHalfPlane_isOpen hu z hz
  exact (hφ.contDiffAt.comp z ((ha z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz))).smul
    hB |>.contDiffWithinAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem native_open_slice_horizontal_derivative (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane) (s t : ℝ) (hs : 0<s) :
    (show ℝ→L[ℝ]E from mfderiv IR IE (fun r=>u (r,t)) s) (1:ℝ) =
      (show P→L[ℝ]E from mfderiv IP IE u (s,t)) domainS := by
  let l : ℝ→P := fun r=>(r,t)
  let L : ℝ→L[ℝ]ℝ := 1
  let D : P→L[ℝ]E := mfderiv IP IE u (s,t)
  let F : ℝ→L[ℝ]E := mfderiv IR IE (u∘l) s
  have hl : HasDerivAt l domainS s := (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  let Dl : ℝ→L[ℝ]P := mfderiv IR IP l s
  have hlD : Dl=L.smulRight domainS := hl.hasFDerivAt.hasMFDerivAt.mfderiv
  have hz : (s,t)∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
  have hDu := (hu (s,t) hz).contMDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)
  have hF : F=D.comp (L.smulRight domainS) := by
    have h := mfderiv_comp s (hDu.mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt
    change F=D.comp Dl at h
    exact h.trans (congrArg (fun A : ℝ→L[ℝ]P=>D.comp A) hlD)
  change F 1=D domainS
  rw [hF,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    show L 1=1 from rfl,one_smul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_cutoff_open_strip_seam_coefficients_match
    (α : Form E M 1) (u : P→M) (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane)
    (a : P→ℝ) (φ : ℝ→ℝ)
    (huSeam : ∀ s>0,u (s,1)=u (s,0)) (haSeam : ∀ s>0,φ (a (s,1))=φ (a (s,0)))
    (s : ℝ) (hs : 0<s) :
    nativePlaneCoefficient (actualCutoffPullback α u a φ) domainS (s,1) =
      nativePlaneCoefficient (actualCutoffPullback α u a φ) domainS (s,0) := by
  have hE : (fun r : ℝ=>u (r,1))=ᶠ[𝓝 s](fun r : ℝ=>u (r,0)) :=
    mem_of_superset (Ioi_mem_nhds hs) (fun r hr=>huSeam r hr)
  have hF := hE.mfderiv_eq (I:=IR) (I':=IE)
  have hD := congrArg (fun A : ℝ→L[ℝ]E=>A 1) hF
  rw [native_open_slice_horizontal_derivative u hu s 1 hs,
    native_open_slice_horizontal_derivative u hu s 0 hs] at hD
  rw [actual_cutoff_plane_coefficient_eval,actual_cutoff_plane_coefficient_eval,haSeam s hs]
  exact congrArg ((φ (a (s,0))) * ·)
    (congrArg₂ (fun p : M=>fun v : E=>Form.eval₁ α p v) (huSeam s hs) hD)

theorem actual_hofer_open_cutoff_end_flux_continuous_slice
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane) (a : P→ℝ)
    (ha : ContDiffOn ℝ ∞ a hoferOpenHalfPlane) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (s : ℝ) (hs : 0<s) :
    Continuous (fun t : ℝ=>nativePlaneCoefficient (actualCutoffPullback α u a φ) domainT (s,t)) := by
  have hC := (cutoff_pullback_halfPlane_smoothOn α hα u hu a ha φ hφ).continuousOn
  have hB := hC.comp_continuous (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  change Continuous (fun t : ℝ=>actualCutoffPullback α u a φ (s,t) ![domainT])
  exact hB.eval_const ![domainT]

/-- Actual weighted contact flux across a positive periodic half-strip, with
only local smoothness on the positive half-plane required. -/
theorem actual_hofer_open_cutoff_strip_boundary_flux
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane) (a : P→ℝ)
    (ha : ContDiffOn ℝ ∞ a hoferOpenHalfPlane) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (huSeam : ∀ s>0,u (s,1)=u (s,0)) (haSeam : ∀ s>0,φ (a (s,1))=φ (a (s,0)))
    (s₀ s₁ : ℝ) (h₀ : 0<s₀) (hs : s₀≤s₁) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1), actualHoferDensity α u a φ z ∂(volume.prod volume)) =
      nativeCutoffEndFlux α u a φ s₁ - nativeCutoffEndFlux α u a φ s₀ := by
  have hSt := actual_open_halfPlane_oneForm_period_stokes (actualCutoffPullback α u a φ)
    (cutoff_pullback_halfPlane_smoothOn α hα u hu a ha φ hφ) s₀ s₁ h₀ hs
    (actual_cutoff_open_strip_seam_coefficients_match α u hu a φ huSeam haSeam)
  have hcont := actual_hofer_open_cutoff_end_flux_continuous_slice α hα u hu a ha φ hφ
  rw [intervalIntegral.integral_sub ((hcont s₁ (h₀.trans_le hs)).intervalIntegrable 0 1)
    ((hcont s₀ h₀).intervalIntegrable 0 1)] at hSt
  exact hSt

#print axioms actual_open_halfPlane_oneForm_period_stokes
#print axioms actual_cutoff_open_strip_seam_coefficients_match
#print axioms actual_hofer_open_cutoff_end_flux_continuous_slice
#print axioms actual_hofer_open_cutoff_strip_boundary_flux
end CannasHarness.Smooth.Ch11HoferEnergy
