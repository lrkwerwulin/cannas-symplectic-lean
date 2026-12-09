import CannasHarness.CodexAIGCChapter29NativeHirzebruchIntrinsicForm

/-! The exact globally glued reduced tensor is intrinsically
smooth, closed and nondegenerate on the installed Mathlib
Hirzebruch manifold. Hence it is a native SymplecticForm. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "V" => HirzPivotParams
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "K[" c "]" => NativeRegularDiskChart.modelSpace c
local notation "I[" c "]" => 𝓘(ℝ,K[c])

private theorem hirzIntrinsicChart_germ (n : ℕ) (p : HirzQuotient n) (u : V)
    (hu : u ∈ (chartAt V p).target) :
    ∃ (c : HirzReducedChart n) (f : V → K[c]), ContDiffAt ℝ ∞ f u ∧ f u ∈ c.model.disk ∧
      (hirzIntrinsicReducedForm n).inChart p =ᶠ[𝓝 u]
        fun w ↦ (hirzReducedCoefficients n c (f w)).compContinuousLinearMap (fderiv ℝ f w) := by
  let e := chartAt V p
  let q := e.symm u
  obtain ⟨c,hc⟩ := hirzReductionCover_point n q
  let f := hirzReductionDiskRead n c ∘ e.symm
  have hE : ContMDiffAt Iₚ Iₚ ∞ e.symm u :=
    ((contMDiffOn_chart_symm (I := Iₚ) (n := ∞) (x := p)) u hu).contMDiffAt
      (e.open_target.mem_nhds hu)
  have hR : ContMDiffAt Iₚ I[c] ∞ (hirzReductionDiskRead n c) q :=
    ((hirzReductionDiskRead_contMDiffOn n c _ hc).contMDiffAt
      ((hirzReducedChartTarget_open n c).mem_nhds hc))
  have hf : ContDiffAt ℝ ∞ f u := (hR.comp u hE).contDiffAt
  refine ⟨c,f,hf,hirzReductionDiskRead_mem n c q hc,?_⟩
  have hNear : ∀ᶠ w in 𝓝 u, e.symm w ∈ hirzReducedChartTarget n c :=
    hE.continuousAt.eventually_mem ((hirzReducedChartTarget_open n c).mem_nhds hc)
  filter_upwards [hNear,e.open_target.mem_nhds hu] with w hw hwt
  have hF := ((hirzReductionDiskRead_contMDiffOn n c _ hw).contMDiffAt
    ((hirzReducedChartTarget_open n c).mem_nhds hw)).mdifferentiableAt (by simp)
  have hG := ((contMDiffOn_chart_symm (I := Iₚ) (n := ∞) (x := p) w hwt).contMDiffAt
    (e.open_target.mem_nhds hwt)).mdifferentiableAt (by simp)
  let J := mfderiv Iₚ Iₚ e.symm w
  have hD : fderiv ℝ f w = (hirzReductionReadDiff n c (e.symm w)).comp J := by
    have h := mfderiv_comp w hF hG
    rw [mfderiv_eq_fderiv] at h
    exact h
  change (hirzIntrinsicReducedForm n (e.symm w)).compContinuousLinearMap J = _
  rw [hirzIntrinsicReducedForm_eq_local n c _ hw,hD]
  ext v
  rfl

theorem hirzIntrinsicReducedForm_smooth (n : ℕ) : (hirzIntrinsicReducedForm n).IsSmooth := by
  intro p u hu
  obtain ⟨c,f,hf,hu',he⟩ := hirzIntrinsicChart_germ n p u hu
  have hB : ContDiffAt ℝ ∞ (hirzReducedCoefficients n c) (f u) :=
    ((hirzNativeReducedFamily n).smooth c _ hu').contDiffAt (c.model.disk_open.mem_nhds hu')
  have hn : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  exact ((nativeAlt₂_comp_contDiffAt (hB.comp u hf) (hf.fderiv_right hn)).congr_of_eventuallyEq
    he).contDiffWithinAt

theorem hirzIntrinsicReducedForm_closed (n : ℕ) : (hirzIntrinsicReducedForm n).IsClosed := by
  intro p u hu
  obtain ⟨c,f,hf,hu',he⟩ := hirzIntrinsicChart_germ n p u hu
  let B := hirzReducedCoefficients n c
  have hB : ContDiffAt ℝ ∞ B (f u) :=
    ((hirzNativeReducedFamily n).smooth c _ hu').contDiffAt (c.model.disk_open.mem_nhds hu')
  have hf₂ : ContDiffAt ℝ 2 f u := hf.of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hN := extDeriv_pullback (hB.differentiableAt (by simp)) hf₂ (by simp)
  have hQ : extDerivWithin ((hirzIntrinsicReducedForm n).inChart p) (chartAt V p).target u =
      extDeriv ((hirzIntrinsicReducedForm n).inChart p) u := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds ((chartAt V p).open_target.mem_nhds hu)]
  have h₀ : extDerivWithin B c.model.disk (f u) = extDeriv B (f u) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.model.disk_open.mem_nhds hu')]
  have hzero : extDerivWithin B c.model.disk (f u) = 0 :=
    (hirzNativeReducedFamily n).closed c (f u) hu'
  rw [hQ,he.extDeriv_eq,hN,← h₀,hzero]
  rfl

theorem hirzIntrinsicReducedForm_nondegenerate (n : ℕ) :
    (hirzIntrinsicReducedForm n).IsNondegenerate := by
  intro q v hv
  obtain ⟨c,hc⟩ := hirzReductionCover_point n q
  let u := hirzReductionDiskRead n c q
  let D := hirzReductionReadDiff n c q
  let F := hirzReductionExtDiff n c u
  have hu : u ∈ c.model.disk := hirzReductionDiskRead_mem n c q hc
  have hq : hirzReductionDiskExtension n c u = q := hirzReductionExtension_read n c q hc
  have hL := hirzReductionDerivative_left n c u hu
  rw [hq] at hL
  have hL' : D.comp F = ContinuousLinearMap.id ℝ K[c] := hL
  let b := (hirzNativeReducedFamily n).coefficients c
  have hD : D v = 0 := by
    apply (hirzNativeReducedFamily n).nondegenerate c ⟨u,hu⟩ (D v)
    intro w
    have h := hv (F w)
    unfold Form.eval₂ at h
    rw [hirzIntrinsicReducedForm_eq_local n c q hc] at h
    have hvec : (D ∘ ![v,F w]) = ![D v,w] := by
      funext i
      fin_cases i
      · rfl
      · exact congrArg (fun T : K[c] →L[ℝ] K[c] ↦ T w) hL'
    change hirzReducedCoefficients n c u (D ∘ ![v,F w]) = 0 at h
    rw [hvec] at h
    have he : hirzReducedCoefficients n c u = b ⟨u,hu⟩ :=
      c.extendTwoCoefficients_apply b u hu
    rwa [he] at h
  have hR : F.comp D = ContinuousLinearMap.id ℝ V :=
    hirzReductionDerivative_right n c q hc
  have h := congrArg (fun T : V →L[ℝ] V ↦ T v) hR
  change F (D v) = v at h
  rw [hD,map_zero] at h
  exact h.symm

/-- The actual native symplectic manifold reduction on the exact
original Hirzebruch carrier. Its disk pullback theorem fixes the
form independently of the proof's chart choice. -/
def hirzIntrinsicReducedSymplectic (n : ℕ) : SymplecticForm V (HirzQuotient n) where
  form := hirzIntrinsicReducedForm n
  isSymplectic := ⟨hirzIntrinsicReducedForm_smooth n,hirzIntrinsicReducedForm_closed n,
    hirzIntrinsicReducedForm_nondegenerate n⟩

end CannasHarness.Delzant.Ch29Hirzebruch
