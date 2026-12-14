import CannasHarness.Chapter24ActualFirstLevelForm
import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter27ActualLocalPullbackSmooth

/-! Smoothness and closedness on the literal first-level atlas, using
exact native exterior naturality already verified in local coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelForm

open Ch16LocalExteriorCalculus Ch27ActualPullback

section Pullback
variable {K E L M : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace K L] [IsManifold 𝓘(ℝ,K) ∞ L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem native_pullback_smooth_closed (j : L → M)
    (hj : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ j) (ωA : Form E M 2)
    (hs : ωA.IsSmooth) (hc : ωA.IsClosed) :
    (Form.pullback (E := K) j ωA).IsSmooth ∧ (Form.pullback (E := K) j ωA).IsClosed := by
  let Ω := Form.pullback (E := K) j ωA
  have hchart (p : L) (y : K) (hy : y ∈ (chartAt K p).target) :
      Form.inChart Ω p y = Form.pullback (E := K) (j ∘ (chartAt K p).symm) ωA y := by
    let c := chartAt K p
    have hc₁ : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ c.symm c.target := contMDiffOn_chart_symm
    have hd := mfderiv_comp (I := 𝓘(ℝ,K)) (I' := 𝓘(ℝ,K)) (I'' := 𝓘(ℝ,E)) y
      (hj.mdifferentiableAt (by simp)) (((hc₁ y hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
    apply ContinuousAlternatingMap.ext
    intro vs
    change (ωA (j (c.symm y))) (fun i ↦
      mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) j (c.symm y) (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) c.symm y (vs i))) =
      (ωA (j (c.symm y))) (fun i ↦ mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) (j ∘ c.symm) y (vs i))
    exact congrArg (ωA (j (c.symm y))) (funext (fun i ↦ (DFunLike.congr_fun hd (vs i)).symm))
  have hzero (q : M) : Form.exteriorDerivative ωA q = 0 := by
    let e := chartAt E q
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e : M → E) q
    have hz : extDerivWithin (Form.inChart ωA q) e.target (e q) = 0 :=
      hc q _ (e.map_source (mem_chart_source E q))
    change (extDerivWithin (Form.inChart ωA q) e.target (e q)).compContinuousLinearMap D = 0
    rw [hz]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  have hU : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ j (univ : Set L) := hj.contMDiffOn
  constructor
  · intro p y hy
    let c := chartAt K p
    let f : K → M := j ∘ c.symm
    have hf : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ f c.target :=
      hU.comp contMDiffOn_chart_symm (fun _ _ ↦ mem_univ _)
    have hAt := actual_local_pullback_contDiffAt ωA hs f c.open_target hf y hy
    have hEq : Form.inChart Ω p =ᶠ[𝓝 y] Form.pullback (E := K) f ωA :=
      Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy) (hchart p)
    exact (hAt.congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro p y hy
    let c := chartAt K p
    let f : K → M := j ∘ c.symm
    have hf : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ f c.target :=
      hU.comp contMDiffOn_chart_symm (fun _ _ ↦ mem_univ _)
    have hEq : Form.inChart Ω p =ᶠ[𝓝 y] Form.pullback (E := K) f ωA :=
      Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy) (hchart p)
    have he := exteriorDerivative_pullback_onOpen f c.open_target hf ωA hs y hy
    rw [exteriorDerivative_model,hzero] at he
    change extDerivWithin (Form.inChart Ω p) c.target y = 0
    have hyN := c.open_target.mem_nhds hy
    unfold extDerivWithin
    rw [fderivWithin_of_mem_nhds hyN]
    change extDeriv (Form.inChart Ω p) y = 0
    rw [hEq.extDeriv_eq,he]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl

end Pullback

open Ch24ActualFirstLevel Ch24ActualOpenLevel Ch24NativeMomentRestriction Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

/-- Actual smooth closed two-form before quotienting. This
does not assert its nondegeneracy on the total first level. -/
theorem actual_firstLevel_form_smooth_closed :
    letI := actualFirstWindowLevelAtlas ψ w μ hm N hi
    let Ω := actualFirstLevelForm ψ w μ hm N hi
    Ω.IsSmooth ∧ Ω.IsClosed := by
  letI := actualFirstWindowLevelAtlas ψ w μ hm N hi
  let geo := actual_firstWindowLevel_geometry ψ w μ hm N hi
  letI : IsManifold 𝓘(ℝ,ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)) ∞
      (NativeFirstWindowLevel (C := C) ψ w μ hm N) := geo.1
  exact native_pullback_smooth_closed
    (actualOpenLevelInclusion (actualFirstWindowOpen ψ w μ hm) (restrictedMoment (C := C) N.subtype μ) 0)
    geo.2.2.1 w.form w.isSymplectic.1 w.isSymplectic.2.1

#print axioms actual_firstLevel_form_smooth_closed
end CannasHarness.Smooth.Ch24ActualFirstLevelForm

