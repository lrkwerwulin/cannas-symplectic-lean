import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter27ActualLocalPullbackSmooth

/-! Global smoothness and closedness of the genuine coordinate
pullback in any degree, using public point-local naturality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeGlobalPullback
open Ch16LocalExteriorCalculus Ch27ActualPullback

variable {K E L M : Type} {k : ℕ}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace K L] [IsManifold 𝓘(ℝ,K) ∞ L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IK" => 𝓘(ℝ,K)
local notation "IE" => 𝓘(ℝ,E)

/-- The public point-local pullback applies after precomposing with
the actual chart inverse; the two pullbacks agree near each point. -/
theorem native_globalPullback_smooth (j : L → M) (hj : ContMDiff IK IE ∞ j)
    (etaA : Form E M k) (hs : etaA.IsSmooth) : (Form.pullback (E := K) j etaA).IsSmooth := by
  intro p y hy
  let c := chartAt K p
  let f : K → M := j ∘ c.symm
  have hc : ContMDiffOn IK IK ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf : ContMDiffOn IK IE ∞ f c.target := hj.comp_contMDiffOn hc
  have hEq : Form.inChart (Form.pullback (E := K) j etaA) p =ᶠ[𝓝 y]
      Form.pullback (E := K) f etaA := by
    filter_upwards [c.open_target.mem_nhds hy] with t ht
    have hd := mfderiv_comp (I := IK) (I' := IK) (I'' := IE) t
      (hj.mdifferentiableAt (by simp)) (((hc t ht).contMDiffAt
        (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp))
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (etaA (j (c.symm t))) (funext (fun a ↦ (DFunLike.congr_fun hd (v a)).symm))
  exact ((actual_local_pullback_contDiffAt etaA hs f c.open_target hf y hy).congr_of_eventuallyEq
    hEq).contDiffWithinAt

omit [IsManifold IE ∞ M] in
/-- Chart-closedness forces the native exterior derivative to vanish
pointwise. This direction needs no independent smoothness premise. -/
theorem native_exteriorDerivative_eq_zero_of_closed (etaA : Form E M k) (hc : etaA.IsClosed) :
    ∀ p : M, Form.exteriorDerivative etaA p = 0 := by
  intro p
  let c := chartAt E p
  change (extDerivWithin (Form.inChart etaA p) c.target (c p)).compContinuousLinearMap
    (mfderiv IE IE (c : M → E) p) = 0
  rw [hc p _ (c.map_source (mem_chart_source E p))]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem native_globalPullback_closed (j : L → M) (hj : ContMDiff IK IE ∞ j)
    (etaA : Form E M k) (hs : etaA.IsSmooth) (hc : etaA.IsClosed) :
    (Form.pullback (E := K) j etaA).IsClosed := by
  let Ω := Form.pullback (E := K) j etaA
  have hΩ : Ω.IsSmooth := native_globalPullback_smooth j hj etaA hs
  have hzero : Form.exteriorDerivative Ω = 0 := by
    funext p
    rw [exteriorDerivative_pullback_onOpen j isOpen_univ hj.contMDiffOn etaA hs p (mem_univ _),
      native_exteriorDerivative_eq_zero_of_closed etaA hc]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  intro p y hy
  rw [← exteriorDerivative_inChart Ω hΩ p y hy,hzero]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

#print axioms native_globalPullback_smooth
#print axioms native_exteriorDerivative_eq_zero_of_closed
#print axioms native_globalPullback_closed
end CannasHarness.Smooth.Ch24NativeGlobalPullback

