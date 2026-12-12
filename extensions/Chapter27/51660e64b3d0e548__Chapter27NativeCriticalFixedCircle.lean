import CannasHarness.Chapter27NativeMomentCriticalComponents
import Mathlib.Topology.LocallyConstant.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27GeneralConvexity

section ZeroMap
variable {D X E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A native smooth manifold-valued map with genuine zero derivative is
locally constant. Both actual source AND target charts are controlled;
no embedding of M or separating-functions hypothesis is used. -/
theorem native_zero_derivative_locallyConstant (f : X → M)
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f)
    (hz : ∀ x : X, (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f x) = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_exists_open f).mpr
  intro x
  let c := chartAt D x
  let e := chartAt E (f x)
  let y := c x
  have hx : x ∈ c.source := mem_chart_source D x
  have hy : y ∈ c.target := c.map_source hx
  have he : f x ∈ e.source := mem_chart_source E (f x)
  have hc := mdifferentiable_chart (I := 𝓘(ℝ,D)) x
  have hd := mdifferentiable_chart (I := 𝓘(ℝ,E)) (f x)
  have hcy : c.symm y = x := c.left_inv hx
  have hcont : ContinuousAt (f ∘ c.symm) y :=
    hf.continuous.continuousAt.comp (hc.mdifferentiableAt_symm hy).continuousAt
  have hmem : e.source ∈ 𝓝 (f (c.symm y)) := by
    simpa only [hcy] using e.open_source.mem_nhds he
  have hW : c.target ∩ (f ∘ c.symm) ⁻¹' e.source ∈ 𝓝 y :=
    inter_mem (c.open_target.mem_nhds hy) (hcont hmem)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hW
  let V := Metric.ball y r
  let U := c.source ∩ c ⁻¹' V
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hxU : x ∈ U := ⟨hx,Metric.mem_ball_self hr⟩
  let F : D → E := e ∘ f ∘ c.symm
  have hF (z : D) (hzV : z ∈ V) : HasFDerivAt F (0 : D →L[ℝ] E) z := by
    have hzW := hrsub hzV
    let A : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f (c.symm z)
    let B : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c.symm z
    let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (f (c.symm z))
    have hraw := (hd.mdifferentiableAt hzW.2).hasMFDerivAt.comp z
      ((hf.mdifferentiableAt (x := c.symm z) (by simp)).hasMFDerivAt.comp z
        (hc.mdifferentiableAt_symm hzW.1).hasMFDerivAt)
    have hraw' : HasFDerivAt F (C.comp (A.comp B)) z := hraw.hasFDerivAt
    apply hraw'.congr_fderiv
    have hA : A = 0 := hz (c.symm z)
    rw [hA,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  refine ⟨U,hU,hxU,?_⟩
  intro v hv
  have hfv : F (c v) = F y :=
    (convex_ball y r).is_const_of_fderivWithin_eq_zero
      (fun z hzV => (hF z hzV).differentiableAt.differentiableWithinAt)
      (fun z hzV => (hF z hzV).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hzV)) hv.2 (Metric.mem_ball_self hr)
  have hvW := hrsub hv.2
  have hfvsource : f v ∈ e.source := by
    have hfvsource' : f (c.symm (c v)) ∈ e.source := hvW.2
    simpa only [c.left_inv hv.1] using hfvsource'
  apply e.injOn hfvsource he
  change e (f (c.symm (c v))) = e (f (c.symm y)) at hfv
  simpa only [c.left_inv hv.1,hcy] using hfv

#print axioms native_zero_derivative_locallyConstant
end ZeroMap

section Fixed
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def leftTranslationNative (g : G) : G ≃ₘ⟮𝓘(ℝ,D),𝓘(ℝ,D)⟯ G where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- Full infinitesimal fixation at the identity propagates to the
actual whole connected group, without a dense-flow or torsion premise. -/
theorem fixed_of_all_fundamental_zero [PreconnectedSpace G]
    (ψ : SmoothAction D G E M) (p : M)
    (hp : ∀ X : D, ψ.fundamental X p = 0) :
    ∀ g : G, ψ.action g p = p := by
  let O : G → M := fun g => ψ.action g p
  have hO : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hunit : (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O 1) = 0 := by
    apply ContinuousLinearMap.ext
    exact hp
  have hzero (g : G) : (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O g) = 0 := by
    let L := leftTranslationNative (D := D) g
    let A : M → M := fun q => ψ.action g q
    have hA : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have he : O ∘ L = A ∘ O := funext (fun h => ψ.mul g h p)
    have hleft := mfderiv_comp (1 : G)
      (hO.mdifferentiableAt (x := L 1) (by simp))
      (L.contMDiff_toFun.mdifferentiableAt (by simp))
    have hright := mfderiv_comp (1 : G)
      (hA.mdifferentiableAt (x := O 1) (by simp)) (hO.mdifferentiableAt (by simp))
    let T : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O g
    let dL : D ≃L[ℝ] D := L.mfderivToContinuousLinearEquiv (by simp) 1
    have hsame := congrArg (fun F : G → M =>
      (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) F 1)) he
    have hleft' : (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (O ∘ L) 1) =
        (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O (L 1)).comp
          dL.toContinuousLinearMap := hleft
    have hright' : (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (A ∘ O) 1) =
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) A (O 1)).comp
          (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O 1) := hright
    have hright0 := hright'.trans (by rw [hunit,ContinuousLinearMap.comp_zero])
    have hcomp0 := hleft'.symm.trans (hsame.trans hright0)
    have hpoint := congrArg (fun q : G =>
      (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O q)) (show L 1 = g from mul_one g)
    have hcomp : T.comp dL.toContinuousLinearMap = 0 :=
      (congrArg (fun P : D →L[ℝ] E => P.comp dL.toContinuousLinearMap) hpoint).symm.trans hcomp0
    change T = 0
    apply ContinuousLinearMap.ext
    intro X
    obtain ⟨Y,hY⟩ := dL.surjective X
    have hh := congrArg (fun K : D →L[ℝ] E => K Y) hcomp
    change T (dL Y) = 0 at hh
    exact (congrArg T hY).symm.trans hh
  have hloc := native_zero_derivative_locallyConstant O hO hzero
  intro g
  have hh := hloc.apply_eq_of_preconnectedSpace g (1 : G)
  exact hh.trans (ψ.one p)

#print axioms fixed_of_all_fundamental_zero
end Fixed

section Circle
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Genuine one-dimensional connected-group critical points are EXACTLY
whole-group fixed points. This is the actual geometric identification
for the circle base of27.1; it does NOT assert connected levels. -/
theorem one_dimensional_critical_iff_fixed (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (p : M) :
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0 ↔
      ∀ g : G, ψ.action g p = p := by
  constructor
  · intro hc
    have hz := (moment_component_critical_iff ψ w μ hμ X p).mp hc
    apply fixed_of_all_fundamental_zero ψ p
    intro Y
    obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' X hX).mp hdim Y
    let L : D →L[ℝ] E :=
      mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G => ψ.action g p) 1
    have hzL : L X = 0 := hz
    change L Y = 0
    exact (congrArg L hr).symm.trans ((L.map_smul r X).trans (by rw [hzL,smul_zero]))
  · intro hp
    apply (moment_component_critical_iff ψ w μ hμ X p).mpr
    have he : (fun g : G => ψ.action g p) = fun _ => p := funext hp
    unfold SmoothAction.fundamental
    rw [he,mfderiv_const]
    rfl

#print axioms one_dimensional_critical_iff_fixed
end Circle
end CannasHarness.Smooth.Ch27GeneralConvexity
