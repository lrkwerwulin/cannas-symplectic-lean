import CannasHarness.CodexAIGCUnnumbered04MixedHessianSmoothOpen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The signed generating criterion on a local smooth coordinate domain

Cannas da Silva §4.2, printed p. 23, PDF p. 31
(`cannas-lsg-2006:p000031:b015–b018`). A finite-dimensional smooth bump
produces a globally smooth representative of the germ. Restrict the
signed graph by its base coordinates to stay inside the original domain.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth
open scoped ContDiff
open Filter Topology Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A smooth real function on an open finite-dimensional domain admits a
globally smooth representative of its germ at any point of that domain. -/
theorem exists_globalSmooth_germ
    (f : E → ℝ) {D : Set E} (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    {p : E} (hp : p ∈ D) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ D ∧ EqOn g f V := by
  obtain ⟨r, hr, hD⟩ := Metric.isOpen_iff.mp ho p hp
  let b : ContDiffBump p := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let g : E → ℝ := fun x ↦ b x * f x
  have hbD : tsupport (b : E → ℝ) ⊆ D := by
    rw [b.tsupport_eq]
    intro x hx
    apply hD
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by change r / 2 < r; linarith))
  refine ⟨g, ?_, Metric.ball p b.rIn, Metric.isOpen_ball,
    Metric.mem_ball_self b.rIn_pos, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ D
    · exact b.contDiffAt.mul ((hf x hx).contDiffAt (ho.mem_nhds hx))
    · have hb : x ∉ tsupport (b : E → ℝ) := fun h ↦ hx (hbD h)
      have hzero : g =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hb] with y hy
        have hy' : y ∉ Function.support (b : E → ℝ) := fun h ↦ hy (subset_closure h)
        change b y * f y = 0
        rw [Function.notMem_support.mp hy', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro x hx
    apply hD
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by change r / 4 < r; linarith))
  · intro x hx
    change b x * f x = f x
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]

/-- The §4.2 sufficient criterion for a smooth function given on an open
coordinate domain. Values of the total representative outside that domain
are irrelevant; the signed graph is taken on an open subset of the domain. -/
theorem generatingSignedCoordinateEquivalence_of_smoothOn
    (f : E × F → ℝ) (p : E × F) {D : Set (E × F)}
    (ho : IsOpen D) (hp : p ∈ D) (hf : ContDiffOn ℝ ∞ f D)
    (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ U : OpenPartialHomeomorph (CotangentModel E) (CotangentModel F),
      ∃ W : Set (CotangentModel E), IsOpen W ∧ IsOpen (U '' W) ∧
      generatingLeftProjection f p ∈ W ∧ generatingRightProjection f p ∈ U '' W ∧
      W ⊆ U.source ∧ ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ U.symm (U '' W) ∧
      (∀ q ∈ W, (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ U q) =
        generatingCoordinateOmega E) ∧
      ∃ A : Set (E × F), IsOpen A ∧ p ∈ A ∧ A ⊆ D ∧
        {q : CotangentModel E × CotangentModel F | q.1 ∈ W ∧ q.2 = U q.1} =
        {q : CotangentModel E × CotangentModel F |
          ∃ z ∈ A, q = (generatingLeftProjection f z, generatingRightProjection f z)} := by
  obtain ⟨g, hg, V, hVo, hpV, hVD, hEq⟩ := exists_globalSmooth_germ f ho hf hp
  have hder (z : E × F) (hz : z ∈ V) : fderiv ℝ g z = fderiv ℝ f z :=
    (Filter.eventuallyEq_of_mem (hVo.mem_nhds hz) hEq).fderiv_eq
  have hleft (z : E × F) (hz : z ∈ V) :
      generatingLeftProjection g z = generatingLeftProjection f z := by
    unfold generatingLeftProjection generatingCoordinateLeft
    rw [hder z hz]
  have hright (z : E × F) (hz : z ∈ V) :
      generatingRightProjection g z = generatingRightProjection f z := by
    unfold generatingRightProjection generatingCoordinateRight
    rw [hder z hz]
  have hm : generatingMixedHessian g p = generatingMixedHessian f p := by
    have ht : generatingCoordinateLeft g =ᶠ[𝓝 p] generatingCoordinateLeft f :=
      Filter.eventuallyEq_of_mem (hVo.mem_nhds hpV) fun z hz ↦ by
        unfold generatingCoordinateLeft
        rw [hder z hz]
    unfold generatingMixedHessian
    have hs : Continuous (fun y : F ↦ (p.1, y)) :=
      continuous_const.prodMk continuous_id
    have ht' : (fun y : F ↦ generatingCoordinateLeft g (p.1, y)) =ᶠ[𝓝 p.2]
        (fun y : F ↦ generatingCoordinateLeft f (p.1, y)) :=
      ht.comp_tendsto (hs.continuousAt (x := p.2))
    exact ht'.fderiv_eq
  obtain ⟨U, W, hWo, _, hpW, _, hWs, hU, hUi, hω, A, hAo, hpA, hgraph⟩ :=
    generatingSignedCoordinateEquivalence_smoothOnImage g p hg e (he.trans hm.symm)
  let base : CotangentModel E → E × F := fun q ↦ (q.1, (U q).1)
  have hbase : ContinuousOn base W :=
    continuous_fst.continuousOn.prodMk (continuous_fst.comp_continuousOn hU.continuousOn)
  let W' := W ∩ base ⁻¹' V
  have hW'o : IsOpen W' := hbase.isOpen_inter_preimage hWo hVo
  have hW's : W' ⊆ U.source := fun _ hx ↦ hWs hx.1
  have hpPair := (Set.ext_iff.mp hgraph
    (generatingLeftProjection g p, generatingRightProjection g p)).mpr ⟨p, hpA, rfl⟩
  have hAtP : U (generatingLeftProjection g p) = generatingRightProjection g p := hpPair.2.symm
  have hpW' : generatingLeftProjection g p ∈ W' := by
    refine ⟨hpW, ?_⟩
    change ((generatingLeftProjection g p).1, (U (generatingLeftProjection g p)).1) ∈ V
    rw [hAtP]
    exact hpV
  have hW'sub : W' ⊆ W := Set.inter_subset_left
  refine ⟨U, W', hW'o, U.isOpen_image_of_subset_source hW'o hW's,
    hleft p hpV ▸ hpW', ⟨generatingLeftProjection g p, hpW', hAtP.trans (hright p hpV)⟩,
    hW's, hU.mono hW'sub, hUi.mono (Set.image_mono hW'sub), ?_, ?_⟩
  · exact fun q hq ↦ hω q hq.1
  · refine ⟨A ∩ V, hAo.inter hVo, ⟨hpA, hpV⟩, fun _ hx ↦ hVD hx.2, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨z, hz, hzq⟩ := (Set.ext_iff.mp hgraph q).mp ⟨hq.1.1, hq.2⟩
      have hdata : z = base q.1 := by
        have hUq := hq.2
        unfold base
        rw [← hUq, hzq]
        rfl
      have hzV : z ∈ V := hdata.symm ▸ hq.1.2
      exact ⟨z, ⟨hz, hzV⟩, hzq.trans (Prod.ext (hleft z hzV) (hright z hzV))⟩
    · rintro ⟨z, hz, hzq⟩
      have hzq' : q = (generatingLeftProjection g z, generatingRightProjection g z) := by
        rw [hleft z hz.2, hright z hz.2]
        exact hzq
      have hq := (Set.ext_iff.mp hgraph q).mpr ⟨z, hz.1, hzq'⟩
      refine ⟨⟨hq.1, ?_⟩, hq.2⟩
      change base q.1 ∈ V
      have hUq := hq.2
      unfold base
      rw [← hUq, hzq']
      exact hz.2

#print axioms exists_globalSmooth_germ
#print axioms generatingSignedCoordinateEquivalence_of_smoothOn

end CannasHarness.Smooth
