import CannasHarness.CodexAIGCChapter25LocalTestSmooth

/-! Cannas §25.3, PDF166:b002–003,b008,b010:
actual coordinate test covectors extend smoothly by zero to the base
and recover the prescribed coefficients on their chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25Curvature

variable {F B D : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

def baseChartTestOneForm (q : B) (b : F → F →L[ℝ] D) : LieValuedOneForm F B D :=
  fun x => show F →L[ℝ] D from by
    classical
    exact if x ∈ (chartAt F q).source then
      (b (chartAt F q x)).comp
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F q) x : F →L[ℝ] F)
      else 0

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem baseChartTestOneForm_eq_on (q : B) (b : F → F →L[ℝ] D)
    (x : B) (hx : x ∈ (chartAt F q).source) :
    (show F →L[ℝ] D from baseChartTestOneForm q b x) =
      (b (chartAt F q x)).comp
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (chartAt F q) x : F →L[ℝ] F) := by
  classical
  unfold baseChartTestOneForm
  rw [if_pos hx]

theorem baseChartTestOneForm_inChart (q : B) (b : F → F →L[ℝ] D)
    (y : F) (hy : y ∈ (chartAt F q).target) :
    (baseChartTestOneForm q b).inChart q y = b y := by
  classical
  let c := chartAt F q
  let x := c.symm y
  have ht : x ∈ c.source := c.map_target hy
  have hl : (c : B → F) ∘ c.symm =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy) (fun z hz => c.right_inv hz)
  have hc := (contMDiffOn_chart (I := 𝓘(ℝ,F)) (x := q) (n := ∞) x ht).contMDiffAt
    (c.open_source.mem_nhds ht)
  have hci := (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) (x := q) (n := ∞) y hy).contMDiffAt
    (c.open_target.mem_nhds hy)
  have hchain := mfderiv_comp y (hc.mdifferentiableAt (by simp)) (hci.mdifferentiableAt (by simp))
  have hr : (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c x : F →L[ℝ] F).comp
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm y : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F :=
    hchain.symm.trans ((hl.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F))).trans (mfderiv_id (I := 𝓘(ℝ,F))))
  change (show F →L[ℝ] D from baseChartTestOneForm q b x).comp
    (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm y : F →L[ℝ] F) = _
  apply (congrArg (fun A : F →L[ℝ] D => A.comp
    (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm y : F →L[ℝ] F)) (baseChartTestOneForm_eq_on q b x ht)).trans
  change ((b (c x)).comp (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c x : F →L[ℝ] F)).comp
    (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm y : F →L[ℝ] F) = b y
  rw [ContinuousLinearMap.comp_assoc, hr]
  exact (ContinuousLinearMap.comp_id (b (c x))).trans (congrArg b (c.right_inv hy))

variable [T2Space B]

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem baseChartTestOneForm_tsupport (q : B) (b : F → F →L[ℝ] D)
    (hb : HasCompactSupport b) (hsub : tsupport b ⊆ (chartAt F q).target) :
    IsCompact ((chartAt F q).symm '' tsupport b) ∧
    tsupport (show B → F →L[ℝ] D from baseChartTestOneForm q b) ⊆
      (chartAt F q).symm '' tsupport b := by
  let c := chartAt F q
  have hK : IsCompact (c.symm '' tsupport b) :=
    hb.image_of_continuousOn (c.continuousOn_symm.mono hsub)
  refine ⟨hK,closure_minimal ?_ hK.isClosed⟩
  intro x hx
  classical
  by_cases hsrc : x ∈ c.source
  · refine ⟨c x, subset_closure ?_, c.left_inv hsrc⟩
    intro hn
    apply hx
    have h0 := hn
    change (show F →L[ℝ] D from baseChartTestOneForm q b x) = 0
    unfold baseChartTestOneForm
    change (if x ∈ c.source then _ else _) = _
    rw [if_pos hsrc, h0, ContinuousLinearMap.zero_comp]
  · exfalso
    apply hx
    change (show F →L[ℝ] D from baseChartTestOneForm q b x) = 0
    unfold baseChartTestOneForm
    change (if x ∈ c.source then _ else _) = _
    rw [if_neg hsrc]

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem baseChartTestOneForm_hasCompactSupport (q : B) (b : F → F →L[ℝ] D)
    (hb : HasCompactSupport b) (hsub : tsupport b ⊆ (chartAt F q).target) :
    HasCompactSupport (show B → F →L[ℝ] D from baseChartTestOneForm q b) :=
  (baseChartTestOneForm_tsupport q b hb hsub).1.of_isClosed_subset isClosed_closure
    (baseChartTestOneForm_tsupport q b hb hsub).2

theorem baseChartTestOneForm_smooth (q : B) (b : F → F →L[ℝ] D)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hsub : tsupport b ⊆ (chartAt F q).target) (p : B) :
    ContDiffOn ℝ ∞ ((baseChartTestOneForm q b).inChart p) (chartAt F p).target := by
  let d := chartAt F p
  let c := chartAt F q
  let K := c.symm '' tsupport b
  have hK : IsClosed K := (baseChartTestOneForm_tsupport q b hc hsub).1.isClosed
  have ht := (baseChartTestOneForm_tsupport q b hc hsub).2
  intro y hy
  have hdi : ContinuousAt (d.symm : F → B) y :=
    (d.continuousOn_symm y hy).continuousAt (d.open_target.mem_nhds hy)
  by_cases hky : d.symm y ∈ K
  · obtain ⟨t,ht',hdt⟩ := hky
    have hyc : d.symm y ∈ c.source := hdt ▸ c.map_target (hsub ht')
    let f := Ch15ChartNaturality.chartTransition (E := F) p q
    have hyf : y ∈ f.source := by
      rw [Ch15ChartNaturality.chartTransition_source]
      exact ⟨hy,hyc⟩
    have hf := Ch15ChartNaturality.chartTransition_contDiffAt p q y hyf
    have hm : ContDiffAt ℝ ∞ (fun z => (b (f z)).comp (fderiv ℝ f z)) y :=
      (hb.contDiffAt.comp y hf).clm_comp (hf.fderiv_right (by simp))
    apply (hm.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [f.open_source.mem_nhds hyf] with z hz
    have hpair : z ∈ d.target ∧ d.symm z ∈ c.source := by
      have hh := hz
      rw [show f.source = _ from Ch15ChartNaturality.chartTransition_source p q] at hh
      exact hh
    have hrel := baseChartTestOneForm_eq_on q b (d.symm z) hpair.2
    let di : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d.symm z
    let dc : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c (d.symm z)
    change (baseChartTestOneForm q b (d.symm z)).comp di =
      (b (c (d.symm z))).comp (fderiv ℝ f z)
    apply (congrArg (fun A : F →L[ℝ] D => A.comp di) hrel).trans
    have hfd : fderiv ℝ f z = dc.comp di := Ch15ChartNaturality.chartTransition_fderiv p q z hz
    rw [hfd]
    exact ContinuousLinearMap.comp_assoc _ _ _
  · apply (contDiffAt_const (c := (0 : F →L[ℝ] D))).contDiffWithinAt.congr_of_eventuallyEq
    · apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
      filter_upwards [hdi.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hky)] with z hz
      have hh : (show F →L[ℝ] D from baseChartTestOneForm q b (d.symm z)) = 0 :=
        Function.notMem_support.mp (fun hm => hz (ht (subset_closure hm)))
      exact (congrArg (fun A : F →L[ℝ] D => A.comp
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d.symm z : F →L[ℝ] F)) hh).trans
        (ContinuousLinearMap.zero_comp _)
    · have hh : (show F →L[ℝ] D from baseChartTestOneForm q b (d.symm y)) = 0 :=
        Function.notMem_support.mp (fun hm => hky (ht (subset_closure hm)))
      exact (congrArg (fun A : F →L[ℝ] D => A.comp
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d.symm y : F →L[ℝ] F)) hh).trans
        (ContinuousLinearMap.zero_comp _)

open Ch25ConnectionAffine

variable {E M G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The Euclidean compactly supported coefficient gives an admissible
global principal difference form on the indicated base patch. -/
def principalTestDifferenceFormOfChart
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (hs : e.source = π ⁻¹' U)
    (he : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞ e e.source)
    (hg : ∀ p ∈ e.source, ∀ g : G, (e (ψ.action g p)).2 = g * (e p).2)
    (q : B) (b : F → F →L[ℝ] D) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b)
    (hsub : tsupport b ⊆ (chartAt F q).target ∩ (chartAt F q).symm ⁻¹' U) :
    differenceForms ψ := by
  have ht : tsupport b ⊆ (chartAt F q).target := fun y hy => (hsub hy).1
  have hbU : tsupport (show B → F →L[ℝ] D from baseChartTestOneForm q b) ⊆ U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (baseChartTestOneForm_tsupport q b hc ht).2 hx
    exact (hsub hy).2
  exact principalTestDifferenceForm ψ π hπ e U hs he hg (baseChartTestOneForm q b)
    (baseChartTestOneForm_smooth q b hb hc ht) hbU

#print axioms principalTestDifferenceFormOfChart
#print axioms baseChartTestOneForm_smooth
#print axioms baseChartTestOneForm_inChart
#print axioms baseChartTestOneForm_tsupport
#print axioms baseChartTestOneForm_hasCompactSupport
end CannasHarness.Smooth.Ch25Curvature
