import CannasHarness.Chapter23ActualCircleBundleProductTransition
import CannasHarness.Chapter23ActualCircleBundleRecenteredTime

/-! Cannas §23.2, printed pp.144–145: the two actual chart changes
are mutually inverse on the entire restricted product overlap.
Native smoothness is established without a global real lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Filter Set Function IsManifold
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleFullOverlap
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleLocalTimeLift
  Ch23CircleBundleCocycle Ch23CircleBundleProductTransition Ch23CircleBundleRecenteredTime
  Smooth.Chapter23NativeAddCircleAtlas

local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IE" => (𝓘(ℝ,Eta))
local notation "IA" => (𝓘(ℝ,Amb))

variable {P : ℝ} {μ : Amb → ℝ} [MulAction (RealCircle P) (ZeroFiber μ)]

/-- The genuine product domain obtained by pulling back the
actual base overlap through the second projection. -/
def productOverlap (A B : RestrictedSection P μ) : Set (AddCircle P × Eta) :=
  Prod.snd ⁻¹' overlap A B

theorem productOverlap_open (A B : RestrictedSection P μ) : IsOpen (productOverlap A B) :=
  (overlap_open A B).preimage continuous_snd

private theorem reverse_base_overlap (A B : RestrictedSection P μ) {y : Eta}
    (hy : y ∈ overlap A B) :
    change A B y ∈ overlap B A ∧ change B A (change A B y) = y := by
  have hy₀ : y ∈ A.chart.symm.source ∩ A.chart.symm ⁻¹' B.chart.source := by
    have h := hy.1
    rwa [change,OpenPartialHomeomorph.trans_source] at h
  have ht : change A B y ∈ B.chart.target := B.chart.map_source hy₀.2
  have hq : B.chart.symm (change A B y) = A.chart.symm y := B.chart.left_inv hy₀.2
  have hSource : (change A B y) ∈ (change B A).source := by
    rw [change,OpenPartialHomeomorph.trans_source]
    refine ⟨ht,?_⟩
    change B.chart.symm (change A B y) ∈ A.chart.source
    rw [hq]
    exact A.chart.map_target hy₀.1
  have hBack : change B A (change A B y) = y :=
    (congrArg (A.chart : _ → Eta) hq).trans (A.chart.right_inv hy₀.1)
  have hD : change B A (change A B y) ∈ A.domain := by
    rw [hBack]
    exact hy.2.1
  exact ⟨⟨hSource,hy.2.2,hD⟩,hBack⟩

private theorem reverse_phase (A B : RestrictedSection P μ) {y : Eta}
    (hy : y ∈ overlap A B)
    (hf : ∀ g : RealCircle P, g • A.representative y = A.representative y → g = 1) :
    phase B A (change A B y) = -phase A B y := by
  obtain ⟨hmem,hback⟩ := reverse_base_overlap A B hy
  have hLift := phase_acts B A hmem
  rw [hback] at hLift
  have hFix : (Multiplicative.ofAdd (phase B A (change A B y) + phase A B y) : RealCircle P) •
      A.representative y = A.representative y := by
    change ((Multiplicative.ofAdd (phase B A (change A B y)) : RealCircle P) *
      Multiplicative.ofAdd (phase A B y)) • A.representative y = _
    rw [mul_smul,phase_acts A B hy,hLift]
  have hzero : phase B A (change A B y) + phase A B y = 0 :=
    congrArg Multiplicative.toAdd (hf _ hFix)
  calc
    phase B A (change A B y) = phase B A (change A B y) + phase A B y - phase A B y :=
      (add_sub_cancel_right _ _).symm
    _ = -phase A B y := by rw [hzero,zero_sub]

private theorem bundleSwitch_mapsTo (A B : RestrictedSection P μ) :
    MapsTo (actualBundleSwitch A B) (productOverlap A B) (productOverlap B A) :=
  fun _ h ↦ (reverse_base_overlap A B h).1

private theorem bundleSwitch_leftInverse (A B : RestrictedSection P μ)
    (hFree : ∀ x : ZeroFiber μ, ∀ g : RealCircle P, g • x = x → g = 1) :
    ∀ z ∈ productOverlap A B, actualBundleSwitch B A (actualBundleSwitch A B z) = z := by
  intro z hz
  have hy : z.2 ∈ overlap A B := hz
  have hPhase := reverse_phase A B hy (hFree (A.representative z.2))
  apply Prod.ext
  · change z.1 - phase A B z.2 - phase B A (change A B z.2) = z.1
    rw [hPhase,sub_neg_eq_add,sub_add_cancel]
  · exact (reverse_base_overlap A B hy).2

/-- A cover by actual original adapted windows of the section
domain; no phase or transition smoothness is included as data.
The section is read in the ambient coordinates of the same level. -/
structure SweepCover (A : RestrictedSection P μ) where
  smoothSection : ContDiffOn ℝ ∞ (fun y : Eta ↦ (A.representative y).val) A.domain
  actualWindow : ∀ y ∈ A.domain, ∃ (V : Set (ZeroFiber μ)) (θ : Amb → ℝ),
    IsOpen V ∧ A.representative y ∈ V ∧ ContDiffAt ℝ ∞ θ (A.representative y).val ∧
    ∀ x ∈ V, q (G := RealCircle P) μ x ∈ A.chart.source ∧
      x = realTimeClass P (θ x.val) • A.representative (A.chart (q (G := RealCircle P) μ x))

section AmbientAction
variable [MulAction (RealCircle P) Amb]

private theorem fixed_ambient_phase_smooth (hP : 0 < P)
    (hAction : letI := actualAddCircleChartedSpace P hP
      ContMDiff (ModelWithCorners.prod IR IA) IA ∞
        (fun z : AddCircle P × Amb ↦ (Multiplicative.ofAdd z.1 : RealCircle P) • z.2))
    (g : RealCircle P) (x : Amb) :
    ContDiffAt ℝ ∞ (fun y : Amb ↦ g • y) x := by
  letI := actualAddCircleChartedSpace P hP
  have hi : ContMDiffAt IA (ModelWithCorners.prod IR IA) ∞
      (fun y : Amb ↦ (Multiplicative.toAdd g,y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hm := (hAction (Multiplicative.toAdd g,x)).comp x hi
  have h' : ContDiffAt ℝ ∞
      (fun y : Amb ↦ (Multiplicative.ofAdd (Multiplicative.toAdd g) : RealCircle P) • y) x :=
    hm.contDiffAt
  have he : (fun y : Amb ↦ (Multiplicative.ofAdd (Multiplicative.toAdd g) : RealCircle P) • y) =
      (fun y : Amb ↦ g • y) := by
    funext y
    rw [ofAdd_toAdd]
  exact he ▸ h'

end AmbientAction

variable [ChartedSpace Eta (ActualQuotient (G := RealCircle P) μ)]
  [IsManifold IE ∞ (ActualQuotient (G := RealCircle P) μ)]

private theorem baseOverlap_smooth (A B : RestrictedSection P μ)
    (hA : A.chart ∈ atlas Eta (ActualQuotient (G := RealCircle P) μ))
    (hB : B.chart ∈ atlas Eta (ActualQuotient (G := RealCircle P) μ)) :
    ContDiffOn ℝ ∞ (change A B) (change A B).source := by
  have hM : change A B ∈ contDiffGroupoid ∞ IE :=
    compatible_of_mem_maximalAtlas (subset_maximalAtlas hA) (subset_maximalAtlas hB)
  have h := (mem_groupoid_of_pregroupoid.mp hM).1
  simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id_eq, id_eq, Set.inter_univ, Function.id_comp, Function.comp_id]
    using h

variable [MulAction (RealCircle P) Amb]

/-- Joint smoothness on the literal entire open overlap. The actual
quotient atlas gives the base change C∞, and the original jointly
smooth ambient action supplies the fixed phases for recentering.
The cover consists of genuine adapted windows of the first section,
not of assumed smoothness of the desired transition map. -/
theorem actual_overlap_switch_smooth_on (A B : RestrictedSection P μ)
    (hA : A.chart ∈ atlas Eta (ActualQuotient (G := RealCircle P) μ))
    (hB : B.chart ∈ atlas Eta (ActualQuotient (G := RealCircle P) μ))
    (cA : SweepCover A) (cB : SweepCover B)
    (hP : 0 < P)
    (hAction : letI := actualAddCircleChartedSpace P hP
      ContMDiff (ModelWithCorners.prod IR IA) IA ∞
        (fun z : AddCircle P × Amb ↦ (Multiplicative.ofAdd z.1 : RealCircle P) • z.2))
    (hRestrict : ∀ (g : RealCircle P) (x : ZeroFiber μ), (g • x).val = g • x.val)
    (hFree : ∀ x : ZeroFiber μ, ∀ g : RealCircle P, g • x = x → g = 1) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffOn (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IE) ∞
      (actualBundleSwitch A B) (productOverlap A B) := by
  letI := actualAddCircleChartedSpace P hP
  rintro ⟨h,y⟩ hy
  have hOver : y ∈ overlap A B := hy
  have hT := (baseOverlap_smooth A B hA hB).contDiffAt
    ((change A B).open_source.mem_nhds hOver.1)
  have hBs := cB.smoothSection.contDiffAt (B.open_domain.mem_nhds hOver.2.2)
  obtain ⟨V,θ,hV,hIn,hθ,hLocal⟩ := cA.actualWindow y hOver.2.1
  have hMove := fixed_ambient_phase_smooth hP hAction ((centerTransport A B y)⁻¹)
    (B.representative (change A B y)).val
  have hPhase := (actual_recentered_time_and_native_phase A B hP θ y hOver V hV hIn
    hLocal hRestrict hθ hT hBs hMove
    (fun z _ ↦ hFree (A.representative z))).2.2
  exact (actual_bundle_switch_joint_smooth A B hP h y hOver hT hPhase).1.contMDiffWithinAt

/-- The original forward and reverse coordinate maps form a genuine
open partial homeomorphism with C∞ forward and inverse, on the same
literal product-overlap source and target. -/
theorem actual_overlap_smooth_partial_inverse (A B : RestrictedSection P μ)
    (hA : A.chart ∈ atlas Eta (ActualQuotient (G := RealCircle P) μ))
    (hB : B.chart ∈ atlas Eta (ActualQuotient (G := RealCircle P) μ))
    (cA : SweepCover A) (cB : SweepCover B)
    (hP : 0 < P)
    (hAction : letI := actualAddCircleChartedSpace P hP
      ContMDiff (ModelWithCorners.prod IR IA) IA ∞
        (fun z : AddCircle P × Amb ↦ (Multiplicative.ofAdd z.1 : RealCircle P) • z.2))
    (hRestrict : ∀ (g : RealCircle P) (x : ZeroFiber μ), (g • x).val = g • x.val)
    (hFree : ∀ x : ZeroFiber μ, ∀ g : RealCircle P, g • x = x → g = 1) :
    letI := actualAddCircleChartedSpace P hP
    ∃ e : OpenPartialHomeomorph (AddCircle P × Eta) (AddCircle P × Eta),
      e.source = productOverlap A B ∧ e.target = productOverlap B A ∧
      (e : AddCircle P × Eta → AddCircle P × Eta) = actualBundleSwitch A B ∧
      (e.symm : AddCircle P × Eta → AddCircle P × Eta) = actualBundleSwitch B A ∧
      ContMDiffOn (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IE) ∞ e e.source ∧
      ContMDiffOn (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IE) ∞ e.symm e.target := by
  letI := actualAddCircleChartedSpace P hP
  have hf := actual_overlap_switch_smooth_on A B hA hB cA cB hP hAction hRestrict hFree
  have hg := actual_overlap_switch_smooth_on B A hB hA cB cA hP hAction hRestrict hFree
  let e : OpenPartialHomeomorph (AddCircle P × Eta) (AddCircle P × Eta) := {
    toPartialEquiv := {
      toFun := actualBundleSwitch A B
      invFun := actualBundleSwitch B A
      source := productOverlap A B
      target := productOverlap B A
      map_source' := bundleSwitch_mapsTo A B
      map_target' := bundleSwitch_mapsTo B A
      left_inv' := fun z hz ↦ bundleSwitch_leftInverse A B hFree z hz
      right_inv' := fun z hz ↦ bundleSwitch_leftInverse B A hFree z hz }
    open_source := productOverlap_open A B
    open_target := productOverlap_open B A
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hg.continuousOn }
  exact ⟨e,rfl,rfl,rfl,rfl,hf,hg⟩

#print axioms actual_overlap_switch_smooth_on
#print axioms actual_overlap_smooth_partial_inverse
end CannasHarness.Ch23CircleBundleFullOverlap
