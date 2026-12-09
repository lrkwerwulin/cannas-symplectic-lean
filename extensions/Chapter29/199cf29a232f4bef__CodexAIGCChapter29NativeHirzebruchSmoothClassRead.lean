import CannasHarness.CodexAIGCChapter29NativeHirzebruchBundleOnReductionDisk

/-! For any smooth actual upstairs representative, the inverse of
each genuine free reduction disk chart is smooth on its open
preimage. This uses the certified local gauge, not an assumed
smooth quotient manifold or an assumed smooth representative. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)

def hirzGaugeCorrected (n : ℕ) (c : HirzReducedChart n) (x : HirzAmbient) : HirzAmbient :=
  (hirzNativeAction n).action (c.model.gauge.move x) x

def hirzGaugeCorrectable (n : ℕ) (c : HirzReducedChart n) : Set HirzAmbient :=
  c.model.gauge.domain ∩ (hirzGaugeCorrected n c) ⁻¹' c.model.visible

theorem hirzGaugeCorrectable_open (n : ℕ) (c : HirzReducedChart n) :
    IsOpen (hirzGaugeCorrectable n c) :=
  c.model.gauge.smooth_corrected.continuousOn.isOpen_inter_preimage
    c.model.gauge.open_domain c.model.open_visible

theorem hirzReductionDiskLevel_mem_correctable (n : ℕ) (c : HirzReducedChart n)
    (u : hirzNativeDiskOpen n c) :
    (hirzReductionDiskLevel n c u).val ∈ hirzGaugeCorrectable n c := by
  let x := c.model.param u.val
  have h₁ : x ∈ c.model.gauge.domain := c.model.in_gauge u.val u.property
  have hz := (c.model.level_and_zero u.val u.property).2
  have h := c.model.gauge.identity_on_zero x h₁ hz
  change x ∈ c.model.gauge.domain ∧ (hirzNativeAction n).action (c.model.gauge.move x) x ∈ c.model.visible
  rw [h,(hirzNativeAction n).one]
  exact ⟨h₁,c.model.param_visible u.val u.property⟩

private theorem hirzGaugeCorrection_class (n : ℕ) (c : HirzReducedChart n)
    (x : HirzLevel n) (hx : x.val ∈ hirzGaugeCorrectable n c) :
    ∃ v : hirzNativeDiskOpen n c, v.val = c.model.read (hirzGaugeCorrected n c x.val) ∧
      hirzReductionDiskClass n c v = hirzClass n x := by
  let t := hirzGaugeCorrected n c x.val
  let g := c.model.gauge.move x.val
  have hv : t ∈ c.model.visible := hx.2
  let v : hirzNativeDiskOpen n c := ⟨c.model.read t,hv.2⟩
  have hz : c.P (c.model.C.map t) = 0 := c.model.gauge.solves x.val hx.1
  have hL : hirzNativeMoment n t = hirzNativeMoment n c.base.val := by
    rw [c.base.property]
    apply (hirzNativeMoment_zero_iff n t).2
    change hirzConstraint n (hirzScale n g x.val) = 0
    rw [hirzConstraint_scale,x.property]
  have hR := c.model.param_read t hv hL hz
  refine ⟨v,rfl,?_⟩
  apply Quotient.sound
  apply (hirzOrbitRel_iff n _ _).2
  exact ⟨g,hR.symm⟩

section SmoothFamily

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def hirzFamilyOnDisk (n : ℕ) (c : HirzReducedChart n) (f : M → HirzLevel n)
    (hf : Continuous f) : Opens M :=
  ⟨(hirzClass n ∘ f) ⁻¹' hirzReducedChartTarget n c,
    (hirzReducedChartTarget_open n c).preimage
      ((continuous_quot_mk : Continuous (hirzClass n)).comp hf)⟩

def hirzFamilyDiskRead (n : ℕ) (c : HirzReducedChart n) (f : M → HirzLevel n)
    (hf : Continuous f) (u : hirzFamilyOnDisk n c f hf) : c.modelSpace :=
  ((hirzReducedDiskHomeomorph n c).symm ⟨hirzClass n (f u.val),u.property⟩).val

/-- The actual inverse disk read is smooth when the quotient map
is fed by a genuine smooth upstairs family. The only local choice
is one fixed transporter at the evaluated point. -/
theorem hirzFamilyDiskRead_contMDiff (n : ℕ) (c : HirzReducedChart n) (f : M → HirzLevel n)
    (hf : ContMDiff I I𝔸 ∞ (fun u ↦ (f u).val)) :
    ContMDiff I 𝓘(ℝ,c.modelSpace) ∞
      (hirzFamilyDiskRead n c f (hf.continuous.subtype_mk _)) := by
  let hf₀ : Continuous f := hf.continuous.subtype_mk _
  let U := hirzFamilyOnDisk n c f hf₀
  intro u
  let v₀ : hirzNativeDiskOpen n c :=
    (hirzReducedDiskHomeomorph n c).symm ⟨hirzClass n (f u.val),u.property⟩
  have hv : hirzReductionDiskClass n c v₀ = hirzClass n (f u.val) := by
    rw [← hirzReducedDiskHomeomorph_exact n c v₀]
    exact congrArg Subtype.val ((hirzReducedDiskHomeomorph n c).apply_symm_apply _)
  have hr : hirzOrbitRel n (hirzReductionDiskLevel n c v₀) (f u.val) := Quotient.exact hv
  obtain ⟨g,hg⟩ := (hirzOrbitRel_iff n _ _).1 hr
  let x : U → HirzLevel n := fun w ↦ ⟨hirzScale n g (f w.val).val,
    (hirzConstraint_scale n g (f w.val).val).trans (f w.val).property⟩
  let F : U → HirzAmbient := fun w ↦ (x w).val
  have hF : ContMDiff I I𝔸 ∞ F := by
    have he : F = (hirzScaleCLM n g) ∘ (fun w : U ↦ (f w.val).val) :=
      funext (fun w ↦ (hirzScaleCLM_apply n g (f w.val).val).symm)
    rw [he]
    exact (hirzScaleCLM n g).contDiff.contMDiff.comp (hf.comp contMDiff_subtype_val)
  have hFu : F u ∈ hirzGaugeCorrectable n c := by
    change hirzScale n g (f u.val).val ∈ _
    rw [hg]
    exact hirzReductionDiskLevel_mem_correctable n c v₀
  let t := hirzGaugeCorrected n c
  have ht : ContMDiffAt I𝔸 I𝔸 ∞ t (F u) :=
    (c.model.gauge.smooth_corrected _ hFu.1).contMDiffAt
      (c.model.gauge.open_domain.mem_nhds hFu.1)
  have htV : t (F u) ∈ c.model.visible := hFu.2
  have hread : ContMDiffAt I𝔸 𝓘(ℝ,c.modelSpace) ∞ c.model.read (t (F u)) :=
    (c.model.smooth_read _ htV.1).contMDiffAt
      (c.model.cut.open_source.mem_nhds htV.1)
  have hSmooth : ContMDiffAt I 𝓘(ℝ,c.modelSpace) ∞ (c.model.read ∘ t ∘ F) u :=
    hread.comp u (ht.comp u (hF u))
  apply hSmooth.congr_of_eventuallyEq
  have hNear : F ⁻¹' hirzGaugeCorrectable n c ∈ 𝓝 u :=
    (hF.continuous.isOpen_preimage _ (hirzGaugeCorrectable_open n c)).mem_nhds hFu
  filter_upwards [hNear] with w hw
  obtain ⟨v,hcoord,hclass⟩ := hirzGaugeCorrection_class n c (x w) hw
  have he : hirzClass n (x w) = hirzClass n (f w.val) :=
    Quotient.sound ((hirzOrbitRel_iff n _ _).2 ⟨g,rfl⟩)
  have hh : (hirzReducedDiskHomeomorph n c v).val = hirzClass n (f w.val) :=
    (hirzReducedDiskHomeomorph_exact n c v).trans (hclass.trans he)
  have hk : hirzReducedDiskHomeomorph n c v = ⟨hirzClass n (f w.val),w.property⟩ :=
    Subtype.ext hh
  have hvw : v = (hirzReducedDiskHomeomorph n c).symm ⟨hirzClass n (f w.val),w.property⟩ :=
    ((hirzReducedDiskHomeomorph n c).symm_apply_eq.mpr hk.symm).symm
  exact (congrArg Subtype.val hvw).symm.trans hcoord

end SmoothFamily
end CannasHarness.Delzant.Ch29Hirzebruch
