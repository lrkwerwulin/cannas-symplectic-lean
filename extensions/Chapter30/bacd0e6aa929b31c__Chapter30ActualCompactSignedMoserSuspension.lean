import CannasHarness.Chapter30ActualBufferedMoserClockWeight
import CannasHarness.Chapter28ActualNativeMoserFieldChart
import CannasHarness.Chapter06TimeSectionSuspension

/-! Construct, rather than assume, the true spatial inverse field
and its globally C∞ compactly supported suspension. The support
germ is separated from any possibly degenerate times. On [0,1]
the native signed Moser field is unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped Bundle ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCompactMoser
open CannasHarness.Chapter28ActualNativeMoserFieldChart
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Smooth.Ch06TimeSectionSuspension
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => ModelWithCorners.prod IR IE
local notation "IP" => 𝓘(ℝ,ℝ×E)
local notation "TB" => TangentBundle IE Q

local instance actualMoserSuspensionCharts : ChartedSpace (ℝ×E) (ℝ×Q) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×Q)
  infer_instance

local instance actualMoserSuspensionManifold : IsManifold IP ∞ (ℝ×Q) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IR) (I':=IE) ℝ Q

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
def actualBufferedNativeMoserSpatial (P : ℝ→Form E Q 2) (α : Form E Q 1) (s : ℝ) (q : Q) : E :=
  actualMoserClockWeight s • actualNativeMoserInverseField P α s q

theorem actual_buffered_native_moser_spatial_smooth
    (P : ℝ→Form E Q 2) (α : Form E Q 1) (hα : α.IsSmooth)
    (hP : ∀ q : Q, ContDiffOn ℝ ∞
      (fun z : ℝ×E => Form.inChart (P z.1) q z.2) (univ ×ˢ (chartAt E q).target))
    (hND : ∀ s∈Icc (-1:ℝ) 2,∀ q : Q,actualNativeComparisonPointRadicalZero (P s) q) :
    ContMDiff IS (IE).tangent ∞
      (fun z : ℝ×Q => (⟨z.2,actualBufferedNativeMoserSpatial (E:=E) (Q:=Q) P α z.1 z.2⟩ : TB)) := by
  intro z
  let q := z.2
  let c := chartAt E q
  let e := trivializationAt E (TangentSpace IE) q
  let W (x : ℝ×Q) := (⟨x.2,actualBufferedNativeMoserSpatial (E:=E) (Q:=Q) P α x.1 x.2⟩ : TB)
  let K := Icc (-3/4:ℝ) (7/4)
  let f : ℝ×Q→E := fun x => (e (W x)).2
  have hq : q∈c.source := mem_chart_source _ _
  have hqE : Continuous (Prod.snd : ℝ×Q→Q) := continuous_snd
  have hS : ∀ᶠ x in 𝓝 z, x.2∈c.source :=
    hqE.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hq)
  have hChart (x : ℝ×Q) (hx : x.2∈c.source) :
      f x=actualMoserClockWeight x.1 • actualNativeMoserFieldChartValue P α q (x.1,c x.2) := by
    change (trivializationAt E (TangentSpace IE) q (W x)).2=_
    simp only [TangentBundle.trivializationAt_apply,W]
    change tangentCoordChange IE x.2 q x.2 (actualBufferedNativeMoserSpatial (E:=E) (Q:=Q) P α x.1 x.2)=_
    rw [←mfderiv_chartAt_eq_tangentCoordChange (I:=IE) hx,actualBufferedNativeMoserSpatial,map_smul]
    change _=actualMoserClockWeight x.1 •
      (mfderiv IE IE c (c.symm (c x.2))) (actualNativeMoserInverseField (E:=E) (M:=Q) P α x.1 (c.symm (c x.2)))
    rw [c.left_inv hx]
    rfl
  change ContMDiffAt IS (ModelWithCorners.prod IE 𝓘(ℝ,E)) ∞ W z
  apply (Bundle.contMDiffAt_totalSpace (IM:=IS) (IB:=IE) (n:=∞) (f:=W)).mpr
  refine ⟨contMDiffAt_snd,?_⟩
  change ContMDiffAt IS IE ∞ f z
  by_cases hz : z.1∈Ioo (-1:ℝ) 2
  · let U := Ioo (-1:ℝ) 2 ×ˢ c.target
    let X := actualNativeMoserFieldChartValue P α q
    let F : ℝ×Q→ℝ×E := fun x => (x.1,c x.2)
    have hU : IsOpen U := isOpen_Ioo.prod c.open_target
    have hFU : F z∈U := ⟨hz,c.map_source hq⟩
    have hPX : ContDiffOn ℝ ∞ (fun x : ℝ×E=>Form.inChart (P x.1) q x.2) U :=
      (hP q).mono (fun _ hx=>⟨mem_univ _,hx.2⟩)
    have hαX : ContDiffOn ℝ ∞ (fun x : ℝ×E=>Form.inChart α q x.2) U :=
      (hα q).comp contDiff_snd.contDiffOn (fun _ hx=>hx.2)
    have hX : ContDiffOn ℝ ∞ X U :=
      actualNativeMoserFieldChartValue_contDiffOn P α q U (fun _ hx=>hx.2)
        (fun x hx=>hND x.1 ⟨hx.1.1.le,hx.1.2.le⟩ (c.symm x.2)) hPX hαX
    have hC : ContMDiffAt IE IE ∞ c q :=
      (contMDiffOn_chart (I:=IE)).contMDiffAt (c.open_source.mem_nhds hq)
    letI : ChartedSpace (ℝ×E) (ℝ×E) := chartedSpaceSelf (ℝ×E)
    have hF : ContMDiffAt IS 𝓘(ℝ,ℝ×E) ∞ F z :=
      contMDiffAt_fst.prodMk_space (hC.comp z contMDiffAt_snd)
    have hV := ((hX.contDiffAt (hU.mem_nhds hFU)).contMDiffAt).comp z hF
    have hW : ContMDiffAt IS IR ∞ (fun x : ℝ×Q=>actualMoserClockWeight x.1) z :=
      actual_moser_clock_weight_contDiff.contMDiff.contMDiffAt.comp z contMDiffAt_fst
    apply (hW.smul hV).congr_of_eventuallyEq
    filter_upwards [hS] with x hx
    exact hChart x hx
  · have hzK : z.1∉K := fun h=>hz (actual_moser_clock_support_buffer h)
    have hK : IsClosed K := isClosed_Icc
    have hNear : ∀ᶠ x : ℝ×Q in 𝓝 z, x.1∉K :=
      continuous_fst.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hzK)
    apply (contMDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [hNear,hS] with x hx hs
    rw [hChart x hs,actual_moser_clock_weight_zero_off x.1 hx,zero_smul]

def actualNativeCompactSignedMoserSuspension
    (P : ℝ→Form E Q 2) (α : Form E Q 1) (hα : α.IsSmooth)
    (hP : ∀ q : Q, ContDiffOn ℝ ∞
      (fun z : ℝ×E => Form.inChart (P z.1) q z.2) (univ ×ˢ (chartAt E q).target))
    (hND : ∀ s∈Icc (-1:ℝ) 2,∀ q : Q,actualNativeComparisonPointRadicalZero (P s) q) :
    SmoothVectorField (ℝ×E) (ℝ×Q) := by
  refine ⟨fun z => (actualMoserClockWeight z.1,actualBufferedNativeMoserSpatial (E:=E) (Q:=Q) P α z.1 z.2),?_⟩
  exact suspended_smooth (fun z : ℝ×Q => actualMoserClockWeight z.1)
    (actualBufferedNativeMoserSpatial (E:=E) (Q:=Q) P α)
    (actual_moser_clock_weight_contDiff.contMDiff.comp contMDiff_fst)
    (actual_buffered_native_moser_spatial_smooth P α hα hP hND)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
theorem actual_native_signed_moser_suspension_support [CompactSpace Q]
    (P : ℝ→Form E Q 2) (α : Form E Q 1) :
    IsCompact (closure {z : ℝ×Q |
      (actualMoserClockWeight z.1,actualBufferedNativeMoserSpatial (E:=E) P α z.1 z.2)≠0}) := by
  let L := Icc (-3/4:ℝ) (7/4) ×ˢ (univ : Set Q)
  apply (show IsCompact L from isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (show IsClosed L from isClosed_Icc.prod isClosed_univ)
  intro x hx
  refine ⟨?_,mem_univ _⟩
  by_contra h
  apply hx
  change (actualMoserClockWeight x.1,actualBufferedNativeMoserSpatial (E:=E) P α x.1 x.2)=(0,0)
  rw [actualBufferedNativeMoserSpatial,actual_moser_clock_weight_zero_off x.1 h,zero_smul]

#print axioms actual_buffered_native_moser_spatial_smooth
#print axioms actualNativeCompactSignedMoserSuspension
#print axioms actual_native_signed_moser_suspension_support
end CannasHarness.Smooth.Ch30ActualCompactMoser
