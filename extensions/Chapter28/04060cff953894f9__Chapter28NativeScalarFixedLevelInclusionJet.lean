import CannasHarness.Chapter28NativeScalarRegularLevelManifold
import CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarFixedLevelInclusionJet
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28NativeScalarRegularLevelManifold

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (modelWithCornersSelf ℝ E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The literal center-slice parameter jet, preceded by the actual
inverse identification from the fixed model of the whole level. -/
def nativeScalarFixedLevelInclusionJet (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) :
    NativeScalarHeightKernel (E:=E) h p →L[ℝ] E :=
  let A := nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q
  let B := nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q
  let L := nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q
  (nativeScalarHeightLevelSliceJet A B 0).comp L.symm.toContinuousLinearMap

/-- For the actual fixed atlas the original level inclusion has
that exact intrinsic native derivative. Only the center chart is
differentiated; the local slice derivative is the already verified jet. -/
theorem nativeScalarFixedLevelInclusion_hasMFDerivAt (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) :
    letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
    let I₀ := 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p)
    HasMFDerivAt I₀ IE (Subtype.val : nativeScalarHeightLevel h p → N) q
      (nativeScalarFixedLevelInclusionJet h p hH hR q) := by
  letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
  letI := nativeScalarHeightFixedLevel_isManifold (E:=E) h p hH hR
  let K₀ := NativeScalarHeightKernel (E:=E) h p
  let Kq := NativeScalarHeightKernel (E:=E) h (q:N)
  let I₀ := 𝓘(ℝ,K₀)
  let Iq := 𝓘(ℝ,Kq)
  let A := nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q
  let B := nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q
  let L := nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q
  let c := nativeScalarHeightFixedLevelChart (E:=E) h p hH hR q
  let f := fun k : Kq => (B.chart.symm k : N)
  have hcc : (extChartAt I₀ q : nativeScalarHeightLevel h p → K₀) = c := rfl
  obtain ⟨hc,hc0⟩ := nativeScalarHeightFixedLevelChart_center (E:=E) h p hH hR q
  have hD : HasMFDerivAt I₀ I₀ c q (ContinuousLinearMap.id ℝ K₀) := by
    rw [←hcc]
    exact ((mdifferentiableAt_extChartAt (I:=I₀) (x:=q)
      (mem_chart_source K₀ q)).hasMFDerivAt).congr_mfderiv (mfderiv_extChartAt_self (I:=I₀))
  have hL : HasMFDerivAt I₀ Iq L.symm (c q) L.symm.toContinuousLinearMap :=
    L.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hL0 : L.symm (c q) = 0 := by
    rw [hc0,map_zero]
  have hB0 : (0:Kq) ∈ B.chart.target := by
    have hh := B.chart.map_source B.center_mem
    rwa [B.center_zero] at hh
  have hF : HasMFDerivAt Iq IE f (L.symm (c q)) (nativeScalarHeightLevelSliceJet A B 0) := by
    rw [hL0]
    exact (nativeScalarHeightLevelSlice_hasMFDerivAt A B (0:Kq) hB0).mdifferentiableAt.hasMFDerivAt
  have hEq : (Subtype.val : nativeScalarHeightLevel h p → N) =ᶠ[𝓝 q] f ∘ (L.symm ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hc] with x hx
    have h := nativeScalarHeightFixedLevelChart_inverse_point (E:=E) h p hH hR q (c x)
    change (c.symm (c x) : N) = f (L.symm (c x)) at h
    rwa [c.left_inv hx] at h
  apply ((hF.comp q (hL.comp q hD)).congr_of_eventuallyEq hEq).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem nativeScalarFixedLevelInclusion_mfderiv (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) :
    letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
    let K₀ := NativeScalarHeightKernel (E:=E) h p
    (show K₀ →L[ℝ] E from mfderiv 𝓘(ℝ,K₀) IE (Subtype.val : nativeScalarHeightLevel h p → N) q) =
      nativeScalarFixedLevelInclusionJet h p hH hR q := by
  letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
  exact (nativeScalarFixedLevelInclusion_hasMFDerivAt h p hH hR q).mfderiv

/-- The actual level inclusion factors through a genuine continuous
linear equivalence onto the literal current kernel, not a fixed
kernel asserted to equal every current subspace. -/
theorem nativeScalarFixedLevelInclusion_factor (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) :
    letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
    let K₀ := NativeScalarHeightKernel (E:=E) h p
    let Kq := NativeScalarHeightKernel (E:=E) h (q:N)
    ∃ F : K₀ ≃L[ℝ] Kq, (show K₀ →L[ℝ] E from
      mfderiv 𝓘(ℝ,K₀) IE (Subtype.val : nativeScalarHeightLevel h p → N) q) =
      Kq.subtypeL.comp F.toContinuousLinearMap := by
  letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
  let K₀ := NativeScalarHeightKernel (E:=E) h p
  let Kq := NativeScalarHeightKernel (E:=E) h (q:N)
  let A := nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR q
  let B := nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR q
  let L := nativeScalarHeightLevelKernelEquiv (E:=E) h p hR q
  have hB0 : (0:Kq) ∈ B.chart.target := by
    have hh := B.chart.map_source B.center_mem
    rwa [B.center_zero] at hh
  have hq : (B.chart.symm (0:Kq) : N) = (q:N) := by
    have he := congrArg Subtype.val (B.chart.left_inv B.center_mem)
    simpa only [B.center_zero] using he
  have hF := nativeScalarHeightLevelSlice_jet_exact_factor A B (0:Kq) hB0
  rw [hq] at hF
  obtain ⟨F,hF⟩ := hF
  refine ⟨L.symm.trans F,?_⟩
  rw [nativeScalarFixedLevelInclusion_mfderiv]
  change (nativeScalarHeightLevelSliceJet A B 0).comp L.symm.toContinuousLinearMap = _
  rw [hF]
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem nativeScalarFixedLevelInclusion_jet_injective_range (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p)
    (q : nativeScalarHeightLevel h p) :
    letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
    let K₀ := NativeScalarHeightKernel (E:=E) h p
    let D : K₀ →L[ℝ] E := mfderiv 𝓘(ℝ,K₀) IE (Subtype.val : nativeScalarHeightLevel h p → N) q
    Injective D ∧ D.toLinearMap.range = NativeScalarHeightKernel (E:=E) h (q:N) := by
  letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) h p hH hR
  let K₀ := NativeScalarHeightKernel (E:=E) h p
  let Kq := NativeScalarHeightKernel (E:=E) h (q:N)
  let D : K₀ →L[ℝ] E := mfderiv 𝓘(ℝ,K₀) IE (Subtype.val : nativeScalarHeightLevel h p → N) q
  obtain ⟨F,hF⟩ := nativeScalarFixedLevelInclusion_factor h p hH hR q
  change Injective D ∧ D.toLinearMap.range = Kq
  have hDF : D = Kq.subtypeL.comp F.toContinuousLinearMap := hF
  rw [hDF]
  refine ⟨Subtype.val_injective.comp F.injective,?_⟩
  ext u
  change (∃ v : K₀, (F v : E) = u) ↔ u ∈ Kq
  constructor
  · rintro ⟨v,rfl⟩
    exact (F v).property
  · intro hu
    obtain ⟨v,hv⟩ := F.surjective ⟨u,hu⟩
    exact ⟨v,congrArg Subtype.val hv⟩

#print axioms nativeScalarFixedLevelInclusionJet
#print axioms nativeScalarFixedLevelInclusion_hasMFDerivAt
#print axioms nativeScalarFixedLevelInclusion_mfderiv
#print axioms nativeScalarFixedLevelInclusion_factor
#print axioms nativeScalarFixedLevelInclusion_jet_injective_range
end CannasHarness.Chapter28NativeScalarFixedLevelInclusionJet
