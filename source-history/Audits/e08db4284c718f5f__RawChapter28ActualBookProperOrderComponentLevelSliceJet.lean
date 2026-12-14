import CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- At the actual center on the order-two component, the differential
of the literal level inverse parameter attains every vector of the
original scalar kernel, injectively and over the original basepoint. -/
theorem raw_actual_book_order_two_local_level_exact_center_jet (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (v : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) v)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (p : S z 2) (q : connectedComponent p)
    (hND : ∀ u, (∀ v, Ω ((q:S z 2):M) u v = 0) → u = 0) :
    letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∃ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A),
      0 ∈ B.chart.target ∧ (B.chart.symm 0 : connectedComponent p) = q ∧
      let J : Kq →L[ℝ] F := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F)
        (fun u ↦ (B.chart.symm u : connectedComponent p)) 0
      Injective J ∧ J.toLinearMap.range = Kq := by
  letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
  obtain ⟨A,B,_,hB⟩ := exists_actualBookProperOrderComponentHeightLocalLevel_tangent z 2 (by decide)
    hAct μ hμ Ω hHam hΩ p q hND
  have h0 := B.chart.map_source B.center_mem
  rw [B.center_zero] at h0
  have hc : (B.chart.symm 0 : connectedComponent p) = q := by
    have e := congrArg Subtype.val (B.chart.left_inv B.center_mem)
    simpa only [B.center_zero] using e
  obtain ⟨hi,hr,_⟩ := hB 0 h0
  change (nativeScalarHeightLevelSliceJet A B 0).toLinearMap.range =
    NativeScalarHeightKernel (E:=K z 2 p) (actualBookProperOrderComponentHeight z 2 μ p)
      (B.chart.symm 0 : connectedComponent p) at hr
  rw [hc] at hr
  exact ⟨A,B,h0,hc,hi,hr⟩

/-- A local level with a genuinely variable tangent kernel: for the
literal function x+y², the current physical second coordinate, not
the original center, occurs in the image equation. -/
theorem raw_native_scalar_parabola_current_kernel :
    let h : ℝ × ℝ → ℝ := fun w ↦ w.1 + w.2*w.2
    let o : ℝ × ℝ := (0,0)
    ∃ (A : NativeScalarHeightLocalChart (E:=ℝ × ℝ) h o) (B : NativeScalarHeightLevelSlice A),
      ∀ v ∈ B.chart.target, ∀ a : ℝ × ℝ,
        a ∈ (nativeScalarHeightLevelSliceJet A B v).toLinearMap.range ↔
          a.1 + (2*(B.chart.symm v : ℝ × ℝ).2)*a.2 = 0 := by
  let h : ℝ × ℝ → ℝ := fun w ↦ w.1 + w.2*w.2
  let o : ℝ × ℝ := (0,0)
  let fst : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := fst + (2*x.2) • snd
  have hL (x : ℝ × ℝ) : HasFDerivAt h (L x) x := by
    have hx := fst.hasFDerivAt (x:=x)
    have hy := snd.hasFDerivAt (x:=x)
    have he := hx.add (hy.mul hy)
    change HasFDerivAt h _ x at he
    refine he.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    change a.1 + (x.2*a.2 + x.2*a.2) = a.1 + (2*x.2)*a.2
    ring
  have hJ (x : ℝ × ℝ) : nativeScalarHeightJet (E:=ℝ × ℝ) h x = L x :=
    (hL x).hasMFDerivAt.mfderiv
  have hH : ContMDiff 𝓘(ℝ,ℝ × ℝ) IR ∞ h := by
    have ha : ContDiff ℝ ∞ fst := fst.contDiff
    have hb : ContDiff ℝ ∞ snd := snd.contDiff
    have he := ha.add (hb.mul hb)
    change ContDiff ℝ ∞ h at he
    exact he.contMDiff
  have hS : Surjective (nativeScalarHeightJet (E:=ℝ × ℝ) h o) := by
    rw [hJ]
    intro t
    refine ⟨(t,0),?_⟩
    change t + (2*(0:ℝ))*0 = t
    ring
  obtain ⟨A⟩ := exists_nativeScalarHeightLocalChart h hH o hS
  obtain ⟨B⟩ := exists_nativeScalarHeightLevelSlice A
  refine ⟨A,B,?_⟩
  intro v hv a
  rw [(nativeScalarHeightLevelSlice_jet_injective_range A B v hv).2]
  change nativeScalarHeightJet (E:=ℝ × ℝ) h (B.chart.symm v : ℝ × ℝ) a = 0 ↔ _
  rw [hJ]
  rfl

#print axioms raw_actual_book_order_two_local_level_exact_center_jet
#print axioms raw_native_scalar_parabola_current_kernel
