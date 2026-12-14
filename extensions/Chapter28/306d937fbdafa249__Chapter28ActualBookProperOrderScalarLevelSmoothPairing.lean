import CannasHarness.Chapter28NativeInclusionBilinearChartPullback
import CannasHarness.Chapter28ActualBookOrderComponentSmoothPairing
import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2750000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelSmoothPairing
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarFixedLevelInclusionJet
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookOrderComponentSmoothPairing
open CannasHarness.Chapter28NativeInclusionBilinearChartPullback
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing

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

/-- The true whole level coefficient chart overlaps the original
component chart through the literal inclusion. On that exact open
overlap the actual inclusion jet has the readout below; the base
point and the two tangent slots are both transported. -/
theorem actualBookProperOrderScalarLevelPairing_chartWindow
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q)
    (s : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
    let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
    let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
    let c := chartAt Kq r
    let b := chartAt F s
    let U := c.target ∩ c.symm ⁻¹' (j ⁻¹' b.source)
    let g := (b : connectedComponent p → F) ∘ (j ∘ c.symm)
    let P := actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q
    let B := actualBookProperOrderComponentPairing z m hm hAct Ω p
    IsOpen U ∧ MapsTo g U b.target ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ x ∈ U,
        let d := nativeScalarFixedLevelInclusionJet H q hH hR (c.symm x)
        let a : Kq →L[ℝ] Kq := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,Kq) c.symm x
        let k : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b.symm (g x)
        d.comp a = k.comp (fderiv ℝ g x)) ∧
      EqOn (cyclicNativeBilinearInChart P c)
        (fun x ↦ cyclicBilinearPullback (cyclicNativeBilinearInChart B b (g x)) (fderiv ℝ g x)) U := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IF := 𝓘(ℝ,F)
  let IK := 𝓘(ℝ,Kq)
  let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let c := chartAt Kq r
  let B := actualBookProperOrderComponentPairing z m hm hAct Ω p
  have hj : ContMDiff IK IF ∞ j :=
    (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.1
  obtain ⟨hU,hMap,hg,hJet,hEq⟩ := nativeBilinearPullbackAlong_chartWindow j hj B r s
  refine ⟨hU,hMap,hg,?_,hEq⟩
  intro x hx
  let a : Kq →L[ℝ] Kq := mfderiv IK IK c.symm x
  let dj : Kq →L[ℝ] F := mfderiv IK IF j (c.symm x)
  let A := nativeScalarFixedLevelInclusionJet H q hH hR (c.symm x)
  have hA : dj = A := nativeScalarFixedLevelInclusion_mfderiv H q hH hR (c.symm x)
  exact (congrArg (fun J : Kq →L[ℝ] F => J.comp a) hA.symm).trans (hJet x hx)

/-- The literal previously constructed level pairing has smooth
intrinsic coefficients in every chart of the same fixed-model
atlas. Only the original ambient coefficient eligibility is assumed. -/
theorem actualBookProperOrderScalarLevelPairing_nativeSmooth
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    CyclicNativeBilinearChartSmooth (actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let B := actualBookProperOrderComponentPairing z m hm hAct Ω p
  have hj : ContMDiff 𝓘(ℝ,Kq) 𝓘(ℝ,F) ∞ j :=
    (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.1
  have hB : CyclicNativeBilinearChartSmooth B :=
    actualBookProperOrderComponentPairing_nativeSmooth z m hm hAct Ω hSmooth p
  exact nativeBilinearPullbackAlong_nativeSmooth j hj B hB

#print axioms actualBookProperOrderScalarLevelPairing_chartWindow
#print axioms actualBookProperOrderScalarLevelPairing_nativeSmooth
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelSmoothPairing
