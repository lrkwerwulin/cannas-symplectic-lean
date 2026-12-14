import CannasHarness.Chapter28ActualBookProperOrderScalarOrbitSelectedMomentRange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 155000
set_option maxRecDepth 384
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback

open CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

open CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalMomentDef
open CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange

open CannasHarness.Chapter28ActualBookProperOrderScalarOrbitSelectedMomentRange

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
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
/-- The same actual supplied order-two center covector is attained
in the moment range of its literal scalar orbit quotient. -/
theorem raw_actual_book_order_two_center_covector_in_selected_range
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    actualBookOrderComponentVectorMoment z 2 μ p q ∈
      Set.range (actualBookProperOrderScalarOrbitOriginalMoment
        z 2 hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q) := by
  let hm : 0 < 2 := by decide
  let η := actualBookOrderComponentVectorMoment z 2 μ p q
  let Z := actualBookIntegralLieEmbedding n z
  let H := actualBookProperOrderComponentHeight z 2 μ p
  have hr := actualBookProperOrderScalarOrbitOriginalMoment_selectedRange
    z 2 hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  have hright : η ∈ Set.range (actualBookOrderComponentVectorMoment z 2 μ p) ∩
      {ξ | ξ Z = H q} := ⟨⟨q,rfl⟩,rfl⟩
  exact Eq.mpr (congrArg (fun U : Set V => η ∈ U) hr) hright

#print axioms raw_actual_book_order_two_center_covector_in_selected_range
