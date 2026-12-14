import CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalMomentDef
import CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 190000
set_option maxRecDepth 384
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarOrbitSelectedMomentRange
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
/-- On the actual scalar orbit quotient, the image of the original
continuous descended moment is exactly the affine cut of the selected
original component image, not of the image of the whole manifold. -/
theorem actualBookProperOrderScalarOrbitOriginalMoment_selectedRange
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    Set.range (actualBookProperOrderScalarOrbitOriginalMoment
      z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q) =
      Set.range (actualBookOrderComponentVectorMoment z m μ p) ∩
        {η | η (actualBookIntegralLieEmbedding n z) =
          actualBookProperOrderComponentHeight z m μ p q} := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let μQ := actualBookProperOrderScalarOrbitOriginalMoment z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let F := actualBookOrderPhysicalScalarLevelVectorMoment z m μ p q
  have hπ : Surjective π := by
    intro b
    refine Quotient.inductionOn b ?_
    intro x
    exact ⟨x,rfl⟩
  have hμproj (x : L) : μQ (π x) = F x :=
    actualBookProperOrderScalarOrbitOriginalMoment_projection
      z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q x
  have he : μQ ∘ π = F := funext hμproj
  have hr : Set.range μQ = Set.range F :=
    (hπ.range_comp μQ).symm.trans (congrArg (fun f : L → V => Set.range f) he)
  exact hr.trans (actualBookOrderPhysicalScalarLevelVectorMoment_range z m μ p q)

#print axioms actualBookProperOrderScalarOrbitOriginalMoment_selectedRange
end CannasHarness.Chapter28ActualBookProperOrderScalarOrbitSelectedMomentRange
