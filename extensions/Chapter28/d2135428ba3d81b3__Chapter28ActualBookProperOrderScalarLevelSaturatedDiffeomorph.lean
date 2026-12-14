import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct
import CannasHarness.Chapter28NativeClockSaturatedDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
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
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice
open CannasHarness.Chapter28NativeClockShortPeriodWindow
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology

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

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct
open CannasHarness.Chapter28NativeClockSaturatedDiffeomorph

/-- Every point of the very same original regular scalar level has a
full reciprocal-phase times transverse-disk native diffeomorphism on
the verified open saturation. The underlying equivalence is the
actual previously constructed open-embedding homeomorphism. All
original real times act by their unscaled class in that AddCircle. -/
theorem exists_actualBookProperOrderScalarLevelSaturatedDiffeomorph
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    let τ : ℝ := 1/(m:ℝ)
    letI := actualAddCircleChartedSpace τ (one_div_pos.mpr (Nat.cast_pos.mpr hm))
    ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < τ ∧
      ∃ B : CompactClockSaturatedProduct (G:=AddCircle τ) r
        (nativeClockTransverseSlice r A.functional) A.radius,
        letI : ChartedSpace A.functional.ker B.diskOpen :=
          TopologicalSpace.Opens.instChartedSpace (H:=A.functional.ker) B.diskOpen
        letI : ChartedSpace Kq B.imageOpen :=
          TopologicalSpace.Opens.instChartedSpace (H:=Kq) B.imageOpen
        ∃ f : Diffeomorph (ModelWithCorners.prod IR 𝓘(ℝ,A.functional.ker)) 𝓘(ℝ,Kq)
          (AddCircle τ × B.diskOpen) B.imageOpen ∞,
          f.toEquiv = B.homeomorph.toEquiv ∧
          (∀ x : AddCircle τ × B.diskOpen,
            (f x : L) = x.1 +ᵥ nativeClockTransverseSlice r A.functional x.2.1) ∧
          ∀ (t : ℝ) (x : AddCircle τ × B.diskOpen),
            (f ((t : AddCircle τ) + x.1,x.2) : L) = t +ᵥ (f x : L) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let IK := 𝓘(ℝ,Kq)
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let τ : ℝ := 1/(m:ℝ)
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  letI := actualAddCircleChartedSpace τ hτ
  have hΓ : ContMDiff (ModelWithCorners.prod IR IK) IK ∞ (fun x : AddCircle τ × L => x.1 +ᵥ x.2) :=
    (actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd
  obtain ⟨A,hA,B,_⟩ := exists_actualBookProperOrderScalarLevelSaturatedProduct
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let σ := nativeClockTransverseSlice r A.functional
  have hRead (x : ℝ × A.functional.ker) (hx : x ∈ A.chart.source) :
      A.chart x = (x.1 : AddCircle τ) +ᵥ σ x.2 :=
    (A.readout x hx).trans (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
      z m hm hAct μ hμ Ω hHam hAlt p q x.1 (σ x.2)).symm
  let f := nativeClockSaturatedProduct_diffeomorph hτ hΓ A B hRead
  change ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < τ ∧ _
  refine ⟨A,hA,B,f,rfl,fun x => B.homeomorph_apply x,?_⟩
  intro t x
  change ((t : AddCircle τ) + x.1) +ᵥ σ x.2.1 = t +ᵥ (x.1 +ᵥ σ x.2.1)
  exact (add_vadd _ _ _).trans (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
    z m hm hAct μ hμ Ω hHam hAlt p q t (x.1 +ᵥ σ x.2.1))

#print axioms exists_actualBookProperOrderScalarLevelSaturatedDiffeomorph
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph
