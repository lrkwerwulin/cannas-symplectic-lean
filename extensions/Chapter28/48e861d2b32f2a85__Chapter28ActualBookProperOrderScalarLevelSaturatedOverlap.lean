import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph
import CannasHarness.Chapter28NativeClockSaturatedOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap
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

open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28NativeClockSaturatedOverlap

/-- For any two of the verified original saturated windows on this
same literal scalar level, the true overlap compares by smooth phase
shift and a true native transverse diffeomorphism. Reading any actual
original clock time in the second window appends the same unscaled
period class to the phase, leaving that transverse readout unchanged. -/
theorem actualBookProperOrderScalarLevelSaturatedOverlap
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
    (r₁ r₂ : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let τ : ℝ := 1/(m:ℝ)
    letI := actualAddCircleChartedSpace τ (one_div_pos.mpr (Nat.cast_pos.mpr hm))
    ∀ (A₁ : NativeClockLocalProduct Γ r₁ (Y r₁))
      (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁
        (nativeClockTransverseSlice r₁ A₁.functional) A₁.radius)
      (A₂ : NativeClockLocalProduct Γ r₂ (Y r₂))
      (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂
        (nativeClockTransverseSlice r₂ A₂.functional) A₂.radius),
      let U₁ := clockSaturatedOverlapDisk B₁ B₂
      let U₂ := clockSaturatedOverlapDisk B₂ B₁
      letI : ChartedSpace A₁.functional.ker U₁ :=
        TopologicalSpace.Opens.instChartedSpace (H:=A₁.functional.ker) U₁
      letI : ChartedSpace A₂.functional.ker U₂ :=
        TopologicalSpace.Opens.instChartedSpace (H:=A₂.functional.ker) U₂
      let I₁ := 𝓘(ℝ,A₁.functional.ker)
      let I₂ := 𝓘(ℝ,A₂.functional.ker)
      ∃ (f : Diffeomorph (ModelWithCorners.prod IR I₁) (ModelWithCorners.prod IR I₂)
          (AddCircle τ × U₁) (AddCircle τ × U₂) ∞)
        (k : Diffeomorph I₁ I₂ U₁ U₂ ∞),
        f.toEquiv = clockSaturatedOverlap_coordinatesEquiv B₁ B₂ ∧
        k.toEquiv = clockSaturatedOverlap_transverseEquiv B₁ B₂ ∧
        ContMDiff I₁ IR ∞ (clockSaturatedOverlap_phase B₁ B₂) ∧
        ∀ (t : ℝ) (a : AddCircle τ) (w : U₁) (y : B₂.imageOpen),
          (y:L) = t +ᵥ (B₁.homeomorph (a,clockSaturatedOverlap_diskInclusion B₁ B₂ w) : L) →
          B₂.homeomorph.symm y = (((t:AddCircle τ)+a) + clockSaturatedOverlap_phase B₁ B₂ w,
            clockSaturatedOverlap_diskInclusion B₂ B₁ (k w)) := by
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
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let τ : ℝ := 1/(m:ℝ)
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  letI := actualAddCircleChartedSpace τ hτ
  change ∀ (A₁ : NativeClockLocalProduct Γ r₁ (Y r₁))
    (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁
      (nativeClockTransverseSlice r₁ A₁.functional) A₁.radius)
    (A₂ : NativeClockLocalProduct Γ r₂ (Y r₂))
    (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂
      (nativeClockTransverseSlice r₂ A₂.functional) A₂.radius), _
  intro A₁ B₁ A₂ B₂
  have hΓ : ContMDiff (ModelWithCorners.prod IR IK) IK ∞ (fun x : AddCircle τ × L => x.1 +ᵥ x.2) :=
    (actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd
  have hRead (r : L) (A : NativeClockLocalProduct Γ r (Y r)) (v : ℝ × A.functional.ker)
      (hv : v ∈ A.chart.source) :
      A.chart v = (v.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice r A.functional v.2 :=
    (A.readout v hv).trans (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
      z m hm hAct μ hμ Ω hHam hAlt p q v.1 (nativeClockTransverseSlice r A.functional v.2)).symm
  have hF₁ : clockSaturatedNativeForwardSmooth (E:=Kq) hτ B₁ :=
    nativeClockSaturatedProduct_forward_smooth hτ hΓ A₁ B₁
  have hI₁ : clockSaturatedNativeInverseSmooth (E:=Kq) hτ B₁ :=
    nativeClockSaturatedProduct_inverse_smooth hτ hΓ A₁ B₁ (hRead r₁ A₁)
  have hF₂ : clockSaturatedNativeForwardSmooth (E:=Kq) hτ B₂ :=
    nativeClockSaturatedProduct_forward_smooth hτ hΓ A₂ B₂
  have hI₂ : clockSaturatedNativeInverseSmooth (E:=Kq) hτ B₂ :=
    nativeClockSaturatedProduct_inverse_smooth hτ hΓ A₂ B₂ (hRead r₂ A₂)
  let f := clockSaturatedOverlap_coordinatesDiffeomorph hτ B₁ B₂ hF₁ hI₁ hF₂ hI₂
  let k := clockSaturatedOverlap_transverseDiffeomorph hτ B₁ B₂ hF₁ hI₁ hF₂ hI₂
  refine ⟨f,k,rfl,rfl,(clockSaturatedOverlap_nativeSmooth hτ B₁ B₂ hF₁ hI₂).2.1,?_⟩
  intro t a w y hy
  let v := clockSaturatedOverlap_diskInclusion B₁ B₂ w
  let σ := nativeClockTransverseSlice r₁ A₁.functional
  let x := clockSaturatedOverlap_point B₁ B₂ ((t:AddCircle τ)+a) w
  have hx : (x:L) = t +ᵥ (B₁.homeomorph (a,v) : L) := by
    calc
      (x:L) = ((t:AddCircle τ)+a) +ᵥ σ w.1 := B₁.homeomorph_apply (((t:AddCircle τ)+a),v)
      _ = (t:AddCircle τ) +ᵥ (a +ᵥ σ w.1) := add_vadd _ _ _
      _ = t +ᵥ (a +ᵥ σ w.1) :=
        actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe z m hm hAct μ hμ Ω hHam hAlt p q t _
      _ = t +ᵥ (B₁.homeomorph (a,v) : L) :=
        congrArg (fun l : L => t +ᵥ l) (B₁.homeomorph_apply (a,v)).symm
  have hY : y = x := Subtype.ext (hy.trans hx.symm)
  exact (congrArg B₂.homeomorph.symm hY).trans (clockSaturatedOverlap_readout B₁ B₂ ((t:AddCircle τ)+a) w)

#print axioms actualBookProperOrderScalarLevelSaturatedOverlap
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap
