import CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarSlicePhysicalRadical
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic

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

/-- The image of the same radical by the actual composed native
slice-to-M differential is the line of the real orbit clock in M. -/
theorem actualBookProperOrderScalarSlicePairing_physical_characteristic
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (p : S z m) (q : connectedComponent p) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hμ : ContMDiff IE IV ∞ μ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∀ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A)
      (v : Kq), v ∈ B.chart.target →
      let i := cyclicStratumComponentInclusion p
      let P := fun u : Kq ↦ (B.chart.symm u : connectedComponent p)
      (∀ u, (∀ w, Ω (i (P v)) u w = 0) → u = 0) →
      (∀ u, Ω (i (P v)) u u = 0) →
      let X := actualBookRealOrbitPhysicalGenerator (E:=E) z (i (P v))
      let L : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ P) v
      let R := (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B v).ker
      Module.finrank ℝ R = 1 ∧ X ≠ 0 ∧ R.map L.toLinearMap = Submodule.span ℝ {X} := by
  letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  dsimp only
  intro A B v hv hND hAlt
  let i := cyclicStratumComponentInclusion p
  let P := fun u : Kq ↦ (B.chart.symm u : connectedComponent p)
  let ωslice := actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B
  let J := nativeScalarHeightLevelSliceJet A B
  let L : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ P) v
  let Jᵢ : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) IE i (P v)
  let X := actualBookProperOrderComponentGenerator z m hm hAct p (P v)
  let Xphys := actualBookRealOrbitPhysicalGenerator (E:=E) z (i (P v))
  obtain ⟨Y,_,hY,_,hRad,_,hDim⟩ := actualBookProperOrderScalarSlicePairing_characteristic
    z m hm hAct μ p q Ω hμ hHam hΩ A B v hv hND hAlt
  have hi : ContMDiff 𝓘(ℝ,F) IE ∞ i := (actualBookCircleProperOrderComponent_native z m hm hAct p).2
  have hP := (nativeScalarHeightLevelSlice_hasMFDerivAt A B v hv).mdifferentiableAt
  have hL : L = Jᵢ.comp (J v) := mfderiv_comp v (hi.mdifferentiableAt (by simp)) hP
  have hX : Jᵢ X = Xphys := actualBookProperOrderComponentGenerator_pushforward z m hm hAct p (P v)
  have hX0 : Xphys ≠ 0 :=
    actualBookProperOrderPhysicalGenerator_ne_zero z m hAct (P v).1
  have hYx : L Y = Xphys := by
    rw [hL]
    change Jᵢ (J v Y) = Xphys
    rw [hY]
    exact hX
  refine ⟨hDim,hX0,?_⟩
  change (ωslice v).ker.map L.toLinearMap = Submodule.span ℝ {Xphys}
  rw [hRad,Submodule.map_span,Set.image_singleton]
  change Submodule.span ℝ {L Y} = _
  rw [hYx]

/-- Under original pointwise nondegeneracy and alternation one gets
actual charts, not supplied slice hypotheses. Every true point in
each such chart has the same physical characteristic-line formula. -/
theorem exists_actualBookProperOrderHeightLevel_physical_characteristic
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (p : S z m) (q : connectedComponent p) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hμ : ContMDiff IE IV ∞ μ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hAlt : ∀ (x : M) u, Ω x u u = 0) :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∃ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A),
      ∀ v ∈ B.chart.target,
        let R := (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B v).ker
        let X := actualBookRealOrbitPhysicalGenerator (E:=E) z (cyclicStratumComponentInclusion p (B.chart.symm v : connectedComponent p))
        let L : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (fun u ↦ cyclicStratumComponentInclusion p (B.chart.symm u : connectedComponent p)) v
        Module.finrank ℝ R = 1 ∧ X ≠ 0 ∧ R.map L.toLinearMap = Submodule.span ℝ {X} := by
  letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
  obtain ⟨A,B,_,_⟩ := exists_actualBookProperOrderComponentHeightLocalLevel_tangent z m hm
    hAct μ hμ Ω hHam hΩ p q (hND _)
  exact ⟨A,B,fun v hv => actualBookProperOrderScalarSlicePairing_physical_characteristic
    z m hm hAct μ p q Ω hμ hHam hΩ A B v hv (hND _) (hAlt _)⟩

#print axioms actualBookProperOrderScalarSlicePairing_physical_characteristic
#print axioms exists_actualBookProperOrderHeightLevel_physical_characteristic
end CannasHarness.Chapter28ActualBookProperOrderScalarSlicePhysicalRadical
