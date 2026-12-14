import CannasHarness.Chapter28ActualBookProperOrderScalarLevelIntrinsicTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelIntrinsicTangent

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

/-- In the original ambient M the intrinsic level inclusion is still
injective on tangent spaces. Its actual image is the original proper-order
fixed tangent intersected with the true ambient scalar-moment kernel. -/
theorem actualBookProperOrderScalarLevel_physical_tangent
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let N := connectedComponent p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → N)
    let i := cyclicStratumComponentInclusion p
    ∀ r : nativeScalarHeightLevel H q,
      let d : Kq →L[ℝ] F := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) j r
      let L : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) IE i (j r)
      let β : E →L[ℝ] ℝ := mfderiv IE IR (actualBookScalarMomentAlong μ z) (i (j r))
      let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r
      J = L.comp d ∧ Injective J ∧ J.toLinearMap.range = K z m (j r : S z m) ⊓ β.ker := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let N := connectedComponent p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IF := 𝓘(ℝ,F)
  let IK := 𝓘(ℝ,Kq)
  let j := (Subtype.val : nativeScalarHeightLevel H q → N)
  let i := cyclicStratumComponentInclusion p
  dsimp only
  intro r
  let x := j r
  let d : Kq →L[ℝ] F := mfderiv IK IF j r
  let L : F →L[ℝ] E := mfderiv IF IE i x
  let β : E →L[ℝ] ℝ := mfderiv IE IR (actualBookScalarMomentAlong μ z) (i x)
  let J : Kq →L[ℝ] E := mfderiv IK IE (i ∘ j) r
  let Lfix := K z m (x:S z m)
  have hi : ContMDiff IF IE ∞ i := (actualBookCircleProperOrderComponent_native z m hm hAct p).2
  have hj : ContMDiff IK IF ∞ j :=
    (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.1
  have hJ : J = L.comp d := mfderiv_comp r (hi.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hH : ContMDiff IE IR ∞ (actualBookScalarMomentAlong μ z) :=
    actualBookScalarMomentAlong_native_contMDiff z μ hμ
  have hβ : nativeScalarHeightJet (E:=F) H x = β.comp L :=
    mfderiv_comp x (hH.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  obtain ⟨hLi,hLr⟩ := actualBookProperOrderComponent_inclusion_jet z m hm hAct p x
  have hLr' : L.toLinearMap.range = Lfix := hLr
  obtain ⟨_,_,hdi,hdr⟩ := actualBookProperOrderScalarLevel_i_hasMFDerivAt_and_range
    z m hm hAct μ hμ Ω hHam hΩ hND p q r
  have hRan : J.toLinearMap.range = Lfix ⊓ β.ker := by
    rw [hJ]
    ext u
    change (∃ v : Kq, L (d v) = u) ↔ u ∈ Lfix ∧ β u = 0
    constructor
    · rintro ⟨v,rfl⟩
      constructor
      · rw [←hLr']
        exact ⟨d v,rfl⟩
      · have h := (show d v ∈ d.toLinearMap.range from ⟨v,rfl⟩)
        rw [hdr] at h
        change nativeScalarHeightJet (E:=F) H x (d v) = 0 at h
        rw [hβ] at h
        exact h
    · rintro ⟨hu,hβu⟩
      have huL : u ∈ L.toLinearMap.range := hLr'.symm ▸ hu
      obtain ⟨w,hw⟩ := huL
      change L w = u at hw
      have hwD : w ∈ d.toLinearMap.range := by
        rw [hdr]
        change nativeScalarHeightJet (E:=F) H x w = 0
        rw [hβ]
        change β (L w) = 0
        rwa [hw]
      obtain ⟨v,hv⟩ := hwD
      exact ⟨v,(congrArg L hv).trans hw⟩
  have hIJ : Injective J := by
    rw [hJ]
    exact hLi.comp hdi
  exact ⟨hJ,hIJ,hRan⟩

#print axioms actualBookProperOrderScalarLevel_physical_tangent
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent
