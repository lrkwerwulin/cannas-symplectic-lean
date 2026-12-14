import CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
open CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
theorem actualBookProperOrderScalarLevelTorusOnLevel_one
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (x : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q (1:T) x = x :=
  Subtype.ext (actualBookProperOrderTorusOnComponent_one z m hAct p x.val)

theorem actualBookProperOrderScalarLevelTorusOnLevel_mul
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (g k : T) (x : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q (g*k) x = actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g (actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q k x) :=
  Subtype.ext (actualBookProperOrderTorusOnComponent_mul z m hAct p g k x.val)

/-- The original torus operations corestricted to the actual level. -/
@[implicit_reducible] def actualBookProperOrderScalarLevelTorusMulAction
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) : MulAction T (nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) where
  smul := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  one_smul := actualBookProperOrderScalarLevelTorusOnLevel_one z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  mul_smul := actualBookProperOrderScalarLevelTorusOnLevel_mul z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q

theorem actualBookProperOrderScalarLevelTorusOnLevel_continuous
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) :
    Continuous (fun gx : T × (nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) => actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q gx.1 gx.2) := by
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  have hC : Continuous (fun gx : T × L => (gx.1,(gx.2:connectedComponent p))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((actualBookProperOrderTorusOnComponent_continuous z m hAct p).comp hC).subtype_mk
    (fun gx => (actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q gx.1 gx.2).property)

/-- Each original fixed phase acts on exactly this inherited level
topology, with inverse the genuine original inverse phase. -/
def actualBookProperOrderScalarLevelTorusHomeomorph
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (g : T) :
    (nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) ≃ₜ (nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) where
  toFun := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g
  invFun := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g⁻¹
  left_inv := fun x => by
    rw [← actualBookProperOrderScalarLevelTorusOnLevel_mul,inv_mul_cancel,
      actualBookProperOrderScalarLevelTorusOnLevel_one]
  right_inv := fun x => by
    rw [← actualBookProperOrderScalarLevelTorusOnLevel_mul,mul_inv_cancel,
      actualBookProperOrderScalarLevelTorusOnLevel_one]
  continuous_toFun := (actualBookProperOrderScalarLevelTorusOnLevel_continuous z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q).comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (actualBookProperOrderScalarLevelTorusOnLevel_continuous z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q).comp
    (continuous_const.prodMk continuous_id)

/-- Equality of the original physical image of the fixed level
under every ambient phase, not just a statement about a modeled
level or a relation defined on some representatives. -/
theorem actualBookProperOrderScalarLevelTorus_image_physicalLevel
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (g : T) :
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let i := fun r : L => (((r:connectedComponent p):S z m):M)
    (fun a : M => g • a) '' range i = range i := by
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let i := fun r : L => (((r:connectedComponent p):S z m):M)
  let F := actualBookProperOrderScalarLevelTorusHomeomorph z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g
  have hF (x : L) : i (F x) = g • i x :=
    actualBookProperOrderScalarLevelTorusOnLevel_physical z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x
  change (fun a : M => g • a) '' range i = range i
  apply Subset.antisymm
  · rintro _ ⟨a,⟨x,rfl⟩,rfl⟩
    exact ⟨F x,hF x⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨i (F.symm x),mem_range_self _,?_⟩
    exact (hF (F.symm x)).symm.trans (congrArg i (F.apply_symm_apply x))

#print axioms actualBookProperOrderScalarLevelTorusMulAction
#print axioms actualBookProperOrderScalarLevelTorusOnLevel_continuous
#print axioms actualBookProperOrderScalarLevelTorusHomeomorph
#print axioms actualBookProperOrderScalarLevelTorus_image_physicalLevel
end CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction
