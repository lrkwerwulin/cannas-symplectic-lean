import CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation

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

/-- One genuine physical translate in the level propagates to all
representatives of that same stock orbit class, by the old clock. -/
theorem actualBookScalarLevelFixedPhase_lift_transfers_on_orbit
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    ∀ (g : T) (x y x' : L), π x = π y → ι x' = g • ι x →
      ∃ y' : L, ι y' = g • ι y ∧ π y' = π x' := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  change ∀ (g : T) (x y x' : L), π x = π y → ι x' = g • ι x →
      ∃ y' : L, ι y' = g • ι y ∧ π y' = π x'
  intro g x y x' h hx
  obtain ⟨t,ht⟩ :=
    (actualBookScalarLevelProjection_eq_iff_physical_clock z m hm hAct μ hμ Ω hHam hAlt p q y x).mp h.symm
  let y' : L := (t:P) +ᵥ x'
  refine ⟨y',?_,clockOrbitProjection_vadd (t:P) x'⟩
  calc
    ι y' = actualBookUnitCircleRealAction z (t,ι x') :=
      actualBookScalarLevelRealPhase_physical z m hm hAct μ hμ Ω hHam hAlt p q t x'
    _ = actualBookUnitCircleRealAction z (t,g • ι x) :=
      congrArg (fun a : M => actualBookUnitCircleRealAction z (t,a)) hx
    _ = g • actualBookUnitCircleRealAction z (t,ι x) :=
      (actualBookFixedAmbientPhase_commutes_with_original_clock z g t (ι x)).symm
    _ = g • ι y := congrArg (fun a : M => g • a) ht.symm


/-- If genuine translated representatives exist, the same orbit
relation is preserved and reflected by the original fixed phase.
Reflection uses its actual inverse phase. -/
theorem actualBookScalarLevelFixedPhase_orbit_class_eq_iff
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    ∀ (g : T) (x y x' y' : L), ι x' = g • ι x → ι y' = g • ι y →
      (π x' = π y' ↔ π x = π y) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  change ∀ (g : T) (x y x' y' : L), ι x' = g • ι x → ι y' = g • ι y →
      (π x' = π y' ↔ π x = π y)
  have hInc := actualBookScalarLevelPhysicalInclusion_injective z m μ p q
  have hmono (g : T) (x y x' y' : L) (h : π x = π y)
      (hx : ι x' = g • ι x) (hy : ι y' = g • ι y) : π x' = π y' := by
    obtain ⟨w,hw,hq⟩ :=
      actualBookScalarLevelFixedPhase_lift_transfers_on_orbit z m hm hAct μ hμ Ω hHam hAlt p q g x y x' h hx
    have e : w = y' := hInc (hw.trans hy.symm)
    exact hq.symm.trans (congrArg π e)
  intro g x y x' y' hx hy
  constructor
  · intro h
    have hix : ι x = g⁻¹ • ι x' := by rw [hx,inv_smul_smul]
    have hiy : ι y = g⁻¹ • ι y' := by rw [hy,inv_smul_smul]
    exact hmono g⁻¹ x' y' x y h hix hiy
  · exact fun h => hmono g x y x' y' h hx hy


/-- Even existence of an in-level image depends only on the
actual initial orbit class. -/
theorem actualBookScalarLevelFixedPhase_lift_existence_class_invariant
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    ∀ (g : T) (x y : L), π x = π y →
      ((∃ x' : L, ι x' = g • ι x) ↔ (∃ y' : L, ι y' = g • ι y)) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  change ∀ (g : T) (x y : L), π x = π y →
      ((∃ x' : L, ι x' = g • ι x) ↔ (∃ y' : L, ι y' = g • ι y))
  intro g x y h
  constructor
  · rintro ⟨x',hx⟩
    obtain ⟨w,hw,_⟩ :=
      actualBookScalarLevelFixedPhase_lift_transfers_on_orbit z m hm hAct μ hμ Ω hHam hAlt p q g x y x' h hx
    exact ⟨w,hw⟩
  · rintro ⟨y',hy⟩
    obtain ⟨w,hw,_⟩ :=
      actualBookScalarLevelFixedPhase_lift_transfers_on_orbit z m hm hAct μ hμ Ω hHam hAlt p q g y x y' h.symm hy
    exact ⟨w,hw⟩


/-- One fixed phase has a unique target class on its genuinely
represented domain. That domain is not assumed to be all classes. -/
theorem actualBookScalarLevelFixedPhase_unique_target_on_actual_domain
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    ∀ (g : T) (b : Q), (∃ x y : L, π x = b ∧ ι y = g • ι x) →
      ∃! c : Q, ∃ x y : L, π x = b ∧ π y = c ∧ ι y = g • ι x := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  change ∀ (g : T) (b : Q), (∃ x y : L, π x = b ∧ ι y = g • ι x) →
      ∃! c : Q, ∃ x y : L, π x = b ∧ π y = c ∧ ι y = g • ι x
  intro g b h
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨π y,⟨x,y,hx,rfl,hy⟩,?_⟩
  rintro c ⟨x',y',hx',hy',hphys⟩
  have e : π y' = π y :=
    (actualBookScalarLevelFixedPhase_orbit_class_eq_iff
      z m hm hAct μ hμ Ω hHam hAlt p q g x' x y' y hphys hy).mpr (hx'.trans hx.symm)
  exact hy'.symm.trans e

#print axioms actualBookScalarLevelFixedPhase_lift_transfers_on_orbit
#print axioms actualBookScalarLevelFixedPhase_orbit_class_eq_iff
#print axioms actualBookScalarLevelFixedPhase_lift_existence_class_invariant
#print axioms actualBookScalarLevelFixedPhase_unique_target_on_actual_domain
end CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer
