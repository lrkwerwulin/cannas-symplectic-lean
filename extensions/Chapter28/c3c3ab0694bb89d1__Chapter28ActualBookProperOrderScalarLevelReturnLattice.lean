import CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelReturnLattice
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleReturnLattice
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction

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

/-- The pointwise stabilizer of the actual level's real action is
exactly the original reciprocal return lattice. Its order parameter
is the true ambient stabilizer cardinal of this very point. -/
theorem actualBookProperOrderScalarLevelRealAddAction_stabilizer
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    AddAction.stabilizer ℝ r = AddSubgroup.zmultiples (1/(m:ℝ)) := by
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let s := ((r:connectedComponent p):S z m)
  have hN : (s:M) ∉ actualBookCircleFullFixedSet z := s.property.1
  obtain ⟨k,_,hR,_,_,_,hCard⟩ := actualBookUnitPhaseStabilizer_finite_cyclic_if_not_full
    z hAct (s:M) hN
  have hk : k = m := hCard.symm.trans s.property.2
  rw [hk] at hR
  change AddAction.stabilizer ℝ r = AddSubgroup.zmultiples (1/(m:ℝ))
  rw [←hR]
  ext t
  change (t +ᵥ r = r) ↔ t ∈ actualBookCircleRealReturnGroup z (s:M)
  rw [actualBookCircleRealReturnGroup_mem_iff]
  constructor
  · intro h
    exact congrArg (fun a : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q ↦
      (((a:connectedComponent p):S z m):M)) h
  · intro h
    exact Subtype.ext (Subtype.ext (Subtype.ext h))

#print axioms actualBookProperOrderScalarLevelRealAddAction_stabilizer
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelReturnLattice
