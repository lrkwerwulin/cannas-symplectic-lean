import CannasHarness.Chapter28ActualBookProperOrderScalarLevelReturnLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelReturnLattice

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

/-- The actual original clock is constant on the real representatives
of the true reciprocal-period class, by its exact return subgroup. -/
def actualBookProperOrderScalarLevelEffectiveCircleClock
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) (a : AddCircle (1/(m:ℝ)))
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q := by
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/(m:ℝ)
  refine Quotient.liftOn a (fun t : ℝ ↦ t +ᵥ r) ?_
  intro t u htu
  have he : (t : AddCircle τ) = (u : AddCircle τ) := Quotient.sound htu
  have hD : t-u ∈ AddSubgroup.zmultiples τ := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hSt : AddAction.stabilizer ℝ r = AddSubgroup.zmultiples τ :=
    actualBookProperOrderScalarLevelRealAddAction_stabilizer z m hm hAct μ hμ Ω hHam hAlt p q r
  have hFix : (t-u) +ᵥ r = r := (AddAction.mem_stabilizer_iff).mp (hSt.symm ▸ hD)
  calc
    t +ᵥ r = ((t-u)+u) +ᵥ r := by rw [sub_add_cancel]
    _ = u +ᵥ ((t-u) +ᵥ r) := by rw [add_comm (t-u) u,add_vadd]
    _ = u +ᵥ r := congrArg (fun x ↦ u +ᵥ x) hFix

/-- Same native level carrier; the parameter group is the literal
reciprocal-period AddCircle, not an orbit quotient of the level. -/
@[reducible] def actualBookProperOrderScalarLevelEffectiveCircleAddAction
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    AddAction (AddCircle (1/(m:ℝ))) (nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) := by
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let ρ := actualBookProperOrderScalarLevelEffectiveCircleClock z m hm hAct μ hμ Ω hHam hAlt p q
  refine { vadd := ρ, add_vadd := ?_, zero_vadd := ?_ }
  · intro a b r
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective b
    let τ : ℝ := 1/(m:ℝ)
    change ρ ((t : AddCircle τ) + (u : AddCircle τ)) r = ρ (t : AddCircle τ) (ρ (u : AddCircle τ) r)
    rw [← AddCircle.coe_add]
    exact add_vadd t u r
  · intro r
    exact zero_vadd ℝ r

/-- The actual descended action at the canonical class of a real time
is exactly the original real action at that same time, not rescaled. -/
theorem actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    ∀ (t : ℝ) (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q),
      (t : AddCircle (1/(m:ℝ))) +ᵥ r = t +ᵥ r :=
  fun _ _ => rfl

/-- Freeness at each actual point of the original proper-order level,
since the killed periods are all and only the actual returns. -/
theorem actualBookProperOrderScalarLevelEffectiveCircleAddAction_fixed_iff
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    ∀ (a : AddCircle (1/(m:ℝ))) (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q),
      a +ᵥ r = r ↔ a = 0 := by
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/(m:ℝ)
  change ∀ (a : AddCircle τ) (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q),
    a +ᵥ r = r ↔ a = 0
  intro a r
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
  change (t +ᵥ r = r) ↔ (t : AddCircle τ) = ((0:ℝ) : AddCircle τ)
  have hSt : AddAction.stabilizer ℝ r = AddSubgroup.zmultiples τ :=
    actualBookProperOrderScalarLevelRealAddAction_stabilizer z m hm hAct μ hμ Ω hHam hAlt p q r
  change t ∈ AddAction.stabilizer ℝ r ↔ _
  rw [hSt,QuotientAddGroup.eq_iff_sub_mem,sub_zero]

#print axioms actualBookProperOrderScalarLevelEffectiveCircleClock
#print axioms actualBookProperOrderScalarLevelEffectiveCircleAddAction
#print axioms actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
#print axioms actualBookProperOrderScalarLevelEffectiveCircleAddAction_fixed_iff
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
