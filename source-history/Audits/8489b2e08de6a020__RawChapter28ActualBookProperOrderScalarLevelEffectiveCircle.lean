import CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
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
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative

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

/-- Literal order-two level with native phase group of period one
half. Both arguments vary in their inherited actual native atlases. -/
theorem raw_actual_book_order_two_effective_circle_joint_smooth
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let τ : ℝ := 1/2
    letI := actualAddCircleChartedSpace τ (by norm_num [τ])
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let I := 𝓘(ℝ,Kq)
    ContMDiff (ModelWithCorners.prod IR I) I ∞
      (fun x : AddCircle τ × nativeScalarHeightLevel H q ↦ x.1 +ᵥ x.2) := by
  exact (actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
    z 2 (by decide) hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd

/-- The original physical half period is removed by this actual phase
parameter; a quarter of the original unit period is not a return. -/
theorem raw_actual_book_order_two_effective_circle_half_not_quarter
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z 2) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let τ : ℝ := 1/2
    ((1/2:ℝ) : AddCircle τ) +ᵥ r = r ∧ ((1/4:ℝ) : AddCircle τ) +ᵥ r ≠ r := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/2
  change ((1/2:ℝ) : AddCircle τ) +ᵥ r = r ∧ ((1/4:ℝ) : AddCircle τ) +ᵥ r ≠ r
  constructor
  · have hzero : ((1/2:ℝ) : AddCircle τ) = (0:AddCircle τ) := AddCircle.coe_period τ
    rw [hzero]
    exact zero_vadd (AddCircle τ) r
  · intro hf
    have he : ((1/4:ℝ) : AddCircle τ) = 0 :=
      (actualBookProperOrderScalarLevelEffectiveCircleAddAction_fixed_iff
        z 2 hm hAct μ hμ Ω hHam hAlt p q _ r).mp hf
    have he' : ((1/4:ℝ) : AddCircle τ) = ((0:ℝ) : AddCircle τ) := he
    have hZ : (1/4:ℝ) - 0 ∈ AddSubgroup.zmultiples τ := QuotientAddGroup.eq_iff_sub_mem.mp he'
    rw [sub_zero] at hZ
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hZ
    change k • (1/2:ℝ) = 1/4 at hk
    rw [zsmul_eq_mul] at hk
    have hk2 : (k:ℝ) = 1/2 := by linarith
    have h0 : 0 < (k:ℝ) := by rw [hk2]; norm_num
    have h1 : (k:ℝ) < 1 := by rw [hk2]; norm_num
    have hk0 : 0 < k := by exact_mod_cast h0
    have hk1 : k < 1 := by exact_mod_cast h1
    omega

#print axioms raw_actual_book_order_two_effective_circle_joint_smooth
#print axioms raw_actual_book_order_two_effective_circle_half_not_quarter
