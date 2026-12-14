import CannasHarness.Chapter28ActualBookPrimitiveOpenConePeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology BigOperators
namespace CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice

variable {n : ℕ}
local notation "Z" => (Fin n → ℤ)
local notation "P" => AddCircle (1 : ℝ)
local notation "T" => ActualBookUnitTorus n

/-- The actual period-one circle in the unchanged ambient torus, with
coordinate exponents in the original integer Lie lattice. -/
def actualBookUnitCircleAlong (z : Z) : Multiplicative P →* T where
  toFun a := Multiplicative.ofAdd (fun i ↦ z i • Multiplicative.toAdd a)
  map_one' := by
    change (fun i ↦ z i • (0 : P)) = 0
    funext i
    exact smul_zero _
  map_mul' a b := by
    change (fun i ↦ z i • (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
      (fun i ↦ z i • Multiplicative.toAdd a + z i • Multiplicative.toAdd b)
    funext i
    exact smul_add _ _ _

theorem actualBookUnitCircleAlong_literal_phase (z : Z) (t : ℝ) :
    actualBookUnitCircleAlong z (Multiplicative.ofAdd (t : P)) =
      actualBookUnitTimeParameter n (t • actualBookIntegralLieEmbedding n z) := by
  change (fun i ↦ z i • (t : P)) =
    (fun i ↦ ((t • actualBookIntegralLieEmbedding n z) i : P))
  funext i
  rw [← AddCircle.coe_zsmul]
  have h : (z i) • t = (t • actualBookIntegralLieEmbedding n z) i := by
    simp only [zsmul_eq_mul,Pi.smul_apply,smul_eq_mul,actualBookIntegralLieEmbedding_apply]
    exact mul_comm _ _
  rw [h]

private def circleAlongPhaseReadout (c : Z) (a : T) : Multiplicative P :=
  Multiplicative.ofAdd (∑ i, c i • Multiplicative.toAdd a i)

private theorem circleAlongPhaseReadout_leftInverse (z c : Z) (h : c ⬝ᵥ z = 1) :
    LeftInverse (circleAlongPhaseReadout c) (actualBookUnitCircleAlong z) := by
  intro a
  change (∑ i, c i • (z i • Multiplicative.toAdd a)) = Multiplicative.toAdd a
  simp only [smul_smul,← Finset.sum_smul]
  change (c ⬝ᵥ z) • Multiplicative.toAdd a = Multiplicative.toAdd a
  rw [h,one_smul]

theorem actualBookUnitCircleAlong_isClosedEmbedding (z c : Z) (h : c ⬝ᵥ z = 1) :
    IsClosedEmbedding (actualBookUnitCircleAlong z) := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hHaus : T2Space P := by
    apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
    let f : ℝ → P := fun x ↦ (x : P)
    have hq : IsQuotientMap f := isQuotientMap_quotient_mk'
    apply hq.isCoinducing.isClosed_preimage.mp
    have hk : f ⁻¹' ({0} : Set P) = range (fun k : ℤ ↦ (k : ℝ)) := by
      ext x
      change (x : P) = 0 ↔ ∃ k : ℤ, (k : ℝ) = x
      simpa only [Int.smul_one_eq_cast] using
        (AddCircle.coe_eq_zero_iff (p:=(1:ℝ)) (x:=x))
    rw [hk]
    exact Int.isClosedEmbedding_coe_real.isClosed_range
  letI : T2Space P := hHaus
  letI : T2Space T := (inferInstance : T2Space (Fin n → P))
  have hc : Continuous (actualBookUnitCircleAlong z) := by
    change Continuous (fun a : P ↦ fun i ↦ z i • a)
    exact continuous_pi (fun i ↦ continuous_zsmul (z i))
  exact hc.isClosedEmbedding (circleAlongPhaseReadout_leftInverse z c h).injective

#print axioms actualBookUnitCircleAlong_literal_phase
#print axioms actualBookUnitCircleAlong_isClosedEmbedding
end CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
