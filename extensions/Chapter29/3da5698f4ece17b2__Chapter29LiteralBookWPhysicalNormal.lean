import CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient

variable {K I : Type} (normal : I → K → ℤ) (rows : Finset I)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "L" => (D → ℝ)
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)

def bookWPhysicalNormalRow (j : D) : E := fun k => (normal j.val k : ℝ)

local notation "R" => bookWPhysicalNormalRow normal rows

/-- The full real normal map on the original retained facets, with
the same signed rows as the literal construction. -/
def bookWPhysicalRealNormal : L →ₗ[ℝ] E where
  toFun u := ∑ j : D, u j • R j
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

local notation "β" => bookWPhysicalRealNormal normal rows

theorem bookWPhysicalRealNormal_apply (u : L) :
    β u = ∑ j : D, u j • R j := rfl

theorem bookWPhysicalRealNormal_single (j : D) [DecidableEq D] :
    β (Pi.single j (1 : ℝ)) = R j := by
  rw [bookWPhysicalRealNormal_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,zero_smul]
  · simp

/-- The actual full period-one phase normal map. In additive phases
an integer signed exponent is a literal integer multiple. -/
def bookWPhysicalPhaseNormal : S →+ T where
  toFun u k := ∑ j : D, normal j.val k • u j
  map_zero' := by funext k; simp
  map_add' _ _ := by
    funext k
    simp only [Pi.add_apply,zsmul_add,Finset.sum_add_distrib]

local notation "b" => bookWPhysicalPhaseNormal normal rows

theorem bookWPhysicalPhaseNormal_apply (u : S) (k : K) :
    b u k = ∑ j : D, normal j.val k • u j := rfl

theorem bookWPhysicalPhaseNormal_period (u : L) :
    b (literalBookStockPeriod D u) = literalBookStockPeriod K (β u) := by
  funext k
  rw [bookWPhysicalPhaseNormal_apply]
  let c := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change (∑ j : D, normal j.val k • c (u j)) = c ((∑ j : D, u j • R j) k)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    change normal j.val k • c (u j) = c (u j * (normal j.val k : ℝ))
    rw [mul_comm]
    simpa only [zsmul_eq_mul] using (map_zsmul c (normal j.val k) (u j)).symm)

theorem bookWPhysicalPhaseNormal_surjective (h : Surjective β) : Surjective b := by
  intro t
  obtain ⟨x,rfl⟩ := literalBookStockPeriod_surjective K t
  obtain ⟨u,rfl⟩ := h x
  exact ⟨literalBookStockPeriod D u,bookWPhysicalPhaseNormal_period normal rows u⟩

#print axioms bookWPhysicalRealNormal_apply
#print axioms bookWPhysicalRealNormal_single
#print axioms bookWPhysicalPhaseNormal_apply
#print axioms bookWPhysicalPhaseNormal_period
#print axioms bookWPhysicalPhaseNormal_surjective
end CannasHarness.Chapter29LiteralBookWPhysicalNormal
