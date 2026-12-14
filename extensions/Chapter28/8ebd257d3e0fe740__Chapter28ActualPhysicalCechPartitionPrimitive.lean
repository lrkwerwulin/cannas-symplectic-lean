import CannasHarness.Chapter28ActualPhysicalCechApexContraction
import CannasHarness.Chapter28ActualFinitePhysicalPartition
import CannasHarness.Chapter28ActualRelativePhysicalBump

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology BigOperators
namespace CannasHarness.Chapter28ActualPhysicalCechPartitionPrimitive
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalCechApexContraction
open CannasHarness.Chapter28ActualFinitePhysicalPartition
open CannasHarness.Chapter28ActualRelativePhysicalBump

variable {ι N : Type} [Fintype ι] [Fintype N]
local notation "V" => (CircleProductModel N →L[ℝ] ℝ)

def actualCechPartitionScalar {P : Set V} {U : ι → Set V}
    (B : ActualFinitePhysicalBumpPartition P U) (F : ActualAdditivePhysicalCech P U) (i : ι) (v : V) : ℝ :=
  (∑ j, B.bump j v * F.scalar j i v) / ∑ j, B.bump j v

/-- Every summand only uses its smooth physical potential on the
true overlap. The corresponding numerator is zero near points
outside that parent and denominators stay positive on the range. -/
theorem actualCechPartitionScalar_smooth {P : Set V} {U : ι → Set V} (ho : ∀ i, IsOpen (U i))
    (B : ActualFinitePhysicalBumpPartition P U) (F : ActualAdditivePhysicalCech P U) (i : ι) :
    ContDiffOn ℝ ∞ (actualCechPartitionScalar B F i) (P ∩ U i) := by
  classical
  have hn : ContDiffOn ℝ ∞ (fun v : V ↦ ∑ j, B.bump j v * F.scalar j i v) (P ∩ U i) := by
    apply ContDiffOn.sum (s := Finset.univ)
    intro j _
    exact actualRelativePhysicalBump_contDiffOn (P ∩ U i) (actualPair P U j i) (U j) (ho j)
      (fun _ hx ↦ ⟨hx.1.1,hx.2,hx.1.2⟩) (B.bump j) (F.scalar j i) (B.smooth j)
      (B.support_inside j) (F.smooth j i)
  have hd : ContDiff ℝ ∞ (fun v : V ↦ ∑ j, B.bump j v) := ContDiff.sum (s := Finset.univ) (fun j _ ↦ B.smooth j)
  exact hn.div hd.contDiffOn (fun v hv ↦ (B.sum_pos v hv.1).ne')

/-- Exact finite scalar gluing on the real pair: all the true
triple equalities are used only where the corresponding
coefficient is active. No derivatives of partition weights
are dropped to obtain this identity. -/
theorem actualCechPartitionScalar_difference {P : Set V} {U : ι → Set V}
    (B : ActualFinitePhysicalBumpPartition P U) (F : ActualAdditivePhysicalCech P U) (i j : ι) :
    EqOn (fun v ↦ actualCechPartitionScalar B F j v - actualCechPartitionScalar B F i v)
      (F.scalar i j) (actualPair P U i j) := by
  classical
  intro v hv
  have hd := (B.sum_pos v hv.1).ne'
  have hu :
      (∑ k, B.bump k v * F.scalar k j v) =
        (∑ k, B.bump k v * F.scalar k i v) + (∑ k, B.bump k v) * F.scalar i j v := by
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : v ∈ U k
    · rw [← F.add_cocycle k i j v ⟨hv.1,hk,hv.2⟩,mul_add]
    · have hz : B.bump k v = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hk (B.support_inside k h))
      simp only [hz,zero_mul,zero_add]
  change (∑ k, B.bump k v * F.scalar k j v) / (∑ k, B.bump k v) -
    (∑ k, B.bump k v * F.scalar k i v) / (∑ k, B.bump k v) = F.scalar i j v
  rw [hu,add_div]
  have he : ((∑ k, B.bump k v) * F.scalar i j v) / (∑ k, B.bump k v) = F.scalar i j v := by
    rw [mul_comm,mul_div_cancel_right₀ _ hd]
  rw [he,add_sub_cancel_left]

/-- The equality of literal within differentials on the actual
closed faces follows by genuine local differentiation of the
scalar equality. -/
theorem actualCechPartitionScalar_differential {P : Set V} {U : ι → Set V}
    (hP : Convex ℝ P) (hi : (interior P).Nonempty) (ho : ∀ i, IsOpen (U i))
    (B : ActualFinitePhysicalBumpPartition P U) (F : ActualAdditivePhysicalCech P U) (i j : ι) :
    EqOn (fun v ↦ fderivWithin ℝ (actualCechPartitionScalar B F j) (P ∩ U j) v -
      fderivWithin ℝ (actualCechPartitionScalar B F i) (P ∩ U i) v)
      (fderivWithin ℝ (F.scalar i j) (actualPair P U i j)) (actualPair P U i j) := by
  intro v hv
  have hi₀ : actualPair P U i j ⊆ P ∩ U i := fun _ hh ↦ ⟨hh.1,hh.2.1⟩
  have hj₀ : actualPair P U i j ⊆ P ∩ U j := fun _ hh ↦ ⟨hh.1,hh.2.2⟩
  have hDj := ((actualCechPartitionScalar_smooth ho B F j).differentiableOn (by simp) _ (hj₀ hv)).hasFDerivWithinAt.mono hj₀
  have hDi := ((actualCechPartitionScalar_smooth ho B F i).differentiableOn (by simp) _ (hi₀ hv)).hasFDerivWithinAt.mono hi₀
  have hD := (hDj.sub hDi).congr' (actualCechPartitionScalar_difference B F i j).symm hv
  exact (hD.fderivWithin (((uniqueDiffOn_convex hP hi).inter ((ho i).inter (ho j))) _ hv)).symm

#print axioms actualCechPartitionScalar_smooth
#print axioms actualCechPartitionScalar_difference
#print axioms actualCechPartitionScalar_differential
end CannasHarness.Chapter28ActualPhysicalCechPartitionPrimitive
