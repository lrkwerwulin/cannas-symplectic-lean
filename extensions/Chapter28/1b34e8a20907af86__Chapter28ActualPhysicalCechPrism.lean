import CannasHarness.Chapter28ActualPhysicalRadialCover
import CannasHarness.Chapter28ActualPhysicalCechApexContraction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter28ActualPhysicalCechPrism
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect

variable {ι α K N : Type} [Fintype N] [AddCommGroup K]
local notation "V" => (CircleProductModel N →L[ℝ] ℝ)

def actualPhysicalPrismEdge (d : ι → ι → ι → K) (f g : α → ι) (i j : α) : K :=
  d (f i) (g i) (g j) - d (f i) (f j) (g j)

omit [Fintype N] in
/-- The degree-2 prism has three actual four-term boundary
identities. One value inhabits all shifted vertices; repeated
indices are allowed and their cochain values are not suppressed. -/
theorem actualPhysicalPrismEdge_boundary
    (P : Set V) (U : ι → Set V) (d : ι → ι → ι → K)
    (hδ : ∀ i j k l, (actualQuad P U i j k l).Nonempty →
      d j k l - d i k l + d i j l - d i j k = 0)
    (f g : α → ι) (i j k : α) {x : V} (hx : x ∈ P)
    (hi : x ∈ U (f i) ∩ U (g i)) (hj : x ∈ U (f j) ∩ U (g j)) (hk : x ∈ U (f k) ∩ U (g k)) :
    actualPhysicalPrismEdge d f g i j + actualPhysicalPrismEdge d f g j k -
      actualPhysicalPrismEdge d f g i k = d (g i) (g j) (g k) - d (f i) (f j) (f k) := by
  have h₁ := hδ (f i) (g i) (g j) (g k) ⟨x,hx,hi.1,hi.2,hj.2,hk.2⟩
  have h₂ := hδ (f i) (f j) (g j) (g k) ⟨x,hx,hi.1,hj.1,hj.2,hk.2⟩
  have h₃ := hδ (f i) (f j) (f k) (g k) ⟨x,hx,hi.1,hj.1,hk.1,hk.2⟩
  unfold actualPhysicalPrismEdge
  calc
    _ = d (g i) (g j) (g k) - d (f i) (f j) (f k) -
      ((d (g i) (g j) (g k) - d (f i) (g j) (g k) + d (f i) (g i) (g k) - d (f i) (g i) (g j)) +
        (d (f j) (f k) (g k) - d (f i) (f k) (g k) + d (f i) (f j) (g k) - d (f i) (f j) (f k)) -
        (d (f j) (g j) (g k) - d (f i) (g j) (g k) + d (f i) (f j) (g k) - d (f i) (f j) (g j))) := by abel
    _ = _ := by rw [h₁,h₂,h₃,zero_add,sub_zero,sub_zero]

def actualPhysicalRadialPrismCorrection {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b : V} (L : ActualPhysicalRadialLabels B b)
    (d : ι → ι → ι → K) (i j : ↥B.centers) : K :=
  d L.terminal_parent L.terminal_parent L.terminal_parent -
    ∑ t ∈ Finset.range L.steps, actualPhysicalPrismEdge d (L.label t) (L.label (t+1)) i j

/-- Telescoping the adjacent genuine fourfold identities. The
constant terminal term keeps the exact repeated-index defect;
it need not vanish or be arbitrarily normalized. -/
theorem actualPhysicalRadialPrismCorrection_boundary {P : Set V} {U : ι → Set V}
    {B : ActualPhysicalLebesgueBallCover P U} {b : V} (L : ActualPhysicalRadialLabels B b)
    (hP : Convex ℝ P) (hb : b ∈ P) (d : ι → ι → ι → K)
    (hδ : ∀ i j k l, (actualQuad P U i j k l).Nonempty →
      d j k l - d i k l + d i j l - d i j k = 0)
    (i j k : ↥B.centers) (hne : (actualTriple P B.window i j k).Nonempty) :
    actualPhysicalRadialPrismCorrection L d i j + actualPhysicalRadialPrismCorrection L d j k -
      actualPhysicalRadialPrismCorrection L d i k = d (L.label 0 i) (L.label 0 j) (L.label 0 k) := by
  obtain ⟨q,hq,hi,hj,hk⟩ := hne
  let z (t : ℕ) := d (L.label t i) (L.label t j) (L.label t k)
  let edge (t : ℕ) := actualPhysicalPrismEdge d (L.label t) (L.label (t+1))
  have hAdj (t : ℕ) (ht : t < L.steps) : edge t i j + edge t j k - edge t i k = z (t+1) - z t := by
    have hXi := L.two_parent_witness hP hb ht i hq hi
    have hXj := L.two_parent_witness hP hb ht j hq hj
    have hXk := L.two_parent_witness hP hb ht k hq hk
    exact actualPhysicalPrismEdge_boundary P U d hδ (L.label t) (L.label (t+1)) i j k hXi.1 hXi.2 hXj.2 hXk.2
  have hTel (m : ℕ) (hm : m ≤ L.steps) :
      (∑ t ∈ Finset.range m, (edge t i j + edge t j k - edge t i k)) = z m - z 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hm),hAdj m (Nat.lt_of_succ_le hm)]
      abel
  have hs := hTel L.steps le_rfl
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hs
  have ht : z L.steps = d L.terminal_parent L.terminal_parent L.terminal_parent := by
    simp only [z,L.terminal]
  rw [ht] at hs
  calc
    _ = d L.terminal_parent L.terminal_parent L.terminal_parent -
      ((∑ t ∈ Finset.range L.steps, edge t i j) + (∑ t ∈ Finset.range L.steps, edge t j k) -
        (∑ t ∈ Finset.range L.steps, edge t i k)) := by
      unfold actualPhysicalRadialPrismCorrection
      change _ - (∑ t ∈ Finset.range L.steps, edge t i j) + (_ - (∑ t ∈ Finset.range L.steps, edge t j k)) -
        (_ - (∑ t ∈ Finset.range L.steps, edge t i k)) = _
      abel
    _ = z 0 := by rw [hs]; abel
    _ = _ := rfl

#print axioms actualPhysicalPrismEdge_boundary
#print axioms actualPhysicalRadialPrismCorrection_boundary
end CannasHarness.Chapter28ActualPhysicalCechPrism
