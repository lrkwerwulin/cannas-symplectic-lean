import CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Metric Topology
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Rᵖ" => (N→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J

/-- The inverse readout of the genuinely signed physical
coordinate map is continuous, with its explicit affine origin. -/
theorem actualStockMixedMomentRead_affine_continuous
    (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ) (c:V) :
    Continuous (actualStockMixedMomentRead S R c) := by
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let D := actualStockMixedMomentEncodeLinear S R
  let D' := actualStockMixedMomentReadLinear S R
  have he (x:Y S) : x=D (Rₘ x)+Eₘ 0 := by
    have h := actualStockMixedMomentEncode_affine S R c (Rₘ x)
    rw [actualStockMixedMomentEncode_read S R c x] at h
    exact h
  have h : Rₘ=(fun x↦D' (x-Eₘ 0)) := by
    funext x
    have ha : x-Eₘ 0=D (Rₘ x) := by
      simpa only [add_sub_cancel_right] using congrArg (fun u:Y S↦u-Eₘ 0) (he x)
    rw [ha]
    exact (actualStockMixedMomentReadLinear_leftInverse S R (Rₘ x)).symm
  rw [show actualStockMixedMomentRead S R c=Rₘ from rfl,h]
  exact D'.continuous.comp (continuous_id.sub continuous_const)

/-- The physical subset of the exact smaller closed corner, not
an auxiliary open box or an extension across a collapsed side. -/
def actualStockPhysicalPotentialCorner (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ)
    (c ν:V) (r ε:ℝ) : Set V :=
  actualStockMixedMomentEncode S R c ⁻¹'
    actualGeneratingPotentialSubcorner S (actualStockMixedMomentEncode S R c ν) r ε

/-- This physical corner is closed and convex with nonempty ambient
interior, and is exactly the read image of the signed relative corner. -/
theorem actualStockPhysicalPotentialCorner_data
    (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ) (c ν:V) (r ε:ℝ) (hr:0<r) (he:0<ε)
    (hz:(actualStockMixedMomentEncode S R c ν).2=0) :
    let Eₘ := actualStockMixedMomentEncode S R c
    let Rₘ := actualStockMixedMomentRead S R c
    let K := actualGeneratingPotentialSubcorner S (Eₘ ν) r ε
    let Q := actualStockPhysicalPotentialCorner S R c ν r ε
    IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ ν∈Q ∧ Q=Rₘ '' K ∧ UniqueDiffOn ℝ Q := by
  intro Eₘ Rₘ K Q
  obtain ⟨hCl,hCv,hInt,_,hp,_⟩ := actualGeneratingPotentialSubcorner_data S (Eₘ ν) r ε hr he hz
  have hE := actualStockMixedMomentEncode_continuous S R c
  let T : V→ᵃ[ℝ]Y S :=
    (actualStockMixedMomentEncodeLinear S R).toLinearMap.toAffineMap+AffineMap.const ℝ V (Eₘ 0)
  have hT : (T:V→Y S)=Eₘ := funext (fun u↦(actualStockMixedMomentEncode_affine S R c u).symm)
  have hQ : Convex ℝ Q := by
    change Convex ℝ (Eₘ ⁻¹' K)
    rw [←hT]
    exact hCv.affine_preimage T
  have hI : (interior Q).Nonempty := by
    obtain ⟨x,hx⟩ := hInt
    let v := Rₘ x
    have hv : v∈Eₘ ⁻¹' interior K := by
      change actualStockMixedMomentEncode S R c (actualStockMixedMomentRead S R c x)∈interior K
      rwa [actualStockMixedMomentEncode_read]
    have hIn : Eₘ ⁻¹' interior K⊆interior Q :=
      interior_maximal (show Eₘ ⁻¹' interior K⊆Q from fun _ hu↦interior_subset (s:=K) hu)
        (isOpen_interior.preimage hE)
    exact ⟨v,hIn hv⟩
  refine ⟨hCl.preimage hE,hQ,hI,hp,?_,uniqueDiffOn_convex hQ hI⟩
  ext v
  constructor
  · intro hv
    exact ⟨Eₘ v,hv,actualStockMixedMomentRead_encode S R c v⟩
  · rintro ⟨u,hu,rfl⟩
    change actualStockMixedMomentEncode S R c (actualStockMixedMomentRead S R c u)∈K
    rwa [actualStockMixedMomentEncode_read]

/-- Shrink the radius of the small ball in the physical corner
while keeping the same anchor, same labeled zero coordinates,
and same squared box. Any prescribed actual open neighborhood of
that physical anchor then contains the whole new corner. -/
theorem exists_actualStockPhysicalPotentialCorner_shrink_into
    (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ) (c ν:V) (r ε:ℝ) (he:0<ε)
    (O:Set V) (hO:IsOpen O) (hν:ν∈O) :
    ∃ε'>0,ε'≤ε ∧ actualStockPhysicalPotentialCorner S R c ν r ε'⊆O := by
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let p := Eₘ ν
  have hp : p∈Rₘ ⁻¹' O := by
    change actualStockMixedMomentRead S R c (actualStockMixedMomentEncode S R c ν)∈O
    rwa [actualStockMixedMomentRead_encode]
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp
    ((hO.preimage (actualStockMixedMomentRead_affine_continuous S R c)).mem_nhds hp)
  let ε' := min ε δ
  have he' : 0<ε' := lt_min he hδ
  refine ⟨ε',he',min_le_left _ _,?_⟩
  intro v hv
  have hE : Eₘ v∈ball p δ :=
    closedBall_subset_ball ((half_lt_self he').trans_le (min_le_right _ _)) hv.1
  have hvO : actualStockMixedMomentRead S R c (actualStockMixedMomentEncode S R c v)∈O := hB hE
  rwa [actualStockMixedMomentRead_encode] at hvO

#print axioms actualStockMixedMomentRead_affine_continuous
#print axioms actualStockPhysicalPotentialCorner_data
#print axioms exists_actualStockPhysicalPotentialCorner_shrink_into
end CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
