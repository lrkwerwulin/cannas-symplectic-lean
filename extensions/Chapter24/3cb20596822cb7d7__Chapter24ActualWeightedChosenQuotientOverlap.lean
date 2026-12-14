import CannasHarness.Chapter24ActualWeightedChosenPivotOverlap

/-! Cannas da Silva §24.5. Both independently given old quotient charts
see the same actual open image of the phase-corrected transition; its
fibers in the new patches are precisely the actual point stabilizers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedChosenQuotientOverlap

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedMatchedPivotQuotients
  Chapter24ActualWeightedChosenPivotOverlap

variable {n : ℕ}

theorem actualWeightedChosen_source_fibers {w : Fin n → ℕ} {i j : Fin n}
    {v : Transverse i} {u : Transverse j} {r s : ℝ} {x : Transverse i} {y : Transverse j}
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    {a b : Transverse i} (ha : a ∈ m.map.source) (hb : b ∈ m.map.source) :
    complexQuotientMk w (sliceVector i a) = complexQuotientMk w (sliceVector i b) ↔
      ∃ g : actualWeightedAffineStabilizer w i x, residualScale w i g.val b = a := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (slicePoint_eq_iff w i a b).1 (Subtype.ext h)
    exact ⟨⟨g,m.source_orbit_separates g b hb (hg.symm ▸ ha)⟩,hg⟩
  · rintro ⟨g,hg⟩
    exact congrArg Subtype.val ((slicePoint_eq_iff w i a b).2 ⟨g.val,hg⟩)

theorem actualWeightedChosen_target_fibers {w : Fin n → ℕ} {i j : Fin n}
    {v : Transverse i} {u : Transverse j} {r s : ℝ} {x : Transverse i} {y : Transverse j}
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    {a b : Transverse j} (ha : a ∈ m.map.target) (hb : b ∈ m.map.target) :
    complexQuotientMk w (sliceVector j a) = complexQuotientMk w (sliceVector j b) ↔
      ∃ h : actualWeightedAffineStabilizer w j y, residualScale w j h.val b = a := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (slicePoint_eq_iff w j a b).1 (Subtype.ext h)
    exact ⟨⟨g,m.target_orbit_separates g b hb (hg.symm ▸ ha)⟩,hg⟩
  · rintro ⟨g,hg⟩
    exact congrArg Subtype.val ((slicePoint_eq_iff w j a b).2 ⟨g.val,hg⟩)

theorem actualWeightedChosen_overlap_image_eq {w : Fin n → ℕ} {i j : Fin n}
    {v : Transverse i} {u : Transverse j} {r s : ℝ} {x : Transverse i} {y : Transverse j}
    (hi : 0 < w i) (hj : 0 < w j)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) :
    actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source =
      actualWeightedStabilizerSubpatchImage w j hj u s hD m.map.target := by
  unfold actualWeightedStabilizerSubpatchImage
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    let b : ActualWeightedStabilizerBall j u s := ⟨m.map a.val,m.target_ball (m.map.map_source ha)⟩
    refine ⟨actualWeightedStabilizerBallMk w j hj u s b,⟨b,m.map.map_source ha,rfl⟩,?_⟩
    rw [actualWeightedStabilizerBallChart_mk,actualWeightedStabilizerBallChart_mk]
    exact (m.same_projective a.val ha).symm
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    let a : ActualWeightedStabilizerBall i v r := ⟨m.map.symm b.val,m.source_ball (m.map.map_target hb)⟩
    refine ⟨actualWeightedStabilizerBallMk w i hi v r a,⟨a,m.map.map_target hb,rfl⟩,?_⟩
    rw [actualWeightedStabilizerBallChart_mk,actualWeightedStabilizerBallChart_mk]
    have hh := m.same_projective a.val (m.map.map_target hb)
    have he : m.map a.val = b.val := m.map.right_inv hb
    rwa [he] at hh

/-- Exact local comparison on the prescribed old ball quotients.
The equality on representatives involves the actual corrected phase
computed from the specified pair; arbitrary choices of old centers
are not linked by a prior hypothesis. -/
theorem actualWeightedChosen_quotient_overlap {w : Fin n → ℕ} {i j : Fin n}
    {v : Transverse i} {u : Transverse j} {r s : ℝ} {x : Transverse i} {y : Transverse j}
    (hi : 0 < w i) (hj : 0 < w j)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) :
    let C := actualWeightedStabilizerBallChart w i hi v r hC
    let D := actualWeightedStabilizerBallChart w j hj u s hD
    let W := actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source
    IsOpen W ∧ complexQuotientMk w (sliceVector i x) ∈ W ∧
      IsOpen (C ⁻¹' W) ∧ IsOpen (D ⁻¹' W) ∧
      ∃ e : (C ⁻¹' W) ≃ₜ (D ⁻¹' W),
        (∀ q : C ⁻¹' W, D (e q).val = C q.val) ∧
        (∀ (a : ActualWeightedStabilizerBall i v r) (ha : a.val ∈ m.map.source),
          let b : ActualWeightedStabilizerBall j u s := ⟨m.map a.val,m.target_ball (m.map.map_source ha)⟩
          let q : C ⁻¹' W := ⟨actualWeightedStabilizerBallMk w i hi v r a,⟨_,⟨a,ha,rfl⟩,rfl⟩⟩
          (e q).val = actualWeightedStabilizerBallMk w j hj u s b) := by
  dsimp only
  let C := actualWeightedStabilizerBallChart w i hi v r hC
  let D := actualWeightedStabilizerBallChart w j hj u s hD
  let W := actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source
  have hw := actualWeightedStabilizerSubpatchImage_open w i hi v r hC m.map.open_source
  have hC' : W ⊆ Set.range C := by
    rintro _ ⟨q,_,rfl⟩
    exact ⟨q,rfl⟩
  have hD' : W ⊆ Set.range D := by
    change actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source ⊆ Set.range D
    rw [actualWeightedChosen_overlap_image_eq hi hj hC hD m]
    rintro _ ⟨q,_,rfl⟩
    exact ⟨q,rfl⟩
  have hCx := actualWeightedStabilizerBallChart_openEmbedding w i hi v r hC
  have hDy := actualWeightedStabilizerBallChart_openEmbedding w j hj u s hD
  let C' : (C ⁻¹' W) ≃ₜ W := hCx.isEmbedding.homeomorphOfSubsetRange hC'
  let D' : (D ⁻¹' W) ≃ₜ W := hDy.isEmbedding.homeomorphOfSubsetRange hD'
  let e := C'.trans D'.symm
  have hEq (q : C ⁻¹' W) : D (e q).val = C q.val := by
    change D (D'.symm (C' q)).val = C q.val
    exact congrArg (fun z : W => z.val) (D'.apply_symm_apply (C' q))
  let x' : ActualWeightedStabilizerBall i v r := ⟨x,m.source_ball m.source_point⟩
  have hW : complexQuotientMk w (sliceVector i x) ∈ W :=
    ⟨actualWeightedStabilizerBallMk w i hi v r x',⟨x',m.source_point,rfl⟩,
      actualWeightedStabilizerBallChart_mk w i hi v r hC x'⟩
  refine ⟨hw,hW,hw.preimage hCx.continuous,hw.preimage hDy.continuous,e,hEq,?_⟩
  intro a ha
  let b' : ActualWeightedStabilizerBall j u s :=
    ⟨m.map a.val,m.target_ball (m.map.map_source ha)⟩
  let q' : C ⁻¹' W :=
    ⟨actualWeightedStabilizerBallMk w i hi v r a,⟨_,⟨a,ha,rfl⟩,rfl⟩⟩
  change (e q').val = actualWeightedStabilizerBallMk w j hj u s b'
  apply hDy.injective
  have hLast : C q'.val = D (actualWeightedStabilizerBallMk w j hj u s b') := by
    change actualWeightedStabilizerBallChart w i hi v r hC (actualWeightedStabilizerBallMk w i hi v r a) =
      actualWeightedStabilizerBallChart w j hj u s hD (actualWeightedStabilizerBallMk w j hj u s b')
    rw [actualWeightedStabilizerBallChart_mk,actualWeightedStabilizerBallChart_mk]
    exact m.same_projective a.val ha
  exact (hEq q').trans hLast

#print axioms actualWeightedChosen_source_fibers
#print axioms actualWeightedChosen_target_fibers
#print axioms actualWeightedChosen_overlap_image_eq
#print axioms actualWeightedChosen_quotient_overlap

end CannasHarness.Chapter24ActualWeightedChosenQuotientOverlap
