import CannasHarness.Chapter24ActualWeightedMatchedPivot

/-! Cannas da Silva §24.5: an actual common open neighborhood in the
weighted projective quotient identifies the corresponding open subsets
of the two literal stabilizer-ball quotients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedMatchedPivotQuotients

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedPivotTransitions Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart Chapter24ActualWeightedPivotInverse
  Chapter24ActualWeightedMatchedPivot

variable {n : ℕ}

theorem actualWeightedStabilizerBallMk_isOpen (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) :
    IsOpenMap (actualWeightedStabilizerBallMk w i hi v r) := by
  let H := actualWeightedAffineStabilizer w i v
  let B := ActualWeightedStabilizerBall i v r
  letI := actualWeightedStabilizerBallAction w i hi v r
  letI : SMul H B := (actualWeightedStabilizerBallAction w i hi v r).toSMul
  letI : ContinuousConstSMul H B := ⟨fun k =>
    ((actualWeightedResidual_isometry w i hi k.val).continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact (MulAction.isOpenQuotientMap_quotientMk (Γ := H) (T := B)).isOpenMap

/-- Actual weighted projective image of the indicated representative
open subset in the same genuine stabilizer-ball chart. -/
def actualWeightedStabilizerSubpatchImage (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (U : Set (Transverse i)) : Set (ComplexProjectiveQuotient w) :=
  actualWeightedStabilizerBallChart w i hi v r hsep ''
    (actualWeightedStabilizerBallMk w i hi v r ''
      ((Subtype.val : ActualWeightedStabilizerBall i v r → Transverse i) ⁻¹' U))

theorem actualWeightedStabilizerSubpatchImage_open (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    {U : Set (Transverse i)} (hU : IsOpen U) :
    IsOpen (actualWeightedStabilizerSubpatchImage w i hi v r hsep U) :=
  (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hsep).isOpenMap _
    (actualWeightedStabilizerBallMk_isOpen w i hi v r _ (hU.preimage continuous_subtype_val))

theorem actualWeightedStabilizerSubpatchImage_preimage (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (U : Set (Transverse i)) :
    actualWeightedStabilizerBallChart w i hi v r hsep ⁻¹'
      actualWeightedStabilizerSubpatchImage w i hi v r hsep U =
        actualWeightedStabilizerBallMk w i hi v r ''
          ((Subtype.val : ActualWeightedStabilizerBall i v r → Transverse i) ⁻¹' U) :=
  Set.preimage_image_eq _ (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hsep).injective

theorem actualWeightedMatchedPivot_projective_eq (w : Fin n → ℕ) (i j : Fin n) (hi : 0 < w i)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s)
    (x : Transverse i) (hx : x ∈ m.map.source) :
    complexQuotientMk w (sliceVector i x) = complexQuotientMk w (sliceVector j (m.map x)) := by
  have hEq := actualWeightedCrossPivot_quotient_eq w i j hi hj hv x (m.source_overlap hx)
  have hMap : m.map x = actualWeightedCrossPivot w i j ((sliceVector i v).val j) x :=
    congrFun m.forward_eq x
  rw [hMap]
  exact hEq.symm

/-- The genuine matched representative open sets project to literally
one and the same open set of the original weighted projective space. -/
theorem actualWeightedMatchedPivot_image_eq (w : Fin n → ℕ) (i j : Fin n) (hi : 0 < w i)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s)
    (hsep : ActualWeightedResidualBallSeparates w i v r)
    (hsep' : ActualWeightedResidualBallSeparates w j (actualWeightedPivotForward w i j v v) s) :
    actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source =
      actualWeightedStabilizerSubpatchImage w j hj (actualWeightedPivotForward w i j v v) s hsep' m.map.target := by
  let u := actualWeightedPivotForward w i j v v
  change actualWeightedStabilizerBallChart w i hi v r hsep ''
      (actualWeightedStabilizerBallMk w i hi v r '' (Subtype.val ⁻¹' m.map.source)) =
    actualWeightedStabilizerBallChart w j hj u s hsep' ''
      (actualWeightedStabilizerBallMk w j hj u s '' (Subtype.val ⁻¹' m.map.target))
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    let y : ActualWeightedStabilizerBall j u s := ⟨m.map x.val,m.target_ball (m.map.map_source hx)⟩
    refine ⟨actualWeightedStabilizerBallMk w j hj u s y,⟨y,m.map.map_source hx,rfl⟩,?_⟩
    rw [actualWeightedStabilizerBallChart_mk,actualWeightedStabilizerBallChart_mk]
    exact (actualWeightedMatchedPivot_projective_eq w i j hi hj v hv r s m x.val hx).symm
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    let x : ActualWeightedStabilizerBall i v r := ⟨m.map.symm y.val,m.source_ball (m.map.map_target hy)⟩
    refine ⟨actualWeightedStabilizerBallMk w i hi v r x,⟨x,m.map.map_target hy,rfl⟩,?_⟩
    rw [actualWeightedStabilizerBallChart_mk,actualWeightedStabilizerBallChart_mk]
    have hEq := actualWeightedMatchedPivot_projective_eq w i j hi hj v hv r s m x.val (m.map.map_target hy)
    have hInv : m.map x.val = y.val := m.map.right_inv hy
    rwa [hInv] at hEq

theorem actualWeightedMatchedPivot_image_center (w : Fin n → ℕ) (i j : Fin n) (hi : 0 < w i)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s)
    (hsep : ActualWeightedResidualBallSeparates w i v r) :
    complexQuotientMk w (sliceVector i v) ∈ actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source := by
  let x : ActualWeightedStabilizerBall i v r := ⟨v,m.source_ball m.source_center⟩
  exact ⟨actualWeightedStabilizerBallMk w i hi v r x,⟨x,m.source_center,rfl⟩,
    actualWeightedStabilizerBallChart_mk w i hi v r hsep x⟩

private theorem actualWeightedStabilizerSubpatchImage_subset_range (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (U : Set (Transverse i)) :
    actualWeightedStabilizerSubpatchImage w i hi v r hsep U ⊆
      Set.range (actualWeightedStabilizerBallChart w i hi v r hsep) := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

/-- Both domains are genuine open subsets of the two original
stabilizer-ball quotients, obtained by the same open set of the actual
weighted projective quotient, not by transported topology. -/
def actualWeightedMatchedPivotQuotientHomeomorph (w : Fin n → ℕ) (i j : Fin n) (hi : 0 < w i)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s)
    (hsep : ActualWeightedResidualBallSeparates w i v r)
    (hsep' : ActualWeightedResidualBallSeparates w j (actualWeightedPivotForward w i j v v) s) :
    let u := actualWeightedPivotForward w i j v v
    let W := actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source
    (actualWeightedStabilizerBallChart w i hi v r hsep ⁻¹' W) ≃ₜ
      (actualWeightedStabilizerBallChart w j hj u s hsep' ⁻¹' W) := by
  let u := actualWeightedPivotForward w i j v v
  let W := actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source
  let C := actualWeightedStabilizerBallChart w i hi v r hsep
  let D := actualWeightedStabilizerBallChart w j hj u s hsep'
  have hC : W ⊆ Set.range C := actualWeightedStabilizerSubpatchImage_subset_range w i hi v r hsep m.map.source
  have hD : W ⊆ Set.range D := by
    rw [show W = actualWeightedStabilizerSubpatchImage w j hj u s hsep' m.map.target from
      actualWeightedMatchedPivot_image_eq w i j hi hj v hv r s m hsep hsep']
    exact actualWeightedStabilizerSubpatchImage_subset_range w j hj u s hsep' m.map.target
  let c := (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hsep).isEmbedding.homeomorphOfSubsetRange hC
  let d := (actualWeightedStabilizerBallChart_openEmbedding w j hj u s hsep').isEmbedding.homeomorphOfSubsetRange hD
  exact c.trans d.symm

theorem actualWeightedMatchedPivotQuotientHomeomorph_commutes (w : Fin n → ℕ)
    (i j : Fin n) (hi : 0 < w i) (hj : 0 < w j) (v : Transverse i)
    (hv : (sliceVector i v).val j ≠ 0) (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s)
    (hsep : ActualWeightedResidualBallSeparates w i v r)
    (hsep' : ActualWeightedResidualBallSeparates w j (actualWeightedPivotForward w i j v v) s)
    (q : actualWeightedStabilizerBallChart w i hi v r hsep ⁻¹'
      actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source) :
    actualWeightedStabilizerBallChart w j hj (actualWeightedPivotForward w i j v v) s hsep'
      (actualWeightedMatchedPivotQuotientHomeomorph w i j hi hj v hv r s m hsep hsep' q).val =
      actualWeightedStabilizerBallChart w i hi v r hsep q.val := by
  let u := actualWeightedPivotForward w i j v v
  let W := actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source
  let C := actualWeightedStabilizerBallChart w i hi v r hsep
  let D := actualWeightedStabilizerBallChart w j hj u s hsep'
  have hC : W ⊆ Set.range C := actualWeightedStabilizerSubpatchImage_subset_range w i hi v r hsep m.map.source
  have hD : W ⊆ Set.range D := by
    rw [show W = actualWeightedStabilizerSubpatchImage w j hj u s hsep' m.map.target from
      actualWeightedMatchedPivot_image_eq w i j hi hj v hv r s m hsep hsep']
    exact actualWeightedStabilizerSubpatchImage_subset_range w j hj u s hsep' m.map.target
  let c : (C ⁻¹' W) ≃ₜ W :=
    (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hsep).isEmbedding.homeomorphOfSubsetRange hC
  let d : (D ⁻¹' W) ≃ₜ W :=
    (actualWeightedStabilizerBallChart_openEmbedding w j hj u s hsep').isEmbedding.homeomorphOfSubsetRange hD
  let z : W := c q
  change D (d.symm z).val = C q.val
  exact congrArg (fun y : W => y.val) (d.apply_symm_apply z)

/-- This is the actual quotient map on representatives, determined
by the unchanged forward affine lift in the matched open domain. -/
theorem actualWeightedMatchedPivotQuotientHomeomorph_mk (w : Fin n → ℕ)
    (i j : Fin n) (hi : 0 < w i) (hj : 0 < w j) (v : Transverse i)
    (hv : (sliceVector i v).val j ≠ 0) (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s)
    (hsep : ActualWeightedResidualBallSeparates w i v r)
    (hsep' : ActualWeightedResidualBallSeparates w j (actualWeightedPivotForward w i j v v) s)
    (x : ActualWeightedStabilizerBall i v r) (hx : x.val ∈ m.map.source) :
    let y : ActualWeightedStabilizerBall j (actualWeightedPivotForward w i j v v) s :=
      ⟨m.map x.val,m.target_ball (m.map.map_source hx)⟩
    let q : actualWeightedStabilizerBallChart w i hi v r hsep ⁻¹'
      actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source :=
        ⟨actualWeightedStabilizerBallMk w i hi v r x,⟨_,⟨x,hx,rfl⟩,rfl⟩⟩
    (actualWeightedMatchedPivotQuotientHomeomorph w i j hi hj v hv r s m hsep hsep' q).val =
      actualWeightedStabilizerBallMk w j hj (actualWeightedPivotForward w i j v v) s y := by
  let u := actualWeightedPivotForward w i j v v
  let y : ActualWeightedStabilizerBall j u s := ⟨m.map x.val,m.target_ball (m.map.map_source hx)⟩
  let q : actualWeightedStabilizerBallChart w i hi v r hsep ⁻¹'
      actualWeightedStabilizerSubpatchImage w i hi v r hsep m.map.source :=
        ⟨actualWeightedStabilizerBallMk w i hi v r x,⟨_,⟨x,hx,rfl⟩,rfl⟩⟩
  change (actualWeightedMatchedPivotQuotientHomeomorph w i j hi hj v hv r s m hsep hsep' q).val =
      actualWeightedStabilizerBallMk w j hj u s y
  apply (actualWeightedStabilizerBallChart_openEmbedding w j hj u s hsep').injective
  rw [actualWeightedMatchedPivotQuotientHomeomorph_commutes w i j hi hj v hv r s m hsep hsep' q,
    actualWeightedStabilizerBallChart_mk]
  change actualWeightedStabilizerBallChart w i hi v r hsep (actualWeightedStabilizerBallMk w i hi v r x) =
    complexQuotientMk w (sliceVector j (m.map x.val))
  rw [actualWeightedStabilizerBallChart_mk]
  exact actualWeightedMatchedPivot_projective_eq w i j hi hj v hv r s m x.val hx

#print axioms actualWeightedStabilizerBallMk_isOpen
#print axioms actualWeightedStabilizerSubpatchImage_preimage
#print axioms actualWeightedMatchedPivot_image_eq
#print axioms actualWeightedMatchedPivot_image_center
#print axioms actualWeightedMatchedPivotQuotientHomeomorph
#print axioms actualWeightedMatchedPivotQuotientHomeomorph_commutes
#print axioms actualWeightedMatchedPivotQuotientHomeomorph_mk

end CannasHarness.Chapter24ActualWeightedMatchedPivotQuotients
