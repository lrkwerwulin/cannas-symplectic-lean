import CannasHarness.Chapter24ActualWeightedResidualBall

/-! Cannas da Silva §24.5, printed pp. 150–151. Restrict the actual
weighted finite rotations to a genuine small affine ball and compare the
resulting stabilizer quotient with an open set of the original quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedStabilizerChart

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall

variable {n : ℕ}

abbrev ActualWeightedStabilizerBall (i : Fin n) (v : Transverse i) (r : ℝ) :=
  {x : Transverse i // x ∈ Metric.ball v r}

@[reducible] def actualWeightedStabilizerBallAction (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) :
    MulAction (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r) :=
  letI := residualAction w i
  { smul := fun g x => ⟨residualScale w i g.val x.val,
      actualWeightedResidualBall_stabilizer_mapsTo w i hi v r g x.property⟩
    one_smul := fun x => Subtype.ext (one_smul (Residual w i) x.val)
    mul_smul := fun g h x => Subtype.ext (mul_smul g.val h.val x.val) }

theorem actualWeightedStabilizerRotation_contDiff (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    ContDiff ℂ ∞ (residualScale w i g.val) := by
  apply contDiff_pi.2
  intro t
  exact contDiff_const.mul (contDiff_apply ℂ ℂ t)

abbrev ActualWeightedStabilizerBallQuotient (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) :=
  letI := actualWeightedStabilizerBallAction w i hi v r
  Quotient (MulAction.orbitRel (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r))

def actualWeightedStabilizerBallMk (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (x : ActualWeightedStabilizerBall i v r) :
    ActualWeightedStabilizerBallQuotient w i hi v r :=
  letI := actualWeightedStabilizerBallAction w i hi v r
  Quotient.mk (MulAction.orbitRel (actualWeightedAffineStabilizer w i v)
    (ActualWeightedStabilizerBall i v r)) x

def actualWeightedResidualBallPatch (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) : Set (ResidualQuotient w i) :=
  residualMk w i '' Metric.ball v r

theorem actualWeightedResidualBallPatch_open (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) :
    IsOpen (actualWeightedResidualBallPatch w i v r) :=
  actualWeightedResidualMk_isOpen w i hi _ Metric.isOpen_ball

def actualWeightedResidualBallProjection (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) (x : ActualWeightedStabilizerBall i v r) :
    actualWeightedResidualBallPatch w i v r :=
  ⟨residualMk w i x.val,⟨x.val,x.property,rfl⟩⟩

theorem actualWeightedResidualBallProjection_continuous (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) :
    Continuous (actualWeightedResidualBallProjection w i v r) :=
  ((actualWeightedResidualMk_continuous w i).comp continuous_subtype_val).subtype_mk _

theorem actualWeightedResidualBallProjection_open (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) :
    IsOpenMap (actualWeightedResidualBallProjection w i v r) := by
  apply ((actualWeightedResidualBallPatch_open w i hi v r).isOpenEmbedding_subtypeVal).isOpenMap_iff.mpr
  exact (actualWeightedResidualMk_isOpen w i hi).comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal).isOpenMap

theorem actualWeightedResidualBallProjection_surjective (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (r : ℝ) :
    Surjective (actualWeightedResidualBallProjection w i v r) := by
  rintro ⟨q,x,hx,hq⟩
  exact ⟨⟨x,hx⟩,Subtype.ext hq⟩

/-- Fibers on the actual chosen ball are precisely the orbits by its
actual center stabilizer, not the entire finite affine group. -/
theorem actualWeightedResidualBallProjection_eq_iff (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (x y : ActualWeightedStabilizerBall i v r) :
    letI := actualWeightedStabilizerBallAction w i hi v r
    actualWeightedResidualBallProjection w i v r x = actualWeightedResidualBallProjection w i v r y ↔
      MulAction.orbitRel (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r) x y := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  letI := actualWeightedStabilizerBallAction w i hi v r
  constructor
  · intro h
    have hq : residualMk w i x.val = residualMk w i y.val := congrArg Subtype.val h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hq))
    have hg' : residualScale w i g y.val = x.val := hg
    have hgH : g ∈ actualWeightedAffineStabilizer w i v := hsep g y.val y.property (hg'.symm ▸ x.property)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨g,hgH⟩,Subtype.ext hg'⟩)
  · intro h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    apply Subtype.ext
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g.val,congrArg Subtype.val hg⟩)

def actualWeightedResidualStabilizerToPatch (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r) :
    ActualWeightedStabilizerBallQuotient w i hi v r → actualWeightedResidualBallPatch w i v r := by
  letI := actualWeightedStabilizerBallAction w i hi v r
  exact Quotient.lift (actualWeightedResidualBallProjection w i v r)
    (fun x y h => (actualWeightedResidualBallProjection_eq_iff w i hi v r hsep x y).2 h)

private theorem actualWeightedResidualStabilizerToPatch_continuous (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r) :
    Continuous (actualWeightedResidualStabilizerToPatch w i hi v r hsep) := by
  letI := actualWeightedStabilizerBallAction w i hi v r
  exact (actualWeightedResidualBallProjection_continuous w i v r).quotient_lift _

private theorem actualWeightedResidualStabilizerToPatch_open (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r) :
    IsOpenMap (actualWeightedResidualStabilizerToPatch w i hi v r hsep) := by
  letI := actualWeightedStabilizerBallAction w i hi v r
  let q := actualWeightedStabilizerBallMk w i hi v r
  let p := actualWeightedResidualBallProjection w i v r
  let F := actualWeightedResidualStabilizerToPatch w i hi v r hsep
  have hqC : Continuous q := continuous_quot_mk
  have hqS : Surjective q := Quot.mk_surjective
  intro V hV
  change IsOpen (F '' V)
  have he : F '' V = p '' (q ⁻¹' V) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := hqS x
      exact ⟨y,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨q y,hy,rfl⟩
  rw [he]
  exact actualWeightedResidualBallProjection_open w i hi v r _ (hqC.isOpen_preimage _ hV)

/-- Actual open topological chart after restricting to the true finite
stabilizer. No promise of a smooth quotient topological space is made. -/
def actualWeightedStabilizerBallHomeomorph (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r) :
    ActualWeightedStabilizerBallQuotient w i hi v r ≃ₜ actualWeightedResidualBallPatch w i v r := by
  letI := actualWeightedStabilizerBallAction w i hi v r
  let F := actualWeightedResidualStabilizerToPatch w i hi v r hsep
  have hI : Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact Quotient.sound ((actualWeightedResidualBallProjection_eq_iff w i hi v r hsep a b).1 h)
  have hS : Surjective F := by
    intro p
    obtain ⟨q,hq⟩ := actualWeightedResidualBallProjection_surjective w i v r p
    exact ⟨actualWeightedStabilizerBallMk w i hi v r q,hq⟩
  let e := Equiv.ofBijective F ⟨hI,hS⟩
  exact e.toHomeomorphOfContinuousOpen
    (actualWeightedResidualStabilizerToPatch_continuous w i hi v r hsep)
    (actualWeightedResidualStabilizerToPatch_open w i hi v r hsep)

def actualWeightedStabilizerBallChart (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r) :
    ActualWeightedStabilizerBallQuotient w i hi v r → ComplexProjectiveQuotient w :=
  (Subtype.val : coordinatePatch w i → ComplexProjectiveQuotient w) ∘ weightedCoordinateChart w i hi ∘
    (Subtype.val : actualWeightedResidualBallPatch w i v r → ResidualQuotient w i) ∘
    actualWeightedStabilizerBallHomeomorph w i hi v r hsep

theorem actualWeightedStabilizerBallChart_openEmbedding (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r) :
    IsOpenEmbedding (actualWeightedStabilizerBallChart w i hi v r hsep) :=
  (coordinatePatch_isOpen w i).isOpenEmbedding_subtypeVal.comp
    ((weightedCoordinateChart w i hi).isOpenEmbedding.comp
      ((actualWeightedResidualBallPatch_open w i hi v r).isOpenEmbedding_subtypeVal.comp
        (actualWeightedStabilizerBallHomeomorph w i hi v r hsep).isOpenEmbedding))

theorem actualWeightedStabilizerBallChart_mk (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r)
    (x : ActualWeightedStabilizerBall i v r) :
    actualWeightedStabilizerBallChart w i hi v r hsep (actualWeightedStabilizerBallMk w i hi v r x) =
      complexQuotientMk w (sliceVector i x.val) := rfl

theorem actualWeightedStabilizerChart_exists (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) :
    ∃ (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r), 0 < r ∧
      IsOpenEmbedding (actualWeightedStabilizerBallChart w i hi v r hsep) ∧
      complexQuotientMk w (sliceVector i v) ∈ Set.range (actualWeightedStabilizerBallChart w i hi v r hsep) := by
  obtain ⟨r,hr,hsep⟩ := actualWeightedResidualBall_exists w i hi v
  refine ⟨r,hsep,hr,actualWeightedStabilizerBallChart_openEmbedding w i hi v r hsep,?_⟩
  exact ⟨actualWeightedStabilizerBallMk w i hi v r ⟨v,Metric.mem_ball_self hr⟩,
    actualWeightedStabilizerBallChart_mk w i hi v r hsep ⟨v,Metric.mem_ball_self hr⟩⟩

#print axioms actualWeightedStabilizerRotation_contDiff
#print axioms actualWeightedResidualBallProjection_eq_iff
#print axioms actualWeightedStabilizerBallHomeomorph
#print axioms actualWeightedStabilizerBallChart_openEmbedding
#print axioms actualWeightedStabilizerBallChart_mk
#print axioms actualWeightedStabilizerChart_exists

end CannasHarness.Chapter24ActualWeightedStabilizerChart
