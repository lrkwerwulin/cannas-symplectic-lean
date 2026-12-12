import CannasHarness.Chapter28ActualRelativeCandidateInvariance

/-! Actual full-H invariance of the literal native lifted one-tensor.
The fixed-H associated maps are constructed and proved smooth from the
original action derivative. No H Lie atlas or fake vertical subspace is
supplied. Smoothness/exactness of the candidate itself stays separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualRelativeHomotopyCandidate
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- Literal native stabilizer derivative restricted to the actual normal
complement; no new linear action is substituted. -/
def normalLinearMap (h : ↥(ψ.stabilizer p)) : N →L[ℝ] N :=
  (((stabilizerRepresentation ψ p h).toContinuousLinearMap).comp N.subtypeL).codRestrict N
    (fun v ↦ C.tangent_invariant h v.val v.property)

theorem normalLinearMap_actual (h : ↥(ψ.stabilizer p)) (v : N) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    normalLinearMap (C := C) h v = h • v := rfl

/-- Actual associated full-H map (g,v)↦(g h^-1,h v), retaining the
original induced H subgroup and topology; no joint H smooth atlas. -/
def nativeAssociatedMap (h : ↥(ψ.stabilizer p)) (z : G × normalOpen T) : G × normalOpen T := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  exact (z.1*h.val⁻¹,⟨h • z.2.val,(T.normal_invariant h z.2.val).mpr z.2.property⟩)

/-- Each actual fixed-H associated map is native C∞. This is not merely
continuity of the associated action and does not require H to be a Lie group. -/
theorem nativeAssociatedMap_smooth [LieGroup 𝓘(ℝ,D) ∞ G] (h : ↥(ψ.stabilizer p)) :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ (nativeAssociatedMap T h) := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  let f : normalOpen T → normalOpen T := fun v ↦
    ⟨h • v.val,(T.normal_invariant h v.val).mpr v.property⟩
  have hN : ContMDiff 𝓘(ℝ,N) 𝓘(ℝ,N) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff (normalOpen T) f).mp
    exact (normalLinearMap (C := C) h).contDiff.contMDiff.comp (contMDiff_subtype_val (U := normalOpen T))
  exact (contMDiff_fst.mul contMDiff_const).prodMk (hN.comp contMDiff_snd)

/-- Literal original quotient projection is unchanged by the actual H map. -/
theorem nativeAssociatedMap_projection (h : ↥(ψ.stabilizer p)) (z : G × normalOpen T) :
    tubeProjection T (nativeAssociatedMap T h z) = tubeProjection T z := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  apply Quotient.sound
  refine (T.relation_exact _ _ _ _).mpr ⟨h⁻¹,rfl,?_⟩
  change z.2.val = h⁻¹ • (h • z.2.val)
  exact (inv_smul_smul h z.2.val).symm

/-- Native full associated-map derivative, not an assumed tangent action. -/
def nativeAssociatedDifferential (h : ↥(ψ.stabilizer p)) (z : G × normalOpen T) :
    (D × N) →L[ℝ] (D × N) :=
  mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) (nativeAssociatedMap T h) z

/-- Exact actual native differential projection identity. -/
theorem nativeAssociatedDifferential_projection [LieGroup 𝓘(ℝ,D) ∞ G]
    (h : ↥(ψ.stabilizer p)) (z : G × normalOpen T) (v : D × N) :
    letI := tubeChartedSpace T
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) (nativeAssociatedMap T h z) : (D × N) →L[ℝ] E)
      (nativeAssociatedDifferential T h z v) =
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z : (D × N) →L[ℝ] E) v := by
  letI := tubeChartedSpace T
  have he : tubeProjection T ∘ nativeAssociatedMap T h = tubeProjection T :=
    funext (nativeAssociatedMap_projection T h)
  have hd := mfderiv_comp z ((tubeProjection_smooth T).mdifferentiableAt (by simp))
    ((nativeAssociatedMap_smooth T h).mdifferentiableAt (by simp))
  rw [he] at hd
  have hv := (congrArg (fun B : (D × N) →L[ℝ] E ↦ B v) hd).symm
  change (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) (nativeAssociatedMap T h z) : (D × N) →L[ℝ] E)
    (nativeAssociatedDifferential T h z v) =
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection T) z : (D × N) →L[ℝ] E) v at hv
  exact hv

/-- Genuine FULL actual-H invariance of the native lifted candidate,
beyond the previously checked pointwise vertical annihilation/descent. -/
theorem liftedCandidate_full_H_invariant [LieGroup 𝓘(ℝ,D) ∞ G]
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ↥(ψ.stabilizer p)) (z : G × normalOpen T) (v : D × N) :
    liftedCandidate T beta (nativeAssociatedMap T h z) ![nativeAssociatedDifferential T h z v] =
      liftedCandidate T beta z ![v] :=
  liftedCandidate_descends T beta (nativeAssociatedMap T h z) z (nativeAssociatedDifferential T h z v) v
    (nativeAssociatedMap_projection T h z) (nativeAssociatedDifferential_projection T h z v)

end CannasHarness.Chapter28ActualRelativeLiftBasic
