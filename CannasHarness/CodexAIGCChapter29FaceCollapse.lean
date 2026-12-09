import CannasHarness.CodexAIGCChapter29ResidualOrbitHomeomorph
import CannasHarness.CodexAIGCUnnumbered29Hausdorff
import CannasHarness.CodexAIGCUnnumbered29ResidualSmooth

/-! §29.4 PDF196:b003: collapse of the torus factor along the subgroups
actually determined by the active facet normals. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Delzant
variable {d n : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "X" => ch29KernelOrbitQuotient v bounds
local notation "D" => halfspacePolytope v bounds
local notation "T" => Fin n → Circle

def ch29PositiveMomentSection (x : D) : X :=
  Quotient.mk _ (ch29FillZeroLevel v bounds (x,1))

theorem ch29PositiveMomentSection_continuous : Continuous (ch29PositiveMomentSection (v := v) (bounds := bounds)) :=
  continuous_quotient_mk'.comp ((ch29FillZeroLevel_continuous v bounds).comp
    (continuous_id.prodMk continuous_const))

theorem ch29PositiveMomentSection_spec (hs : Function.Surjective (ch28RealProjection v)) (x : D) :
    ch29OrbitQuotientMoment v bounds hs (ch29PositiveMomentSection x) = x.1 := by
  apply ch29DualProjection_injective v hs
  change dualProjection v (ch29MomentRepresentative v bounds (ch29FillZeroLevel v bounds (x,1))) = _
  rw [ch29MomentRepresentative_spec]
  change ambientMoment bounds (diagonalAction 1 (ch29NonnegativeRadiusLift v bounds x)) = _
  rw [ch29AmbientMoment_diagonalAction,ch29NonnegativeRadiusLift_moment]

theorem ch29PositiveMomentSection_stabilizer (ht : Function.Surjective (torusProjection v))
    (x : D) (t : T) :
    ch29ResidualOnClasses v bounds ht t (ch29PositiveMomentSection x) = ch29PositiveMomentSection x ↔
      ∃ a : Fin d → Circle, torusProjection v a = t ∧
        ∀ i, dualProjection v x.1 i ≠ bounds i → a i = 1 := by
  let z := ch29FillZeroLevel v bounds (x,1)
  have hm : ambientMoment bounds z.1 = dualProjection v x.1 := by
    change ambientMoment bounds (diagonalAction 1 (ch29NonnegativeRadiusLift v bounds x)) = _
    rw [ch29AmbientMoment_diagonalAction,ch29NonnegativeRadiusLift_moment]
  have hf (a : Fin d → Circle) : diagonalAction a z.1 = z.1 ↔
      ∀ i, dualProjection v x.1 i ≠ bounds i → a i = 1 := by
    rw [ch29DiagonalAction_eq_self_iff]
    constructor <;> intro h i hi <;> apply h i
    · exact fun hz => hi ((ch29Active_iff_zero_of_moment v bounds x.1 z.1 hm i).mpr hz)
    · exact fun hx => hi ((ch29Active_iff_zero_of_moment v bounds x.1 z.1 hm i).mp hx)
  constructor
  · intro he
    let a := (ht t).choose
    have hap : torusProjection v a = t := (ht t).choose_spec
    rw [← hap,ch29ResidualOnClasses_of_lift] at he
    change Quotient.mk (ch29KernelOrbitSetoid v bounds) (ch29DiagonalOnLevel v bounds a z) =
      Quotient.mk _ z at he
    obtain ⟨b,hb,he⟩ := Quotient.exact he
    have hmul : torusProjection v (b*a) = torusProjection v b * torusProjection v a := by
      funext j
      simp [torusProjection, mul_zpow, Finset.prod_mul_distrib]
    refine ⟨b*a,by rw [hmul,hb,one_mul,hap],(hf _).mp ?_⟩
    change diagonalAction b (diagonalAction a z.1) = z.1 at he
    funext i
    have hi := congrFun he i
    simpa [diagonalAction,mul_assoc] using hi
  · rintro ⟨a,ha,hf'⟩
    rw [← ha,ch29ResidualOnClasses_of_lift]
    change Quotient.mk (ch29KernelOrbitSetoid v bounds) (ch29DiagonalOnLevel v bounds a z) =
      Quotient.mk _ z
    exact congrArg (Quotient.mk _) (Subtype.ext ((hf a).mpr hf'))

def ch29TorusPolytopeFill (ht : Function.Surjective (torusProjection v)) (u : T × D) : X :=
  ch29ResidualOnClasses v bounds ht u.1 (ch29PositiveMomentSection u.2)

theorem ch29TorusPolytopeFill_moment (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) (u : T × D) :
    ch29OrbitQuotientMoment v bounds hs (ch29TorusPolytopeFill ht u) = u.2.1 := by
  have h := (ch29OrbitQuotientMoment_eq_iff_residualOrbit v bounds hs ht
    (ch29PositiveMomentSection u.2) (ch29TorusPolytopeFill ht u)).mpr ⟨u.1,rfl⟩
  exact h.symm.trans (ch29PositiveMomentSection_spec hs u.2)

theorem ch29TorusPolytopeFill_surjective (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) :
    Function.Surjective (ch29TorusPolytopeFill (bounds := bounds) ht) := by
  intro x
  let p := ch29MomentIntoPolytope hs x
  have he : ch29OrbitQuotientMoment v bounds hs (ch29PositiveMomentSection p) =
      ch29OrbitQuotientMoment v bounds hs x := ch29PositiveMomentSection_spec hs p
  obtain ⟨a,ha⟩ := (ch29OrbitQuotientMoment_eq_iff_residualOrbit v bounds hs ht _ _).mp he
  exact ⟨(a,p),ha⟩

def ch29FaceCollapseSetoid (ht : Function.Surjective (torusProjection v)) : Setoid (T × D) :=
  Setoid.ker (ch29TorusPolytopeFill ht)

theorem ch29FaceCollapseSetoid_iff (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) (u w : T × D) :
    (ch29FaceCollapseSetoid ht).r u w ↔ u.2 = w.2 ∧
      ∃ a : Fin d → Circle, torusProjection v a = w.1⁻¹*u.1 ∧
        ∀ i, dualProjection v u.2.1 i ≠ bounds i → a i = 1 := by
  change ch29TorusPolytopeFill ht u = ch29TorusPolytopeFill ht w ↔ _
  have hl := ch29ResidualOnClasses_laws v bounds ht
  constructor
  · intro he
    have hm := congrArg (ch29OrbitQuotientMoment v bounds hs) he
    rw [ch29TorusPolytopeFill_moment hs ht,ch29TorusPolytopeFill_moment hs ht] at hm
    have hbase : u.2 = w.2 := Subtype.ext hm
    refine ⟨hbase,(ch29PositiveMomentSection_stabilizer ht u.2 _).mp ?_⟩
    have hmove := congrArg (ch29ResidualOnClasses v bounds ht w.1⁻¹) he
    unfold ch29TorusPolytopeFill at hmove
    rw [← hl.2,← hl.2,inv_mul_cancel,hl.1,← hbase] at hmove
    exact hmove
  · rintro ⟨hbase,ha⟩
    have hf := (ch29PositiveMomentSection_stabilizer ht u.2 _).mpr ha
    have hmove := congrArg (ch29ResidualOnClasses v bounds ht w.1) hf
    rw [← hl.2,← mul_assoc,mul_inv_cancel,one_mul] at hmove
    unfold ch29TorusPolytopeFill
    rw [← hbase]
    exact hmove

def ch29FaceCollapseHomeomorph (hD : IsDelzant D) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v))
    (ht : Function.Surjective (torusProjection v)) :
    Quotient (ch29FaceCollapseSetoid (bounds := bounds) ht) ≃ₜ X := by
  letI := ch29TorusChartedSpace n
  letI := ch29VertexChartedSpace hD hF
  letI := ch29KernelOrbitQuotient_t2Space v bounds
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (by
    obtain ⟨s,_,he⟩ := hD.1
    rw [he]
    exact s.finite_toSet.isCompact_convexHull ℝ)
  let F : Quotient (ch29FaceCollapseSetoid (bounds := bounds) ht) → X :=
    Quotient.lift (ch29TorusPolytopeFill ht) (fun _ _ h => h)
  have hFbij : Function.Bijective F := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b => exact fun h => Quotient.sound h
    · intro x
      obtain ⟨u,hu⟩ := ch29TorusPolytopeFill_surjective (bounds := bounds) hs ht x
      exact ⟨Quotient.mk _ u,hu⟩
  have hFcont : Continuous F := by
    apply continuous_quot_lift
    exact (ch29ResidualOnClasses_jointlySmooth hD hF ht).continuous.comp
      (continuous_fst.prodMk (ch29PositiveMomentSection_continuous.comp continuous_snd))
  exact (Equiv.ofBijective F hFbij).toHomeomorphOfContinuousClosed hFcont hFcont.isClosedMap

theorem ch29FaceCollapseHomeomorph_compute (hD : IsDelzant D) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) (ht : Function.Surjective (torusProjection v))
    (u : T × D) :
    ch29FaceCollapseHomeomorph hD hF hs ht (Quotient.mk _ u) = ch29TorusPolytopeFill ht u := rfl

def ch29FaceCollapseHomeomorph_of_delzant
    (hD : IsDelzant D) (hF : IsFacetPresentation v bounds) :
    Quotient (ch29FaceCollapseSetoid (bounds := bounds)
      (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1) ≃ₜ X :=
  ch29FaceCollapseHomeomorph hD hF
    (ch28Projection_surjective_of_delzant v bounds hD hF).2
    (ch28TorusProjection_surjective_connectedKernel_of_delzant v bounds hD hF).1

#print axioms ch29FaceCollapseHomeomorph_of_delzant
#print axioms ch29FaceCollapseSetoid_iff
#print axioms ch29FaceCollapseHomeomorph
#print axioms ch29FaceCollapseHomeomorph_compute
end CannasHarness.Delzant
