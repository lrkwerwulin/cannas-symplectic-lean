import CannasHarness.Chapter17ActualKodairaThurstonActualTripleCircle
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval

/-! Actual winding periods of the three original circle-valued coordinates,
computed from arbitrary continuous real lifts, not from a postulated
singular-homology or de Rham comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

noncomputable section
open Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

/-- Integer differences between two genuine continuous real lifts of
the same unit-circle path are constant on the connected interval. -/
theorem ktCircleEqualLifts_differByInteger (f g : I → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r, ktCircleProj (g r) = ktCircleProj (f r)) :
    ∃ n : ℤ, ∀ r, f r = g r + (n : ℝ) := by
  let ν (r : I) : ℤ := Classical.choose ((ktCircleProj_eq_iff (g r) (f r)).1 (h r))
  have he (r : I) : f r = g r + (ν r : ℝ) :=
    Classical.choose_spec ((ktCircleProj_eq_iff (g r) (f r)).1 (h r))
  have hc : Continuous ((fun n : ℤ => (n : ℝ)) ∘ ν) := (hf.sub hg).congr fun r => by
    change f r - g r = (ν r : ℝ)
    calc
      f r - g r = (g r + (ν r : ℝ)) - g r := congrArg (fun z => z - g r) (he r)
      _ = _ := add_sub_cancel_left _ _
  have hν : Continuous ν := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  have hl : IsLocallyConstant ν := (IsLocallyConstant.iff_continuous ν).2 hν
  exact ⟨ν 0,fun r => (he r).trans
    (congrArg (fun n : ℤ => g r + (n : ℝ)) (hl.apply_eq_of_preconnectedSpace r 0))⟩

theorem ktTripleEqualLifts_differByInteger (F G : I → KTRealTriple)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ r, ktPeriodReduction (F r) = ktPeriodReduction (G r)) :
    ∃ n : Triple, ∀ r, G r = F r + ktIntegralTripleCast n := by
  obtain ⟨a,ha⟩ := ktCircleEqualLifts_differByInteger (fun r => (G r).1) (fun r => (F r).1)
    hG.fst hF.fst (fun r => congrArg Prod.fst (h r))
  obtain ⟨c,hc⟩ := ktCircleEqualLifts_differByInteger (fun r => (G r).2.1) (fun r => (F r).2.1)
    hG.snd.fst hF.snd.fst (fun r => congrArg (fun w : KTPeriodTorus => w.2.1) (h r))
  obtain ⟨d,hd⟩ := ktCircleEqualLifts_differByInteger (fun r => (G r).2.2) (fun r => (F r).2.2)
    hG.snd.snd hF.snd.snd (fun r => congrArg (fun w : KTPeriodTorus => w.2.2) (h r))
  exact ⟨(a,c,d),fun r => Prod.ext (ha r) (Prod.ext (hc r) (hd r))⟩

def ktActualLoopPeriodLift {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : C(I,KTRealTriple) :=
  ⟨ktWindingCoordinates ∘ ktBasedLift x hx p,
    ktWindingCoordinates_continuous.comp (ktBasedLift x hx p).continuous⟩

theorem ktActualLoopPeriodLift_projection {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) (r : I) :
    ktPeriodReduction (ktActualLoopPeriodLift x hx p r) = ktActualPeriodMap (p r) := by
  change ktActualPeriodMap (ktProjection (ktBasedLift x hx p r)) = ktActualPeriodMap (p r)
  rw [ktBasedLift_projection]

theorem ktActualLoopPeriodLift_displacement {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) :
    ktActualLoopPeriodLift x hx p 1 - ktActualLoopPeriodLift x hx p 0 =
      ktIntegralTripleCast (ktActualLoopIntegralReadout x hx (ktActualLoopClass p)).toAdd := by
  change ktWindingCoordinates (ktBasedLift x hx p 1) -
    ktWindingCoordinates (ktBasedLift x hx p 0) = _
  rw [← ktBasedLoopLabel_smul x hx p,ktBasedLift_zero,ktWindingCoordinates_smul,
    ktActualLoopIntegralReadout_class,add_sub_cancel_left]

/-- Any actual real lift of the three-circle image, with any real
initial representatives, has exactly the same integral winding periods. -/
theorem ktActualLoop_anyPeriodLift_displacement {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) (P : C(I,KTRealTriple))
    (hP : ∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (p r)) :
    P 1 - P 0 = ktIntegralTripleCast (ktActualLoopIntegralReadout x hx (ktActualLoopClass p)).toAdd := by
  let F := ktActualLoopPeriodLift x hx p
  obtain ⟨n,hn⟩ := ktTripleEqualLifts_differByInteger F P F.continuous P.continuous
    (fun r => (ktActualLoopPeriodLift_projection x hx p r).trans (hP r).symm)
  calc
    P 1 - P 0 = F 1 - F 0 := by rw [hn 1,hn 0,add_sub_add_right_eq_sub]
    _ = _ := ktActualLoopPeriodLift_displacement x hx p

theorem ktIntegralTripleCast_injective : Injective ktIntegralTripleCast := by
  intro m n h
  apply Prod.ext
  · have e : (m.1 : ℝ) = (n.1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast e
  · apply Prod.ext
    · have e : (m.2.1 : ℝ) = (n.2.1 : ℝ) := congrArg (fun z : KTRealTriple => z.2.1) h
      exact_mod_cast e
    · have e : (m.2.2 : ℝ) = (n.2.2 : ℝ) := congrArg (fun z : KTRealTriple => z.2.2) h
      exact_mod_cast e

theorem ktActualLoop_has_unique_integralWinding (q : ActualKTQuotient) (p : Path q q) :
    ∃! n : Triple, ∃ P : C(I,KTRealTriple),
      (∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (p r)) ∧ P 1 - P 0 = ktIntegralTripleCast n := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  refine ⟨(ktActualLoopIntegralReadout x hx (ktActualLoopClass p)).toAdd,
    ⟨ktActualLoopPeriodLift x hx p,ktActualLoopPeriodLift_projection x hx p,
      ktActualLoopPeriodLift_displacement x hx p⟩,?_⟩
  rintro m ⟨P,hP,hm⟩
  exact ktIntegralTripleCast_injective (hm.symm.trans (ktActualLoop_anyPeriodLift_displacement x hx p P hP))

theorem ktActualWinding_realizes_every_integerTriple (q : ActualKTQuotient) (n : Triple) :
    ∃ (p : Path q q) (P : C(I,KTRealTriple)),
      (∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (p r)) ∧ P 1 - P 0 = ktIntegralTripleCast n := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  obtain ⟨γ,hγ⟩ := actual_printedGamma_readout_surjective (Multiplicative.ofAdd n)
  obtain ⟨p,hp⟩ := ktBasedLoopLabel_surjective x hx γ
  refine ⟨p,ktActualLoopPeriodLift x hx p,ktActualLoopPeriodLift_projection x hx p,?_⟩
  rw [ktActualLoopPeriodLift_displacement,ktActualLoopIntegralReadout_class,hp,hγ]
  rfl

theorem ktActualWinding_homotopy_invariant {q : ActualKTQuotient}
    (p r : Path q q) (H : KTFixedEndpointHomotopy p r q q)
    (P R : C(I,KTRealTriple)) (hP : ∀ t, ktPeriodReduction (P t) = ktActualPeriodMap (p t))
    (hR : ∀ t, ktPeriodReduction (R t) = ktActualPeriodMap (r t)) : P 1 - P 0 = R 1 - R 0 := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  rw [ktActualLoop_anyPeriodLift_displacement x hx p P hP,
    ktActualLoop_anyPeriodLift_displacement x hx r R hR,(ktActualLoopClass_eq_iff p r).2 H]

#print axioms ktCircleEqualLifts_differByInteger
#print axioms ktTripleEqualLifts_differByInteger
#print axioms ktActualLoopPeriodLift_displacement
#print axioms ktActualLoop_anyPeriodLift_displacement
#print axioms ktActualLoop_has_unique_integralWinding
#print axioms ktActualWinding_realizes_every_integerTriple
#print axioms ktActualWinding_homotopy_invariant

end CannasHarness.Ch17ActualKodairaThurston
