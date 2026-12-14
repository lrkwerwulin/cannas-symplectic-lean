import CannasHarness.Chapter17ActualKodairaThurstonLoopAbelianization
import CannasHarness.Chapter17ActualKodairaThurstonTorusProjection
import Mathlib.Topology.Instances.AddCircle.Defs

/-! The three nonsheared coordinates of the actual real orbit quotient
give one genuine continuous map to a product of three unit circles. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTRealTriple := ℝ×ℝ×ℝ
abbrev KTPeriodTorus := KTUnitCircle × KTUnitCircle × KTUnitCircle

/-- In the same order as the accepted integral group readout: x₁, y₂, y₁. -/
def ktWindingCoordinates (z : Phase) : KTRealTriple := (z 0,z 3,z 2)
def ktIntegralTripleCast (n : Triple) : KTRealTriple :=
  ((n.1 : ℝ),(n.2.1 : ℝ),(n.2.2 : ℝ))

def ktPeriodReduction (u : KTRealTriple) : KTPeriodTorus :=
  (ktCircleProj u.1,ktCircleProj u.2.1,ktCircleProj u.2.2)

theorem ktWindingCoordinates_continuous : Continuous ktWindingCoordinates :=
  (continuous_apply (0 : Fin 4)).prodMk
    ((continuous_apply (3 : Fin 4)).prodMk (continuous_apply (2 : Fin 4)))

theorem ktPeriodReduction_continuous : Continuous ktPeriodReduction := by
  let h := ktCircleProj_isOpenQuotientMap.continuous
  exact (h.comp continuous_fst).prodMk ((h.comp continuous_snd.fst).prodMk (h.comp continuous_snd.snd))

theorem ktPeriodReduction_eq_iff (u v : KTRealTriple) :
    ktPeriodReduction u = ktPeriodReduction v ↔ ∃ n : Triple, v = u + ktIntegralTripleCast n := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (ktCircleProj_eq_iff u.1 v.1).1 (congrArg Prod.fst h)
    obtain ⟨c,hc⟩ := (ktCircleProj_eq_iff u.2.1 v.2.1).1
      (congrArg (fun w : KTPeriodTorus => w.2.1) h)
    obtain ⟨d,hd⟩ := (ktCircleProj_eq_iff u.2.2 v.2.2).1
      (congrArg (fun w : KTPeriodTorus => w.2.2) h)
    exact ⟨(a,c,d),Prod.ext ha (Prod.ext hc hd)⟩
  · rintro ⟨n,rfl⟩
    exact Prod.ext ((ktCircleProj_eq_iff _ _).2 ⟨n.1,rfl⟩)
      (Prod.ext ((ktCircleProj_eq_iff _ _).2 ⟨n.2.1,rfl⟩)
        ((ktCircleProj_eq_iff _ _).2 ⟨n.2.2,rfl⟩))

theorem ktWindingCoordinates_smul (γ : PrintedGamma) (z : Phase) :
    ktWindingCoordinates (γ • z) = ktWindingCoordinates z + ktIntegralTripleCast (deckReadout γ).toAdd := by
  rw [actual_gamma_smul_readout]
  rfl

theorem ktPeriodRaw_smul (γ : PrintedGamma) (z : Phase) :
    ktPeriodReduction (ktWindingCoordinates (γ • z)) = ktPeriodReduction (ktWindingCoordinates z) :=
  ((ktPeriodReduction_eq_iff _ _).2 ⟨(deckReadout γ).toAdd,ktWindingCoordinates_smul γ z⟩).symm

/-- The third circle is not the sheared x₂ coordinate: y₂ is already
unchanged modulo the period by every original deck permutation. -/
def ktActualPeriodMap : ActualKTQuotient → KTPeriodTorus :=
  Quotient.lift (ktPeriodReduction ∘ ktWindingCoordinates) fun x y h => by
    obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp h
    exact (congrArg (ktPeriodReduction ∘ ktWindingCoordinates) hγ).symm.trans (ktPeriodRaw_smul γ y)

@[simp] theorem ktActualPeriodMap_projection (z : Phase) :
    ktActualPeriodMap (ktProjection z) = ktPeriodReduction (ktWindingCoordinates z) := rfl

theorem ktActualPeriodMap_continuous : Continuous ktActualPeriodMap :=
  ktProjection_isOpenQuotientMap.isQuotientMap.continuous_iff.2
    (ktPeriodReduction_continuous.comp ktWindingCoordinates_continuous)

theorem ktActualPeriodMap_surjective : Surjective ktActualPeriodMap := by
  intro w
  obtain ⟨a,ha⟩ := ktCircleProj_isOpenQuotientMap.surjective w.1
  obtain ⟨c,hc⟩ := ktCircleProj_isOpenQuotientMap.surjective w.2.1
  obtain ⟨d,hd⟩ := ktCircleProj_isOpenQuotientMap.surjective w.2.2
  exact ⟨ktProjection ![a,0,d,c],Prod.ext ha (Prod.ext hc hd)⟩

/-- The first and third components are exactly the base projection in
the independently accepted flat-torus bundle, not a second base map. -/
theorem ktActualPeriodMap_recovers_flatBase (q : ActualKTQuotient) :
    ((ktActualPeriodMap q).1,(ktActualPeriodMap q).2.2) = ktBundleProjection q := by
  obtain ⟨z,rfl⟩ := ktProjection_isOpenQuotientMap.surjective q
  rfl

#print axioms ktPeriodReduction_eq_iff
#print axioms ktWindingCoordinates_smul
#print axioms ktActualPeriodMap_continuous
#print axioms ktActualPeriodMap_surjective
#print axioms ktActualPeriodMap_recovers_flatBase

end CannasHarness.Ch17ActualKodairaThurston
