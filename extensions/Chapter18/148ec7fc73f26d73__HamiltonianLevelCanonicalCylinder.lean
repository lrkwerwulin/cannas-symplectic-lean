import CannasHarness.CannasSix.Ch18.JointHamiltonianOrbitSmoothness
import CannasHarness.CannasSix.Ch18.DiscretePeriodCylinder

/-! The exact canonical conclusion of Lemma 18.11 from two remaining
analytic inputs on the actual complete Hamiltonian time maps:
their pairwise commutation and C¹ regularity at the identity of their
joint maps into the genuine regular submanifold. Smooth ambient
orbit regularity is proved by an actual differential readout. The real lattice, its rank,
the same linear change, and the same ODEs in the book's circle
coordinates are all constructed, not assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18RegularCoordinateFlow
open Ch18StandardPeriods

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] {n : ℕ}

local notation "IE" => 𝓘(ℝ,E)
local notation "Vn" => IntegralCoordinates n
local notation "IV" => 𝓘(ℝ,Vn)

private def subtypeComponentHomeomorph {s : Set M} (p : s) :
    connectedComponent p ≃ₜ connectedComponentIn s p.val :=
  ((show IsEmbedding (Subtype.val : s → M) from IsEmbedding.subtypeVal).homeomorphImage
    (connectedComponent p)).trans (Homeomorph.setCongr
      (connectedComponentIn_eq_image p.property).symm)

/-- Conditional closure of the book's exact result, with all geometry
attached to the verified genuine regular embedding and actual ODEs.
The analytic inputs cannot be substituted by a formal symbolic bracket. -/
theorem nativeHamiltonianComponent_hasLinearFlowCoordinates
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    (hr : IsRegularIntegralValue (E := E) f c)
    [ChartedSpace Vn (integralLevel f c)] [IsManifold IV ∞ (integralLevel f c)]
    (hs : ContMDiff IV IE ∞ (Subtype.val : integralLevel f c → M))
    (hC : ActualJointOrbitC1AtZero sys f c hc hi hcomm)
    (p : integralLevel f c) :
    HasLinearFlowCoordinates sys.symplectic f (connectedComponentIn (integralLevel f c) p.val) := by
  letI := jointCoordinateAction sys f c hc hi hcomm
  let H := AddAction.stabilizer Vn p
  letI : DiscreteTopology H := actualJointLevel_stabilizer_discrete sys f c hc hi hcomm hr hs hC p
  obtain ⟨k,hk,L,C,hCEquiv⟩ := discretePeriodSubgroup_cylinder n H
  let Q := actualJointLevelQuotientHomeomorphComponent sys f c hc hi hcomm hr hs hC p
  let A := connectedComponentIn (integralLevel f c) p.val
  let Φ : Vn ⧸ H ≃ₜ A := Q.trans (subtypeComponentHomeomorph p)
  let e : A ≃ₜ CylinderOfAngles n k := Φ.symm.trans C
  have hΦ (v : Vn) : (Φ (QuotientAddGroup.mk v)).val =
      (actualJointLevelOrbit sys f c hc hi hcomm p v).val := rfl
  have hlift (q : A) :
      ∃ q' : integralLevel f c, ∀ v : Vn,
        (e.symm (translateAngles (L v) (e q))).val =
          (actualJointLevelOrbit sys f c hc hi hcomm q' v).val := by
    obtain ⟨w,hw⟩ := QuotientAddGroup.mk_surjective (Φ.symm q)
    let q' : integralLevel f c := actualJointLevelOrbit sys f c hc hi hcomm p w
    refine ⟨q',?_⟩
    intro v
    have h₁ : e q = C (QuotientAddGroup.mk w) := by
      change C (Φ.symm q) = _
      rw [hw]
    have h₂ : e.symm (translateAngles (L v) (e q)) = Φ (QuotientAddGroup.mk (v+w)) := by
      rw [h₁,← hCEquiv v w]
      change Φ (C.symm (C (QuotientAddGroup.mk (v+w)))) = _
      rw [C.symm_apply_apply]
    rw [h₂,hΦ]
    exact congrArg Subtype.val (add_vadd v w p)
  refine ⟨k,e,L.toLinearEquiv,hk,?_,?_⟩
  · intro q
    obtain ⟨q',h⟩ := hlift q
    have heq : (fun v : Vn => (e.symm (translateAngles (L v) (e q))).val) =
      (fun v => (actualJointLevelOrbit sys f c hc hi hcomm q' v).val) := funext h
    change ContMDiff IV IE ∞ (fun v : Vn => (e.symm (translateAngles (L v) (e q))).val)
    rw [heq]
    exact ambientJointOrbit_contMDiff_top_of_C1AtZero sys f c hc hi hcomm hs hC q'
  · intro i q
    obtain ⟨q',h⟩ := hlift q
    have heq : (fun t : ℝ => (e.symm (translateAngles (L (EuclideanSpace.single i t)) (e q))).val) =
      (fun t : ℝ => ((jointCoordinateAction sys f c hc hi hcomm).vadd (EuclideanSpace.single i t) q').val) :=
      funext fun t => h (EuclideanSpace.single i t)
    change IsMIntegralCurve (I := IE)
      (fun t : ℝ => (e.symm (translateAngles (L (EuclideanSpace.single i t)) (e q))).val)
      (hamiltonianVector sys.symplectic (f i))
    rw [heq]
    exact jointCoordinateAction_axis_integral sys f c hc hi hcomm i q'

end CannasHarness.Smooth.Ch18RegularCoordinateFlow
