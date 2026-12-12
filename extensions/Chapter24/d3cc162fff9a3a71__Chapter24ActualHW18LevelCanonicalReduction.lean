import CannasHarness.Chapter24ActualHW18AngularCanonical
import CannasHarness.Chapter24ActualHW18AngleCoverDifferential

/-! Descent on the genuine whole fixed-momentum level. The coordinate
homeomorphisms are the previously checked actual level and quotient
ones; the angular generator and all transverse tangents are covered. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance levelCanonicalFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "IC" => 𝓡 1
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JA" => 𝓘(ℝ,PendulumAngularModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def actualLevelCoordinateParameter (j : ℝ) (q : PendulumLevelCoordinates) : Phase :=
  cotangentTurn q.1 (meridianCotangentPoint q.2.1 j q.2.2)

theorem actualLevelCoordinateParameter_smooth (j : ℝ) :
    ContMDiff JC PhaseI ∞ (actualLevelCoordinateParameter j) := by
  have hM : ContMDiff JC PhaseI ∞ (fun q : PendulumLevelCoordinates =>
      meridianCotangentPoint q.2.1 j q.2.2) := (meridianCotangentPoint_smooth j).comp contMDiff_snd
  exact cotangentTurn_joint_smooth.comp (contMDiff_fst.prodMk hM)

def actualPendulumLevelHeightProduct {j : ℝ} (hj : j ≠ 0) :
    MomentumLevel j ≃ₜ PendulumLevelCoordinates :=
  (actualPendulumLevelProduct hj).trans
    ((Homeomorph.refl Circle).prodCongr (actualMeridianHeightMomentumHomeomorph hj))

theorem actualPendulumLevelHeightProduct_inverse {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates) :
    ((actualPendulumLevelHeightProduct hj).symm q).val = actualLevelCoordinateParameter j q := rfl

theorem actualPendulumLevelHeightProduct_projection {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p) =
      (actualPendulumLevelHeightProduct hj p).2 := rfl

theorem actualLevelParameter_angular_comp (j : ℝ) (g : Circle) :
    actualLevelCoordinateParameter j ∘ angularLevelCover g = angularMeridianPhase g j := rfl

/-- The coefficient (dz wedge dk) is the literal pullback of the actual
cotangent canonical form at every point and on every pair of tangent
directions of the product realization of the genuine nonzero level. -/
theorem actualPendulumLevel_canonical_from_reduced (j : ℝ) (q : PendulumLevelCoordinates)
    (v w : PendulumLevelModel) :
    Form.eval₂ nativeSphericalPendulumCanonical (actualLevelCoordinateParameter j q)
      (mfderiv JC PhaseI (actualLevelCoordinateParameter j) q v)
      (mfderiv JC PhaseI (actualLevelCoordinateParameter j) q w) =
        v.2.1 * w.2.2 - w.2.1 * v.2.2 := by
  let p : PendulumAngularCoordinates := (0,q.2)
  let A : PendulumAngularCoordinates → PendulumLevelCoordinates := angularLevelCover q.1
  let F : PendulumLevelCoordinates → Phase := actualLevelCoordinateParameter j
  let D : PendulumAngularModel →L[ℝ] PendulumLevelModel := mfderiv JT JC A p
  let L : PendulumLevelModel →L[ℝ] PendulumPhaseModel := mfderiv JC PhaseI F q
  let M : PendulumAngularModel →L[ℝ] PendulumPhaseModel :=
    mfderiv JA IP (angularMeridianPhase q.1 j) p
  have hq : A p = q := angularLevelCover_start q
  obtain ⟨a,ha⟩ := angularLevelCover_mfderiv_surjective q v
  obtain ⟨b,hb⟩ := angularLevelCover_mfderiv_surjective q w
  change D a = v at ha
  change D b = w at hb
  have hDa : a.2 = v.2 := (angularLevelCover_mfderiv_snd q a).symm.trans (congrArg Prod.snd ha)
  have hDb : b.2 = w.2 := (angularLevelCover_mfderiv_snd q b).symm.trans (congrArg Prod.snd hb)
  have hF : MDifferentiableAt JC PhaseI F q :=
    (actualLevelCoordinateParameter_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt JT JC A p :=
    (angularLevelCover_smooth q.1).contMDiffAt.mdifferentiableAt (by simp)
  have hc1 := mfderiv_comp_of_eq (x := p) (y := q) hF hA hq
  change (mfderiv JT PhaseI (F ∘ A) p : PendulumAngularModel →L[ℝ] PendulumPhaseModel) =
    (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from mfderiv JC PhaseI F (A p)).comp D at hc1
  have hr : (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from mfderiv JC PhaseI F (A p)) = L := by
    unfold L
    rw [hq]
  rw [hr] at hc1
  have he : F ∘ A = angularMeridianPhase q.1 j := rfl
  rw [he] at hc1
  have hc : M = L.comp D := by
    unfold M
    rw [pendulumAngularModel_withCorners,pendulumPhaseModel_withCorners]
    exact hc1
  have hMa : M a = L v := by rw [hc,ContinuousLinearMap.comp_apply,ha]
  have hMb : M b = L w := by rw [hc,ContinuousLinearMap.comp_apply,hb]
  have hPoint : angularMeridianPhase q.1 j p = F q := (congrArg F hq)
  have h := actualAngularMeridian_pullback_canonical q.1 j p a b
  change Form.eval₂ nativeSphericalPendulumCanonical (angularMeridianPhase q.1 j p) (M a) (M b) =
    a.2.1 * b.2.2 - b.2.1 * a.2.2 at h
  rw [hMa,hMb,hDa,hDb] at h
  change Form.eval₂ nativeSphericalPendulumCanonical (F q) (L v) (L w) = _
  let ev : Phase → ℝ := fun x => Form.eval₂ nativeSphericalPendulumCanonical x (L v) (L w)
  exact (congrArg ev hPoint).symm.trans h

#print axioms actualLevelCoordinateParameter_smooth
#print axioms actualPendulumLevelHeightProduct_projection
#print axioms actualPendulumLevel_canonical_from_reduced
end CannasHarness.Smooth.Ch24HW18
