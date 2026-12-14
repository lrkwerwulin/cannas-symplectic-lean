import CannasHarness.Chapter24ActualSO3NativeShiftRadical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3NativeShiftRadical

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelAction Chapter24ActualSO3NativeShiftRadical

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem literal_actual_shifted_level_radical_is_the_actual_orbit_jet
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) :
    letI := actualCoadjointRotatedChartedSpace A
    let IS := ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
      (𝓘(ℝ,OrthogonalPlane x))
    let D : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
      mfderiv IS (𝓘(ℝ,NativeSkewDual)) (@actualNativeShiftMoment x) (q,p)
    let J : Skew →L[ℝ] ActualShiftTangent x :=
      mfderiv (𝓘(ℝ,Skew)) IS (fun g : G => actualNativeShiftAction g (q,p)) 1
    {v : ActualShiftTangent x | D v = 0 ∧
      ∀ w : ActualShiftTangent x, D w = 0 → actualNativeShiftForm A (q,p) ![v,w] = 0} =
        Set.range (fun B : Skew => J B) := by
  letI := actualCoadjointRotatedChartedSpace A
  let z : ActualShiftSpace x := (q,p)
  let D := actualNativeShiftDifferential A z
  let J := actualShiftLevelOrbitDerivative A z 1
  change {v : ActualShiftTangent x | D v = 0 ∧
    ∀ w : ActualShiftTangent x, D w = 0 → actualNativeShiftForm A z ![v,w] = 0} =
      Set.range (fun B : Skew => J B)
  have he : (actualShiftLevelRadical A z).map D.ker.subtype = J.toLinearMap.range :=
    actualShiftLevelRadical_ambient_eq_orbit_range A z hz
  ext v
  constructor
  · rintro ⟨hv,hf⟩
    let u : ActualShiftLevelKernel A z := ⟨v,hv⟩
    have hu : u ∈ actualShiftLevelRadical A z := by
      apply (actualShiftLevelRadical_mem_iff A z u).mpr
      intro w
      exact (actualShiftLevelRestrictedForm_eval A z u w).trans (hf w w.property)
    have hm : v ∈ (actualShiftLevelRadical A z).map D.ker.subtype := ⟨u,hu,rfl⟩
    rw [he] at hm
    exact hm
  · intro hv
    have hm : v ∈ J.toLinearMap.range := hv
    rw [← he] at hm
    obtain ⟨u,hu,huv⟩ := hm
    have hV : (u : ActualShiftTangent x) = v := huv
    have hZero : D (u : ActualShiftTangent x) = 0 := u.property
    change D v = 0 ∧
      ∀ w : ActualShiftTangent x, D w = 0 → actualNativeShiftForm A z ![v,w] = 0
    refine ⟨by rwa [hV] at hZero,?_⟩
    intro w hw
    let k : ActualShiftLevelKernel A z := ⟨w,hw⟩
    have hk := (actualShiftLevelRadical_mem_iff A z u).mp hu k
    rw [actualShiftLevelRestrictedForm_eval,hV] at hk
    exact hk

#print axioms literal_actual_shifted_level_radical_is_the_actual_orbit_jet

end AuditCannasCh24ActualSO3NativeShiftRadical
