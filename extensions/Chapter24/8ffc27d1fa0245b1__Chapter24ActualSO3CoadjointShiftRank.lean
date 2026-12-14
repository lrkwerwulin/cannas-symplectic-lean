import CannasHarness.Chapter22ActualSO3AxialRiesz
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The actual SO(3) angular momentum on the verified native cotangent
bundle, at the original §24.4 coadjoint shift. This is the genuine
ambient group-parameterized rank comparison at a point of the zero graph;
it does not assert a KKS form or a reduced smooth quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointShiftRank
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3AxialRiesz

abbrev G := Chapter22ActualSO3GramIdentityChart.SO3
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IV" => (𝓘(ℝ,NativeSkewDual))
local notation "ITG" => (ModelWithCorners.prod IT IG)

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

private def metricVectorL : Cov →L[ℝ] Position :=
  ({ toFun := rieszVector
     map_add' := fun _ _ => WithLp.ofLp_injective 2 (funext fun _ => rfl)
     map_smul' := fun _ _ => WithLp.ofLp_injective 2 (funext fun _ => rfl) } :
      Cov →ₗ[ℝ] Position).toContinuousLinearMap

private def posCoords : Position ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private def coordL (i : Fin 3) : Position →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp posCoords.toContinuousLinearMap

private theorem cross_product_contDiff :
    ContDiff ℝ ∞ (fun z : Position × Position => bookCross z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : Position × Position => (bookCross z.1 z.2).ofLp) := by
    apply contDiff_pi.mpr
    intro i
    have hx (j : Fin 3) : ContDiff ℝ ∞ (fun z : Position × Position => z.1 j) :=
      (coordL j).contDiff.comp contDiff_fst
    have hy (j : Fin 3) : ContDiff ℝ ∞ (fun z : Position × Position => z.2 j) :=
      (coordL j).contDiff.comp contDiff_snd
    fin_cases i
    · exact ((hx 1).mul (hy 2)).sub ((hx 2).mul (hy 1))
    · exact ((hx 2).mul (hy 0)).sub ((hx 0).mul (hy 2))
    · exact ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))
  change ContDiff ℝ ∞ ((posCoords.symm.toContinuousLinearMap : (Fin 3 → ℝ) → Position)
    ∘ (fun z : Position × Position => (bookCross z.1 z.2).ofLp))
  exact posCoords.symm.toContinuousLinearMap.contDiff.comp h

/-- Smoothness of the literal actual dual, derived from its verified x×y
description and the continuous axial/Riesz isomorphism, without a supplied moment regularity assumption. -/
theorem actualSO3AngularDual_smooth : ContMDiff IT IV ∞ actualSO3AngularDual := by
  have hx : ContDiff ℝ ∞ (fun z : W => z.1) := contDiff_fst
  have hy : ContDiff ℝ ∞ (fun z : W => metricVectorL z.2) :=
    metricVectorL.contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ (fun z : W => bookCross z.1 (rieszVector z.2)) :=
    cross_product_contDiff.comp (hx.prodMk hy)
  have hL : ContDiff ℝ ∞ (actualDualAxialIdentification : Position → NativeSkewDual) := by
    have hLin : IsLinearMap ℝ (actualDualAxialIdentification : Position → NativeSkewDual) :=
      actualDualAxialIdentification.toLinearEquiv.toLinearMap.isLinear
    have hCont : Continuous (actualDualAxialIdentification : Position → NativeSkewDual) :=
      actualDualAxialIdentification.continuous
    have hBound : IsBoundedLinearMap ℝ (actualDualAxialIdentification : Position → NativeSkewDual) :=
      (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap
        (𝕜 := ℝ) (actualDualAxialIdentification : Position → NativeSkewDual)).mp ⟨hLin,hCont⟩
    exact hBound.contDiff
  have he : ContDiff ℝ ∞ (fun z : W =>
      actualDualAxialIdentification (bookCross z.1 (rieszVector z.2))) := hL.comp hc
  have hEq : actualSO3AngularDual =
      (fun z : W => actualDualAxialIdentification (bookCross z.1 (rieszVector z.2))) ∘ cotCoords :=
    funext fun q => actualAngularDual_in_axial_Riesz q
  rw [hEq]
  exact he.contMDiff.comp cotCoords_smooth

/-- Literal parameterized shift of the actual coadjoint orbit. The second
variable still lies in the original SO(3), not an assumed orbit atlas. -/
def actualSO3ParameterizedShift (ξ : NativeSkewDual) (z : NativeCotangent × G) : NativeSkewDual :=
  actualSO3AngularDual z.1 - actualSO3Coadjoint z.2 ξ

private def shiftTransportPoint (q : NativeCotangent) (g : G) : NativeCotangent :=
  nativeCotangentRotation g⁻¹ q

private theorem shift_transport_orbit (q : NativeCotangent) (g : G) :
    actualSO3Orbit (shiftTransportPoint q g) g = q := by
  change nativeCotangentRotation g (nativeCotangentRotation g⁻¹ q) = q
  rw [← nativeCotangentRotation_mul,mul_inv_cancel,nativeCotangentRotation_one]

private theorem actual_shiftOrbit_eq (ξ : NativeSkewDual) (q : NativeCotangent) (g : G)
    (hz : actualSO3ParameterizedShift ξ (q,g) = 0) :
    (fun h : G => actualSO3Coadjoint h ξ) =
      actualSO3AngularDual ∘ actualSO3Orbit (shiftTransportPoint q g) := by
  have hq : actualSO3AngularDual q = actualSO3Coadjoint g ξ := sub_eq_zero.mp hz
  have hξ : actualSO3AngularDual (shiftTransportPoint q g) = ξ := by
    unfold shiftTransportPoint
    rw [actualSO3AngularDual_equivariant,hq,← actualSO3Coadjoint_mul,inv_mul_cancel,
      actualSO3Coadjoint_one]
  funext h
  change actualSO3Coadjoint h ξ =
    actualSO3AngularDual (nativeCotangentRotation h (shiftTransportPoint q g))
  rw [actualSO3AngularDual_equivariant,hξ]

/-- Full actual derivative on the literal zero graph. The group direction
is the composition of the actual moment derivative at q with the actual
group-orbit derivative through the inverse-shifted point. -/
theorem actualSO3ParameterizedShift_hasMFDerivAt (ξ : NativeSkewDual)
    (q : NativeCotangent) (g : G) (hz : actualSO3ParameterizedShift ξ (q,g) = 0) :
    HasMFDerivAt ITG IV (actualSO3ParameterizedShift ξ) (q,g)
      (((mfderiv IT IV actualSO3AngularDual q).comp (ContinuousLinearMap.fst ℝ W Skew)) -
        (((mfderiv IT IV actualSO3AngularDual q).comp
          (mfderiv IG IT (actualSO3Orbit (shiftTransportPoint q g)) g)).comp
          (ContinuousLinearMap.snd ℝ W Skew))) := by
  have hm := (actualSO3AngularDual_smooth q).mdifferentiableAt (by simp)
  have hg := ((actualSO3Orbit_isSmooth (shiftTransportPoint q g)) g).mdifferentiableAt (by simp)
  have hF : HasMFDerivAt ITG IV (actualSO3AngularDual ∘ Prod.fst) (q,g)
      ((mfderiv IT IV actualSO3AngularDual q).comp (ContinuousLinearMap.fst ℝ W Skew)) :=
    hm.hasMFDerivAt.comp (q,g) (hasMFDerivAt_fst (q,g))
  have hOrbit : HasMFDerivAt IG IV (fun h : G => actualSO3Coadjoint h ξ) g
      ((mfderiv IT IV actualSO3AngularDual q).comp
        (mfderiv IG IT (actualSO3Orbit (shiftTransportPoint q g)) g)) := by
    rw [actual_shiftOrbit_eq ξ q g hz]
    have hm' : HasMFDerivAt IT IV actualSO3AngularDual
        (actualSO3Orbit (shiftTransportPoint q g) g) (mfderiv IT IV actualSO3AngularDual q) := by
      rw [shift_transport_orbit]
      exact hm.hasMFDerivAt
    exact hm'.comp g hg.hasMFDerivAt
  have hS : HasMFDerivAt ITG IG (@Prod.snd NativeCotangent G) (q,g)
      (ContinuousLinearMap.snd ℝ W Skew) := hasMFDerivAt_snd (q,g)
  have hO : HasMFDerivAt ITG IV ((fun h : G => actualSO3Coadjoint h ξ) ∘ Prod.snd) (q,g)
      ((((mfderiv IT IV actualSO3AngularDual q).comp
        (mfderiv IG IT (actualSO3Orbit (shiftTransportPoint q g)) g))).comp
        (ContinuousLinearMap.snd ℝ W Skew)) := hOrbit.comp (q,g) hS
  exact hF.sub hO

/-- The actual parameterized derivative is surjective exactly when the
original SO(3) angular momentum is regular at q. No transverse orbit
direction adds to the image of the original derivative. -/
theorem actualSO3Shift_surjective_mfderiv_iff (ξ : NativeSkewDual) (q : NativeCotangent)
    (g : G) (hz : actualSO3ParameterizedShift ξ (q,g) = 0) :
    Surjective (mfderiv ITG IV (actualSO3ParameterizedShift ξ) (q,g)) ↔
      Surjective (mfderiv IT IV actualSO3AngularDual q) := by
  rw [(actualSO3ParameterizedShift_hasMFDerivAt ξ q g hz).mfderiv]
  let L : W →L[ℝ] NativeSkewDual := mfderiv IT IV actualSO3AngularDual q
  let B : Skew →L[ℝ] W := mfderiv IG IT (actualSO3Orbit (shiftTransportPoint q g)) g
  constructor
  · intro h v
    obtain ⟨u,hu⟩ := h v
    refine ⟨u.1 - B u.2,?_⟩
    change L u.1 - L (B u.2) = v at hu
    rw [map_sub]
    exact hu
  · intro h v
    obtain ⟨u,hu⟩ := h v
    let u₀ : W := u
    have hu₀ : L u₀ = (show NativeSkewDual from v) := hu
    refine ⟨(u₀, (0 : Skew)),?_⟩
    change L u₀ - L (B 0) = (show NativeSkewDual from v)
    calc
      _ = L u₀ := by
        rw [map_zero,map_zero]
        exact sub_zero (show NativeSkewDual from L u₀)
      _ = _ := hu₀

#print axioms actualSO3AngularDual_smooth
#print axioms actualSO3ParameterizedShift_hasMFDerivAt
#print axioms actualSO3Shift_surjective_mfderiv_iff
end CannasHarness.Chapter24ActualSO3CoadjointShiftRank
