import CannasHarness.Chapter24ActualSO3NativeShiftGlobalInclusion
import CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient
import CannasHarness.Chapter24ActualSO3NativeShiftRadical

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The native regular-level action, its actual orbit tangent, the differential
kernel of the true orbit projection and the horizontal original signed tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftOrbitKernel

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelAction Chapter24ActualSO3NativeShiftOrbitImmersionJet
  Chapter24ActualSO3NativeShiftRadical Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftLevelAtlas
  Chapter24ActualSO3NativeShiftSmoothQuotient Chapter24ActualSO3NativeShiftGlobalInclusion

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IS" =>
  (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
    (𝓘(ℝ,OrthogonalPlane x)))
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))
local notation "IQ" => (𝓘(ℝ,ℝ × ℝ))

/-- The actual restricted diagonal action on the unchanged level subtype. -/
def actualShiftLevelJointAction (p : G × ActualShiftedZero x) : ActualShiftedZero x :=
  letI := actualShiftedZeroMulAction x
  p.1 • p.2

/-- At each genuine level point the actual parameterized orbit is smooth in
the previously constructed native level charts. -/
theorem actualShiftLevelOrbit_smooth (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) :
    letI := actualShiftLevelChartedSpace A
    ContMDiff IG IL ∞ (fun g : G => actualShiftLevelJointAction (g,z)) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  let f := fun g : G => actualShiftLevelJointAction (g,z)
  let E := fun g : G => (g,z.val)
  have hI : ContMDiff IG IG ∞ (@id G) := contMDiff_id
  have hZ : ContMDiff IG IS ∞ (fun _ : G => z.val) := contMDiff_const
  have hE : ContMDiff IG (ModelWithCorners.prod IG IS) ∞ E := hI.prodMk hZ
  have h : ContMDiff IG IS ∞
      ((fun p : G × ActualShiftSpace x => actualNativeShiftAction p.1 p.2) ∘ E) :=
    (actualNativeShiftAction_smooth A).comp hE
  exact actualShiftLevel_contMDiff_of_subtype A IG f h

/-- The intrinsic orbit derivative in the original smooth five-manifold. -/
def actualShiftLevelIntrinsicOrbitDerivative (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : Skew →L[ℝ] ActualShiftLevelModel :=
  letI := actualShiftLevelChartedSpace A
  mfderiv IG IL (fun g : G => actualShiftLevelJointAction (g,z)) 1

theorem actualShiftLevelIntrinsicOrbitDerivative_included
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    (actualShiftLevelSubtypeDerivative A z).comp (actualShiftLevelIntrinsicOrbitDerivative A z) =
      actualShiftLevelOrbitDerivative A z.val 1 := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftedZeroMulAction x
  let f := fun g : G => actualShiftLevelJointAction (g,z)
  have hf : MDifferentiableAt IG IL f 1 :=
    (actualShiftLevelOrbit_smooth A z).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) z :=
    (actualShiftLevelSubtype_smooth A).mdifferentiableAt (by simp)
  have h : f 1 = z := one_smul G z
  have hI' : MDifferentiableAt IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x)
      (f 1) := by rwa [h]
  have hD := mfderiv_comp (I := IG) (I' := IL) (I'' := IS) (f := f)
    (g := (Subtype.val : ActualShiftedZero x → ActualShiftSpace x)) (1 : G) hI' hf
  rw [h] at hD
  exact hD.symm

theorem actualShiftLevelIntrinsicOrbitDerivative_injective
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    Injective (actualShiftLevelIntrinsicOrbitDerivative A z) := by
  intro a b hab
  apply actualShiftLevelOrbitDerivative_injective_at_zero A z.val z.property
  rw [← actualShiftLevelIntrinsicOrbitDerivative_included A z]
  exact congrArg (actualShiftLevelSubtypeDerivative A z) hab

/-- The actual quotient differential uses the genuine manifold structures
already checked on source and target, and the original class map. -/
def actualShiftQuotientNativeDerivative (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : ActualShiftLevelModel →L[ℝ] (ℝ × ℝ) :=
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  mfderiv IL IQ (actualShiftQuotientProjection x) z

theorem actualShiftQuotientNativeDerivative_comp_orbit
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    (actualShiftQuotientNativeDerivative A z).comp (actualShiftLevelIntrinsicOrbitDerivative A z) =
      0 := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  letI := actualShiftedZeroMulAction x
  let f := fun g : G => actualShiftLevelJointAction (g,z)
  let p := actualShiftQuotientProjection x
  have hf : MDifferentiableAt IG IL f 1 :=
    (actualShiftLevelOrbit_smooth A z).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt IL IQ p z :=
    (actualShiftQuotientProjection_smooth A).mdifferentiableAt (by simp)
  have h : f 1 = z := one_smul G z
  have hC : p ∘ f = fun _ : G => p z := by
    funext g
    apply Quotient.sound
    change ∃ j : G, j • z = g • z
    exact ⟨g,rfl⟩
  have hp' : MDifferentiableAt IL IQ p (f 1) := by rwa [h]
  have hD := mfderiv_comp (I := IG) (I' := IL) (I'' := IQ) (f := f) (g := p)
    (1 : G) hp' hf
  rw [hC,mfderiv_const,h] at hD
  exact hD.symm

/-- The actual dπ kernel is the true orbit range, not merely a pointwise
abstract tangent quotient. Inclusion uses the genuine constant orbit class;
the other inclusion uses the actual ranks 5→2 and the injected 3 directions. -/
theorem actualShiftQuotientNativeDerivative_ker_eq_orbit
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    (actualShiftQuotientNativeDerivative A z).ker =
      (actualShiftLevelIntrinsicOrbitDerivative A z).toLinearMap.range := by
  let d := actualShiftQuotientNativeDerivative A z
  let j := actualShiftLevelIntrinsicOrbitDerivative A z
  have hJ : Injective j.toLinearMap := actualShiftLevelIntrinsicOrbitDerivative_injective A z
  have hD : Surjective d.toLinearMap := actualShiftQuotientProjection_mfderiv_surjective A z
  have h0 := actualShiftQuotientNativeDerivative_comp_orbit A z
  have hle : j.toLinearMap.range ≤ d.ker := by
    rintro y ⟨b,rfl⟩
    change d (j b) = 0
    exact congrArg (fun T : Skew →L[ℝ] (ℝ × ℝ) => T b) h0
  have hSk : Module.finrank ℝ Skew = 3 :=
    actualAxialIdentification.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  have hRan : Module.finrank ℝ j.toLinearMap.range = 3 :=
    (LinearEquiv.ofInjective j.toLinearMap hJ).finrank_eq.symm.trans hSk
  have hDimQ : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  have hDimL : Module.finrank ℝ ActualShiftLevelModel = 5 := finrank_euclideanSpace_fin
  have htop : d.toLinearMap.range = ⊤ := LinearMap.range_eq_top_of_surjective _ hD
  have hr := LinearMap.finrank_range_add_finrank_ker d.toLinearMap
  rw [htop,finrank_top,hDimQ,hDimL] at hr
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [hRan]
  change 2 + Module.finrank ℝ d.ker = 5 at hr
  omega

/-- Pull back the actual signed two-form by the genuine global inclusion,
as a continuous alternating tensor on the original native level tangent. -/
def actualShiftLevelNativeForm (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) : ActualShiftLevelModel [⋀^Fin 2]→L[ℝ] ℝ :=
  (actualNativeShiftForm A z.val).compContinuousLinearMap (actualShiftLevelSubtypeDerivative A z)

theorem actualShiftLevelNativeForm_eval (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftedZero x) (v w : ActualShiftLevelModel) :
    actualShiftLevelNativeForm A z ![v,w] =
      actualNativeShiftForm A z.val
        ![actualShiftLevelSubtypeDerivative A z v,actualShiftLevelSubtypeDerivative A z w] := by
  unfold actualShiftLevelNativeForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (actualNativeShiftForm A z.val)
  funext i
  fin_cases i <;> rfl

/-- The left radical in the literal smooth-level tangent is exactly ker dπ.
Thus the actual level pullback is horizontal in every genuine vertical
direction. It is not yet a proof of invariance or of descent. -/
theorem actualShiftLevelNativeForm_radical_iff_quotient_kernel
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x)
    (v : ActualShiftLevelModel) :
    (∀ w : ActualShiftLevelModel, actualShiftLevelNativeForm A z ![v,w] = 0) ↔
      v ∈ (actualShiftQuotientNativeDerivative A z).ker := by
  let I := actualShiftLevelSubtypeDerivative A z
  let J := actualShiftLevelIntrinsicOrbitDerivative A z
  have hR := actualShiftLevelSubtypeDerivative_range A z
  have hI := actualShiftLevelSubtypeDerivative_injective A z
  have hvm : I v ∈ I.toLinearMap.range := ⟨v,rfl⟩
  have hv : I v ∈ (actualNativeShiftDifferential A z.val).ker := hR ▸ hvm
  let u : ActualShiftLevelKernel A z.val := ⟨I v,hv⟩
  rw [actualShiftQuotientNativeDerivative_ker_eq_orbit]
  constructor
  · intro h
    have hRad : u ∈ actualShiftLevelRadical A z.val := by
      apply (actualShiftLevelRadical_mem_iff A z.val u).mpr
      intro w
      obtain ⟨w',hw'⟩ : (w : ActualShiftTangent x) ∈ I.toLinearMap.range := hR.symm ▸ w.property
      rw [actualShiftLevelRestrictedForm_eval]
      change actualNativeShiftForm A z.val ![I v,(w : ActualShiftTangent x)] = 0
      rw [← hw']
      exact (actualShiftLevelNativeForm_eval A z v w').symm.trans (h w')
    obtain ⟨b,hb⟩ := (actualShiftLevelRadical_iff_orbit_generator A z.val z.property u).mp hRad
    refine ⟨b,hI ?_⟩
    change I (J b) = (u : ActualShiftTangent x)
    rw [show I (J b) = actualShiftLevelOrbitDerivative A z.val 1 b from
      congrArg (fun T : Skew →L[ℝ] ActualShiftTangent x => T b)
        (actualShiftLevelIntrinsicOrbitDerivative_included A z)]
    exact hb
  · rintro ⟨b,hb⟩ w
    have hB : J b = v := hb
    have hEval : I (J b) = actualShiftLevelOrbitDerivative A z.val 1 b :=
      congrArg (fun T : Skew →L[ℝ] ActualShiftTangent x => T b)
        (actualShiftLevelIntrinsicOrbitDerivative_included A z)
    have hOrb : actualShiftLevelOrbitDerivative A z.val 1 b =
        (u : ActualShiftTangent x) := hEval.symm.trans (congrArg I hB)
    have hRad := (actualShiftLevelRadical_iff_orbit_generator A z.val z.property u).mpr ⟨b,hOrb⟩
    have hwm : I w ∈ I.toLinearMap.range := ⟨w,rfl⟩
    have hw : I w ∈ (actualNativeShiftDifferential A z.val).ker := hR ▸ hwm
    let k : ActualShiftLevelKernel A z.val := ⟨I w,hw⟩
    exact (actualShiftLevelNativeForm_eval A z v w).trans
      ((actualShiftLevelRestrictedForm_eval A z.val u k).symm.trans
        ((actualShiftLevelRadical_mem_iff A z.val u).mp hRad k))

#print axioms actualShiftLevelOrbit_smooth
#print axioms actualShiftLevelIntrinsicOrbitDerivative_included
#print axioms actualShiftQuotientNativeDerivative_comp_orbit
#print axioms actualShiftQuotientNativeDerivative_ker_eq_orbit
#print axioms actualShiftLevelNativeForm_eval
#print axioms actualShiftLevelNativeForm_radical_iff_quotient_kernel

end CannasHarness.Chapter24ActualSO3NativeShiftOrbitKernel
