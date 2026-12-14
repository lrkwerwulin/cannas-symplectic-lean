import CannasHarness.Chapter24ActualSO3NativeKksMoment
import CannasHarness.Chapter24ActualSO3CoadjointShiftRank

/-! §24.4, PDF p. 158:b002. The actual shifted product of the true
cotangent SO(3) Hamiltonian space and the very same native coadjoint orbit.
The second factor uses the negative of the transported KKS form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3ShiftedProduct

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentGlobal Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3SmoothKks Chapter24ActualSO3NativeKksMoment

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))

abbrev ActualShiftSpace (x : Position) := NativeCotangent × ActualAxialOrbit x
abbrev ActualShiftTangent (x : Position) := W × OrthogonalPlane x
variable {x : Position} {hx : x ≠ 0}
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)

/-- No group parameter is added: the second coordinate is the actual point
of the true smooth coadjoint orbit. -/
def actualNativeShiftAction (g : G) (z : ActualShiftSpace x) : ActualShiftSpace x :=
  (nativeCotangentRotation g z.1,actualOrbitJointAction (g,z.2))

/-- Literal original cotangent moment minus the literal orbit inclusion. -/
def actualNativeShiftMoment (z : ActualShiftSpace x) : NativeSkewDual :=
  actualSO3AngularDual z.1 - actualOrbitInclusionMoment z.2

/-- The actual pointwise signed product tensor in the native product tangent. -/
def actualNativeShiftForm (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    ActualShiftTangent x [⋀^Fin 2]→L[ℝ] ℝ :=
  (nativeCanonicalTwo z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ W (OrthogonalPlane x)) -
  (actualNativeOrbitKks A z.2).compContinuousLinearMap
    (ContinuousLinearMap.snd ℝ W (OrthogonalPlane x))

theorem actualNativeShiftForm_eval (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (v w : ActualShiftTangent x) :
    actualNativeShiftForm A z ![v,w] =
      nativeCanonicalTwo z.1 ![v.1,w.1] - actualNativeOrbitKks A z.2 ![v.2,w.2] := by
  unfold actualNativeShiftForm
  simp only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg₂ (· - ·)
    (congrArg (nativeCanonicalTwo z.1) ?_) (congrArg (actualNativeOrbitKks A z.2) ?_)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- Current same signed tensor is exactly the difference of the pullbacks by the
true manifold projection derivatives, not artificial or independently supplied maps. -/
theorem actualNativeShiftForm_projection_pullback
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    actualNativeShiftForm A z =
      (nativeCanonicalTwo z.1).compContinuousLinearMap
        (mfderiv IS IC (@Prod.fst NativeCotangent (ActualAxialOrbit x)) z) -
      (actualNativeOrbitKks A z.2).compContinuousLinearMap
        (mfderiv IS IO (@Prod.snd NativeCotangent (ActualAxialOrbit x)) z) := by
  letI := actualCoadjointRotatedChartedSpace A
  rw [mfderiv_fst,mfderiv_snd]
  rfl

private theorem canonicalCotangent_nonzero_test (q : NativeCotangent) (v : W)
    (h : ∀ w : W, nativeCanonicalTwo q ![v,w] = 0) : v = 0 := by
  have hR := h (0,rieszCovector v.1)
  rw [nativeCanonicalTwo_eval] at hR
  change rieszCovector v.1 v.1 - v.2 0 = 0 at hR
  rw [map_zero,sub_zero] at hR
  have hx : v.1 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hR
  have hL : v.2 = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    have hh := h (y,0)
    rw [nativeCanonicalTwo_eval] at hh
    change 0 - v.2 y = 0 at hh
    rw [zero_sub,neg_eq_zero] at hh
    exact hh
  exact Prod.ext hx hL

/-- Nondegeneracy is tested by independent actual cotangent and orbit
tangents. No extra regularity or abstract symplectic-product input. -/
theorem actualNativeShiftForm_nondegenerate
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (v : ActualShiftTangent x) (h : ∀ u, actualNativeShiftForm A z ![v,u] = 0) :
    v = 0 := by
  have hv₁ : v.1 = 0 := canonicalCotangent_nonzero_test z.1 v.1 (by
    intro u
    have hu := h (u,0)
    rw [actualNativeShiftForm_eval] at hu
    have hz : actualNativeOrbitKks A z.2 ![v.2,0] = 0 :=
      (actualNativeOrbitKks A z.2).map_coord_zero 1 rfl
    change nativeCanonicalTwo z.1 ![v.1,u] - actualNativeOrbitKks A z.2 ![v.2,0] = 0 at hu
    rwa [hz,sub_zero] at hu)
  have hv₂ : v.2 = 0 := actualNativeOrbitKks_nondegenerate A z.2 v.2 (by
    intro u
    have hu := h (0,u)
    rw [actualNativeShiftForm_eval] at hu
    have hz : nativeCanonicalTwo z.1 ![v.1,0] = 0 :=
      (nativeCanonicalTwo z.1).map_coord_zero 1 rfl
    change nativeCanonicalTwo z.1 ![v.1,0] - actualNativeOrbitKks A z.2 ![v.2,u] = 0 at hu
    rwa [hz,zero_sub,neg_eq_zero] at hu)
  exact Prod.ext hv₁ hv₂

/-- Joint smoothness of the literal diagonal action on the original native product. -/
theorem actualNativeShiftAction_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff (ModelWithCorners.prod IG IS) IS ∞
      (fun p : G × ActualShiftSpace x => actualNativeShiftAction p.1 p.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  let L : G × ActualShiftSpace x → G × NativeCotangent :=
    Prod.map id Prod.fst
  let R : G × ActualShiftSpace x → G × ActualAxialOrbit x :=
    Prod.map id Prod.snd
  have hI : ContMDiff IG IG ∞ (@id G) := contMDiff_id
  have hF : ContMDiff IS IC ∞ (@Prod.fst NativeCotangent (ActualAxialOrbit x)) := contMDiff_fst
  have hS : ContMDiff IS IO ∞ (@Prod.snd NativeCotangent (ActualAxialOrbit x)) := contMDiff_snd
  have hL : ContMDiff (ModelWithCorners.prod IG IS) (ModelWithCorners.prod IG IC) ∞ L :=
    hI.prodMap hF
  have hR : ContMDiff (ModelWithCorners.prod IG IS) (ModelWithCorners.prod IG IO) ∞ R :=
    hI.prodMap hS
  have h₁ : ContMDiff (ModelWithCorners.prod IG IS) IC ∞ (originalCotangentRotation ∘ L) :=
    originalCotangentRotation_global_smooth.comp hL
  have h₂ : ContMDiff (ModelWithCorners.prod IG IS) IO ∞ ((@actualOrbitJointAction x) ∘ R) :=
    (actualOrbitJointAction_smooth A).comp hR
  exact h₁.prodMk h₂

/-- The product moment on the original native product is C∞ without a
supplied abstract differential. -/
theorem actualNativeShiftMoment_smooth (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff IS IDu ∞ (@actualNativeShiftMoment x) := by
  letI := actualCoadjointRotatedChartedSpace A
  have h₁ : ContMDiff IS IDu ∞ (fun z : ActualShiftSpace x => actualSO3AngularDual z.1) :=
    Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth.comp contMDiff_fst
  have h₂ : ContMDiff IS IDu ∞ (fun z : ActualShiftSpace x => actualOrbitInclusionMoment z.2) :=
    (actualOrbitInclusionMoment_smooth A).comp contMDiff_snd
  let subValue : NativeSkewDual × NativeSkewDual → NativeSkewDual := fun p => p.1 - p.2
  have hsub : ContDiff ℝ ∞ subValue := contDiff_fst.sub contDiff_snd
  have hd : ContMDiff IS 𝓘(ℝ,NativeSkewDual × NativeSkewDual) ∞
      (fun z : ActualShiftSpace x => (actualSO3AngularDual z.1,actualOrbitInclusionMoment z.2)) :=
    h₁.prodMk_space h₂
  exact hsub.contMDiff.comp hd

theorem actualNativeShiftMoment_equivariant (g : G) (z : ActualShiftSpace x) :
    actualNativeShiftMoment (actualNativeShiftAction g z) =
      actualSO3Coadjoint g (actualNativeShiftMoment z) := by
  apply ContinuousLinearMap.ext
  intro B
  have hs := actualSO3AngularDual_equivariant g z.1
  have ho := actualOrbitInclusionMoment_equivariant g z.2
  change actualSO3AngularDual (nativeCotangentRotation g z.1) B -
      actualOrbitInclusionMoment (actualOrbitJointAction (g,z.2)) B =
      actualSO3Coadjoint g (actualSO3AngularDual z.1 - actualOrbitInclusionMoment z.2) B
  rw [hs,ho]
  rfl

private theorem actualNativeShiftMoment_componentDerivative
    (A : NativeSO3CoadjointSpherePatch x hx) (B : Skew) (z : ActualShiftSpace x)
    (v : ActualShiftTangent x) :
    letI := actualCoadjointRotatedChartedSpace A
    mfderiv IS IR (fun w : ActualShiftSpace x => actualNativeShiftMoment w B) z v =
      (show ℝ from mfderiv IC IR (fun q => actualSO3AngularDual q B) z.1 v.1) -
      (show ℝ from mfderiv IO IR (fun p : ActualAxialOrbit x => actualOrbitInclusionMoment p B) z.2 v.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  let f : NativeCotangent → ℝ := fun q => actualSO3AngularDual q B
  let h : ActualAxialOrbit x → ℝ := fun p => actualOrbitInclusionMoment p B
  have hf : ContMDiff IC IR ∞ f := Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth.clm_apply contMDiff_const
  have hh : ContMDiff IO IR ∞ h := (actualOrbitInclusionMoment_smooth A).clm_apply contMDiff_const
  have h₁ : ContMDiff IS IR ∞ (f ∘ (@Prod.fst NativeCotangent (ActualAxialOrbit x))) :=
    hf.comp contMDiff_fst
  have h₂ : ContMDiff IS IR ∞ (h ∘ (@Prod.snd NativeCotangent (ActualAxialOrbit x))) :=
    hh.comp contMDiff_snd
  change mfderiv IS IR
    ((f ∘ (@Prod.fst NativeCotangent (ActualAxialOrbit x))) -
      (h ∘ (@Prod.snd NativeCotangent (ActualAxialOrbit x)))) z v =
      (show ℝ from mfderiv IC IR f z.1 v.1) - (show ℝ from mfderiv IO IR h z.2 v.2)
  rw [mfderiv_sub ((h₁ z).mdifferentiableAt (by simp)) ((h₂ z).mdifferentiableAt (by simp)),
    mfderiv_comp z ((hf z.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    mfderiv_comp z ((hh z.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd,
    mfderiv_fst,mfderiv_snd]
  rfl

private theorem actualNativeShiftFundamental_components
    (A : NativeSO3CoadjointSpherePatch x hx) (B : Skew) (z : ActualShiftSpace x) :
    letI := actualCoadjointRotatedChartedSpace A
    mfderiv IG IS (fun g : G => actualNativeShiftAction g z) 1 B =
      (mfderiv IG IC (actualSO3Orbit z.1) 1 B, actualOrbitFundamental A B z.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  let H : G → G × ActualAxialOrbit x := fun g => (g,z.2)
  have hI : ContMDiff IG IG ∞ (@id G) := contMDiff_id
  have hC : ContMDiff IG IO ∞ (fun _ : G => z.2) := contMDiff_const
  have hH : ContMDiff IG (ModelWithCorners.prod IG IO) ∞ H := hI.prodMk hC
  let K : G → ActualAxialOrbit x := fun g => actualOrbitJointAction (g,z.2)
  have hK : ContMDiff IG IO ∞ K := (actualOrbitJointAction_smooth A).comp hH
  have hQ := actualSO3Orbit_isSmooth z.1
  change mfderiv IG IS (fun g : G => (actualSO3Orbit z.1 g,K g)) 1 B =
    (mfderiv IG IC (actualSO3Orbit z.1) 1 B,mfderiv IG IO K 1 B)
  rw [mfderiv_prodMk ((hQ 1).mdifferentiableAt (by simp)) ((hK 1).mdifferentiableAt (by simp))]
  rfl

/-- The book's signed diagonal Hamilton equation on the actual native product,
with the negative KKS factor and the subtraction of its own dual point. -/
theorem actualNativeShiftMoment_Hamilton (A : NativeSO3CoadjointSpherePatch x hx)
    (B : Skew) (z : ActualShiftSpace x) (v : ActualShiftTangent x) :
    letI := actualCoadjointRotatedChartedSpace A
    actualNativeShiftForm A z ![mfderiv IG IS (fun g : G => actualNativeShiftAction g z) 1 B,v] =
      mfderiv IS IR (fun w : ActualShiftSpace x => actualNativeShiftMoment w B) z v := by
  letI := actualCoadjointRotatedChartedSpace A
  rw [actualNativeShiftFundamental_components A B z,actualNativeShiftForm_eval,
    actualNativeShiftMoment_componentDerivative A B z v]
  exact congrArg₂ (fun a b : ℝ => a-b) (actualSO3AngularDual_Hamilton B z.1 v.1)
    (actualOrbitInclusionMoment_Hamilton A B z.2 v.2)

#print axioms actualNativeShiftForm_eval
#print axioms actualNativeShiftForm_projection_pullback
#print axioms actualNativeShiftForm_nondegenerate
#print axioms actualNativeShiftAction_smooth
#print axioms actualNativeShiftMoment_smooth
#print axioms actualNativeShiftMoment_equivariant
#print axioms actualNativeShiftMoment_Hamilton

end CannasHarness.Chapter24ActualSO3ShiftedProduct
