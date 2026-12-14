import CannasHarness.Chapter24ActualSO3CoadjointNormalPlane

/-! Cannas §24.4 b002 and HW17: the actual SO(3) native adjoint
infinitesimal commutator and the signed, normalized pointwise axial
formula for KKS on its true coadjoint derivative image. This is not
a construction of a global orbit chart or a closed-form comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3AxialKks
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

/-- Literal matrix commutator, in the same actual skew tangent used
for the SO(3) Gram chart and dual. -/
def actualSkewCommutator (A B : Skew) : Skew :=
  ⟨A.val*B.val-B.val*A.val,by
    rw [skewModel_mem_iff,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,
      (skewModel_mem_iff _).mp A.property,(skewModel_mem_iff _).mp B.property]
    simp only [neg_mul,mul_neg,neg_neg,neg_sub]⟩

private theorem axial_entries (a : Position) :
    (bookAxialSkew a).val = !![0,-a 2,a 1; a 2,0,-a 0; -a 1,a 0,0] := rfl

theorem actualSkewCommutator_axial (a b : Position) :
    actualSkewCommutator (bookAxialSkew a) (bookAxialSkew b) = bookAxialSkew (bookCross a b) := by
  apply Subtype.ext
  change (bookAxialSkew a).val*(bookAxialSkew b).val -
    (bookAxialSkew b).val*(bookAxialSkew a).val = (bookAxialSkew (bookCross a b)).val
  rw [axial_entries,axial_entries,axial_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bookCross] <;> ring

private theorem trueAxialOrbit_is_rotation (b : Position) (g : G) :
    actualAxialCoadjointOrbit b g = rotationCLM g b := by
  unfold actualAxialCoadjointOrbit
  rw [actualCoadjoint_is_original_rotation,actualDualAxialIdentification.symm_apply_apply]

private theorem trueAxialOrbit_smooth (b : Position) :
    ContMDiff IG IP ∞ (actualAxialCoadjointOrbit b) := by
  have h : actualAxialCoadjointOrbit b = cotProj ∘ actualSO3Orbit (phaseRieszPack (b,0)) := by
    funext g
    rw [trueAxialOrbit_is_rotation]
    rfl
  rw [h]
  exact cotProj_smooth.comp (actualSO3Orbit_isSmooth (phaseRieszPack (b,0)))

/-- The differentiated actual adjoint action gives the matrix
commutator in the *native* Gram tangent chart, not just an abstract
isomorphism between two selected three-dimensional vector spaces. -/
theorem actualAdjoint_native_mfderiv_commutator (A B : Skew) :
    mfderiv IG IG (fun g : G => actualSO3Adjoint g B) (1 : G) A =
      actualSkewCommutator A B := by
  obtain ⟨a,rfl⟩ := bookAxialSkew_surjective A
  obtain ⟨b,rfl⟩ := bookAxialSkew_surjective B
  have e : (fun g : G => actualSO3Adjoint g (bookAxialSkew b)) =
      actualAxialIdentification ∘ actualAxialCoadjointOrbit b := by
    funext g
    change actualSO3Adjoint g (bookAxialSkew b) =
      actualAxialIdentification (actualAxialCoadjointOrbit b g)
    rw [trueAxialOrbit_is_rotation,← actualAxialIdentification_apply b]
    exact actualAdjoint_is_original_rotation g b
  let L : Position →L[ℝ] Skew := actualAxialIdentification
  have hL : HasMFDerivAt IP IG actualAxialIdentification
      (actualAxialCoadjointOrbit b (1 : G)) L := L.hasFDerivAt.hasMFDerivAt
  have hO := ((trueAxialOrbit_smooth b) (1 : G)).mdifferentiableAt (by simp)
  rw [e,mfderiv_comp (1 : G) hL.mdifferentiableAt hO,hL.mfderiv]
  change actualAxialIdentification
      (mfderiv IG IP (actualAxialCoadjointOrbit b) (1 : G) (bookAxialSkew a)) = _
  rw [actualAxialCoadjointOrbit_mfderiv_one,actualAxialIdentification_apply,actualSkewCommutator_axial]

private theorem inner_coords (x y : Position) :
    inner ℝ x y = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three]

private theorem inner_triple_rotation (x a b : Position) :
    inner ℝ (bookCross b x) a = inner ℝ x (bookCross a b) := by
  rw [inner_coords,inner_coords]
  simp [bookCross]
  ring

private theorem inner_cross_cross_expansion (x a v : Position) :
    inner ℝ x (bookCross (bookCross a x) v) =
      inner ℝ x x * inner ℝ v a - inner ℝ x a * inner ℝ x v := by
  simp only [inner_coords]
  simp [bookCross]
  ring

private theorem cross_pair_antisymm (x u v : Position) :
    inner ℝ x (bookCross u v) = -inner ℝ x (bookCross v u) := by
  rw [inner_coords,inner_coords]
  simp [bookCross]
  ring

/-- The axial scalar area formula. Restrict u and v to the actual
derivative image; the denominator is the squared radius rather
than the radius, because the numerator contains the center vector. -/
def actualAxialKksArea (x u v : Position) : ℝ :=
  inner ℝ x (bookCross u v) / inner ℝ x x

/-- Generic tangent means belonging to the true native derivative
image, not a supplied surrogate vector-space model. -/
abbrev ActualOrbitImage (x : Position) :=
  Set.range (fun A : Skew => (show Position from
    mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) A))

private theorem actual_generator_mem (x : Position) (A : Skew) :
    (show Position from mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) A) ∈
      ActualOrbitImage x := ⟨A,rfl⟩

private theorem actualDual_component_inner (a : Position) :
    (fun y : Position => actualDualAxialIdentification y (bookAxialSkew a)) =
      (innerSL ℝ a : Position →L[ℝ] ℝ) := by
  funext y
  rw [← actualAxialIdentification_apply a,actualDualAxialIdentification_eval]
  change inner ℝ y a = inner ℝ a y
  exact real_inner_comm _ _

/-- Native contraction with the signed actual fundamental vector equals
the derivative of the literal linear coadjoint moment component. -/
theorem actualAxialKksArea_contract (x : Position) (hx : x ≠ 0) (a v : Position)
    (hv : v ∈ ActualOrbitImage x) :
    actualAxialKksArea x
      (mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) (bookAxialSkew a)) v =
      fderiv ℝ (fun y : Position => actualDualAxialIdentification y (bookAxialSkew a)) x v := by
  rw [actualAxialCoadjointOrbit_mfderiv_one]
  have ht : inner ℝ x v = 0 := by
    change v ∈ Set.range _ at hv
    rwa [actualAxialCoadjointOrbit_range_one x hx] at hv
  rw [actualDual_component_inner a,((innerSL ℝ a : Position →L[ℝ] ℝ).hasFDerivAt (x := x)).fderiv]
  change actualAxialKksArea x (bookCross a x) v = inner ℝ a v
  rw [actualAxialKksArea,inner_cross_cross_expansion,ht,mul_zero,sub_zero,
    mul_comm (inner ℝ x x),mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hx),real_inner_comm]

/-- The explicit area equals the actual Riesz coadjoint value paired
against the native differentiated conjugation, with the source's sign. -/
theorem actualAxialKksArea_original_generators (x : Position) (hx : x ≠ 0) (A B : Skew) :
    actualAxialKksArea x
      (mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) A)
      (mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) B) =
        actualDualAxialIdentification x
          (mfderiv IG IG (fun g : G => actualSO3Adjoint g B) (1 : G) A) := by
  obtain ⟨a,rfl⟩ := bookAxialSkew_surjective A
  obtain ⟨b,rfl⟩ := bookAxialSkew_surjective B
  have hc := actualAxialKksArea_contract x hx a _ (actual_generator_mem x (bookAxialSkew b))
  rw [hc,actualAdjoint_native_mfderiv_commutator,actualSkewCommutator_axial,
    ← actualAxialIdentification_apply (bookCross a b),actualDualAxialIdentification_eval,
    actualAxialCoadjointOrbit_mfderiv_one]
  rw [actualDual_component_inner a,((innerSL ℝ a : Position →L[ℝ] ℝ).hasFDerivAt (x := x)).fderiv]
  change inner ℝ a (bookCross b x) = inner ℝ x (bookCross a b)
  exact (real_inner_comm _ _).trans (inner_triple_rotation x a b)

theorem actualAxialKksArea_alt (x u : Position) : actualAxialKksArea x u u = 0 := by
  have h := cross_pair_antisymm x u u
  have hz : inner ℝ x (bookCross u u) = 0 := by linarith
  simp [actualAxialKksArea,hz]

theorem actualAxialKksArea_nondegenerate_on_true_image (x : Position) (hx : x ≠ 0)
    (u : Position) (hu : u ∈ ActualOrbitImage x)
    (h : ∀ v ∈ ActualOrbitImage x, actualAxialKksArea x u v = 0) : u = 0 := by
  let v : Position := mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) (bookAxialSkew u)
  have hv : v ∈ ActualOrbitImage x := actual_generator_mem x (bookAxialSkew u)
  have hh := actualAxialKksArea_contract x hx u u hu
  rw [actualDual_component_inner u,((innerSL ℝ u : Position →L[ℝ] ℝ).hasFDerivAt (x := x)).fderiv] at hh
  change actualAxialKksArea x v u = inner ℝ u u at hh
  have hskew : actualAxialKksArea x v u = -actualAxialKksArea x u v := by
    rw [actualAxialKksArea,actualAxialKksArea,cross_pair_antisymm x v u,neg_div]
  have hzero : inner ℝ u u = 0 := by rw [← hh,hskew,h v hv,neg_zero]
  exact inner_self_eq_zero.mp hzero

/-- The actual linear image of the native coadjoint derivative, used
as the carrier of the pointwise two-form. -/
abbrev ActualOrbitTangent (x : Position) : Submodule ℝ Position :=
  (mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G)).toLinearMap.range

def actualAxialKksBilinear (x : Position) :
    Position →ₗ[ℝ] Position →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (actualAxialKksArea x) ?_ ?_ ?_ ?_
  · intro u v w
    simp only [actualAxialKksArea,inner_coords,bookCross,PiLp.add_apply,div_eq_mul_inv]
    simp
    ring
  · intro c u v
    simp only [actualAxialKksArea,inner_coords,bookCross,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv]
    simp
    ring
  · intro u v w
    simp only [actualAxialKksArea,inner_coords,bookCross,PiLp.add_apply,div_eq_mul_inv]
    simp
    ring
  · intro c u v
    simp only [actualAxialKksArea,inner_coords,bookCross,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv]
    simp
    ring

/-- The actual native tangent-image pairing, not a new chosen
two-dimensional vector-space identification. -/
def actualAxialKksTangentForm (x : Position) :
    ActualOrbitTangent x →ₗ[ℝ] ActualOrbitTangent x →ₗ[ℝ] ℝ :=
  ((actualAxialKksBilinear x).compl₂ (ActualOrbitTangent x).subtype).comp
    (ActualOrbitTangent x).subtype

theorem actualAxialKksTangentForm_alt_nondegenerate (x : Position) (hx : x ≠ 0) :
    (∀ u : ActualOrbitTangent x, actualAxialKksTangentForm x u u = 0) ∧
    ∀ u : ActualOrbitTangent x, (∀ v, actualAxialKksTangentForm x u v = 0) → u = 0 := by
  refine ⟨(fun u => actualAxialKksArea_alt x u.val),?_⟩
  intro u hu
  apply Subtype.ext
  apply actualAxialKksArea_nondegenerate_on_true_image x hx u.val u.property
  intro v hv
  exact hu ⟨v,hv⟩

#print axioms actualSkewCommutator_axial
#print axioms actualAdjoint_native_mfderiv_commutator
#print axioms actualAxialKksArea_contract
#print axioms actualAxialKksArea_original_generators
#print axioms actualAxialKksArea_alt
#print axioms actualAxialKksArea_nondegenerate_on_true_image
#print axioms actualAxialKksTangentForm_alt_nondegenerate
end CannasHarness.Chapter24ActualSO3AxialKks
