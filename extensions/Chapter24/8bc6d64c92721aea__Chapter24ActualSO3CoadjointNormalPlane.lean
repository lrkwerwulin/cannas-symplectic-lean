import CannasHarness.Chapter22ActualSO3AxialRiesz
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The literal SO(3) coadjoint orbit in the actual canonical axial/Riesz
coordinates. Its identity derivative is the original signed angular vector,
and its range is exactly the true orthogonal plane when the dual value is nonzero.
No orbit atlas, KKS form, or reduction is inferred here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointNormalPlane
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3AxialRiesz

abbrev G := Chapter22ActualSO3GramIdentityChart.SO3
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IT" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

/-- The orbit of the actual coadjoint representation, expressed in the
already verified oriented and unscaled axial/Riesz coordinates. -/
def actualAxialCoadjointOrbit (x : Position) (g : G) : Position :=
  actualDualAxialIdentification.symm (actualSO3Coadjoint g (actualDualAxialIdentification x))

private theorem actualAxialOrbit_eq_native_projection (x : Position) :
    actualAxialCoadjointOrbit x = cotProj ∘ actualSO3Orbit (phaseRieszPack (x,0)) := by
  funext g
  unfold actualAxialCoadjointOrbit
  rw [actualCoadjoint_is_original_rotation,actualDualAxialIdentification.symm_apply_apply]
  rfl

/-- The actual native derivative under the accepted axial identification
is literally a × x, with the sign and units of the original SO(3) orbit. -/
theorem actualAxialCoadjointOrbit_mfderiv_one (x a : Position) :
    mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G) (bookAxialSkew a) = bookCross a x := by
  rw [actualAxialOrbit_eq_native_projection]
  let q := phaseRieszPack (x,(0 : Position))
  have hO := ((actualSO3Orbit_isSmooth q) (1 : G)).mdifferentiableAt (by simp)
  have hP := (cotProj_smooth (actualSO3Orbit q 1)).mdifferentiableAt (by simp)
  change mfderiv IG IP (cotProj ∘ actualSO3Orbit q) (1 : G) (bookAxialSkew a) = _
  rw [mfderiv_comp (1 : G) hP hO,cotProj_mfderiv]
  let D : Skew →L[ℝ] W := mfderiv IG IT (actualSO3Orbit q) 1
  have hD : D (bookAxialSkew a) = (show W from nativeAngularTangent a q) :=
    actualSO3Orbit_derivative_axial a q
  change (D (bookAxialSkew a)).1 = _
  rw [hD]
  rfl

private theorem actual_inner_cross_right_zero (x a : Position) :
    inner ℝ x (bookCross a x) = 0 := by
  simp only [bookCross,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

private theorem actual_cross_cross_same_right (x y : Position) :
    bookCross (bookCross x y) x = (inner ℝ x x) • y - (inner ℝ x y) • x := by
  have hxx : inner ℝ x x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three]
  rw [hxx]
  ext i
  fin_cases i
  · change (bookCross (bookCross x y) x) 0 = ((_ : Position) 0)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (bookCross x y) x) 1 = ((_ : Position) 1)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (bookCross x y) x) 2 = ((_ : Position) 2)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring

private theorem actual_cross_left_smul (s : ℝ) (x y : Position) :
    bookCross (s • x) y = s • bookCross x y := by
  ext i
  fin_cases i
  · change (bookCross (s • x) y) 0 = ((_ : Position) 0)
    simp [bookCross,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (s • x) y) 1 = ((_ : Position) 1)
    simp [bookCross,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (s • x) y) 2 = ((_ : Position) 2)
    simp [bookCross,PiLp.smul_apply,smul_eq_mul]
    ring

/-- The entire image of the genuine coadjoint orbit derivative at 1, in the
verified axial/Riesz coordinates, is the actual orthogonal plane. -/
theorem actualAxialCoadjointOrbit_range_one (x : Position) (hx : x ≠ 0) :
    Set.range (fun A : Skew => (show Position from mfderiv IG IP
      (actualAxialCoadjointOrbit x) (1 : G) A)) =
      {y : Position | inner ℝ x y = 0} := by
  ext y
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨a,rfl⟩ := bookAxialSkew_surjective A
    change inner ℝ x (show Position from mfderiv IG IP
      (actualAxialCoadjointOrbit x) (1 : G) (bookAxialSkew a)) = 0
    rw [actualAxialCoadjointOrbit_mfderiv_one]
    exact actual_inner_cross_right_zero x a
  · intro hy
    change inner ℝ x y = 0 at hy
    have hxx : inner ℝ x x ≠ 0 := inner_self_ne_zero.mpr hx
    let a := (inner ℝ x x)⁻¹ • bookCross x y
    refine ⟨bookAxialSkew a,?_⟩
    calc
      _ = bookCross a x := actualAxialCoadjointOrbit_mfderiv_one x a
      _ = y := by
        change bookCross ((inner ℝ x x)⁻¹ • bookCross x y) x = y
        rw [actual_cross_left_smul,actual_cross_cross_same_right,hy,zero_smul,
          sub_zero,smul_smul,inv_mul_cancel₀ hxx,one_smul]

/-- The degenerate zero coadjoint orbit has the zero derivative at identity. -/
theorem actualAxialCoadjointOrbit_zero_mfderiv_one :
    mfderiv IG IP (actualAxialCoadjointOrbit 0) (1 : G) = 0 := by
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨a,rfl⟩ := bookAxialSkew_surjective A
  rw [actualAxialCoadjointOrbit_mfderiv_one]
  change bookCross a (0 : Position) = (0 : Position)
  ext i
  fin_cases i
  · change (bookCross a (0 : Position)) 0 = 0
    simp [bookCross]
  · change (bookCross a (0 : Position)) 1 = 0
    simp [bookCross]
  · change (bookCross a (0 : Position)) 2 = 0
    simp [bookCross]


/-- The rank in the actual native tangent model is two at every nonzero
dual center, after the same oriented linear coordinate identification. -/
theorem actualAxialCoadjointOrbit_rank_one (x : Position) (hx : x ≠ 0) :
    Module.finrank ℝ ((mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G)).toLinearMap.range) = 2 := by
  let L : Skew →L[ℝ] Position := mfderiv IG IP (actualAxialCoadjointOrbit x) (1 : G)
  let f : Position →ₗ[ℝ] ℝ := (innerSL ℝ x).toLinearMap
  have hker : L.toLinearMap.range = f.ker := by
    ext v
    exact Set.ext_iff.mp (actualAxialCoadjointOrbit_range_one x hx) v
  have hs : Surjective f := by
    intro t
    have hxx : inner ℝ x x ≠ 0 := inner_self_ne_zero.mpr hx
    refine ⟨(t / inner ℝ x x) • x,?_⟩
    change inner ℝ x ((t / inner ℝ x x) • x) = t
    rw [real_inner_smul_right,div_mul_cancel₀ _ hxx]
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,finrank_euclideanSpace_fin] at hdim
  change Module.finrank ℝ L.toLinearMap.range = 2
  rw [hker]
  omega

#print axioms actualAxialCoadjointOrbit_rank_one

#print axioms actualAxialCoadjointOrbit_mfderiv_one
#print axioms actualAxialCoadjointOrbit_range_one
#print axioms actualAxialCoadjointOrbit_zero_mfderiv_one
end CannasHarness.Chapter24ActualSO3CoadjointNormalPlane
