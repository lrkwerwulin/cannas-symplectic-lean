import CannasHarness.Chapter13ActualS4RealStereographic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# True stable radial decomposition on the native tangent of the round S⁴

The intrinsic inclusion differential is injective, and its image is
perpendicular to the actual unit position vector. Adding that literal
radial line gives an explicit continuous-linear isomorphism of each fiber.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Module
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace CannasHarness.Chapter13ActualFourSphere

local instance : ChartedSpace K4 ActualS4 := sphere4Atlas
local notation "IS4" => 𝓘(ℝ,K4)
local notation "IE5" => 𝓘(ℝ,E5)
local instance : IsManifold IS4 ∞ ActualS4 := sphere4_manifold

abbrev S4Tangent (x : ActualS4) := TangentSpace IS4 x

def sphere4InclusionDeriv (x : ActualS4) : S4Tangent x →L[ℝ] E5 :=
  mfderiv IS4 IE5 sphere4Inclusion x

theorem sphere4_Q_hasFDerivAt (x : E5) :
    HasFDerivAt sphere4Q ((2:ℝ) • innerSL ℝ x) x := by
  let A : E5 →L[ℝ] (E5 × E5) := (ContinuousLinearMap.id ℝ E5).prod (ContinuousLinearMap.id ℝ E5)
  let H := isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E5)
  have hp := (H.hasFDerivAt (x,x)).comp (f := (A : E5 → E5 × E5)) x A.hasFDerivAt
  have hD : (H.deriv (x,x)).comp A = (2:ℝ) • innerSL ℝ x := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply, A,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm y x]
    ring
  rw [hD] at hp
  exact hp

theorem sphere4_chart_mdiff (s : ℝ) (hs : s^2=1) :
    (sphere4Chart s hs).MDifferentiable IS4 IS4 :=
  mdifferentiable_of_mem_atlas (I := IS4) (sphere4_chart_mem s hs)

/-- The chart derivative is the actual derivative of the ambient rational
chart composed with the actual manifold-inclusion derivative. -/
theorem sphere4_chart_deriv (s : ℝ) (hs : s^2=1) (x : ActualS4)
    (hx : x ∈ (sphere4Chart s hs).source) :
    mfderiv IS4 IS4 (sphere4Chart s hs) x =
      (fderiv ℝ (sphere4F s) (x : E5)).comp (sphere4InclusionDeriv x) := by
  have hx' : (x : E5) ∈ {z : E5 | sphere4Den s z ≠ 0} := hx
  have hf : MDifferentiableAt IE5 IS4 (sphere4F s) (sphere4Inclusion x) :=
    (((sphere4_F_smooth s).contDiffAt ((sphere4_den_open s).mem_nhds hx')).differentiableAt
      (by simp)).mdifferentiableAt
  have hi : MDifferentiableAt IS4 IE5 sphere4Inclusion x :=
    (sphere4_inclusion_smooth x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hf hi
  rw [mfderiv_eq_fderiv] at h
  exact h

theorem sphere4_chart_deriv_left_inverse (s : ℝ) (hs : s^2=1)
    (x : ActualS4) (hx : x ∈ (sphere4Chart s hs).source) (v : S4Tangent x) :
    mfderiv IS4 IS4 (sphere4Chart s hs).symm ((sphere4Chart s hs) x)
      (mfderiv IS4 IS4 (sphere4Chart s hs) x v) = v :=
  DFunLike.congr_fun ((sphere4_chart_mdiff s hs).symm_comp_deriv hx) v

theorem sphere4_incl_deriv_injective (x : ActualS4) :
    Injective (sphere4InclusionDeriv x) := by
  obtain ⟨s,hs,he⟩ := sphere4_chart_at x
  have hx : x ∈ (sphere4Chart s hs).source := by
    rw [← he]
    exact mem_chart_source K4 x
  intro u v huv
  apply (sphere4_chart_mdiff s hs).mfderiv_injective hx
  rw [sphere4_chart_deriv s hs x hx]
  exact congrArg (fderiv ℝ (sphere4F s) (x : E5)) huv

theorem sphere4_incl_deriv_perpendicular (x : ActualS4) (v : S4Tangent x) :
    ⟪(x : E5), sphere4InclusionDeriv x v⟫ = 0 := by
  have hQ : MDifferentiableAt IE5 𝓘(ℝ,ℝ) sphere4Q (sphere4Inclusion x) :=
    ((sphere4_Q_hasFDerivAt (x : E5)).differentiableAt).mdifferentiableAt
  have hI : MDifferentiableAt IS4 IE5 sphere4Inclusion x :=
    (sphere4_inclusion_smooth x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hQ hI
  have heq : sphere4Q ∘ sphere4Inclusion = (fun _ : ActualS4 => (1:ℝ)) :=
    funext sphere4_unit_Q
  rw [heq, mfderiv_const, mfderiv_eq_fderiv,
    (sphere4_Q_hasFDerivAt (sphere4Inclusion x)).fderiv] at h
  have hv := DFunLike.congr_fun h v
  change (0:ℝ) = ((2:ℝ) • innerSL ℝ (x : E5)) (sphere4InclusionDeriv x v) at hv
  rw [smul_apply, innerSL_apply_apply, smul_eq_mul] at hv
  linarith

/-- Addition of the actual tangent velocity and the actual radial normal. -/
def sphere4StableFiber (x : ActualS4) : (S4Tangent x × ℝ) →L[ℝ] E5 :=
  (sphere4InclusionDeriv x).coprod (ContinuousLinearMap.toSpanSingleton ℝ (x : E5))

theorem sphere4_stable_fiber_apply (x : ActualS4) (z : S4Tangent x × ℝ) :
    sphere4StableFiber x z = sphere4InclusionDeriv x z.1 + z.2 • (x : E5) := rfl

theorem sphere4_radial_readout (x : ActualS4) (z : S4Tangent x × ℝ) :
    ⟪(x : E5),sphere4StableFiber x z⟫ = z.2 := by
  rw [sphere4_stable_fiber_apply, inner_add_right, sphere4_incl_deriv_perpendicular,
    real_inner_smul_right, show ⟪(x : E5),(x : E5)⟫ = 1 from sphere4_unit_Q x, mul_one, zero_add]

theorem sphere4_stable_fiber_bijective (x : ActualS4) : Bijective (sphere4StableFiber x) := by
  letI : FiniteDimensional ℝ (S4Tangent x) := by change FiniteDimensional ℝ K4; infer_instance
  have hi : Injective (sphere4StableFiber x) := by
    intro u v huv
    have h := congrArg (fun z : E5 => ⟪(x : E5),z⟫) huv
    rw [sphere4_radial_readout, sphere4_radial_readout] at h
    apply Prod.ext ?_ h
    apply sphere4_incl_deriv_injective x
    have hd : sphere4InclusionDeriv x u.1 + v.2 • (x : E5) =
        sphere4InclusionDeriv x v.1 + v.2 • (x : E5) := by
      simpa only [sphere4_stable_fiber_apply, h] using huv
    exact add_right_cancel hd
  have hr : Module.finrank ℝ (S4Tangent x × ℝ) = Module.finrank ℝ E5 := by
    change Module.finrank ℝ (K4 × ℝ) = Module.finrank ℝ E5
    rw [Module.finrank_prod, sphere4_model_rank, Module.finrank_self, finrank_euclideanSpace_fin]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := (sphere4StableFiber x).toLinearMap)).mp hi⟩

/-- The same radial formula as an actual fiberwise continuous linear equivalence. -/
def sphere4StableFiberEquiv (x : ActualS4) : (S4Tangent x × ℝ) ≃L[ℝ] E5 := by
  letI : FiniteDimensional ℝ (S4Tangent x) := by change FiniteDimensional ℝ K4; infer_instance
  letI : T2Space (S4Tangent x) := by change T2Space K4; infer_instance
  exact (LinearEquiv.ofBijective (sphere4StableFiber x).toLinearMap
    (sphere4_stable_fiber_bijective x)).toContinuousLinearEquiv

theorem sphere4_stable_equiv_apply (x : ActualS4) (z : S4Tangent x × ℝ) :
    sphere4StableFiberEquiv x z = sphere4StableFiber x z := rfl

theorem sphere4_radial_inverse_coordinate (x : ActualS4) (w : E5) :
    ((sphere4StableFiberEquiv x).symm w).2 = ⟪(x : E5),w⟫ := by
  rw [← sphere4_radial_readout x ((sphere4StableFiberEquiv x).symm w)]
  rw [← sphere4_stable_equiv_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem sphere4_tangent_inverse_ambient (x : ActualS4) (w : E5) :
    sphere4InclusionDeriv x ((sphere4StableFiberEquiv x).symm w).1 =
      w - ⟪(x : E5),w⟫ • (x : E5) := by
  have h := (sphere4StableFiberEquiv x).apply_symm_apply w
  rw [sphere4_stable_equiv_apply, sphere4_stable_fiber_apply,
    sphere4_radial_inverse_coordinate] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Image equality for the actual native tangent inclusion, not merely a rank count. -/
theorem sphere4_native_tangent_image (x : ActualS4) (w : E5) :
    w ∈ (sphere4InclusionDeriv x).toLinearMap.range ↔ ⟪(x : E5),w⟫ = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact sphere4_incl_deriv_perpendicular x v
  · intro h
    refine ⟨((sphere4StableFiberEquiv x).symm w).1, ?_⟩
    rw [show (sphere4InclusionDeriv x).toLinearMap
        ((sphere4StableFiberEquiv x).symm w).1 =
        sphere4InclusionDeriv x ((sphere4StableFiberEquiv x).symm w).1 from rfl,
        sphere4_tangent_inverse_ambient, h, zero_smul, sub_zero]

#print axioms sphere4_Q_hasFDerivAt
#print axioms sphere4_chart_mdiff
#print axioms sphere4_chart_deriv
#print axioms sphere4_chart_deriv_left_inverse
#print axioms sphere4_incl_deriv_injective
#print axioms sphere4_incl_deriv_perpendicular
#print axioms sphere4StableFiber
#print axioms sphere4_stable_fiber_apply
#print axioms sphere4_radial_readout
#print axioms sphere4_stable_fiber_bijective
#print axioms sphere4StableFiberEquiv
#print axioms sphere4_stable_equiv_apply
#print axioms sphere4_radial_inverse_coordinate
#print axioms sphere4_tangent_inverse_ambient
#print axioms sphere4_native_tangent_image
end CannasHarness.Chapter13ActualFourSphere
