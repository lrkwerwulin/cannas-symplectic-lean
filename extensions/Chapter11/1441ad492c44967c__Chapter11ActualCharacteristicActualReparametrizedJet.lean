import CannasHarness.Chapter11ActualCharacteristicCofactorAlgebra
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! At a true covector/characteristic zero, differentiating the
variable cofactor multiplier leaves only the actual conjugated first
jet. Actual source reparametrizations are open local diffeomorphisms
on a genuine smaller window, not merely specified tangent isomorphisms. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set Filter Function
open scoped ContDiff Topology
local notation "P" => ActualSurfaceCoord
local notation "e" => actualSurfaceBasis

theorem actual_surface_zero_jet_transforms_by_true_cofactor
    {φ W Wφ : P → P} {x : P} (hφ : ContDiffAt ℝ 2 φ x)
    (hW : DifferentiableAt ℝ W (φ x)) (hZero : W (φ x) = 0)
    (hCov : Wφ =ᶠ[𝓝 x] fun y => actualSurfaceCofactor (fderiv ℝ φ y) (W (φ y))) :
    fderiv ℝ Wφ x =
      (actualSurfaceCofactor (fderiv ℝ φ x)).comp ((fderiv ℝ W (φ x)).comp (fderiv ℝ φ x)) := by
  let C := fun y => actualSurfaceCofactor (fderiv ℝ φ y)
  let F := W ∘ φ
  have hf := hφ.differentiableAt two_ne_zero
  have hf' := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hC : DifferentiableAt ℝ C x :=
    ((actual_surface_cofactor_smooth.differentiable (by simp)) (fderiv ℝ φ x)).comp x hf'
  have hF : DifferentiableAt ℝ F x := hW.comp x hf
  have hF0 : F x = 0 := hZero
  rw [hCov.fderiv_eq]
  change fderiv ℝ (fun y => C y (F y)) x = _
  rw [fderiv_clm_apply hC hF,show fderiv ℝ F x = _ from fderiv_comp x hW hf,hF0]
  have hFlip : (fderiv ℝ C x).flip 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (fderiv ℝ C x v).map_zero
  rw [hFlip,add_zero]

theorem actual_surface_zero_jet_transforms_by_signed_conjugacy
    {φ W Wφ : P → P} {x : P} (hφ : ContDiffAt ℝ 2 φ x)
    (hW : DifferentiableAt ℝ W (φ x)) (hZero : W (φ x) = 0)
    (hCov : Wφ =ᶠ[𝓝 x] fun y => actualSurfaceCofactor (fderiv ℝ φ y) (W (φ y)))
    (hA : (fderiv ℝ φ x).det ≠ 0) :
    let A := fderiv ℝ φ x
    fderiv ℝ Wφ x = A.det •
      ((A.toContinuousLinearEquivOfDetNeZero hA).symm.toContinuousLinearMap.comp
        ((fderiv ℝ W (φ x)).comp A)) := by
  rw [actual_surface_zero_jet_transforms_by_true_cofactor hφ hW hZero hCov,
    actual_surface_cofactor_is_signed_inverse _ hA]
  rfl

theorem actual_surface_scaled_squared_det_preserves_both_signs {b d d' : ℝ}
    (hb : b ≠ 0) (h : d' = b^2 * d) :
    (d' = 0 ↔ d = 0) ∧ (0 < d' ↔ 0 < d) ∧ (d' < 0 ↔ d < 0) := by
  have hp := sq_pos_of_ne_zero hb
  rw [h]
  refine ⟨?_,mul_pos_iff_of_pos_left hp,?_⟩
  · exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left hp.ne',fun h0 => by rw [h0,mul_zero]⟩
  · constructor
    · intro hNeg
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hp.le (le_of_not_gt hn))) hNeg
    · exact mul_neg_of_pos_of_neg hp

theorem actual_surface_true_smooth_local_inverse_of_real_reparametrization
    {φ : P → P} {V U : Set P} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hMap : MapsTo φ V U) {x : P} (hx : x ∈ V) (hA : (fderiv ℝ φ x).det ≠ 0) :
    ∃ q : OpenPartialHomeomorph P P,
      x ∈ q.source ∧ q.source ⊆ V ∧ q.target ⊆ U ∧
      (q : P → P) = φ ∧
      ContDiffOn ℝ ∞ (q : P → P) q.source ∧
      ContDiffOn ℝ ∞ (q.symm : P → P) q.target ∧
      ∀ y ∈ q.source, (fderiv ℝ φ y).det ≠ 0 := by
  let A := (fderiv ℝ φ x).toContinuousLinearEquivOfDetNeZero hA
  have hd := hφ.contDiffAt (hV.mem_nhds hx)
  have hdf : HasFDerivAt φ (A : P →L[ℝ] P) x := (hd.differentiableAt (by simp)).hasFDerivAt
  let k := hd.toOpenPartialHomeomorph φ hdf (by simp)
  have hk : x ∈ k.source := hd.mem_toOpenPartialHomeomorph_source hdf (by simp)
  have hDfSmooth : ContDiffOn ℝ ∞ (fderiv ℝ φ) V := hφ.fderiv_of_isOpen hV (by simp)
  have hDf : ContinuousOn (fderiv ℝ φ) V := hDfSmooth.continuousOn
  have he (i j : Fin 2) : ContinuousOn (fun y => fderiv ℝ φ y (e i) j) V :=
    (continuous_apply j).comp_continuousOn (hDf.clm_apply continuousOn_const)
  have hp : ContinuousOn (fun y => (fderiv ℝ φ y).det) V :=
    (((he 0 0).mul (he 1 1)).sub ((he 1 0).mul (he 0 1))).congr
      (fun y _ => actual_surface_true_operator_det_minor (fderiv ℝ φ y))
  let B := V ∩ ((fun y => (fderiv ℝ φ y).det) ⁻¹' ({0}ᶜ : Set ℝ))
  have hB : IsOpen B := hp.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
  let q := k.restrOpen B hB
  have hq (y : P) (hy : y ∈ q.source) : y ∈ V ∧ (fderiv ℝ φ y).det ≠ 0 := hy.2
  have hSub : q.source ⊆ V := fun y hy => (hq y hy).1
  have hTarget : q.target ⊆ U := by
    intro z hz
    have h := hMap (hSub (q.map_target hz))
    change q (q.symm z) ∈ U at h
    rwa [q.right_inv hz] at h
  refine ⟨q,⟨hk,hx,hA⟩,hSub,hTarget,rfl,hφ.mono hSub,?_,fun y hy => (hq y hy).2⟩
  intro z hz
  have hz' := hq (q.symm z) (q.map_target hz)
  let A' := (fderiv ℝ φ (q.symm z)).toContinuousLinearEquivOfDetNeZero hz'.2
  have hd' := hφ.contDiffAt (hV.mem_nhds hz'.1)
  have hf' : HasFDerivAt q (A' : P →L[ℝ] P) (q.symm z) := (hd'.differentiableAt (by simp)).hasFDerivAt
  exact (q.contDiffAt_symm hz hf' hd').contDiffWithinAt

#print axioms actual_surface_zero_jet_transforms_by_true_cofactor
#print axioms actual_surface_zero_jet_transforms_by_signed_conjugacy
#print axioms actual_surface_scaled_squared_det_preserves_both_signs
#print axioms actual_surface_true_smooth_local_inverse_of_real_reparametrization
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
