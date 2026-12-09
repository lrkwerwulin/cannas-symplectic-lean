import CannasHarness.CodexAIGCChapter30NativeHigherWeightVolume
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Actual unit sphere tangent and outward orientation for the real
linear weight model. The native angular form restricts to the literal
polynomial form there. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module Metric
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeHigherWeight

/-- Unit sphere in the true Euclidean metric of the signed blocks. -/
abbrev Sphere (m : ℕ) := sphere (0 : Model (m+1)) 1
abbrev SphereModel (m : ℕ) := EuclideanSpace ℝ (Fin (m*2+1))

instance sphereAmbientDim (m : ℕ) : Fact (finrank ℝ (Model (m+1)) = (m*2+1)+1) :=
  ⟨by simp [Model]; omega⟩

variable {m : ℕ}

def spherePush (q : Sphere m) : SphereModel m →L[ℝ] Model (m+1) :=
  mfderiv (𝓡 (m*2+1)) 𝓘(ℝ,Model (m+1)) (Subtype.val : Sphere m → Model (m+1)) q

theorem spherePush_range (q : Sphere m) : (spherePush q).range = (ℝ ∙ q.val)ᗮ :=
  range_mfderiv_coe_sphere (n := m*2+1) q

theorem spherePush_injective (q : Sphere m) : Function.Injective (spherePush q) :=
  mfderiv_coe_sphere_injective (n := m*2+1) q

/-- The explicit normal has unit length and points out of the actual
unit ball: the radial line crosses from its boundary to its exterior. -/
theorem sphere_radial_outward (q : Sphere m) (t : ℝ) (ht : 0 < t) :
    ‖q.val‖ = 1 ∧ 1 < ‖(1+t) • q.val‖ := by
  have hq := mem_sphere_zero_iff_norm.mp q.property
  refine ⟨hq,?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hq, mul_one]
  linarith

def sphereAmbientBasis (m : ℕ) : Basis (Fin ((m*2+1)+1)) ℝ (Model (m+1)) :=
  (blockBasis (m+1)).reindex (finCongr (by omega))

/-- Actual positively block-ordered Euclidean top form. -/
def sphereAmbientVolume (m : ℕ) : NativeAlt (Model (m+1)) ((m*2+1)+1) :=
  let e := (sphereAmbientBasis m).equivFun.toContinuousLinearEquiv
  covectorVolume ((m*2+1)+1) (fun j => (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap)

theorem sphereAmbientVolume_eval_det (m : ℕ) (v : Fin ((m*2+1)+1) → Model (m+1)) :
    sphereAmbientVolume m v = (sphereAmbientBasis m).det v := by
  rw [sphereAmbientVolume,covectorVolume_apply_det,Basis.det_apply]
  congr 1

/-- The true outward orientation form on the actual sphere. The first
ambient slot is the unit outward normal, followed by its tangent slots. -/
def sphereOutwardVolume (m : ℕ) : Form (SphereModel m) (Sphere m) (m*2+1) :=
  fun q => ((sphereAmbientVolume m).curryLeft q.val).compContinuousLinearMap (spherePush q)

theorem sphereOutwardVolume_eval_det (q : Sphere m) (v : Fin (m*2+1) → SphereModel m) :
    (show NativeAlt (SphereModel m) (m*2+1) from sphereOutwardVolume m q) v =
      (sphereAmbientBasis m).det (Fin.cons q.val (spherePush q ∘ v)) := by
  exact sphereAmbientVolume_eval_det m _

/-- The determinant contraction is nonzero on every actual tangent
basis, so it does give an orientation on the genuine sphere tangent. -/
theorem sphereOutwardVolume_basis_ne_zero (q : Sphere m)
    (b : Basis (Fin (m*2+1)) ℝ (SphereModel m)) :
    (show NativeAlt (SphereModel m) (m*2+1) from sphereOutwardVolume m q) b ≠ 0 := by
  rw [sphereOutwardVolume_eval_det]
  let D := spherePush q
  have hD : LinearIndependent ℝ (D ∘ b) :=
    b.linearIndependent.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr (spherePush_injective q))
  have hs : Submodule.span ℝ (range (D ∘ b)) ≤ (ℝ ∙ q.val)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← spherePush_range]
    exact ⟨b i,rfl⟩
  have hq : q.val ∉ Submodule.span ℝ (range (D ∘ b)) := by
    intro h
    have H := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs h)
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp q.property,one_pow] at H
    exact one_ne_zero H
  have hI := hD.finCons hq
  have hspan := hI.span_eq_top_of_card_eq_finrank (by simp only [Fintype.card_fin]; exact (sphereAmbientDim m).out.symm)
  exact ((Basis.is_basis_iff_det (sphereAmbientBasis m)).mp ⟨hI,hspan⟩).ne_zero

/-- Actual angular form on the unit sphere, obtained via the genuine
inclusion from the ambient zero-extended punctured-model connection. -/
def sphereEta (w : Fin (m+1) → ℤ) : Form (SphereModel m) (Sphere m) 1 :=
  Form.pullback (E := SphereModel m) (Subtype.val : Sphere m → Model (m+1))
    (nativeOpenFormExtend (Moving w) (eta w))

theorem sphereEta_eq_sigma (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    sphereEta w =
      Form.pullback (E := SphereModel m) (Subtype.val : Sphere m → Model (m+1)) (sigma w) := by
  funext q
  have hunit : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
  have hne : q.val ≠ 0 := fun h => by rw [h,norm_zero] at hunit; exact zero_ne_one hunit
  have hq : q.val ∈ Moving w := fun h => hne ((blockAction_fixed_iff_zero w hw q.val).mp h)
  let u : Moving w := ⟨q.val,hq⟩
  have he : (show NativeAlt (Model (m+1)) 1 from eta w u) = sigma w q.val := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : (![v 0] : Fin 1 → Model (m+1)) = v := by
      funext j
      fin_cases j
      rfl
    rw [← hv]
    exact eta_on_unitSphere_eval w u hunit (v 0)
  unfold sphereEta Form.pullback
  rw [nativeOpenFormExtend_apply (Moving w) (eta w) u]
  exact congrArg (fun A : NativeAlt (Model (m+1)) 1 => A.compContinuousLinearMap (spherePush q)) he

end CannasHarness.Smooth.NativeHigherWeight
