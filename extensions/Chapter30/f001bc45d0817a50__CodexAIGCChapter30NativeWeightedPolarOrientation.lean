import CannasHarness.CodexAIGCChapter30NativeWeightedPolarIntegral

/-! Signed ambient-to-boundary coefficient identity. The outward
radial vector is literally the first vector of the ambient orientation;
all tangential contributions of the radial covector vanish. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ}

theorem sphereRadial_norm (q : Sphere m) {r : ℝ} (hr : 0 ≤ r) :
    ‖sphereRadial r q‖ = r := by
  rw [sphereRadial,norm_smul,Real.norm_of_nonneg hr,mem_sphere_zero_iff_norm.mp q.property,mul_one]

def sphereRadialCovector (q : Sphere m) : Model (m+1) →L[ℝ] ℝ := innerSL ℝ q.val

theorem sphereRadialCovector_normal (q : Sphere m) : sphereRadialCovector q q.val = 1 := by
  rw [sphereRadialCovector,innerSL_apply_apply,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp q.property,one_pow]

theorem sphereRadialCovector_annihilates_tangent (q : Sphere m) (v : SphereModel m) :
    sphereRadialCovector q (spherePush q v) = 0 := by
  have h : spherePush q v ∈ (spherePush q).range := ⟨v,rfl⟩
  rw [spherePush_range] at h
  unfold sphereRadialCovector
  rw [innerSL_apply_apply]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp h

/-- Exact signed Euclidean top coefficient of the wedge by the actual
outward radial covector, relative to the true outward sphere density. -/
theorem sphereRadialCovector_wedge_ambientCoeff (q : Sphere m)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1)) (r : ℝ) :
    (wedgeCovector (sphereRadialCovector q) (A (sphereRadial r q)))
        (sphereAmbientBasis m) =
      sphereOrientedDensity (sphereRadialUnscaled A r) q := by
  let E := Model (m+1)
  let F := SphereModel m
  let b := sphereAmbientBasis m
  let c := sphereChartBasis m
  let d := spherePush q
  let a := sphereRadialCovector q
  let B : NativeAlt E (m*2+1) := A (sphereRadial r q)
  let T := wedgeCovector a B
  let v : Fin ((m*2+1)+1) → E := Fin.cons q.val (d ∘ c)
  let V : NativeAlt F (m*2+1) := sphereOutwardVolume m q
  have hV : V c ≠ 0 := sphereOutwardVolume_basis_ne_zero q c
  have hdet := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b T.toAlternatingMap) v
  change T v = T b * b.det v at hdet
  have hv : V c = b.det v := sphereOutwardVolume_eval_det q c
  rw [← hv] at hdet
  have hz : a.comp d = 0 := by
    ext u
    exact sphereRadialCovector_annihilates_tangent q u
  have hT : T v = B (d ∘ c) := by
    change (T.curryLeft q.val) (d ∘ c) = _
    unfold T
    rw [curryLeft_wedgeCovector,ContinuousAlternatingMap.sub_apply,sphereRadialCovector_normal,one_smul]
    have he := congrArg (fun W : NativeAlt F (m*2+1) => W c)
      (wedgeCovector_comp a (B.curryLeft q.val) d)
    change wedgeCovector a (B.curryLeft q.val) (d ∘ c) =
      wedgeCovector (a.comp d) ((B.curryLeft q.val).compContinuousLinearMap d) c at he
    rw [hz,show wedgeCovector (0 : F →L[ℝ] ℝ) ((B.curryLeft q.val).compContinuousLinearMap d) = 0 from
      (wedgeCovector_leftLinear ((B.curryLeft q.val).compContinuousLinearMap d)).map_zero] at he
    rw [he]
    change B (d ∘ c) - 0 = _
    rw [sub_zero]
  change T b = B (d ∘ c) / V c
  rw [← hT,hdet,mul_div_cancel_right₀ _ hV]

/-- With the exact Haar polar Jacobian inserted, this is the genuine
ordinary density of the pulled-back form on the shrinking sphere. -/
theorem sphereRadialCovector_wedge_scaledCoeff (q : Sphere m)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1)) (r : ℝ) :
    r^(m*2+1) * (wedgeCovector (sphereRadialCovector q) (A (sphereRadial r q))) (sphereAmbientBasis m) =
      sphereOrientedDensity (Form.pullback (E := SphereModel m) (sphereRadial r) A) q := by
  rw [sphereRadialCovector_wedge_ambientCoeff,sphereRadial_pullback_eq,sphereOrientedDensity_smul]
  rfl

end CannasHarness.Smooth.NativeCartanExcision
