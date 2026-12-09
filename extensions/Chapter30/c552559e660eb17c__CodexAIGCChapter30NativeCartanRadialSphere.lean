import CannasHarness.CodexAIGCChapter30NativeCartanBoundaryRecurrence

/-! Genuine radial parametrization of the shrinking weighted spheres.
The ambient tangent differential is multiplied by r, while the
normalized angular connection and curvature pull back unchanged. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanBoundary

variable {m : ℕ}

def sphereRadial (r : ℝ) (q : Sphere m) : Model (m+1) := r • q.val

/-- The positive radial normal leaves the ball and its negative
leaves the exterior. Thus the exterior region uses the opposite
boundary orientation at the same actual scaled unit vector. -/
theorem sphereRadial_normal_sides (q : Sphere m) {r t : ℝ} (ht : 0 < t) (htr : t < r) :
    ‖sphereRadial r q + t • q.val‖ = r+t ∧
      ‖sphereRadial r q - t • q.val‖ = r-t := by
  have hq := mem_sphere_zero_iff_norm.mp q.property
  have hr₁ : 0 ≤ r+t := by linarith
  have hr₂ : 0 ≤ r-t := by linarith
  unfold sphereRadial
  rw [← add_smul,← sub_smul,norm_smul,norm_smul,hq,
    Real.norm_of_nonneg hr₁,Real.norm_of_nonneg hr₂,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem sphereRadial_smooth (r : ℝ) :
    ContMDiff 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) ∞ (sphereRadial (m := m) r) := by
  have h : ContDiff ℝ ∞ (fun z : Model (m+1) => r • z) :=
    (contDiff_const (c := r)).smul contDiff_id
  exact h.contMDiff.comp (sphereInclusion_smooth m)

theorem sphereRadial_mfderiv (r : ℝ) (q : Sphere m) :
    mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) (sphereRadial r) q =
      r • spherePush q := by
  let L : Model (m+1) →L[ℝ] Model (m+1) := r • ContinuousLinearMap.id ℝ (Model (m+1))
  have H : MDifferentiableAt 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,Model (m+1)) L q.val :=
    (L.contDiff.contDiffAt (x := q.val) : ContDiffAt ℝ ∞ L q.val).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp q H
    (((sphereInclusion_smooth m) q).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) (sphereRadial r) q =
    (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,Model (m+1)) L q.val).comp (spherePush q) at h
  rw [mfderiv_eq_fderiv,L.fderiv] at h
  exact h.trans (by ext v; rfl)

/-- The genuine restriction to the sphere at radius r with the r
factors of tangent vectors kept separate. It is defined also at r=0. -/
def sphereRadialUnscaled {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k)
    (r : ℝ) : Form (SphereModel m) (Sphere m) k :=
  fun q => (show NativeAlt (Model (m+1)) k from A (sphereRadial r q)).compContinuousLinearMap (spherePush q)

theorem sphereRadial_pullback_eq {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k) (r : ℝ) :
    Form.pullback (E := SphereModel m) (sphereRadial r) A =
      r^k • sphereRadialUnscaled A r := by
  funext q
  ext v
  unfold Form.pullback
  rw [sphereRadial_mfderiv]
  let T : NativeAlt (Model (m+1)) k := A (sphereRadial r q)
  change T.toAlternatingMap (fun i => r • spherePush q (v i)) =
    r^k * T (fun i => spherePush q (v i))
  rw [AlternatingMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rfl

def sphereRadialMoving (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) {r : ℝ} (hr : 0 < r)
    (q : Sphere m) : Moving w :=
  ⟨sphereRadial r q,fun h =>
    (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere q))
      ((blockAction_fixed_iff_zero w hw (sphereRadial r q)).mp h)⟩

theorem sphereRadialMoving_smooth (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) {r : ℝ} (hr : 0 < r) :
    ContMDiff 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) ∞ (sphereRadialMoving w hw hr) :=
  (ContMDiff.subtypeVal_comp_iff (Moving w) _).mp (sphereRadial_smooth r)

theorem sphereRadialMoving_mfderiv (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    {r : ℝ} (hr : 0 < r) (q : Sphere m) :
    mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) (sphereRadialMoving w hw hr) q =
      r • spherePush q := by
  let f := sphereRadialMoving w hw hr
  have H := mfderiv_comp q
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Model (m+1))) (U := Moving w)
      (n := ∞) (f q)).mdifferentiableAt (by simp))
    (((sphereRadialMoving_smooth w hw hr) q).mdifferentiableAt (by simp))
  rw [nativeOpenInclusion_mfderiv] at H
  let D : SphereModel m →L[ℝ] Model (m+1) :=
    mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) f q
  change (show SphereModel m →L[ℝ] Model (m+1) from
    mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) (sphereRadial r) q) =
    (ContinuousLinearMap.id ℝ (Model (m+1))).comp D at H
  rw [ContinuousLinearMap.id_comp] at H
  exact H.symm.trans (sphereRadial_mfderiv r q)

theorem sphereRadialMoving_pullback_ambient (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    {r : ℝ} (hr : 0 < r) {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k) :
    Form.pullback (E := SphereModel m) (sphereRadialMoving w hw hr)
      (Form.pullback (E := Model (m+1)) (Subtype.val : Moving w → Model (m+1)) A) =
    r^k • sphereRadialUnscaled A r := by
  rw [← sphereRadial_pullback_eq]
  funext q
  unfold Form.pullback
  rw [sphereRadialMoving_mfderiv,sphereRadial_mfderiv,nativeOpenInclusion_mfderiv]
  rfl

theorem sphereRadialMoving_pullback_eta (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Form.pullback (E := SphereModel m) (sphereRadialMoving w hw hr) (eta w) =
      sphereEta w := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0] : Fin 1 → SphereModel m) = v := by
    funext j
    fin_cases j
    rfl
  rw [← hv]
  unfold Form.pullback
  rw [sphereRadialMoving_mfderiv]
  let x := sphereRadialMoving w hw hr q
  have he : (fun j => (r • spherePush q) (![v 0] j)) = ![r • spherePush q (v 0)] := by
    funext j
    fin_cases j
    rfl
  change (show NativeAlt (Model (m+1)) 1 from eta w x)
    (fun j => (r • spherePush q) (![v 0] j)) = _
  rw [he]
  change Form.eval₁ (eta w) x (r • spherePush q (v 0)) = Form.eval₁ (sphereEta w) q (v 0)
  rw [eta_eval,sphereEta_eval w hw]
  change (‖r • q.val‖^2)⁻¹ * sigmaCovector w (r • q.val) (r • spherePush q (v 0)) = _
  rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp q.property,mul_one]
  have hL : sigmaCovector w (r • q.val) = r • sigmaCovector w q.val :=
    _root_.map_smul (sigmaCovector w) r q.val
  rw [hL,_root_.smul_apply,smul_eq_mul,_root_.map_smul,smul_eq_mul]
  field_simp [hr.ne']

theorem sphereRadialMoving_pullback_curvature (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Form.pullback (E := SphereModel m) (sphereRadialMoving w hw hr) (eta w).exteriorDerivative =
      (sphereEta w).exteriorDerivative := by
  rw [← nativeExteriorDerivative_pullback _ (eta_isSmooth w hw) (sphereRadialMoving_smooth w hw hr),
    sphereRadialMoving_pullback_eta]

end CannasHarness.Smooth.NativeCartanBoundary
