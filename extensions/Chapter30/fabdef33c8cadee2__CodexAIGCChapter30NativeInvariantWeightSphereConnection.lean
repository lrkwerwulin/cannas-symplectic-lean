import CannasHarness.CodexAIGCChapter30NativeConnectionAngularExactness

/-! The actual weight representation restricts to the actual unit
sphere. Its polynomial angular connection is invariant and normalized
for this true sphere action, so a different normalized connection
changes its top angular form by an ordinary exact form. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped ContDiff Manifold Topology
open Set Metric
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

theorem blockRotate_unitSphere (w : Fin (m+1) → ℤ) (g : Circle) (q : Sphere m) :
    blockRotate w g q.val ∈ sphere (0 : Model (m+1)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := blockRotate_norm_sq w g q.val
  rw [mem_sphere_zero_iff_norm.mp q.property,one_pow] at h
  nlinarith [norm_nonneg (blockRotate w g q.val)]

def sphereRotate (w : Fin (m+1) → ℤ) (g : Circle) (q : Sphere m) : Sphere m :=
  ⟨blockRotate w g q.val,blockRotate_unitSphere w g q⟩

theorem sphereRotate_smooth (w : Fin (m+1) → ℤ) :
    ContMDiff ((𝓡 1).prod (𝓡 (m*2+1))) (𝓡 (m*2+1)) ∞
      (fun q : Circle × Sphere m => sphereRotate w q.1 q.2) := by
  let f : Circle × Sphere m → Model (m+1) := fun q => blockRotate w q.1 q.2.val
  have hf : ContMDiff ((𝓡 1).prod (𝓡 (m*2+1))) 𝓘(ℝ,Model (m+1)) ∞ f :=
    (blockRotate_smooth w).comp (contMDiff_fst.prodMk ((sphereInclusion_smooth m).comp contMDiff_snd))
  exact hf.codRestrict_sphere (fun q => blockRotate_unitSphere w q.1 q.2)

/-- The native restriction of the actual linear weight action. -/
def sphereAction (w : Fin (m+1) → ℤ) : NativeCircleAction (SphereModel m) (Sphere m) where
  act := sphereRotate w
  unit q := Subtype.ext ((blockAction w).unit q.val)
  mul g h q := Subtype.ext ((blockAction w).mul g h q.val)
  smooth := sphereRotate_smooth w

theorem spherePush_generator (w : Fin (m+1) → ℤ) (q : Sphere m) :
    spherePush q ((sphereAction w).generator q) = (blockAction w).generator q.val := by
  let a := sphereAction w
  let b := blockAction w
  let i := sphereInclusion m
  have he : i ∘ a.orbitCurve q = b.orbitCurve q.val := rfl
  have H := mfderiv_comp_of_eq
    (((sphereInclusion_smooth m) q).mdifferentiableAt (by simp))
    ((a.orbitCurve_smooth q 0).mdifferentiableAt (by simp))
    (a.orbitCurve_zero q)
  rw [he,a.orbitCurve_zero] at H
  have hv := congrArg (fun L : ℝ →L[ℝ] Model (m+1) => L 1) H
  exact hv.symm

theorem spherePush_translateD (w : Fin (m+1) → ℤ) (g : Circle) (q : Sphere m) (v : SphereModel m) :
    spherePush ((sphereAction w).act g q) ((sphereAction w).translateD g q v) =
      (blockAction w).translateD g q.val (spherePush q v) := by
  let a := sphereAction w
  let b := blockAction w
  let i := sphereInclusion m
  have he : i ∘ a.act g = b.act g ∘ i := rfl
  have h₁ := mfderiv_comp q (((sphereInclusion_smooth m) (a.act g q)).mdifferentiableAt (by simp))
    ((a.translate_smooth g q).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp q ((b.translate_smooth g q.val).mdifferentiableAt (by simp))
    (((sphereInclusion_smooth m) q).mdifferentiableAt (by simp))
  rw [he] at h₁
  have H := h₁.symm.trans h₂
  exact DFunLike.congr_fun H v

theorem sphereAction_generator_ne_zero (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (q : Sphere m) : (sphereAction w).generator q ≠ 0 := by
  intro hz
  have hh := spherePush_generator w q
  rw [hz,_root_.map_zero] at hh
  have hfix := ((blockAction w).mem_fixedLocus_iff_generator_zero q.val).mpr hh.symm
  exact (ne_zero_of_mem_unit_sphere q) ((blockAction_fixed_iff_zero w hw q.val).mp hfix)

theorem sphereEta_eval (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (q : Sphere m) (v : SphereModel m) :
    Form.eval₁ (sphereEta w) q v = sigmaCovector w q.val (spherePush q v) := by
  rw [sphereEta_eq_sigma w hw]
  change sigmaField w q.val (fun j => spherePush q (![v] j)) = _
  rw [sigmaField_apply]
  rfl

theorem sphereEta_invariant (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    (sphereAction w).Invariant (sphereEta w) := by
  intro g
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0] : Fin 1 → SphereModel m) = v := by
    funext j
    fin_cases j
    rfl
  rw [← hv]
  let a := sphereAction w
  let T := a.translateD g q
  have he : (fun j => T (![v 0] j)) = ![T (v 0)] := by
    funext j
    fin_cases j
    rfl
  change (show NativeAlt (SphereModel m) 1 from sphereEta w (a.act g q))
    (fun j => T (![v 0] j)) =
      (show NativeAlt (SphereModel m) 1 from sphereEta w q) ![v 0]
  rw [he]
  change Form.eval₁ (sphereEta w) (a.act g q) (T (v 0)) = Form.eval₁ (sphereEta w) q (v 0)
  rw [sphereEta_eval w hw,sphereEta_eval w hw,spherePush_translateD w g q (v 0)]
  exact sigmaCovector_block_invariant w g q.val (spherePush q (v 0))

/-- The actual sphere one-form from the local residue theorem is a
normalized connection for the restricted infinitesimal circle action. -/
def sphereConnection (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    NativeCircleConnection (sphereAction w) where
  oneForm := sphereEta w
  smooth := by
    rw [sphereEta_eq_sigma w hw]
    exact nativePullback_isSmooth (sigma w) (sigma_smooth w) (sphereInclusion_smooth m)
  invariant := sphereEta_invariant w hw
  normalized q := by
    rw [sphereEta_eval w hw,spherePush_generator,blockAction_generator,sigmaCovector_velocity w hw,
      mem_sphere_zero_iff_norm.mp q.property,one_pow]

/-- Actual connection independence in the ordinary de Rham complex on
the genuine invariant sphere. The original local wedge uses the
polynomial normalized connection, not an arbitrary model placeholder. -/
theorem sphereAngular_other_connection_exact (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (θ : NativeCircleConnection (sphereAction w)) :
    ∃ P : Form (SphereModel m) (Sphere m) (2*m), P.IsSmooth ∧
      P.exteriorDerivative = connectionAngular θ m - sphereAngularTop w := by
  have hdim : Module.finrank ℝ (SphereModel m) = 2*m+1 := by simp [SphereModel]; omega
  exact connectionAngular_sub_exact θ (sphereConnection w hw) m hdim
    (sphereAction_generator_ne_zero w hw)

end CannasHarness.Smooth.NativeHigherWeight
