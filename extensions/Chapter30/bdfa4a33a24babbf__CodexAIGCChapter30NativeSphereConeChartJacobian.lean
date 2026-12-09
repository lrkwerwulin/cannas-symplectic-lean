import CannasHarness.CodexAIGCChapter30NativeInvariantWeightSphereConnection

/-! Actual radial cone over each native sphere chart. Its signed
Jacobian is the genuine outward chart top coefficient times r^d. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators Pointwise
open Set Filter Metric Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

def sphereChartParam (p : Sphere m) (y : SphereModel m) : Model (m+1) :=
  ((chartAt (SphereModel m) p).symm y).val

theorem sphereChartParam_smooth (p : Sphere m) :
    ContDiffOn ℝ ∞ (sphereChartParam p) (chartAt (SphereModel m) p).target := by
  have H : ContMDiffOn 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) ∞
      (sphereInclusion m ∘ (chartAt (SphereModel m) p).symm)
      (chartAt (SphereModel m) p).target :=
    (sphereInclusion_smooth m).comp_contMDiffOn contMDiffOn_chart_symm
  exact contMDiffOn_iff_contDiffOn.mp H

theorem sphereChartParam_unit (p : Sphere m) (y : SphereModel m) :
    ‖sphereChartParam p y‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ((chartAt (SphereModel m) p).symm y).property

theorem sphereChartParam_fderiv (p : Sphere m) {y : SphereModel m}
    (hy : y ∈ (chartAt (SphereModel m) p).target) :
    fderiv ℝ (sphereChartParam p) y =
      (spherePush ((chartAt (SphereModel m) p).symm y)).comp
        (mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,SphereModel m) (chartAt (SphereModel m) p).symm y) := by
  let e := chartAt (SphereModel m) p
  have hi := ((sphereInclusion_smooth m) (e.symm y)).mdifferentiableAt (by simp)
  have he : ContMDiffAt 𝓘(ℝ,SphereModel m) 𝓘(ℝ,SphereModel m) ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have H := mfderiv_comp y hi (he.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,Model (m+1)) (sphereChartParam p) y :
    SphereModel m →L[ℝ] Model (m+1)) = _ at H
  rw [mfderiv_eq_fderiv] at H
  exact H

def sphereConeChart (p : Sphere m) (z : ℝ × SphereModel m) : Model (m+1) :=
  z.1 • sphereChartParam p z.2

theorem sphereConeChart_hasFDerivAt (p : Sphere m) {y : SphereModel m}
    (hy : y ∈ (chartAt (SphereModel m) p).target) (r : ℝ) :
    HasFDerivAt (sphereConeChart p)
      (((ContinuousLinearMap.fst ℝ ℝ (SphereModel m)).smulRight (sphereChartParam p y)) +
        r • ((fderiv ℝ (sphereChartParam p) y).comp (ContinuousLinearMap.snd ℝ ℝ (SphereModel m))))
      (r,y) := by
  have hd : DifferentiableAt ℝ (sphereChartParam p) y :=
    (((sphereChartParam_smooth p) y hy).contDiffAt
      ((chartAt (SphereModel m) p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have hs : HasFDerivAt (fun q : ℝ × SphereModel m => q.2)
      (snd ℝ ℝ (SphereModel m)) (r,y) := hasFDerivAt_snd
  have hr : HasFDerivAt (fun q : ℝ × SphereModel m => q.1)
      (fst ℝ ℝ (SphereModel m)) (r,y) := hasFDerivAt_fst
  have H := hr.smul (hd.hasFDerivAt.comp (r,y) hs)
  change HasFDerivAt (sphereConeChart p)
    (r • ((fderiv ℝ (sphereChartParam p) y).comp (snd ℝ ℝ (SphereModel m))) +
      (fst ℝ ℝ (SphereModel m)).smulRight (sphereChartParam p y)) (r,y) at H
  rw [add_comm (r • ((fderiv ℝ (sphereChartParam p) y).comp (snd ℝ ℝ (SphereModel m))))
    ((fst ℝ ℝ (SphereModel m)).smulRight (sphereChartParam p y))] at H
  exact H

theorem sphereConeChart_injOn (p : Sphere m) :
    InjOn (sphereConeChart p) ((Ioi 0 : Set ℝ) ×ˢ (chartAt (SphereModel m) p).target) := by
  intro a ha b hb hab
  have hnorm := congrArg norm hab
  change ‖a.1 • sphereChartParam p a.2‖ = ‖b.1 • sphereChartParam p b.2‖ at hnorm
  rw [norm_smul,norm_smul,sphereChartParam_unit,sphereChartParam_unit,
    Real.norm_of_nonneg ha.1.le,Real.norm_of_nonneg hb.1.le,mul_one,mul_one] at hnorm
  apply Prod.ext hnorm
  let e := chartAt (SphereModel m) p
  change a.1 • (e.symm a.2).val = b.1 • (e.symm b.2).val at hab
  rw [← hnorm] at hab
  have ha0 : a.1 ≠ 0 := ne_of_gt (show 0 < a.1 from ha.1)
  have hv := (smul_right_injective (Model (m+1)) ha0).eq_iff.mp hab
  exact e.symm.injOn ha.2 hb.2 (Subtype.ext hv)

theorem sphereConeChart_image (p : Sphere m) (I : Set ℝ) (U : Set (SphereModel m)) :
    sphereConeChart p '' (I ×ˢ U) = I • (sphereChartParam p '' U) := by
  ext x
  constructor
  · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
    exact ⟨r,hr,sphereChartParam p y,⟨y,hy,rfl⟩,rfl⟩
  · rintro ⟨r,hr,z,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨(r,y),⟨hr,hy⟩,rfl⟩

def sphereChartBasis (m : ℕ) : Basis (Fin (m*2+1)) ℝ (SphereModel m) :=
  (EuclideanSpace.basisFun (Fin (m*2+1)) ℝ).toBasis

/-- Signed determinant of the actual differential of the cone in the
positive order (radial, tangent coordinates), evaluated against the
actual ambient block orientation. -/
def sphereConeSignedJacobian (p : Sphere m) (r : ℝ) (y : SphereModel m) : ℝ :=
  let D := fderiv ℝ (sphereConeChart p) (r,y)
  sphereAmbientVolume m (Fin.cons (D (1,0)) (fun i => D (0,sphereChartBasis m i)))

theorem sphereConeSignedJacobian_eq (p : Sphere m) (r : ℝ) {y : SphereModel m}
    (hy : y ∈ (chartAt (SphereModel m) p).target) :
    sphereConeSignedJacobian p r y = r^(m*2+1) *
      topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y := by
  let e := chartAt (SphereModel m) p
  let x := e.symm y
  let D := fderiv ℝ (sphereChartParam p) y
  let J := mfderiv 𝓘(ℝ,SphereModel m) 𝓘(ℝ,SphereModel m) e.symm y
  have h := (sphereConeChart_hasFDerivAt p hy r).fderiv
  unfold sphereConeSignedJacobian
  rw [h]
  let L := (fst ℝ ℝ (SphereModel m)).smulRight (sphereChartParam p y) +
    r • (D.comp (snd ℝ ℝ (SphereModel m)))
  change sphereAmbientVolume m (Fin.cons (L (1,0)) (fun i => L (0,sphereChartBasis m i))) = _
  have hRad : L (1,0) = x.val := by
    change (1:ℝ) • x.val + r • D 0 = _
    simp
  have hTan (i : Fin (m*2+1)) : L (0,sphereChartBasis m i) = r • D (sphereChartBasis m i) := by
    change (0:ℝ) • x.val + r • D (sphereChartBasis m i) = _
    rw [zero_smul,zero_add]
  rw [hRad]
  simp_rw [hTan]
  let A : NativeAlt (Model (m+1)) (m*2+1) := (sphereAmbientVolume m).curryLeft x.val
  change A.toAlternatingMap (fun i => r • D (sphereChartBasis m i)) = _
  rw [AlternatingMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  congr 1
  have hD : D = (spherePush x).comp J := sphereChartParam_fderiv p hy
  unfold topFormCoefficient Form.inChart Form.pullback
  change A (fun i => D (sphereChartBasis m i)) =
    A (fun i => spherePush x (J (sphereChartBasis m i)))
  rw [hD]
  rfl

end CannasHarness.Smooth.NativeHigherWeight
