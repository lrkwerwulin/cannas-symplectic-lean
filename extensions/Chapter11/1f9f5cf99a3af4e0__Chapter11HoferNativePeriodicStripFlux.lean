import CannasHarness.Chapter11HoferNativeRectangularStokes

/-! Native cutoff flux for cylindrical maps whose actual boundary
values agree at the seam. Smoothness supplies the seam derivative;
there is no independently supplied tangent identification or Stokes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open scoped ContDiff Manifold
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private theorem cutoff_pullback_plane_smooth
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (hu : ContMDiff IP IE ∞ u)
    (a : P→ℝ) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (show PlaneOneCoefficients from actualCutoffPullback α u a φ) := by
  have hB : ContDiff ℝ ∞ (fun z : P =>
      (show P [⋀^Fin 1]→L[ℝ]ℝ from Form.pullback (E:=P) u α z)) :=
    contDiff_iff_contDiffAt.mpr (fun z=>
      actual_local_pullback_contDiffAt α hα u isOpen_univ hu.contMDiffOn z (mem_univ z))
  exact (hφ.comp ha).smul hB

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Evaluation of the actual cutoff coefficient against a native directional derivative. -/
theorem actual_cutoff_plane_coefficient_eval
    (α : Form E M 1) (u : P→M) (a : P→ℝ) (φ : ℝ→ℝ) (z v : P) :
    nativePlaneCoefficient (actualCutoffPullback α u a φ) v z =
      φ (a z) * Form.eval₁ α (u z) (mfderiv IP IE u z v) := by
  let Ξ : E [⋀^Fin 1]→L[ℝ]ℝ := α (u z)
  let D : P→L[ℝ]E := mfderiv IP IE u z
  change (φ (a z) • Ξ.compContinuousLinearMap D) ![v] = φ (a z) * Ξ ![D v]
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  congr 1
  change Ξ (fun i=>D (![v] i)) = Ξ ![D v]
  congr 1
  funext i
  fin_cases i
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem native_slice_horizontal_derivative (u : P→M) (hu : ContMDiff IP IE ∞ u)
    (s t : ℝ) :
    (show ℝ→L[ℝ]E from mfderiv IR IE (fun r=>u (r,t)) s) (1:ℝ) =
      (show P→L[ℝ]E from mfderiv IP IE u (s,t)) domainS := by
  let l : ℝ→P := fun r=>(r,t)
  let L : ℝ→L[ℝ]ℝ := 1
  let D : P→L[ℝ]E := mfderiv IP IE u (s,t)
  let F : ℝ→L[ℝ]E := mfderiv IR IE (u∘l) s
  have hl : HasDerivAt l domainS s := (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  let Dl : ℝ→L[ℝ]P := mfderiv IR IP l s
  have hlD : Dl=L.smulRight domainS := hl.hasFDerivAt.hasMFDerivAt.mfderiv
  have hF : F=D.comp (L.smulRight domainS) := by
    have h := mfderiv_comp s (hu.mdifferentiableAt (by simp))
      hl.differentiableAt.mdifferentiableAt
    change F=D.comp Dl at h
    exact h.trans (congrArg (fun A : ℝ→L[ℝ]P=>D.comp A) hlD)
  change F 1=D domainS
  rw [hF,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    show L 1=1 from rfl,one_smul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Agreement of the actual boundary maps forces agreement of their
s-direction cutoff one-form values, by the true derivative. -/
theorem actual_cutoff_strip_seam_coefficients_match
    (α : Form E M 1) (u : P→M) (hu : ContMDiff IP IE ∞ u)
    (a : P→ℝ) (φ : ℝ→ℝ)
    (huSeam : ∀ s : ℝ,u (s,1)=u (s,0)) (haSeam : ∀ s : ℝ,a (s,1)=a (s,0)) (s : ℝ) :
    nativePlaneCoefficient (actualCutoffPullback α u a φ) domainS (s,1) =
      nativePlaneCoefficient (actualCutoffPullback α u a φ) domainS (s,0) := by
  let d : ℝ→E := fun t=>mfderiv IP IE u (s,t) domainS
  have hSlice : (fun r : ℝ=>u (r,1))=(fun r : ℝ=>u (r,0)) := funext huSeam
  have hD : d 1=d 0 := by
    calc
      _ = (show ℝ→L[ℝ]E from mfderiv IR IE (fun r=>u (r,1)) s) (1:ℝ) :=
        (native_slice_horizontal_derivative u hu s 1).symm
      _ = (show ℝ→L[ℝ]E from mfderiv IR IE (fun r=>u (r,0)) s) (1:ℝ) :=
        congrArg (fun γ : ℝ→M=>(show ℝ→L[ℝ]E from mfderiv IR IE γ s) (1:ℝ)) hSlice
      _ = _ := native_slice_horizontal_derivative u hu s 0
  rw [actual_cutoff_plane_coefficient_eval,actual_cutoff_plane_coefficient_eval,haSeam]
  exact congrArg ((φ (a (s,0))) * ·)
    (congrArg₂ (fun p : M=>fun v : E=>Form.eval₁ α p v) (huSeam s) hD)

/-- Integral of the actual cutoff contact covector along a t-slice. -/
def nativeCutoffEndFlux
    (α : Form E M 1) (u : P→M) (a : P→ℝ) (φ : ℝ→ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, nativePlaneCoefficient (actualCutoffPullback α u a φ) domainT (s,t)

/-- Actual cutoff Stokes for a smooth plane lift of a strip with
matching boundary values, not assumed matching derivatives. -/
theorem actual_hofer_cutoff_strip_boundary_flux
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (hu : ContMDiff IP IE ∞ u)
    (a : P→ℝ) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (huSeam : ∀ s : ℝ,u (s,1)=u (s,0)) (haSeam : ∀ s : ℝ,a (s,1)=a (s,0))
    (s₀ s₁ : ℝ) (hs : s₀≤s₁) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1), actualHoferDensity α u a φ z ∂(volume.prod volume)) =
      nativeCutoffEndFlux α u a φ s₁ - nativeCutoffEndFlux α u a φ s₀ := by
  let B : PlaneOneCoefficients := actualCutoffPullback α u a φ
  have hB : ContDiff ℝ ∞ B := cutoff_pullback_plane_smooth α hα u hu a ha φ hφ
  have hSt := actual_plane_period_strip_stokes B hB s₀ s₁ hs
    (actual_cutoff_strip_seam_coefficients_match α u hu a φ huSeam haSeam)
  have hcont (s : ℝ) : Continuous (fun t=>nativePlaneCoefficient B domainT (s,t)) :=
    (nativePlaneCoefficient_smooth B hB domainT).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_sub ((hcont s₁).intervalIntegrable 0 1)
    ((hcont s₀).intervalIntegrable 0 1)] at hSt
  exact hSt

/-- For cylindrical CR data the actual weighted contact flux is
monotone in the s direction, by genuine strip Stokes and already
proved nonnegativity of the literal cutoff density. -/
theorem actual_hofer_cutoff_end_flux_monotone
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : P→M) (hu : ContMDiff IP IE ∞ u)
    (a : P→ℝ) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (huSeam : ∀ s : ℝ,u (s,1)=u (s,0)) (haSeam : ∀ s : ℝ,a (s,1)=a (s,0))
    (hCR : ∀ z, CylindricalCRAt α R (J (u z)) u a z)
    (hφ0 : ∀ x, 0≤φ x) (hφd : ∀ x, 0≤deriv φ x)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v)) :
    Monotone (nativeCutoffEndFlux α u a φ) := by
  intro s₀ s₁ hs
  have hn : 0≤(∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1),
      actualHoferDensity α u a φ z ∂(volume.prod volume)) := by
    refine setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    intro z _
    exact actual_hofer_density_nonnegative α hα R hR (J (u z)) u isOpen_univ hu.contMDiffOn
      a φ z (mem_univ z) (ha.differentiable (by simp) z) (hφ.differentiable (by simp) (a z))
      (hCR z) (hφ0 _) (hφd _) (hJ (u z))
  rw [actual_hofer_cutoff_strip_boundary_flux α hα u hu a ha φ hφ huSeam haSeam s₀ s₁ hs] at hn
  exact sub_nonneg.mp hn

#print axioms actual_cutoff_strip_seam_coefficients_match
#print axioms actual_hofer_cutoff_strip_boundary_flux
#print axioms actual_hofer_cutoff_end_flux_monotone
end CannasHarness.Smooth.Ch11HoferEnergy
