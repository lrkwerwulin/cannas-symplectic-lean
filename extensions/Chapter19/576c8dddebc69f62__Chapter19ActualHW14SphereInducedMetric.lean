import CannasHarness.Chapter19ActualHW14MetricSpeed
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The original sphere carries the actual metric induced by the differential
of its analytic inclusion. Here its physical speed is the ambient speed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19HW14

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n+1)]
local notation "S" => Metric.sphere (0 : E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "ES" => EuclideanSpace ℝ (Fin n)

def sphereInclusion : S → E := Subtype.val

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = n+1)] in
theorem sphereInclusion_norm (p : S) : ‖sphereInclusion p‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp p.property

omit [FiniteDimensional ℝ E] in
theorem sphereInclusion_smooth : ContMDiff (𝓡 n) IE ∞ (sphereInclusion (E := E)) :=
  contMDiff_coe_sphere

def sphereInclusionD (p : S) : TangentSpace (𝓡 n) p →L[ℝ] E :=
  mfderiv (𝓡 n) IE (sphereInclusion (E := E)) p

def sphereTangentInner (p : S) : PositiveInnerProduct (TangentSpace (𝓡 n) p) where
  bilinear :=
    { toFun := fun u => ((innerSL ℝ (sphereInclusionD p u)).comp (sphereInclusionD p)).toLinearMap
      map_add' := fun u v => by
        ext w
        change ⟪sphereInclusionD p (u+v),sphereInclusionD p w⟫_ℝ =
          ⟪sphereInclusionD p u,sphereInclusionD p w⟫_ℝ + ⟪sphereInclusionD p v,sphereInclusionD p w⟫_ℝ
        rw [map_add,inner_add_left]
      map_smul' := fun c u => by
        ext w
        change ⟪sphereInclusionD p (c • u),sphereInclusionD p w⟫_ℝ =
          c * ⟪sphereInclusionD p u,sphereInclusionD p w⟫_ℝ
        rw [map_smul,real_inner_smul_left] }
  symmetric u v := real_inner_comm _ _
  positive u hu := by
    change 0 < ⟪sphereInclusionD p u,sphereInclusionD p u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro h
    apply hu
    apply mfderiv_coe_sphere_injective p
    rw [map_zero]
    exact h

omit [FiniteDimensional ℝ E] in
theorem sphereTangentInner_apply (p : S) (u v : TangentSpace (𝓡 n) p) :
    (sphereTangentInner p).bilinear u v = ⟪sphereInclusionD p u,sphereInclusionD p v⟫_ℝ := rfl

def unitSphereInducedMetric : SmoothRiemannianMetric ES S where
  metric := sphereTangentInner
  smooth X := by
    let m := tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)
    have hT := (sphereInclusion_smooth (E := E) (n := n)).contMDiff_tangentMap (m := ∞) (by simp)
    have hS : ContMDiff (𝓡 n) (ModelWithCorners.prod IE IE) ∞
        (fun p : S => m (tangentMap (𝓡 n) IE (sphereInclusion (E := E)) ⟨p, X.atPoint p⟩)) :=
      m.contMDiff.comp (hT.comp X.smooth)
    have hpm : ContMDiff (ModelWithCorners.prod IE IE) 𝓘(ℝ,E×E) ∞
        (ModelWithCorners.prod IE IE) := contMDiff_model
    have hpr : ContMDiff (ModelWithCorners.prod IE IE) IE ∞ (fun x : ModelProd E E => x.2) :=
      (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff.comp hpm
    have hv : ContMDiff (𝓡 n) IE ∞ (fun p : S => sphereInclusionD p (X.atPoint p)) := by
      change ContMDiff (𝓡 n) IE ∞
        ((fun x : ModelProd E E => x.2) ∘
          (fun p : S => m (tangentMap (𝓡 n) IE (sphereInclusion (E := E)) ⟨p,X.atPoint p⟩)))
      exact hpr.comp hS
    have hh : ContMDiff (ModelWithCorners.prod IE IE) IR ∞ (fun x : E × E => ⟪x.1,x.2⟫_ℝ) := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (contDiff_inner (𝕜 := ℝ) (E := E) (n := ∞)).contMDiff
    exact hh.comp (hv.prodMk hv)

omit [FiniteDimensional ℝ E] in
theorem unitSphereInducedMetric_apply (p : S) (u v : TangentSpace (𝓡 n) p) :
    ((unitSphereInducedMetric (E := E) (n := n)).metric p).bilinear u v =
      ⟪sphereInclusionD p u,sphereInclusionD p v⟫_ℝ := rfl

omit [FiniteDimensional ℝ E] in
theorem unitSphere_bookSpeed_eq_ambient_derivWithin
    {γ : ℝ → S} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn IR (𝓡 n) ∞ γ (Icc a b)) :
    bookSpeed (unitSphereInducedMetric (E := E) (n := n)) γ a b t =
      ‖derivWithin (sphereInclusion ∘ γ) (Icc a b) t‖ := by
  have H := mfderiv_comp_mfderivWithin t
    ((sphereInclusion_smooth (E := E) (n := n)).mdifferentiable (by simp) (γ t))
    (hγ.mdifferentiableOn (by simp) t ht) ((uniqueDiffOn_Icc hab).uniqueMDiffOn t ht)
  rw [mfderivWithin_eq_fderivWithin] at H
  have h := congrArg (fun L : ℝ →L[ℝ] E => L (1:ℝ)) H
  change derivWithin (sphereInclusion ∘ γ) (Icc a b) t =
    sphereInclusionD (γ t) (bookVelocity (E := ES) γ a b t) at h
  rw [h,bookSpeed,bookSpeedSquared,unitSphereInducedMetric_apply,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

omit [FiniteDimensional ℝ E] in
theorem unitSphere_ambient_contDiffOn {γ : ℝ → S} {a b : ℝ}
    (hγ : ContMDiffOn IR (𝓡 n) ∞ γ (Icc a b)) :
    ContDiffOn ℝ ∞ (sphereInclusion ∘ γ) (Icc a b) :=
  ((sphereInclusion_smooth (E := E) (n := n)).comp_contMDiffOn hγ).contDiffOn

omit [FiniteDimensional ℝ E] in
theorem unitSphere_bookArcLength_eq_ambient_integral
    {γ : ℝ → S} {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn IR (𝓡 n) ∞ γ (Icc a b)) :
    bookArcLength (unitSphereInducedMetric (E := E) (n := n)) γ a b =
      ∫ t in a..b, ‖derivWithin (sphereInclusion ∘ γ) (Icc a b) t‖ := by
  unfold bookArcLength
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro t ht
  exact unitSphere_bookSpeed_eq_ambient_derivWithin hab ⟨ht.1.le,ht.2.le⟩ hγ

#print axioms unitSphereInducedMetric
#print axioms unitSphere_bookSpeed_eq_ambient_derivWithin
#print axioms unitSphere_bookArcLength_eq_ambient_integral
end CannasHarness.Smooth.Ch19HW14
