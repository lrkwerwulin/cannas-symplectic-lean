import CannasHarness.Chapter19ActualHW14SphereAngleGeometry
import CannasHarness.Chapter19ActualHW14SphereInducedMetric
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.VecNotation

/-! A real analytic great-circle arc in the actual two-plane of its
endpoints. All values are in the native unit sphere and its physical
speed equals the angular separation, including the constant case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
noncomputable section
open Set
open scoped ContDiff Manifold InnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19HW14

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sphereAmbientShortArc (p q : E) (t : ℝ) : E :=
  Real.cos (t*sphereAngle p q) • p + Real.sin (t*sphereAngle p q) • sphereArcDirection p q

theorem sphereAmbientShortArc_self {p : E} (hp : ‖p‖ = 1) (t : ℝ) :
    sphereAmbientShortArc p p t = p := by
  simp [sphereAmbientShortArc,sphereAngle_self hp]

private theorem norm_linear_combination_sq {p u : E}
    (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (ho : ⟪p,u⟫_ℝ = 0) (a b : ℝ) :
    ‖a • p + b • u‖ ^ 2 = a^2 + b^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,mul_zero,mul_zero,
    mul_zero,add_zero,norm_smul,norm_smul,hp,hu,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]

theorem sphereAmbientShortArc_norm {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ -q) (t : ℝ) :
    ‖sphereAmbientShortArc p q t‖ = 1 := by
  by_cases h : p = q
  · subst q
    simpa only [sphereAmbientShortArc_self hp] using hp
  have h0 := (sphereAngle_pos_iff_ne hp hq).2 h
  have hπ := (sphereAngle_lt_pi_iff_ne_neg hp hq).2 hne
  have he : ‖sphereAmbientShortArc p q t‖ ^ 2 = 1 := by
    rw [sphereAmbientShortArc,norm_linear_combination_sq hp
      (sphereArcDirection_norm hp hq h0 hπ) (sphereArcDirection_orthogonal hp q),add_comm]
    exact Real.sin_sq_add_cos_sq _
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using he.le))
    ((sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by simpa using he.ge))

theorem sphereAmbientShortArc_zero (p q : E) : sphereAmbientShortArc p q 0 = p := by
  simp [sphereAmbientShortArc]

theorem sphereAmbientShortArc_one {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ -q) : sphereAmbientShortArc p q 1 = q := by
  by_cases h : p = q
  · subst q
    exact sphereAmbientShortArc_self hp 1
  rw [sphereAmbientShortArc,one_mul,sphereArcDirection_sine_smul
    ((sphereAngle_pos_iff_ne hp hq).2 h) ((sphereAngle_lt_pi_iff_ne_neg hp hq).2 hne),
    add_comm,sphereTransverse_add_normal hp hq]

theorem sphereAmbientShortArc_angular_parameter {p q : E} (hp : ‖p‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    sphereAngle p (sphereAmbientShortArc p q t) = t*sphereAngle p q := by
  have h0 : 0 ≤ t*sphereAngle p q := mul_nonneg ht.1 (sphereAngle_nonneg p q)
  have hπ : t*sphereAngle p q ≤ Real.pi :=
    (mul_le_of_le_one_left (sphereAngle_nonneg p q) ht.2).trans (sphereAngle_le_pi p q)
  have hI : ⟪p,sphereAmbientShortArc p q t⟫_ℝ = Real.cos (t*sphereAngle p q) := by
    rw [sphereAmbientShortArc,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      sphereArcDirection_orthogonal hp,inner_self_eq_one_of_norm_eq_one hp,mul_zero,add_zero,mul_one]
  rw [sphereAngle,hI,Real.arccos_cos h0 hπ]

theorem sphereAmbientShortArc_deriv (p q : E) (t : ℝ) :
    HasDerivAt (sphereAmbientShortArc p q)
      ((-Real.sin (t*sphereAngle p q)*sphereAngle p q) • p +
        (Real.cos (t*sphereAngle p q)*sphereAngle p q) • sphereArcDirection p q) t := by
  have h := (hasDerivAt_id t).mul_const (sphereAngle p q)
  rw [one_mul] at h
  exact (h.cos.smul_const p).add (h.sin.smul_const (sphereArcDirection p q))

theorem sphereAmbientShortArc_speed {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ -q) (t : ℝ) :
    ‖deriv (sphereAmbientShortArc p q) t‖ = sphereAngle p q := by
  rw [(sphereAmbientShortArc_deriv p q t).deriv]
  by_cases h : p = q
  · subst q
    simp only [sphereAngle_self hp,mul_zero,zero_smul,add_zero,norm_zero]
  have h0 := (sphereAngle_pos_iff_ne hp hq).2 h
  have hπ := (sphereAngle_lt_pi_iff_ne_neg hp hq).2 hne
  have he : ‖(-Real.sin (t*sphereAngle p q)*sphereAngle p q) • p +
        (Real.cos (t*sphereAngle p q)*sphereAngle p q) • sphereArcDirection p q‖ ^ 2 =
      (sphereAngle p q)^2 := by
    rw [norm_linear_combination_sq hp
      (sphereArcDirection_norm hp hq h0 hπ) (sphereArcDirection_orthogonal hp q)]
    linear_combination (sphereAngle p q)^2 * Real.sin_sq_add_cos_sq (t*sphereAngle p q)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) h0.le).1 he.le)
    ((sq_le_sq₀ h0.le (norm_nonneg _)).1 he.ge)

def sphereEndpointPlane (p q : E) : Submodule ℝ E := Submodule.span ℝ {p,q}

theorem sphereArcDirection_mem_plane (p q : E) : sphereArcDirection p q ∈ sphereEndpointPlane p q := by
  have hP : p ∈ sphereEndpointPlane p q := Submodule.subset_span (by simp)
  have hQ : q ∈ sphereEndpointPlane p q := Submodule.subset_span (by simp)
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hQ (Submodule.smul_mem _ _ hP))

theorem sphereAmbientShortArc_mem_plane (p q : E) (t : ℝ) :
    sphereAmbientShortArc p q t ∈ sphereEndpointPlane p q := by
  have hP : p ∈ sphereEndpointPlane p q := Submodule.subset_span (by simp)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hP)
    (Submodule.smul_mem _ _ (sphereArcDirection_mem_plane p q))

theorem sphereEndpointPlane_dimension {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hd : p ≠ q) (hne : p ≠ -q) : Module.finrank ℝ (sphereEndpointPlane p q) = 2 := by
  let u := sphereArcDirection p q
  have h0 := (sphereAngle_pos_iff_ne hp hq).2 hd
  have hπ := (sphereAngle_lt_pi_iff_ne_neg hp hq).2 hne
  have hu : ‖u‖ = 1 := sphereArcDirection_norm hp hq h0 hπ
  have hpU : ⟪p,u⟫_ℝ = 0 := sphereArcDirection_orthogonal hp q
  have hi : LinearIndependent ℝ ![p,u] := by
    apply LinearIndependent.pair_iff.2
    intro s t h
    have h1 := congrArg (fun v : E => ⟪p,v⟫_ℝ) h
    have h2 := congrArg (fun v : E => ⟪u,v⟫_ℝ) h
    simp only [inner_add_right,real_inner_smul_right,inner_self_eq_one_of_norm_eq_one hp,hpU,
      mul_one,mul_zero,add_zero,inner_zero_right] at h1
    have huP : ⟪u,p⟫_ℝ = 0 := (real_inner_comm p u).trans hpU
    simp only [inner_add_right,real_inner_smul_right,inner_self_eq_one_of_norm_eq_one hu,
      huP,mul_one,mul_zero,zero_add,inner_zero_right] at h2
    exact ⟨h1,h2⟩
  have hr : Set.range ![p,u] = {p,u} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hx
      rcases (Set.mem_insert_iff.mp hx) with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  have hsp : sphereEndpointPlane p q = Submodule.span ℝ {p,u} := by
    apply le_antisymm
    · apply Submodule.span_le.2
      intro v hv
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · rw [hv]; exact Submodule.subset_span (by simp)
      · rw [Set.mem_singleton_iff.mp hv]
        rw [← sphereAmbientShortArc_one hp hq hne]
        unfold sphereAmbientShortArc
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [u])))
    · apply Submodule.span_le.2
      intro v hv
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · rw [hv]; exact Submodule.subset_span (by simp)
      · rw [Set.mem_singleton_iff.mp hv]; exact sphereArcDirection_mem_plane p q
  rw [hsp,← hr,finrank_span_eq_card hi,Fintype.card_fin]

variable {n : ℕ} [Fact (Module.finrank ℝ E = n+1)]
local notation "S" => Metric.sphere (0 : E) 1
local notation "IR" => 𝓘(ℝ,ℝ)

def actualSphereShortArc (p q : S) (h : (p : E) ≠ -(q : E)) (t : ℝ) : S :=
  ⟨sphereAmbientShortArc p q t, mem_sphere_zero_iff_norm.mpr
    (sphereAmbientShortArc_norm (sphereInclusion_norm p) (sphereInclusion_norm q) h t)⟩

omit [Fact (Module.finrank ℝ E = n+1)] in
theorem actualSphereShortArc_zero (p q : S) (h : (p : E) ≠ -(q : E)) :
    actualSphereShortArc p q h 0 = p :=
  Subtype.ext (sphereAmbientShortArc_zero (p : E) (q : E))

omit [Fact (Module.finrank ℝ E = n+1)] in
theorem actualSphereShortArc_one (p q : S) (h : (p : E) ≠ -(q : E)) :
    actualSphereShortArc p q h 1 = q :=
  Subtype.ext (sphereAmbientShortArc_one (sphereInclusion_norm p) (sphereInclusion_norm q) h)

theorem actualSphereShortArc_smooth (p q : S) (h : (p : E) ≠ -(q : E)) :
    ContMDiff IR (𝓡 n) ∞ (actualSphereShortArc p q h) := by
  have hA : ContDiff ℝ ∞ (sphereAmbientShortArc (p : E) (q : E)) := by
    unfold sphereAmbientShortArc
    fun_prop
  exact hA.contMDiff.codRestrict_sphere
    (fun t => (actualSphereShortArc p q h t).property)

theorem actualSphereShortArc_bookSpeed (p q : S) (h : (p : E) ≠ -(q : E))
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    bookSpeed (unitSphereInducedMetric (E := E) (n := n)) (actualSphereShortArc p q h) a b t =
      sphereAngle (p : E) (q : E) := by
  rw [unitSphere_bookSpeed_eq_ambient_derivWithin hab ht (actualSphereShortArc_smooth p q h).contMDiffOn]
  change ‖derivWithin (sphereAmbientShortArc (p : E) (q : E)) (Icc a b) t‖ = _
  have hD := sphereAmbientShortArc_deriv (p : E) (q : E) t
  rw [hD.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab) t ht),← hD.deriv]
  exact sphereAmbientShortArc_speed (sphereInclusion_norm p) (sphereInclusion_norm q) h t

#print axioms sphereEndpointPlane_dimension
#print axioms sphereAmbientShortArc_angular_parameter
#print axioms actualSphereShortArc_smooth
#print axioms actualSphereShortArc_bookSpeed
end CannasHarness.Smooth.Ch19HW14
