import CannasHarness.CodexAIGCUnnumbered29PhaseJacobian
import CannasHarness.CodexAIGCUnnumbered29SliceCoordinates
import CannasHarness.CodexAIGCUnnumbered29ActiveFacets
import CannasHarness.CodexAIGCUnnumbered29Lemma293
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Delzant regularity for the genuine ambient moment equation. The target
is the quotient by the image of the actual dual projection; this is
canonically the dual of the Lie algebra of the reducing torus. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set

namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- The actual shifted affine plane is the image of the real dual projection. -/
abbrev ch29MomentPlane (v : Fin d → Fin n → ℤ) : Submodule ℝ (Fin d → ℝ) :=
  (ch29DualProjectionCLM v).toLinearMap.range

local instance momentPlaneClosed (v : Fin d → Fin n → ℤ) :
    IsClosed (ch29MomentPlane v : Set (Fin d → ℝ)) :=
  (ch29MomentPlane v).closed_of_finiteDimensional

abbrev Ch29ConstraintSpace (v : Fin d → Fin n → ℤ) :=
  (Fin d → ℝ) ⧸ ch29MomentPlane v

/-- The actual constraint obtained from the printed ambientMoment by
taking its class modulo the image of the dual projection. -/
def ch29Constraint (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (z : Fin d → ℂ) : Ch29ConstraintSpace v :=
  (ch29MomentPlane v).mkQ (ambientMoment bounds z)

theorem ch29Constraint_eq_zero_iff (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (z : Fin d → ℂ) :
    ch29Constraint v bounds z = 0 ↔ z ∈ zeroLevel v bounds := by
  change (ch29MomentPlane v).mkQ (ambientMoment bounds z) = 0 ↔ _
  rw [LinearMap.mem_ker.symm, Submodule.ker_mkQ]
  change (∃ x, ch29DualProjectionCLM v x = ambientMoment bounds z) ↔ _
  simp only [ch29DualProjectionCLM_apply]
  rfl

private theorem ambientMoment_differentiable (bounds : Fin d → ℝ) :
    Differentiable ℝ (ambientMoment bounds) := by
  have h : ambientMoment bounds = fun q i =>
      bounds i - Real.pi * ((q i).re * (q i).re + (q i).im * (q i).im) := by
    funext q i
    simp [ambientMoment, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [h]
  intro z
  apply differentiableAt_pi.mpr
  intro i
  let R : (Fin d → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj i)
  let I : (Fin d → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj i)
  change DifferentiableAt ℝ (fun q => bounds i - Real.pi * (R q * R q + I q * I q)) z
  exact (hasFDerivAt_const (bounds i) z).differentiableAt.sub (((R.differentiableAt.mul R.differentiableAt).add
    (I.differentiableAt.mul I.differentiableAt)).const_mul Real.pi)

theorem ch29Constraint_fderiv_apply (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (z u : Fin d → ℂ) :
    fderiv ℝ (ch29Constraint v bounds) z u =
      (ch29MomentPlane v).mkQ (fderiv ℝ (ambientMoment bounds) z u) := by
  let P : (Fin d → ℝ) →L[ℝ] Ch29ConstraintSpace v :=
    (ch29MomentPlane v).mkQ.toContinuousLinearMap
  have hh := P.hasFDerivAt.comp z ((ambientMoment_differentiable bounds z).hasFDerivAt)
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Ch29ConstraintSpace v => L u) hh.fderiv

private theorem zero_support_contained_in_vertex
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds) :
    ∃ (face : Fin n ↪ Fin d) (c : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
      (∀ i, v (face i) = c i) ∧ ∀ i, z i = 0 → i ∈ range face := by
  obtain ⟨x,hx⟩ := hz
  have hxD : x ∈ halfspacePolytope v bounds := by
    intro i
    rw [congrFun hx i]
    change bounds i - Real.pi * ‖z i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)
  obtain ⟨p,hp,hret⟩ := ch29Exists_vertex_with_active_superset v bounds x hD.1 hxD
  obtain ⟨face,c,hc,hact⟩ := ch29ActiveFacets_eq_range_of_delzant v bounds hD hF p hp
  refine ⟨face,c,hc,?_⟩
  intro i hi
  apply (hact i).mp
  apply hret
  have he := congrFun hx i
  rw [ambientMoment] at he
  simpa [hi] using he

/-- The derivative of the actual Delzant constraint is surjective at
every point of its literal zero level, under the genuine Delzant and
primitive facet presentation hypotheses. At the zero coordinates a
vertex normal basis supplies the correction in the moment plane; the
remaining coordinates are solved by radial velocities. -/
theorem ch29Constraint_fderiv_surjective_on_zeroLevel
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds) :
    Function.Surjective (fderiv ℝ (ch29Constraint v bounds) z) := by
  classical
  obtain ⟨face,c,hc,hzface⟩ := zero_support_contained_in_vertex v bounds hD hF z hz
  intro y
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (ch29MomentPlane v) y
  obtain ⟨x,hx⟩ := (ch29VertexNormalPairing_bijective v face c hc).2
    (fun j => a (face j))
  let w : Fin d → ℝ := a - ch29DualProjectionCLM v x
  have hwzero (i : Fin d) (hi : z i = 0) : w i = 0 := by
    obtain ⟨j,rfl⟩ := hzface i hi
    change a (face j) - ch29DualProjectionCLM v x (face j) = 0
    rw [ch29DualProjectionCLM_apply]
    exact sub_eq_zero.mpr (congrFun hx j).symm
  let u : Fin d → ℂ := fun i =>
    (w i / (-2 * Real.pi * Complex.normSq (z i))) • z i
  have hu : fderiv ℝ (ambientMoment bounds) z u = w := by
    funext i
    rw [ch29AmbientMoment_fderiv_apply]
    by_cases hz₀ : z i = 0
    · rw [hwzero i hz₀]
      simp [hz₀]
    · let k := w i / (-2 * Real.pi * Complex.normSq (z i))
      change -2 * Real.pi * ((z i).re * (k • z i).re +
        (z i).im * (k • z i).im) = w i
      rw [Complex.smul_re, Complex.smul_im]
      simp only [smul_eq_mul]
      have hmul : -2 * Real.pi * ((z i).re * (k * (z i).re) +
          (z i).im * (k * (z i).im)) =
            k * (-2 * Real.pi * Complex.normSq (z i)) := by
        rw [Complex.normSq_apply]
        ring
      rw [hmul]
      exact div_mul_cancel₀ _ (mul_ne_zero (by positivity)
        (Complex.normSq_pos.mpr hz₀).ne')
  refine ⟨u,?_⟩
  rw [ch29Constraint_fderiv_apply, hu]
  change (ch29MomentPlane v).mkQ (a - ch29DualProjectionCLM v x) = _
  rw [map_sub]
  have hzQ : (ch29MomentPlane v).mkQ (ch29DualProjectionCLM v x) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact ⟨x,rfl⟩
  rw [hzQ, sub_zero]

/-- The dimension d+n of the actual regular-level tangent kernel;
this statement does not postulate a chart or manifold on the level. -/
theorem ch29Constraint_finrank_ker_on_zeroLevel
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds) :
    Module.finrank ℝ (fderiv ℝ (ch29Constraint v bounds) z).ker = d + n := by
  let P := (ch29DualProjectionCLM v).toLinearMap
  have hp : Function.Injective P := by
    intro x y hxy
    apply ch29DualProjection_injective v (ch28Projection_surjective_of_delzant v bounds hD hF).2
    simpa only [P, ContinuousLinearMap.coe_coe, ch29DualProjectionCLM_apply] using hxy
  have hP : Module.finrank ℝ (ch29MomentPlane v) = n := by
    rw [← (LinearEquiv.ofInjective P hp).finrank_eq]
    simp
  have hQ := LinearMap.finrank_range_add_finrank_ker (ch29MomentPlane v).mkQ
  rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _), finrank_top,
    Submodule.ker_mkQ, hP] at hQ
  have hQ' : Module.finrank ℝ (Ch29ConstraintSpace v) + n = d := by simpa using hQ
  let D := (fderiv ℝ (ch29Constraint v bounds) z).toLinearMap
  have hK := LinearMap.finrank_range_add_finrank_ker D
  rw [LinearMap.range_eq_top.mpr (ch29Constraint_fderiv_surjective_on_zeroLevel v bounds hD hF z hz),
    finrank_top] at hK
  have hK' : Module.finrank ℝ (Ch29ConstraintSpace v) + Module.finrank ℝ D.ker = d * 2 := by
    simpa [Module.finrank_pi_fintype] using hK
  change Module.finrank ℝ D.ker = _
  omega

#print axioms ch29Constraint_finrank_ker_on_zeroLevel
#print axioms ch29Constraint_eq_zero_iff
#print axioms ch29Constraint_fderiv_apply
#print axioms ch29Constraint_fderiv_surjective_on_zeroLevel

end CannasHarness.Delzant
