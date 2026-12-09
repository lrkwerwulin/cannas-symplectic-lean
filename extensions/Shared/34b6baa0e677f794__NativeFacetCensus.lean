import CannasHarness.NativeAbstractFacetDimension
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A relative open neighborhood contains a small continuation past its
marked point on every line in the affine ambient space. -/
theorem nativeExists_openSegment_of_affineInterior
    (A : AffineSubspace ℝ E) {S : Set E} (x y : A)
    (hx : x ∈ interior ((↑) ⁻¹' S : Set A)) :
    ∃ z ∈ S, (x : E) ∈ openSegment ℝ (y : E) z := by
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let w : E := x.val - y.val
  let t : ℝ := ε / (‖w‖ + 1)
  have hd : 0 < ‖w‖ + 1 := by positivity
  have ht : 0 < t := div_pos hε hd
  have hwd : w ∈ A.direction := AffineSubspace.vsub_mem_direction x.property y.property
  let z : A := ⟨x.val + t • w, by
    simpa only [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem t hwd) x.property⟩
  have htz : dist z x = t * ‖w‖ := by
    change dist (x.val + t • w) x.val = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hz : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, htz]
    change ε / (‖w‖ + 1) * ‖w‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith
  refine ⟨z.val,hB hz,mem_openSegment_iff_div.mpr ?_⟩
  refine ⟨t,1,ht,one_pos,?_⟩
  change (t / (t + 1)) • y.val + (1 / (t + 1)) • (x.val + t • (x.val - y.val)) = x.val
  have hne : t+1 ≠ 0 := by positivity
  rw [smul_add, smul_smul, smul_sub, sub_eq_add_neg]
  rw [show (1 / (t + 1)) * t = t / (t + 1) from by ring]
  have ha : 1 / (t+1) + t / (t+1) = 1 := by
    rw [← add_div, add_comm 1 t, div_self hne]
  have hh : (1 / (t+1)) • x.val + (t / (t+1)) • x.val = x.val := by
    rw [← add_smul,ha,one_smul]
  convert hh using 1; abel

/-- An extreme face containing a relative interior point of a subset also
contains that subset; in fact it contains every point of the ambient
convex set in that subset's affine span. -/
theorem nativeExtreme_contains_of_intrinsicInterior
    {K S F : Set E} {x : E} (hF : IsExtreme ℝ K F) (hS : S ⊆ K)
    (hx : x ∈ intrinsicInterior ℝ S) (hxF : x ∈ F) :
    K ∩ (affineSpan ℝ S : Set E) ⊆ F := by
  obtain ⟨x',hx',rfl⟩ := mem_intrinsicInterior.mp hx
  intro y hy
  obtain ⟨z,hz,h⟩ := nativeExists_openSegment_of_affineInterior
    (affineSpan ℝ S) x' ⟨y,hy.2⟩ hx'
  exact hF.left_mem_of_mem_openSegment hy.1 (hS hz) hxF h

theorem nativeExtreme_eq_of_finrank
    [FiniteDimensional ℝ E] {K F : Set E}
    (hF : IsExtreme ℝ K F) (hc : Convex ℝ F) (hne : F.Nonempty)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ (vectorSpan ℝ K)) :
    F = K := by
  obtain ⟨x,hx⟩ := hne.intrinsicInterior hc
  have hle := affineSpan_mono ℝ hF.subset
  have he : affineSpan ℝ F = affineSpan ℝ K := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ (hne.affineSpan ℝ) hle
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, hd]
  refine Subset.antisymm hF.subset fun y hy ↦ ?_
  exact nativeExtreme_contains_of_intrinsicInterior hF hF.subset hx
    (intrinsicInterior_subset hx) ⟨hy,he.symm ▸ subset_affineSpan ℝ K hy⟩

end Relative

/-- Every nonempty proper facet of a finite intersection of halfspaces is
one of the displayed saturated faces, provided each displayed face really
is a facet. No uniqueness of the indexing is assumed. -/
theorem nativeHalfspace_facet_eq_row {n d : ℕ}
    (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (hrows : ∀ i, IsFacet (halfspacePolytope v c)
      {x ∈ halfspacePolytope v c | dualProjection v x i = c i})
    {F : Set (Fin n → ℝ)} (hF : IsFacet (halfspacePolytope v c) F)
    (hne : F.Nonempty) (hproper : F ≠ halfspacePolytope v c) :
    ∃ i, F = {x ∈ halfspacePolytope v c | dualProjection v x i = c i} := by
  let K := halfspacePolytope v c
  obtain ⟨x,hx⟩ := hne.intrinsicInterior hF.1
  have hxF : x ∈ F := intrinsicInterior_subset hx
  have hxK : x ∈ K := hF.2.1.subset hxF
  have hact : ∃ i, dualProjection v x i = c i := by
    by_contra! hh
    let S := ⋂ i, {x | nativeAbstractRowEval (v i) x < c i}
    have hSo : IsOpen S := isOpen_iInter_of_finite fun i ↦
      isOpen_lt (LinearMap.toContinuousLinearMap (nativeAbstractRowEval (v i))).continuous
        continuous_const
    have hxS : x ∈ S := mem_iInter.mpr fun i ↦ lt_of_le_of_ne (hxK i) (hh i)
    have hSK : S ⊆ K := fun x hx i ↦ (mem_iInter.mp hx i).le
    have hle : K ⊆ F := by
      intro y hy
      let A : AffineSubspace ℝ (Fin n → ℝ) := ⊤
      let x' : A := ⟨x,by simp [A]⟩
      let y' : A := ⟨y,by simp [A]⟩
      have he : x' ∈ interior ((↑) ⁻¹' K : Set A) :=
        interior_maximal (preimage_mono hSK) (hSo.preimage continuous_subtype_val) hxS
      obtain ⟨z,hz,hseg⟩ := nativeExists_openSegment_of_affineInterior A x' y' he
      exact hF.2.1.left_mem_of_mem_openSegment hy hz hxF hseg
    exact hproper (Subset.antisymm hF.2.1.subset hle)
  obtain ⟨i,hi⟩ := hact
  let B := {x ∈ K | dualProjection v x i = c i}
  have hB : IsFacet K B := hrows i
  have hFB : F ⊆ B := by
    intro y hy
    exact nativeExtreme_contains_of_intrinsicInterior hB.2.1 hF.2.1.subset hx
      ⟨hxK,hi⟩ ⟨hF.2.1.subset hy, subset_affineSpan ℝ F hy⟩
  refine ⟨i,nativeExtreme_eq_of_finrank ?_ hF.1 hne ?_⟩
  · exact ⟨hFB,fun y hy z hz w hw hseg ↦
      hF.2.1.left_mem_of_mem_openSegment (hB.2.1.subset hy) (hB.2.1.subset hz) hw hseg⟩
  · exact Nat.add_right_cancel (hF.2.2.trans hB.2.2.symm)

end CannasHarness.Delzant
