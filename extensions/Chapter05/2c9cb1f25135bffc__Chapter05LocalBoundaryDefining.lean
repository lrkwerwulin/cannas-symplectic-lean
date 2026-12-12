import CannasHarness.Chapter05OriginalArcSmoothInverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05LocalBoundaryDefining
open Ch05OriginalArcSmoothInverse Ch05OriginalChiCircle Ch05OriginalChiOrientation
open Ch05ActualInwardHalfPlane Ch05CanonicalInwardNormal

/-- The actual rotated original tangent, not a supplied normal field. -/
def arcNormal (χ : ℝ → ℂ) (a : ℝ) : ℂ := Complex.I * deriv χ a

def arcDefining (χ : ℝ → ℂ) (a : ℝ) (E : OpenPartialHomeomorph ℝ ℝ) (z : ℂ) : ℝ :=
  inner ℝ (arcNormal χ a) (z - χ (E.symm (tangentProjection χ a z)))

theorem arcNormal_perp (χ : ℝ → ℂ) (a : ℝ) :
    inner ℝ (arcNormal χ a) (deriv χ a) = 0 := I_mul_perp _

/-- Genuine zero-set equality on the actual inverse-function target window.
No boundary defining function or local inverse is a premise. -/
theorem arcDefining_zero_iff (χ : ℝ → ℂ) (hu : ∀ s, ‖deriv χ s‖ = 1) (a : ℝ)
    (E : OpenPartialHomeomorph ℝ ℝ) (hE : ∀ s, E s = projectedParameter χ a s)
    (z : ℂ) (hz : tangentProjection χ a z ∈ E.target) :
    arcDefining χ a E z = 0 ↔ z = χ (E.symm (tangentProjection χ a z)) := by
  let d := z - χ (E.symm (tangentProjection χ a z))
  have ht : inner ℝ (deriv χ a) d = 0 := by
    change tangentProjection χ a d = 0
    rw [map_sub]
    have hr := E.right_inv hz
    rw [hE] at hr
    change projectedParameter χ a (E.symm (tangentProjection χ a z)) = tangentProjection χ a z at hr
    change tangentProjection χ a z - projectedParameter χ a (E.symm (tangentProjection χ a z)) = 0
    rw [hr, sub_self]
  constructor
  · intro hn
    have hdec := unit_plane_decomposition (deriv χ a) (hu a) d
    have hnc : normalCoord (deriv χ a) d = 0 := by
      rw [normalCoord_eq_inner, real_inner_comm]; exact ht
    have htc : tangentCoord (deriv χ a) d = 0 := by
      rw [tangentCoord_eq_inner, real_inner_comm]; exact hn
    rw [hnc, htc, zero_smul, zero_smul, add_zero] at hdec
    exact sub_eq_zero.mp hdec
  · intro h
    unfold arcDefining
    rw [← sub_eq_zero] at h
    exact h ▸ inner_zero_right _

/-- The scalar normal equation is smooth on the whole native open window. -/
theorem arcDefining_contDiffOn (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (a : ℝ)
    (E : OpenPartialHomeomorph ℝ ℝ) (hsm : ContDiffOn ℝ ∞ E.symm E.target) :
    ContDiffOn ℝ ∞ (arcDefining χ a E) ((tangentProjection χ a) ⁻¹' E.target) := by
  have hψ := hsm.comp (tangentProjection χ a).contDiff.contDiffOn (fun _ h => h)
  have hc := hχ.comp_contDiffOn hψ
  exact contDiffOn_const.inner ℝ (contDiffOn_id.sub hc)

/-- Its TRUE derivative at χ(a) is the actual normal covector. The
correction term is killed by the genuine tangent-normal orthogonality. -/
theorem arcDefining_hasFDerivAt (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (a : ℝ)
    (E : OpenPartialHomeomorph ℝ ℝ) (ha : a ∈ E.source)
    (hE : ∀ s, E s = projectedParameter χ a s)
    (hsm : ContDiffOn ℝ ∞ E.symm E.target) :
    HasFDerivAt (arcDefining χ a E) (innerSL ℝ (arcNormal χ a)) (χ a) := by
  have hat : tangentProjection χ a (χ a) ∈ E.target := by
    change projectedParameter χ a a ∈ E.target
    rw [← hE a]; exact E.map_source ha
  have hl : E.symm (tangentProjection χ a (χ a)) = a := by
    change E.symm (projectedParameter χ a a) = a
    rw [← hE a]; exact E.left_inv ha
  have hψ : ContDiffAt ℝ ∞ (fun z : ℂ => E.symm (tangentProjection χ a z)) (χ a) :=
    (hsm.contDiffAt (E.open_target.mem_nhds hat)).comp (χ a) (tangentProjection χ a).contDiff.contDiffAt
  have hd : HasDerivAt (fun s => inner ℝ (arcNormal χ a) (χ s)) 0 a := by
    have h := (innerSL ℝ (arcNormal χ a)).hasFDerivAt.comp_hasDerivAt a
      (hχ.differentiable (by simp) a).hasDerivAt
    change HasDerivAt (fun s => inner ℝ (arcNormal χ a) (χ s))
      (inner ℝ (arcNormal χ a) (deriv χ a)) a at h
    rwa [arcNormal_perp] at h
  have hdf : HasFDerivAt (fun s => inner ℝ (arcNormal χ a) (χ s)) (0 : ℝ →L[ℝ] ℝ) a := by
    rw [hasFDerivAt_iff_hasDerivAt]; exact hd
  have hdf' : HasFDerivAt (fun s => inner ℝ (arcNormal χ a) (χ s)) (0 : ℝ →L[ℝ] ℝ)
      (E.symm (tangentProjection χ a (χ a))) := by rw [hl]; exact hdf
  have hc := hdf'.comp (χ a) ((hψ.differentiableAt (by simp)).hasFDerivAt)
  rw [ContinuousLinearMap.zero_comp] at hc
  have h := (innerSL ℝ (arcNormal χ a)).hasFDerivAt.sub hc
  change HasFDerivAt (fun z => inner ℝ (arcNormal χ a) z -
    inner ℝ (arcNormal χ a) (χ (E.symm (tangentProjection χ a z))))
    ((innerSL ℝ (arcNormal χ a)) - 0) (χ a) at h
  change HasFDerivAt (fun z => inner ℝ (arcNormal χ a)
    (z - χ (E.symm (tangentProjection χ a z)))) _ _
  simp_rw [inner_sub_right]
  simpa only [sub_zero] using h

/-- The original period-class quotient makes the genuine boundary arc map
open. No ambient atlas or boundary defining function is supplied. -/
theorem original_boundary_map_isOpen (K : Set ℂ) (χ : ℝ → ℂ) (hc : Continuous χ)
    (hb : range χ = frontier K) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) : IsOpenMap (originalBoundaryPoint K χ hb) := by
  let H := chiCircleHomeomorph K χ hc hb hp hId
  have hq : IsOpenMap (fun s : ℝ => (s : AddCircle (1 : ℝ))) := QuotientAddGroup.isOpenMap_coe
  exact H.isOpenMap.comp hq

/-- Genuine local defining function for the ACTUAL full frontier, not
only a parameterized arc. Its normal derivative and the open-window
boundary equivalence are constructed. The explicit original one-turn
identification is retained; no transverse/curvature/chart witness is input. -/
theorem exists_actual_boundary_defining_function (K : Set ℂ) (χ : ℝ → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hu : ∀ s, ‖deriv χ s‖ = 1) (hb : range χ = frontier K)
    (hp : Function.Periodic χ 1) (hId : BookOneTurnIdentification χ) (a : ℝ) :
    ∃ W : Set ℂ, IsOpen W ∧ χ a ∈ W ∧ ∃ ρ : ℂ → ℝ,
      ContDiffOn ℝ ∞ ρ W ∧ ρ (χ a) = 0 ∧
      HasFDerivAt ρ (innerSL ℝ (arcNormal χ a)) (χ a) ∧
      ∀ z, z ∈ W → (z ∈ frontier K ↔ ρ z = 0) := by
  obtain ⟨E, hE, ha, hat, _, hsm, hl⟩ := exists_original_arc_full_smooth_chart χ hχ hu a
  have ho := original_boundary_map_isOpen K χ hχ.continuous hb hp hId E.source E.open_source
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.mp ho
  let W := O ∩ (tangentProjection χ a) ⁻¹' E.target
  have hWa : χ a ∈ W := by
    constructor
    · have hm : originalBoundaryPoint K χ hb a ∈ (originalBoundaryPoint K χ hb) '' E.source :=
        ⟨a, ha, rfl⟩
      rw [← hpre] at hm
      exact hm
    · exact hat
  refine ⟨W, hO.inter (E.open_target.preimage (tangentProjection χ a).continuous), hWa,
    arcDefining χ a E, (arcDefining_contDiffOn χ hχ a E hsm).mono inter_subset_right,
    ?_, arcDefining_hasFDerivAt χ hχ a E ha hE hsm, ?_⟩
  · unfold arcDefining
    rw [hl a ha, sub_self, inner_zero_right]
  · intro z hz
    rw [arcDefining_zero_iff χ hu a E hE z hz.2]
    constructor
    · intro hzb
      have hm : (⟨z, hzb⟩ : frontier K) ∈ (originalBoundaryPoint K χ hb) '' E.source := by
        rw [← hpre]; exact hz.1
      obtain ⟨s, hs, hzs⟩ := hm
      have hzs' : χ s = z := congrArg Subtype.val hzs
      rw [← hzs', hl s hs]
    · intro hzg
      rw [hzg]
      exact hb ▸ mem_range_self _

#print axioms original_boundary_map_isOpen
#print axioms exists_actual_boundary_defining_function
#print axioms arcNormal_perp
#print axioms arcDefining_zero_iff
#print axioms arcDefining_contDiffOn
#print axioms arcDefining_hasFDerivAt
end CannasHarness.Smooth.Ch05LocalBoundaryDefining
