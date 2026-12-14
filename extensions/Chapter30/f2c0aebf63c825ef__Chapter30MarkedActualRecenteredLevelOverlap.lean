import CannasHarness.Chapter30MarkedActualCenteredMomentChart

/-! The constructed new chart overlaps the entire old literal fiber
patch at its own moment value (and similarly at other offsets).
Record its exact affine transition and inverse, on their genuine
domains. No connectedness or quotient structure is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

section Overlap
variable {V F K L : Type} [NormedAddCommGroup V]
  [NormedAddCommGroup F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- When one real chart is the explicit recentering of another, the
exact source and target overlap are their entire corresponding
level slices. The actual transition is the affine rebase. -/
theorem marked_actual_affine_rebase_level_overlap
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F)
    (Q : K ≃L[ℝ] L) (p₀ : F × K) {c c' t s : F}
    (h₀ : ∀ y ∈ a.source, μ y = c+(a y).1)
    (h₁ : ∀ y ∈ (markedActualPostcomposeChart a (markedActualCenteredProductHomeomorph Q p₀)).source,
      μ y = c'+((markedActualPostcomposeChart a (markedActualCenteredProductHomeomorph Q p₀)) y).1)
    (h : c+t = c'+s) :
    let r := markedActualCenteredProductHomeomorph Q p₀
    let b := markedActualPostcomposeChart a r
    let τ := markedNativeLevelCoordinateOverlap a b μ h₀ h₁ h
    τ.source = (markedNativeMomentSlice a t : Set K) ∧
      τ.target = (markedNativeMomentSlice b s : Set L) ∧
      EqOn τ (fun u => Q (u-p₀.2)) τ.source ∧
      EqOn τ.symm (fun u => Q.symm u+p₀.2) τ.target ∧
      (∀ u ∈ τ.source, fderiv ℝ τ u = (Q : K →L[ℝ] L)) ∧
      ∀ u ∈ τ.target, fderiv ℝ τ.symm u = (Q.symm : L →L[ℝ] K) := by
  let r := markedActualCenteredProductHomeomorph Q p₀
  let b := markedActualPostcomposeChart a r
  let τ := markedNativeLevelCoordinateOverlap a b μ h₀ h₁ h
  have hS : b.source = a.source := marked_actual_postcompose_chart_source a r
  have hT : b.target = r '' a.target := marked_actual_postcompose_chart_target a r
  have hun : τ.source = (markedNativeMomentSlice a t : Set K) := by
    ext u
    change ((t,u) ∈ a.target ∧ markedLevelPoint a t u ∈ b.source) ↔ (t,u) ∈ a.target
    exact ⟨And.left,fun hu => ⟨hu,hS.symm ▸ a.map_target hu⟩⟩
  have hvs : τ.target = (markedNativeMomentSlice b s : Set L) := by
    ext v
    change ((s,v) ∈ b.target ∧ markedLevelPoint b s v ∈ a.source) ↔ (s,v) ∈ b.target
    exact ⟨And.left,fun hv => ⟨hv,hS ▸ b.map_target hv⟩⟩
  have hF : EqOn τ (fun u => Q (u-p₀.2)) τ.source := by
    intro u hu
    change (r (a (a.symm (t,u)))).2 = Q (u-p₀.2)
    rw [a.right_inv hu.1]
    rfl
  have hI : EqOn τ.symm (fun u => Q.symm u+p₀.2) τ.target := by
    intro u hu
    have hU : (s,u) ∈ r '' a.target := hT ▸ hu.1
    obtain ⟨z,hz,hzu⟩ := hU
    have hR : r.symm (s,u) ∈ a.target := by
      rw [← hzu,r.symm_apply_apply]
      exact hz
    change (a (a.symm (r.symm (s,u)))).2 = Q.symm u+p₀.2
    rw [a.right_inv hR]
    rfl
  refine ⟨hun,hvs,hF,hI,?_,?_⟩
  · intro u hu
    have hNear : (τ : K → L) =ᶠ[𝓝 u] fun w => Q (w-p₀.2) :=
      Filter.mem_of_superset (τ.open_source.mem_nhds hu) fun _w hw => hF hw
    have hA : HasFDerivAt (fun w => Q (w-p₀.2)) (Q : K →L[ℝ] L) u := by
      have hQ : HasFDerivAt (fun v : K => Q v) (Q : K →L[ℝ] L) (u-p₀.2) :=
        (Q : K →L[ℝ] L).hasFDerivAt
      have h := hQ.comp u ((hasFDerivAt_id u).sub_const p₀.2)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    exact (hA.congr_of_eventuallyEq hNear).fderiv
  · intro u hu
    have hNear : (τ.symm : L → K) =ᶠ[𝓝 u] fun w => Q.symm w+p₀.2 :=
      Filter.mem_of_superset (τ.open_target.mem_nhds hu) fun _w hw => hI hw
    have hA : HasFDerivAt (fun w => Q.symm w+p₀.2) (Q.symm : L →L[ℝ] K) u :=
      (Q.symm : L →L[ℝ] K).hasFDerivAt.add_const p₀.2
    exact (hA.congr_of_eventuallyEq hNear).fderiv

end Overlap

variable {X Y F K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c : F} {q : X}
variable {a : OpenPartialHomeomorph X (F × K)} {b : OpenPartialHomeomorph Y (F × K)}

/-- The actual overlap into the newly built kernel chart at its
literal center value, with both original ambient sides matched.
The source, target, transition and inverse are actual, not assumed.
The neighborhood is the original ambient window, not a larger one. -/
theorem marked_actual_native_kernel_recenter_overlap_at
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    let Q := markedActualChartKernelRebase C hq
    let r := markedActualCenteredProductHomeomorph Q (a q)
    let a' := markedActualPostcomposeChart a r
    let b' := markedActualPostcomposeChart b r
    let C' := (marked_actual_native_kernel_recenter_pair_at C hq).1
    let t := (a q).1
    let h : c+t = μ₀ q+0 := (C.sourceMomentCoordinate q hq).symm.trans (add_zero _).symm
    let τ₀ := markedNativeLevelCoordinateOverlap a a' μ₀ C.sourceMomentCoordinate C'.sourceMomentCoordinate h
    let τ₁ := markedNativeLevelCoordinateOverlap b b' μ₁ C.targetMomentCoordinate C'.targetMomentCoordinate h
    τ₀.source = (markedNativeMomentSlice a t : Set K) ∧
      τ₀.target = (markedNativeMomentSlice a' 0 : Set (fderiv ℝ μ₀ q).toLinearMap.ker) ∧
      τ₀.source = τ₁.source ∧ τ₀.target = τ₁.target ∧
      EqOn τ₀ (fun u => Q (u-(a q).2)) τ₀.source ∧
      EqOn τ₁ (fun u => Q (u-(a q).2)) τ₁.source ∧
      EqOn τ₀.symm (fun u => Q.symm u+(a q).2) τ₀.target ∧
      EqOn τ₁.symm (fun u => Q.symm u+(a q).2) τ₁.target ∧
      (a q).2 ∈ τ₀.source ∧ (a q).2 ∈ τ₁.source ∧
      τ₀ (a q).2 = 0 ∧ τ₁ (a q).2 = 0 := by
  let Q := markedActualChartKernelRebase C hq
  let r := markedActualCenteredProductHomeomorph Q (a q)
  let a' := markedActualPostcomposeChart a r
  let b' := markedActualPostcomposeChart b r
  let C' := (marked_actual_native_kernel_recenter_pair_at C hq).1
  let h : c+(a q).1 = μ₀ q+0 := (C.sourceMomentCoordinate q hq).symm.trans (add_zero _).symm
  let τ₀ := markedNativeLevelCoordinateOverlap a a' μ₀ C.sourceMomentCoordinate C'.sourceMomentCoordinate h
  let τ₁ := markedNativeLevelCoordinateOverlap b b' μ₁ C.targetMomentCoordinate C'.targetMomentCoordinate h
  obtain ⟨hS,hT,hF,hI,_,_⟩ :=
    marked_actual_affine_rebase_level_overlap a μ₀ Q (a q) C.sourceMomentCoordinate C'.sourceMomentCoordinate h
  have hS' : τ₀.source = τ₁.source := actual_matched_regular_level_overlap_source C C' h
  have hT' : τ₀.target = τ₁.target := actual_matched_regular_level_overlap_target C C' h
  have he := actual_matched_regular_level_overlap_forward C C' h
  have hei := actual_matched_regular_level_overlap_inverse C C' h
  have hf₁ : EqOn τ₁ (fun u => Q (u-(a q).2)) τ₁.source := by
    intro u hu
    have hu' : u ∈ τ₀.source := hS'.symm ▸ hu
    exact (he hu').symm.trans (hF hu')
  have hi₁ : EqOn τ₁.symm (fun u => Q.symm u+(a q).2) τ₁.target := by
    intro u hu
    have hu' : u ∈ τ₀.target := hT'.symm ▸ hu
    exact (hei hu').symm.trans (hI hu')
  have hm₀ : (a q).2 ∈ τ₀.source := hS.symm ▸ a.map_source hq
  have hm₁ : (a q).2 ∈ τ₁.source := hS' ▸ hm₀
  have hz : τ₀ (a q).2 = 0 :=
    (hF hm₀).trans ((congrArg Q (sub_self (a q).2)).trans (map_zero Q))
  exact ⟨hS,hT,hS',hT',hF,hf₁,hI,hi₁,hm₀,hm₁,hz,(he hm₀).symm.trans hz⟩

end Cannas.ActualCoisotropicAffine
