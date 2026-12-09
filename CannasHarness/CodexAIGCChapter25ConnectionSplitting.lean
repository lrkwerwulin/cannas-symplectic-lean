import CannasHarness.CodexAIGCUnnumbered25SmoothCurvature

/-! Cannas §25.1–2, PDF164:b006–009 and PDF165:b001–002, printed pp.156–157.
The connection-form-to-splitting direction on a native principal bundle:
the smooth equivariant horizontal projection has image ker A. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B]

theorem connectionForm_horizontalProjection_ehresmann
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) :
    IsEhresmannConnection (F := F) ψ π (horizontalProjection ψ A.val) := by
  have hkill (p : M) (v : E) : A.val p (horizontalProjection ψ A.val p v) = 0 := by
    rw [horizontalProjection_apply, map_sub, A.property.vertical, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    apply (horizontalInChart_smooth ψ A p).congr
    intro y hy
    ext v
    have he := horizontalInChart_comm ψ A.val p hy v
    let e := chartAt E p
    let x := e.symm y
    let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x
    have hloc : (e : M → E) ∘ e.symm =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hy) (fun z hz => e.right_inv hz)
    have hright := hloc.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    have hde := ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := p) (n := ∞)) x
      (e.map_target hy)).contMDiffAt (e.open_source.mem_nhds (e.map_target hy))
    have hdi := ((contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := p) (n := ∞)) y hy).contMDiffAt
      (e.open_target.mem_nhds hy)
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E p : M → E) ∘
      ((chartAt E p).symm : E → M)) y = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id y at hright
    have hchain := mfderiv_comp y (hde.mdifferentiableAt (by simp)) (hdi.mdifferentiableAt (by simp))
    have hr : de.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y) = ContinuousLinearMap.id ℝ E :=
      hchain.symm.trans (hright.trans (mfderiv_id (I := 𝓘(ℝ,E)) (x := y)))
    change de (horizontalProjection ψ A.val x
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y v)) = horizontalInChart ψ A.val p y v
    apply (congrArg (fun k : E => de k) he).trans
    exact DFunLike.congr_fun hr _
  · intro p v
    change (horizontalProjection ψ A.val p (horizontalProjection ψ A.val p v) : E) = _
    change (horizontalProjection ψ A.val p v : E) -
      fundamentalCLM ψ p (A.val p (horizontalProjection ψ A.val p v)) = _
    rw [hkill, map_zero, sub_zero]; rfl
  · intro p
    ext v
    change horizontalProjection ψ A.val p v = 0 ↔ v ∈ verticalSpace (F := F) π p
    rw [← SetLike.mem_coe, ← fundamental_image_eq_vertical ψ π hπ p]
    constructor
    · intro hv
      exact ⟨A.val p v, (sub_eq_zero.mp (by simpa only [horizontalProjection_apply] using hv)).symm⟩
    · rintro ⟨X,rfl⟩
      exact horizontalProjection_fundamental ψ A p X
  · intro g p v
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    change dg ((show E from v) - fundamentalCLM ψ p (A.val p v)) =
      dg v - fundamentalCLM ψ (ψ.action g p) (A.val (ψ.action g p) (dg v))
    have heq := A.property.equivariant g p v
    change A.val (ψ.action g p) (dg v) = adjointCLM (D := D) g (A.val p v) at heq
    rw [map_sub, heq]
    exact congrArg (fun k : E => dg v - k) (action_derivative_fundamental ψ g p (A.val p v))

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem connectionForm_horizontalProjection_range_eq_ker
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    LinearMap.range (horizontalProjection ψ A.val p).toLinearMap =
      LinearMap.ker (A.val p).toLinearMap := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    change A.val p (horizontalProjection ψ A.val p u) = 0
    rw [horizontalProjection_apply, map_sub, A.property.vertical, sub_self]
  · intro hv
    change A.val p v = 0 at hv
    refine ⟨v,?_⟩
    change horizontalProjection ψ A.val p v = v
    rw [horizontalProjection_apply, hv, show ψ.fundamental (0 : D) p = 0 from
      map_zero (fundamentalCLM ψ p), sub_zero]

#print axioms connectionForm_horizontalProjection_ehresmann
#print axioms connectionForm_horizontalProjection_range_eq_ker
end CannasHarness.Smooth.Ch25Curvature
