import CannasHarness.CodexAIGCChapter25SplittingReconstruction

/-! Cannas §25.1–2, PDF164:b006–009 and PDF165:b001–002, printed pp.156–157.
The splitting-to-connection reconstruction on actual tangent spaces:
smooth connection from the actual vertical inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B]

open Ch23MomentImage

variable (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
  (P : TangentEndomorphism E M) (hP : IsEhresmannConnection (F := F) ψ π P)

include hπ hP in
theorem splittingConnectionField_smooth (p : M) :
    ContDiffOn ℝ ∞ ((splittingConnectionField ψ π hπ P hP).inChart p) (chartAt E p).target := by
  let e := chartAt E p
  let C := fundamentalInChart ψ p
  let A := (splittingConnectionField ψ π hπ P hP).inChart p
  let W := fun t : E => ContinuousLinearMap.id ℝ E - P.inChart p t
  have hW : ContDiffOn ℝ ∞ W e.target := contDiffOn_const.sub (hP.smooth p)
  have hC : ContDiffOn ℝ ∞ C e.target := fundamentalInChart_smooth ψ p
  have hr (t : E) (ht : t ∈ e.target) : (C t).comp (A t) = W t := by
    let x := e.symm t
    let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x
    let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm t
    have hloc : (e : M → E) ∘ e.symm =ᶠ[𝓝 t] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds ht) (fun z hz => e.right_inv hz)
    have hright := hloc.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    have hde := ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := p) (n := ∞)) x
      (e.map_target ht)).contMDiffAt (e.open_source.mem_nhds (e.map_target ht))
    have hdi := ((contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := p) (n := ∞)) t ht).contMDiffAt
      (e.open_target.mem_nhds ht)
    have hchain := mfderiv_comp t (hde.mdifferentiableAt (by simp)) (hdi.mdifferentiableAt (by simp))
    have hcomp : de.comp di = ContinuousLinearMap.id ℝ E :=
      hchain.symm.trans (hright.trans (mfderiv_id (I := 𝓘(ℝ,E)) (x := t)))
    ext v
    change de (fundamentalCLM ψ x (splittingConnectionField ψ π hπ P hP x (di v))) =
      v - de ((P x : E →L[ℝ] E) (di v))
    have hh := congrArg (fun k : E => de k)
      (splittingConnectionField_fundamental ψ π hπ P hP x (di v))
    exact hh.trans (by
      rw [map_sub]
      exact congrArg (fun k : E => k - de ((P x : E →L[ℝ] E) (di v)))
        (DFunLike.congr_fun hcomp v))
  intro y hy
  have hInj : Function.Injective (C y) := by
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    have hinv := Ch15ChartNaturality.chartInverse_forwardDeriv p x hx
    have hi : Function.Injective (fundamentalCLM ψ x) :=
      nativeOrbitDifferential_injective_of_free ψ x (fun g hg => by
        have hm : g ∈ ψ.stabilizer x := hg
        rw [hπ.free x] at hm
        exact hm)
    intro a b hab
    apply hi
    have h := congrArg (fun v : E => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x) : E →L[ℝ] E) v) hab
    exact (DFunLike.congr_fun hinv (fundamentalCLM ψ x a)).symm.trans
      (h.trans (DFunLike.congr_fun hinv (fundamentalCLM ψ x b)))
  obtain ⟨L0,hL0⟩ := (C y).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  let L := L0.toContinuousLinearMap
  have hL (a : D) : L (C y a) = a := DFunLike.congr_fun hL0 a
  let K := fun t => L.comp (C t)
  have hKy : K y = (1 : D →L[ℝ] D) := ContinuousLinearMap.ext hL
  have hK : ContDiffAt ℝ ∞ K y := contDiffAt_const.clm_comp
    ((hC y hy).contDiffAt (e.open_target.mem_nhds hy))
  have hInv : ContDiffAt ℝ ∞ (Ring.inverse ∘ K) y := by
    apply ContDiffAt.comp y _ hK
    rw [hKy]
    exact contDiffAt_ringInverse ℝ (1 : (D →L[ℝ] D)ˣ)
  have hu : ∀ᶠ t in 𝓝 y, IsUnit (K t) :=
    hK.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (hKy ▸ isUnit_one))
  have hmodel : ContDiffAt ℝ ∞ (fun t => (Ring.inverse (K t)).comp (L.comp (W t))) y :=
    hInv.clm_comp (contDiffAt_const.clm_comp ((hW y hy).contDiffAt (e.open_target.mem_nhds hy)))
  apply ContDiffAt.contDiffWithinAt
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [hu,e.open_target.mem_nhds hy] with t hut ht
  have hrel : (K t).comp (A t) = L.comp (W t) :=
    (ContinuousLinearMap.comp_assoc _ _ _).symm.trans (congrArg (L.comp ·) (hr t ht))
  rw [← hrel]
  ext v
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel (K t) hut) (A t v)).symm

include hπ hP in
theorem splittingConnectionField_isConnection :
    IsConnectionForm ψ (splittingConnectionField ψ π hπ P hP) :=
  ⟨splittingConnectionField_smooth ψ π hπ P hP,
   splittingConnectionField_equivariant ψ π hπ P hP,
   fun X p => splittingConnectionField_normalized ψ π hπ P hP p X⟩

include hπ in
/-- The textbook correspondence, bundled for the existing native
chart-smooth predicates. -/
def principalConnectionFormEquivSplitting :
    ConnectionForms ψ ≃ {P : TangentEndomorphism E M // IsEhresmannConnection (F := F) ψ π P} where
  toFun A := ⟨horizontalProjection ψ A.val, connectionForm_horizontalProjection_ehresmann ψ π hπ A⟩
  invFun Q := ⟨splittingConnectionField ψ π hπ Q.val Q.property,
    splittingConnectionField_isConnection ψ π hπ Q.val Q.property⟩
  left_inv A := by
    apply Subtype.ext
    funext p
    ext v
    let Q := horizontalProjection ψ A.val
    let hQ := connectionForm_horizontalProjection_ehresmann ψ π hπ A
    change splittingConnectionField ψ π hπ Q hQ p v = A.val p v
    apply nativeOrbitDifferential_injective_of_free ψ p (fun g hg => by
      have hm : g ∈ ψ.stabilizer p := hg
      rw [hπ.free p] at hm
      exact hm)
    change fundamentalCLM ψ p (splittingConnectionField ψ π hπ Q hQ p v) =
      fundamentalCLM ψ p (A.val p v)
    rw [splittingConnectionField_fundamental]
    change (show E from v) - ((show E from v) - fundamentalCLM ψ p (A.val p v)) = _
    rw [sub_sub_cancel]
  right_inv Q := by
    apply Subtype.ext
    funext p
    exact splittingConnectionField_recovers_projector ψ π hπ Q.val Q.property p

#print axioms principalConnectionFormEquivSplitting
#print axioms splittingConnectionField_smooth
#print axioms splittingConnectionField_isConnection
end CannasHarness.Smooth.Ch25Curvature
