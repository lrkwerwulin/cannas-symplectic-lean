import CannasHarness.CodexAIGCUnnumbered04MixedHessianOmega
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth signed generating map on its actual open graph patch

Cannas da Silva §4.2, printed p. 23, PDF p. 31
(`cannas-lsg-2006:p000031:b015–b018`). This coordinate theorem
retains the exact signed graph, the canonical coordinate form, and
smoothness on the entire chosen open source and its actual open image.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth

open scoped ContDiff
open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth open partial homeomorphism whose inverse is smooth at the marked
point has smooth inverse throughout a possibly smaller open target patch.
First obtain a C¹ inverse on a neighborhood, then use the inverse derivative
identities and the smooth inverse function theorem at every point there. -/
theorem openPartialHomeomorph_smoothInverseOn_near [CompleteSpace E]
    (P : OpenPartialHomeomorph E F) (hP : ContDiff ℝ ∞ P)
    {y : F} (hy : y ∈ P.target) (hi : ContDiffAt ℝ ∞ P.symm y) :
    ∃ V : Set F, IsOpen V ∧ y ∈ V ∧ V ⊆ P.target ∧
      ∀ q ∈ V, ContDiffAt ℝ ∞ P.symm q := by
  obtain ⟨S, hS, hOn⟩ := hi.contDiffOn (m := 1)
    (by exact WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨T, hTS, hT, hyT⟩ := mem_nhds_iff.mp hS
  refine ⟨T ∩ P.target, hT.inter P.open_target, ⟨hyT, hy⟩,
    Set.inter_subset_right, ?_⟩
  intro q hq
  let x := P.symm q
  have hx : x ∈ P.source := P.map_target hq.2
  have hPx : P x = q := P.right_inv hq.2
  have hf : DifferentiableAt ℝ P x := hP.contDiffAt.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ P.symm q :=
    ((((hOn.mono hTS) q hq.1)).contDiffAt (hT.mem_nhds hq.1)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ P.symm (P x) := hPx ▸ hg
  have hl : P.symm ∘ P =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (P.open_source.mem_nhds hx) fun _ hw ↦ P.left_inv hw
  have hr : P ∘ P.symm =ᶠ[𝓝 q] id :=
    Filter.eventuallyEq_of_mem (P.open_target.mem_nhds hq.2) fun _ hw ↦ P.right_inv hw
  have hleft : (fderiv ℝ P.symm q).comp (fderiv ℝ P x) = ContinuousLinearMap.id ℝ E := by
    have hh := fderiv_comp x hg' hf
    rw [hPx] at hh
    exact hh.symm.trans (hl.fderiv_eq.trans (fderiv_id))
  have hright : (fderiv ℝ P x).comp (fderiv ℝ P.symm q) = ContinuousLinearMap.id ℝ F :=
    (fderiv_comp q hf hg).symm.trans (hr.fderiv_eq.trans (fderiv_id))
  let e := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ P x) (fderiv ℝ P.symm q)
    (fun v ↦ congrArg (fun A : E →L[ℝ] E ↦ A v) hleft)
    (fun v ↦ congrArg (fun A : F →L[ℝ] F ↦ A v) hright)
  exact P.contDiffAt_symm (f₀' := e) hq.2 hf.hasFDerivAt hP.contDiffAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A mixed-Hessian witness gives a two-sided smooth signed generating map
on open cotangent coordinate neighborhoods, with the inverse smooth on the
actual image and with preservation of the canonical coordinate two-form. -/
theorem generatingSignedCoordinateEquivalence_smoothOnImage
    (f : E × F → ℝ) (p : E × F) (hf : ContDiff ℝ ∞ f)
    (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ U : OpenPartialHomeomorph (CotangentModel E) (CotangentModel F),
      ∃ W : Set (CotangentModel E), IsOpen W ∧ IsOpen (U '' W) ∧
      generatingLeftProjection f p ∈ W ∧ generatingRightProjection f p ∈ U '' W ∧
      W ⊆ U.source ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ U.symm (U '' W) ∧
      (∀ q ∈ W, (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ U q) =
        generatingCoordinateOmega E) ∧
      ∃ A' : Set (E × F), IsOpen A' ∧ p ∈ A' ∧
        {q : CotangentModel E × CotangentModel F | q.1 ∈ W ∧ q.2 = U q.1} =
          {q : CotangentModel E × CotangentModel F |
            ∃ z ∈ A', q = (generatingLeftProjection f z, generatingRightProjection f z)} := by
  obtain ⟨L, hL, hpL, hLt, hLi⟩ :=
    (generatingLeftProjection_locallyInvertible_iff f p hf).mpr ⟨e, he⟩
  obtain ⟨R, hR, hpR, hRt, hRi⟩ := generatingRightProjection_locallyInvertible f p hf e he
  have hsL : ContDiff ℝ ∞ L := by
    rw [hL]
    exact contDiff_fst.prodMk (generatingCoordinateLeft_smooth f hf)
  have hsR : ContDiff ℝ ∞ R := hR ▸ generatingRightProjection_smooth f hf
  obtain ⟨A, hAo, ha, _, hAi⟩ := openPartialHomeomorph_smoothInverseOn_near L hsL hLt hLi
  obtain ⟨B, hBo, hb, _, hBi⟩ := openPartialHomeomorph_smoothInverseOn_near R hsR hRt hRi
  let U := L.symm.trans R
  let W := A ∩ (U.source ∩ U ⁻¹' B)
  have hLp : L.symm (generatingLeftProjection f p) = p := by
    rw [← hL]
    exact L.left_inv hpL
  have hUp : generatingLeftProjection f p ∈ U.source := by
    change generatingLeftProjection f p ∈ L.target ∧ L.symm (generatingLeftProjection f p) ∈ R.source
    exact ⟨hLt, by rw [hLp]; exact hpR⟩
  have hU : U (generatingLeftProjection f p) = generatingRightProjection f p := by
    change R (L.symm (generatingLeftProjection f p)) = _
    rw [hLp]
    exact congrFun hR p
  have hWo : IsOpen W := hAo.inter (U.isOpen_inter_preimage hBo)
  have hWs : W ⊆ U.source := fun _ hw ↦ hw.2.1
  have hpW : generatingLeftProjection f p ∈ W := by
    refine ⟨ha, hUp, ?_⟩
    change U (generatingLeftProjection f p) ∈ B
    exact hU ▸ hb
  refine ⟨U, W, hWo, U.isOpen_image_of_subset_source hWo hWs, hpW,
    ⟨_, hpW, hU⟩, hWs, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact (hsR.contDiffAt.comp q (hAi q hq.1)).contDiffWithinAt
  · rintro _ ⟨q, hq, rfl⟩
    exact (hsL.contDiffAt.comp (U q) (hBi (U q) hq.2.2)).contDiffWithinAt
  · intro q hq
    change (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ (R ∘ L.symm) q) = _
    rw [hR]
    exact generatingSignedLocalMap_preservesCoordinateOmega f hf L hL q hq.2.1.1
      ((hAi q hq.1).differentiableAt (by simp))

  · let A' := (L.source ∩ R.source) ∩ generatingLeftProjection f ⁻¹' W
    have ho : IsOpen A' :=
      (L.open_source.inter R.open_source).inter
        (hWo.preimage (show Continuous (generatingLeftProjection f) by
          rw [← hL]; exact hsL.continuous))
    refine ⟨A', ho, ⟨⟨hpL, hpR⟩, hpW⟩, ?_⟩
    have hgraph := generatingSignedLocalGraph_eq_of_projections f L R hL hR
    ext q
    constructor
    · intro hq
      obtain ⟨z, hz, hqz⟩ := Set.ext_iff.mp hgraph q |>.mp ⟨hWs hq.1, hq.2⟩
      refine ⟨z, ⟨hz, ?_⟩, hqz⟩
      change generatingLeftProjection f z ∈ W
      have hq₁ : q.1 = generatingLeftProjection f z := congrArg Prod.fst hqz
      rw [← hq₁]
      exact hq.1
    · rintro ⟨z, hz, hqz⟩
      have hh := (Set.ext_iff.mp hgraph q).mpr ⟨z, hz.1, hqz⟩
      have hq₁ : q.1 = generatingLeftProjection f z := congrArg Prod.fst hqz
      exact ⟨hq₁.symm ▸ hz.2, hh.2⟩

#print axioms openPartialHomeomorph_smoothInverseOn_near
#print axioms generatingSignedCoordinateEquivalence_smoothOnImage

end CannasHarness.Smooth
