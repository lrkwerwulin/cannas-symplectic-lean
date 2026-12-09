import CannasHarness.CodexAIGCUnnumbered04MixedHessianNecessity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Right local projection from the mixed Hessian

Cannas da Silva §4.2, printed p. 23 (PDF p. 31),
cannas-lsg-2006:p000031:b015–b018. Use the true negative swap,
real symmetry of second derivatives, the finite-dimensional double dual,
and the already-proved left inverse. This establishes both local
coordinate inverses, not yet the preservation of symplectic forms.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Swap the base variables and reverse the sign; the left projection of
this generating function is the right projection of the original one. -/
def generatingNegSwap (f : E × F → ℝ) (p : F × E) : ℝ := -f p.swap

private theorem generatingNegSwap_smooth (f : E × F → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (generatingNegSwap f) :=
  (hf.comp (ContinuousLinearEquiv.prodComm ℝ F E).contDiff).neg

private theorem negSwapLeft (f : E × F → ℝ) (p : F × E)
    (hf : ContDiff ℝ ∞ f) :
    generatingCoordinateLeft (generatingNegSwap f) p =
      -generatingCoordinateRight f p.swap := by
  have hd : DifferentiableAt ℝ f p.swap := (hf.differentiable (by simp)) _
  have hc := (hd.hasFDerivAt.comp p
    (ContinuousLinearEquiv.prodComm ℝ F E).toContinuousLinearMap.hasFDerivAt).neg
  have hh : fderiv ℝ (generatingNegSwap f) p =
    -((fderiv ℝ f p.swap).comp (ContinuousLinearEquiv.prodComm ℝ F E).toContinuousLinearMap) :=
    hc.fderiv
  unfold generatingCoordinateLeft generatingCoordinateRight
  rw [hh]
  ext z
  rfl

private theorem rightSliceDeriv (x : E) (y : F) :
    HasFDerivAt (fun z : F ↦ (x, z)) (ContinuousLinearMap.inr ℝ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

private theorem leftSliceDeriv (x : E) (y : F) :
    HasFDerivAt (fun z : E ↦ (z, y)) (ContinuousLinearMap.inl ℝ E F) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)

private theorem mixedFromDouble (f : E × F → ℝ) (p : E × F)
    (hf : ContDiff ℝ ∞ f) (x : E) (y : F) :
    generatingMixedHessian f p y x = fderiv ℝ (fderiv ℝ f) p (0, y) (x, 0) := by
  let pre := (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip
    (ContinuousLinearMap.inl ℝ E F)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
  have hc := (pre.hasFDerivAt.comp p hd.hasFDerivAt).comp p.2 (rightSliceDeriv p.1 p.2)
  have hD : generatingMixedHessian f p =
    (pre.comp (fderiv ℝ (fderiv ℝ f) p)).comp (ContinuousLinearMap.inr ℝ E F) :=
    hc.fderiv
  rw [hD]
  rfl

theorem generatingNegSwap_mixedHessian_apply (f : E × F → ℝ) (p : E × F)
    (hf : ContDiff ℝ ∞ f) (x : E) (y : F) :
    generatingMixedHessian (generatingNegSwap f) p.swap x y =
      - generatingMixedHessian f p y x := by
  let pre := (ContinuousLinearMap.compL ℝ F (E × F) ℝ).flip
    (ContinuousLinearMap.inr ℝ E F)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
  have hc := ((pre.hasFDerivAt.comp p hd.hasFDerivAt).comp p.1 (leftSliceDeriv p.1 p.2)).neg
  have hfun : (fun z : E ↦ generatingCoordinateLeft (generatingNegSwap f) (p.2, z)) =
      fun z : E ↦ -generatingCoordinateRight f (z, p.2) := by
    funext z
    exact negSwapLeft f (p.2, z) hf
  have hm : generatingMixedHessian (generatingNegSwap f) p.swap =
    -((pre.comp (fderiv ℝ (fderiv ℝ f) p)).comp (ContinuousLinearMap.inl ℝ E F)) := by
    unfold generatingMixedHessian
    change fderiv ℝ (fun z : E ↦ generatingCoordinateLeft (generatingNegSwap f) (p.2, z)) p.1 = _
    rw [hfun]
    exact hc.fderiv
  have hsymm : IsSymmSndFDerivAt ℝ f p := hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [hm, mixedFromDouble f p hf x y]
  change -(fderiv ℝ (fderiv ℝ f) p (x, 0) (0, y)) =
    -(fderiv ℝ (fderiv ℝ f) p (0, y) (x, 0))
  rw [hsymm (x, 0) (0, y)]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The transpose equivalence obtained from the finite-dimensional evaluation isomorphism. -/
private def realTranspose (e : F ≃L[ℝ] (E →L[ℝ] ℝ)) : E ≃L[ℝ] (F →L[ℝ] ℝ) :=
  (((Module.evalEquiv ℝ E).trans
    ((e.toLinearEquiv.trans (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm).dualMap)
    ).trans (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ))).toContinuousLinearEquiv

private theorem realTranspose_apply (e : F ≃L[ℝ] (E →L[ℝ] ℝ)) (x : E) (y : F) :
    realTranspose e x y = e y x := by
  change (((e.toLinearEquiv.trans (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := E) (F' := ℝ)).symm).dualMap) ((Module.evalEquiv ℝ E) x)) y = _
  rw [LinearEquiv.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply]
  rfl

/-- Invertibility of the left mixed Hessian implies genuinely invertible
right signed mixed derivative, by transposition and the finite double dual. -/
theorem generatingNegSwap_mixedHessian_invertible (f : E × F → ℝ) (p : E × F)
    (hf : ContDiff ℝ ∞ f) (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ e' : E ≃L[ℝ] (F →L[ℝ] ℝ),
      (e' : E →L[ℝ] (F →L[ℝ] ℝ)) = generatingMixedHessian (generatingNegSwap f) p.swap := by
  refine ⟨(realTranspose e).trans (ContinuousLinearEquiv.neg ℝ), ?_⟩
  ext x y
  change -(realTranspose e x y) = generatingMixedHessian (generatingNegSwap f) p.swap x y
  rw [realTranspose_apply, generatingNegSwap_mixedHessian_apply f p hf x y, ← he]
  rfl

/-- Actual smooth local inverse of the right signed projection in §4.2. -/
theorem generatingRightProjection_locallyInvertible
    (f : E × F → ℝ) (p : E × F) (hf : ContDiff ℝ ∞ f)
    (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ U : OpenPartialHomeomorph (E × F) (F × (F →L[ℝ] ℝ)),
      (U : E × F → F × (F →L[ℝ] ℝ)) = generatingRightProjection f ∧
      p ∈ U.source ∧ generatingRightProjection f p ∈ U.target ∧
      ContDiffAt ℝ ∞ U.symm (generatingRightProjection f p) := by
  obtain ⟨e', he'⟩ := generatingNegSwap_mixedHessian_invertible f p hf e he
  let g := generatingNegSwap f
  obtain ⟨V, hV, hp, hq, hi⟩ := generatingLeftProjection_locallyInvertible g p.swap
    (generatingNegSwap_smooth f hf) e' he'
  let s := (ContinuousLinearEquiv.prodComm ℝ E F)
  let U := s.toHomeomorph.transOpenPartialHomeomorph V
  have hpred (q : E × F) : generatingLeftProjection g q.swap = generatingRightProjection f q :=
    Prod.ext rfl (negSwapLeft f q.swap hf)
  refine ⟨U, ?_, hp, ?_, ?_⟩
  · funext q
    change V q.swap = _
    rw [hV, hpred]
  · change generatingRightProjection f p ∈ V.target
    rwa [hpred] at hq
  · change ContDiffAt ℝ ∞ (fun v ↦ s.symm (V.symm v)) (generatingRightProjection f p)
    rw [hpred] at hi
    exact s.symm.contDiff.contDiffAt.comp _ hi


/-- The common parameter domain of the two local projections gives the
graph of their composition with the actual momentum signs. -/
theorem generatingSignedLocalGraph_eq_of_projections
    (f : E × F → ℝ)
    (L : OpenPartialHomeomorph (E × F) (E × (E →L[ℝ] ℝ)))
    (R : OpenPartialHomeomorph (E × F) (F × (F →L[ℝ] ℝ)))
    (hL : (L : E × F → E × (E →L[ℝ] ℝ)) = generatingLeftProjection f)
    (hR : (R : E × F → F × (F →L[ℝ] ℝ)) = generatingRightProjection f) :
    {q : (E × (E →L[ℝ] ℝ)) × (F × (F →L[ℝ] ℝ)) |
      q.1 ∈ (L.symm.trans R).source ∧ q.2 = (L.symm.trans R) q.1} =
    {q : (E × (E →L[ℝ] ℝ)) × (F × (F →L[ℝ] ℝ)) |
      ∃ z ∈ L.source ∩ R.source, q = (generatingLeftProjection f z,
        generatingRightProjection f z)} := by
  ext q
  constructor
  · rintro ⟨hq, hval⟩
    change q.1 ∈ L.target ∧ L.symm q.1 ∈ R.source at hq
    have hl := L.right_inv hq.1
    refine ⟨L.symm q.1, ⟨L.map_target hq.1, hq.2⟩, Prod.ext ?_ ?_⟩
    · rw [hL] at hl
      exact hl.symm
    · change q.2 = R (L.symm q.1) at hval
      rwa [hR] at hval
  · rintro ⟨z, hz, rfl⟩
    have hh := L.left_inv hz.1
    have hmem := L.map_source hz.1
    rw [hL] at hh hmem
    constructor
    · change generatingLeftProjection f z ∈ L.target ∧
        L.symm (generatingLeftProjection f z) ∈ R.source
      exact ⟨hmem, by rw [hh]; exact hz.2⟩
    · change generatingRightProjection f z = R (L.symm (generatingLeftProjection f z))
      rw [hh, hR]

/-- The two honest projections compose to a local equivalence of the
cotangent coordinate spaces. Both directions are smooth at the marked
points. No preservation of the canonical forms is asserted here. -/
theorem generatingSignedLocalCoordinateEquivalence
    (f : E × F → ℝ) (p : E × F) (hf : ContDiff ℝ ∞ f)
    (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ U : OpenPartialHomeomorph (E × (E →L[ℝ] ℝ)) (F × (F →L[ℝ] ℝ)),
      generatingLeftProjection f p ∈ U.source ∧
      generatingRightProjection f p ∈ U.target ∧
      U (generatingLeftProjection f p) = generatingRightProjection f p ∧
      ContDiffAt ℝ ∞ U (generatingLeftProjection f p) ∧
      ContDiffAt ℝ ∞ U.symm (generatingRightProjection f p) ∧
      ∃ W : Set (E × F), IsOpen W ∧ p ∈ W ∧
        {q : (E × (E →L[ℝ] ℝ)) × (F × (F →L[ℝ] ℝ)) |
          q.1 ∈ U.source ∧ q.2 = U q.1} =
        {q : (E × (E →L[ℝ] ℝ)) × (F × (F →L[ℝ] ℝ)) |
          ∃ z ∈ W, q = (generatingLeftProjection f z, generatingRightProjection f z)} := by
  obtain ⟨L, hL, hpL, hLt, hLi⟩ :=
    (generatingLeftProjection_locallyInvertible_iff f p hf).mpr ⟨e, he⟩
  obtain ⟨R, hR, hpR, hRt, hRi⟩ := generatingRightProjection_locallyInvertible f p hf e he
  have hLp : L.symm (generatingLeftProjection f p) = p := by rw [← hL]; exact L.left_inv hpL
  have hRp : R.symm (generatingRightProjection f p) = p := by rw [← hR]; exact R.left_inv hpR
  refine ⟨L.symm.trans R, ⟨hLt, ?_⟩, ⟨hRt, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change L.symm (generatingLeftProjection f p) ∈ R.source
    rwa [hLp]
  · change R.symm (generatingRightProjection f p) ∈ L.source
    rwa [hRp]
  · change R (L.symm (generatingLeftProjection f p)) = generatingRightProjection f p
    rw [hLp, hR]
  · change ContDiffAt ℝ ∞ (R ∘ L.symm) (generatingLeftProjection f p)
    have hR' : ContDiffAt ℝ ∞ R (L.symm (generatingLeftProjection f p)) := by
      rw [hLp, hR]
      exact (generatingRightProjection_smooth f hf).contDiffAt
    exact hR'.comp _ hLi
  · change ContDiffAt ℝ ∞ (L ∘ R.symm) (generatingRightProjection f p)
    have hL' : ContDiffAt ℝ ∞ L (R.symm (generatingRightProjection f p)) := by
      rw [hRp, hL]
      exact contDiffAt_fst.prodMk (generatingCoordinateLeft_smooth f hf).contDiffAt
    exact hL'.comp _ hRi
  · exact ⟨L.source ∩ R.source, L.open_source.inter R.open_source, ⟨hpL, hpR⟩,
      generatingSignedLocalGraph_eq_of_projections f L R hL hR⟩

#print axioms generatingNegSwap_mixedHessian_apply
#print axioms generatingNegSwap_mixedHessian_invertible
#print axioms generatingRightProjection_locallyInvertible
#print axioms generatingSignedLocalGraph_eq_of_projections
#print axioms generatingSignedLocalCoordinateEquivalence

end CannasHarness.Smooth
