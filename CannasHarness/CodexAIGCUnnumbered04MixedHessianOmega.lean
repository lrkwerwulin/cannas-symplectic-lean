import CannasHarness.CodexAIGCUnnumbered04MixedHessianRight
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The local signed generating map preserves the canonical coordinate form

Cannas da Silva §4.2, printed p. 23 (PDF p. 31),
cannas-lsg-2006:p000031:b015–b018. This handles the real cotangent
coordinate model using a genuine continuous alternating two-form,
equal to minus the exterior derivative of the coordinate tautological
one-form. No comparison with the charted-bundle canonical form or
global bijectivity is used.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Filter Topology

/-- The tautological one-form on the real cotangent coordinate model, as a
linear function of its point. -/
def generatingCoordinateTheta (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CotangentModel E →L[ℝ] (CotangentModel E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := CotangentModel E)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).flip.bilinearComp
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)))

/-- The constant coordinate canonical two-form, with the convention
`ω = -dθ`. -/
def generatingCoordinateOmega (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CotangentModel E [⋀^Fin 2]→L[ℝ] ℝ :=
  -ContinuousAlternatingMap.alternatizeUncurryFin (generatingCoordinateTheta E)

theorem generatingCoordinateOmega_eq_neg_extDeriv
    (q : CotangentModel E) :
    generatingCoordinateOmega E = -extDeriv (generatingCoordinateTheta E) q := by
  rw [extDeriv, ContinuousLinearMap.fderiv]
  rfl

theorem generatingCoordinateOmega_eval (u v : CotangentModel E) :
    generatingCoordinateOmega E ![u, v] = v.2 u.1 - u.2 v.1 := by
  simp only [generatingCoordinateOmega, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change -(∑ i : Fin 2, (-1 : ℤ) ^ i.val • (generatingCoordinateTheta E (![u,v] i))
    (i.removeNth ![u,v])) = _
  rw [Fin.sum_univ_two]
  change -(((-1 : ℤ) ^ (0 : ℕ)) • u.2 v.1 + ((-1 : ℤ) ^ (1 : ℕ)) • v.2 u.1) = v.2 u.1 - u.2 v.1
  simp only [pow_zero, pow_one, one_zsmul, neg_zsmul]
  ring

private theorem generatingCoordinateProjectionDerivatives (f : E × F → ℝ)
    (hf : ContDiff ℝ ∞ f) (p a : E × F) :
    fderiv ℝ (generatingLeftProjection f) p a =
      (a.1, (fderiv ℝ (fderiv ℝ f) p a).comp (ContinuousLinearMap.inl ℝ E F)) ∧
    fderiv ℝ (generatingRightProjection f) p a =
      (a.2, -(fderiv ℝ (fderiv ℝ f) p a).comp (ContinuousLinearMap.inr ℝ E F)) := by
  let l := (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip (ContinuousLinearMap.inl ℝ E F)
  let r := (ContinuousLinearMap.compL ℝ F (E × F) ℝ).flip (ContinuousLinearMap.inr ℝ E F)
  let D := fderiv ℝ (fderiv ℝ f) p
  have hd : HasFDerivAt (fderiv ℝ f) D p :=
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p).hasFDerivAt
  have hl : HasFDerivAt (generatingCoordinateLeft f) (l.comp D) p :=
    l.hasFDerivAt.comp p hd
  have hr : HasFDerivAt (generatingCoordinateRight f) (r.comp D) p :=
    r.hasFDerivAt.comp p hd
  have hL : HasFDerivAt (generatingLeftProjection f)
      ((ContinuousLinearMap.fst ℝ E F).prod (l.comp D)) p :=
    hasFDerivAt_fst.prodMk hl
  have hR : HasFDerivAt (generatingRightProjection f)
      ((ContinuousLinearMap.snd ℝ E F).prod (-(r.comp D))) p :=
    hasFDerivAt_snd.prodMk hr.neg
  rw [hL.fderiv, hR.fderiv]
  exact ⟨rfl, rfl⟩

/-- Pullback equality of the actual continuous alternating coordinate
two-forms along the two signed projections. -/
theorem generatingCoordinateOmega_projection_eq (f : E × F → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : E × F) :
    (generatingCoordinateOmega E).compContinuousLinearMap
        (fderiv ℝ (generatingLeftProjection f) p) =
      (generatingCoordinateOmega F).compContinuousLinearMap
        (fderiv ℝ (generatingRightProjection f) p) := by
  ext v
  let a := v 0
  let b := v 1
  have hv : v = ![a, b] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) j) i
  rw [hv]
  let L := fderiv ℝ (generatingLeftProjection f) p
  let R := fderiv ℝ (generatingRightProjection f) p
  change generatingCoordinateOmega E (L ∘ ![a,b]) = generatingCoordinateOmega F (R ∘ ![a,b])
  have hvL : L ∘ ![a,b] = ![L a, L b] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) j) i
  have hvR : R ∘ ![a,b] = ![R a, R b] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) j) i
  rw [hvL, hvR, generatingCoordinateOmega_eval, generatingCoordinateOmega_eval]
  have ha := generatingCoordinateProjectionDerivatives f hf p a
  have hb := generatingCoordinateProjectionDerivatives f hf p b
  change L a = _ ∧ R a = _ at ha
  change L b = _ ∧ R b = _ at hb
  rw [ha.1, ha.2, hb.1, hb.2]
  let H := fderiv ℝ (fderiv ℝ f) p
  change H b (a.1,0) - H a (b.1,0) = -H b (0,a.2) - (-H a (0,b.2))
  have hab : H a b = H a (b.1,0) + H a (0,b.2) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hba : H b a = H b (a.1,0) + H b (0,a.2) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hs : IsSymmSndFDerivAt ℝ f p := hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have he : H a b = H b a := hs a b
  linarith

/-- The canonical coordinate form is preserved by the actual map obtained
by solving the left equation and then inserting its solution in the
signed right equation. -/
theorem generatingSignedLocalMap_preservesCoordinateOmega
    (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f)
    (U : OpenPartialHomeomorph (E × F) (CotangentModel E))
    (hU : (U : E × F → CotangentModel E) = generatingLeftProjection f)
    (q : CotangentModel E) (hq : q ∈ U.target)
    (hi : DifferentiableAt ℝ U.symm q) :
    (generatingCoordinateOmega F).compContinuousLinearMap
        (fderiv ℝ (generatingRightProjection f ∘ U.symm) q) =
      generatingCoordinateOmega E := by
  let z := U.symm q
  let A := fderiv ℝ U.symm q
  let L := generatingLeftProjection f
  let R := generatingRightProjection f
  let D := fderiv ℝ L z
  let D' := fderiv ℝ R z
  have hsL : ContDiff ℝ ∞ L := contDiff_fst.prodMk (generatingCoordinateLeft_smooth f hf)
  have hsR : ContDiff ℝ ∞ R := generatingRightProjection_smooth f hf
  have hDA : HasFDerivAt (L ∘ U.symm) (D.comp A) q :=
    ((hsL.differentiable (by simp)) z).hasFDerivAt.comp q hi.hasFDerivAt
  have hright : id =ᶠ[𝓝 q] L ∘ U.symm := by
    filter_upwards [U.open_target.mem_nhds hq] with y hy
    change y = generatingLeftProjection f (U.symm y)
    rw [← hU]
    exact (U.right_inv hy).symm
  have hDA' : D.comp A = ContinuousLinearMap.id ℝ (CotangentModel E) :=
    (hDA.congr_of_eventuallyEq hright).unique (hasFDerivAt_id q)
  have hcomp : fderiv ℝ (R ∘ U.symm) q = D'.comp A :=
    (((hsR.differentiable (by simp)) z).hasFDerivAt.comp q hi.hasFDerivAt).fderiv
  rw [hcomp]
  have hmodel := generatingCoordinateOmega_projection_eq f hf z
  change (generatingCoordinateOmega E).compContinuousLinearMap D =
    (generatingCoordinateOmega F).compContinuousLinearMap D' at hmodel
  ext v
  have hv := congrArg (fun B : (E × F) [⋀^Fin 2]→L[ℝ] ℝ ↦ B (A ∘ v)) hmodel
  change generatingCoordinateOmega E (D ∘ (A ∘ v)) =
    generatingCoordinateOmega F (D' ∘ (A ∘ v)) at hv
  have he : D ∘ (A ∘ v) = v := by
    funext i
    exact congrArg (fun B : CotangentModel E →L[ℝ] CotangentModel E ↦ B (v i)) hDA'
  rw [he] at hv
  exact hv.symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The two-sided signed coordinate equivalence preserves the actual
constant model two-form at every point of an open source neighborhood.
This theorem concerns the real coordinate cotangent model. -/
theorem generatingSignedLocalCoordinateEquivalence_preservesOmega
    (f : E × F → ℝ) (p : E × F) (hf : ContDiff ℝ ∞ f)
    (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ U : OpenPartialHomeomorph (CotangentModel E) (CotangentModel F),
      ∃ W : Set (CotangentModel E), IsOpen W ∧ generatingLeftProjection f p ∈ W ∧
      W ⊆ U.source ∧
      (∀ q ∈ W, (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ U q) =
        generatingCoordinateOmega E) ∧
      ContDiffAt ℝ ∞ U (generatingLeftProjection f p) ∧
      ContDiffAt ℝ ∞ U.symm (generatingRightProjection f p) ∧
      ∃ A : Set (E × F), IsOpen A ∧ p ∈ A ∧
        {q : CotangentModel E × CotangentModel F | q.1 ∈ U.source ∧ q.2 = U q.1} =
        {q : CotangentModel E × CotangentModel F |
          ∃ z ∈ A, q = (generatingLeftProjection f z, generatingRightProjection f z)} := by
  obtain ⟨L, hL, hpL, hLt, hLi⟩ :=
    (generatingLeftProjection_locallyInvertible_iff f p hf).mpr ⟨e, he⟩
  obtain ⟨R, hR, hpR, hRt, hRi⟩ := generatingRightProjection_locallyInvertible f p hf e he
  let U := L.symm.trans R
  have hLp : L.symm (generatingLeftProjection f p) = p := by rw [← hL]; exact L.left_inv hpL
  have hRp : R.symm (generatingRightProjection f p) = p := by rw [← hR]; exact R.left_inv hpR
  have hUp : generatingLeftProjection f p ∈ U.source := by
    change generatingLeftProjection f p ∈ L.target ∧ L.symm (generatingLeftProjection f p) ∈ R.source
    exact ⟨hLt, by rw [hLp]; exact hpR⟩
  obtain ⟨S, hS, hLiOn⟩ := hLi.contDiffOn (m := 1) (by
    exact WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨T, hTS, hTo, hpT⟩ := mem_nhds_iff.mp hS
  let W := T ∩ U.source
  refine ⟨U, W, hTo.inter U.open_source, ⟨hpT, hUp⟩, Set.inter_subset_right, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hqT : q ∈ T := hq.1
    have hqU : q ∈ U.source := hq.2
    have hqL : q ∈ L.target := hqU.1
    have hdi : DifferentiableAt ℝ L.symm q :=
      (((hLiOn.mono hTS) q hqT).contDiffAt (hTo.mem_nhds hqT)).differentiableAt (by simp)
    change (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ (R ∘ L.symm) q) = _
    rw [hR]
    exact generatingSignedLocalMap_preservesCoordinateOmega f hf L hL q hqL hdi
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

#print axioms generatingCoordinateTheta
#print axioms generatingCoordinateOmega_eq_neg_extDeriv
#print axioms generatingCoordinateOmega_eval
#print axioms generatingCoordinateOmega_projection_eq
#print axioms generatingSignedLocalMap_preservesCoordinateOmega
#print axioms generatingSignedLocalCoordinateEquivalence_preservesOmega

end CannasHarness.Smooth
