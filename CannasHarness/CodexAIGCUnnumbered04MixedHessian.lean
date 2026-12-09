import CannasHarness.CodexAIGCUnnumbered04
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Mixed Hessian criterion for a generating function in vector coordinates

Cannas da Silva, §4.2, printed p. 23 (PDF p. 31),
cannas-lsg-2006:p000031:b015–b018. Invertibility of the mixed derivative
is understood as a continuous linear equivalence from the right coordinate
space to the left cotangent fiber. This is the basis-free version of the
nonzero determinant condition.

We prove the smooth local inverse of the left projection, together with the
resulting signed graph on its open source/target. No global bijectivity or
right-projection invertibility is claimed; we do not prove here that the
resulting map is a symplectomorphism.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open ContinuousLinearMap
namespace CannasHarness.Smooth

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def generatingCoordinateLeft (f : E × F → ℝ) (p : E × F) : E →L[ℝ] ℝ :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E F)

def generatingCoordinateRight (f : E × F → ℝ) (p : E × F) : F →L[ℝ] ℝ :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F)

def generatingLeftProjection (f : E × F → ℝ) (p : E × F) : E × (E →L[ℝ] ℝ) :=
  (p.1, generatingCoordinateLeft f p)

def generatingRightProjection (f : E × F → ℝ) (p : E × F) : F × (F →L[ℝ] ℝ) :=
  (p.2, -generatingCoordinateRight f p)

def generatingMixedHessian (f : E × F → ℝ) (p : E × F) :
    F →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ (fun y : F ↦ generatingCoordinateLeft f (p.1, y)) p.2

private theorem sliceRight (x : E) (y : F) :
    HasFDerivAt (fun z : F ↦ (x, z)) (ContinuousLinearMap.inr ℝ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

private theorem sliceLeft (x : E) (y : F) :
    HasFDerivAt (fun z : E ↦ (z, y)) (ContinuousLinearMap.inl ℝ E F) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)

theorem generatingCoordinateLeft_eq_slice (f : E × F → ℝ) (p : E × F)
    (hf : DifferentiableAt ℝ f p) :
    generatingCoordinateLeft f p = fderiv ℝ (fun x' : E ↦ f (x', p.2)) p.1 := by
  exact (hf.hasFDerivAt.comp p.1 (sliceLeft p.1 p.2)).fderiv.symm

theorem generatingCoordinateRight_eq_slice (f : E × F → ℝ) (p : E × F)
    (hf : DifferentiableAt ℝ f p) :
    generatingCoordinateRight f p = fderiv ℝ (fun y' : F ↦ f (p.1, y')) p.2 := by
  exact (hf.hasFDerivAt.comp p.2 (sliceRight p.1 p.2)).fderiv.symm

theorem generatingCoordinateLeft_smooth (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (generatingCoordinateLeft f) := by
  let I := ContinuousLinearMap.inl ℝ E F
  let pre := (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip I
  exact pre.contDiff.comp (hf.fderiv_right (by simp))

theorem generatingCoordinateRight_smooth (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (generatingCoordinateRight f) := by
  let I := ContinuousLinearMap.inr ℝ E F
  let pre := (ContinuousLinearMap.compL ℝ F (E × F) ℝ).flip I
  exact pre.contDiff.comp (hf.fderiv_right (by simp))

theorem generatingMixedHessian_apply (f : E × F → ℝ) (p : E × F)
    (hf : DifferentiableAt ℝ (generatingCoordinateLeft f) p) (v : F) :
    generatingMixedHessian f p v = fderiv ℝ (generatingCoordinateLeft f) p (0, v) := by
  have h := (hf.hasFDerivAt.comp p.2 (sliceRight p.1 p.2)).fderiv
  exact congrArg (fun A : F →L[ℝ] (E →L[ℝ] ℝ) => A v) h

private theorem triangular_bijective {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : E × F →L[ℝ] G) (e : F ≃L[ℝ] G) (h : ∀ v, D (0, v) = e v) :
    Function.Bijective (((ContinuousLinearMap.fst ℝ E F).prod D) : E × F → E × G) := by
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ heq
    have hx : x = y := congrArg Prod.fst heq
    subst y
    have huv : D (x,u) = D (x,v) := congrArg Prod.snd heq
    have hh (v' : F) : D (x,v') = D (x,0) + e v' := by
      rw [show (x,v') = (x,0)+(0,v') by simp, map_add, h]
    rw [hh u, hh v, add_left_cancel_iff] at huv
    exact Prod.ext rfl (e.injective huv)
  · rintro ⟨x,ξ⟩
    let y := e.symm (ξ - D (x,0))
    refine ⟨(x,y), Prod.ext rfl ?_⟩
    change D (x,y) = ξ
    rw [show (x,y) = (x,0)+(0,y) by simp, map_add, h]
    simp [y, sub_eq_add_neg, add_left_comm]

theorem generatingLeftProjection_locallyInvertible
    [CompleteSpace E] [CompleteSpace F] (f : E × F → ℝ) (p : E × F)
    (hf : ContDiff ℝ ∞ f) (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) :
    ∃ U : OpenPartialHomeomorph (E × F) (E × (E →L[ℝ] ℝ)),
      (U : E × F → E × (E →L[ℝ] ℝ)) = generatingLeftProjection f ∧
      p ∈ U.source ∧ generatingLeftProjection f p ∈ U.target ∧
      ContDiffAt ℝ ∞ U.symm (generatingLeftProjection f p) := by
  let D := fderiv ℝ (generatingCoordinateLeft f) p
  let P := (ContinuousLinearMap.fst ℝ E F).prod D
  have hA := generatingCoordinateLeft_smooth f hf
  have hA' : DifferentiableAt ℝ (generatingCoordinateLeft f) p :=
    (hA.differentiable (by simp)) p
  have hb := triangular_bijective D e (fun v => by
    have hm := generatingMixedHessian_apply f p hA' v
    rw [← he] at hm
    exact hm.symm)
  let B := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hb.injective) (LinearMap.range_eq_top.mpr hb.surjective)
  have hB : (B : (E × F) →L[ℝ] (E × (E →L[ℝ] ℝ))) = P :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hder : HasFDerivAt (generatingLeftProjection f) (B : (E × F) →L[ℝ]
      (E × (E →L[ℝ] ℝ))) p := by
    rw [hB]
    exact hasFDerivAt_fst.prodMk hA'.hasFDerivAt
  have hs : ContDiffAt ℝ ∞ (generatingLeftProjection f) p :=
    contDiffAt_fst.prodMk hA.contDiffAt
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hs.toOpenPartialHomeomorph _ hder h0, rfl,
    hs.mem_toOpenPartialHomeomorph_source hder h0,
    hs.image_mem_toOpenPartialHomeomorph_target hder h0, ?_⟩
  exact hs.to_localInverse hder h0

theorem generatingRightProjection_smooth (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (generatingRightProjection f) :=
  contDiff_snd.prodMk (generatingCoordinateRight_smooth f hf).neg

theorem generatingLocalSignedGraph_eq (f : E × F → ℝ) (U : Set (E × F))
    (e : OpenPartialHomeomorph (E × F) (E × (E →L[ℝ] ℝ)))
    (he : (e : E × F → E × (E →L[ℝ] ℝ)) = generatingLeftProjection f)
    (hU : U = e.source) :
    {q : (E × (E →L[ℝ] ℝ)) × (F × (F →L[ℝ] ℝ)) |
      ∃ p ∈ U, q = (generatingLeftProjection f p, generatingRightProjection f p)} =
    {q : (E × (E →L[ℝ] ℝ)) × (F × (F →L[ℝ] ℝ)) |
      q.1 ∈ e.target ∧ q.2 = generatingRightProjection f (e.symm q.1)} := by
  subst U
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hmem := e.map_source hp
    have hleft := e.left_inv hp
    rw [he] at hmem hleft
    exact ⟨hmem, congrArg (generatingRightProjection f) hleft.symm⟩
  · rintro ⟨hq, hval⟩
    have hright := e.right_inv hq
    rw [he] at hright
    exact ⟨e.symm q.1, e.map_target hq, Prod.ext hright.symm hval⟩

theorem generatingSignedLocalMap_smoothAt (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f)
    (e : OpenPartialHomeomorph (E × F) (E × (E →L[ℝ] ℝ)))
    (q : E × (E →L[ℝ] ℝ)) (h : ContDiffAt ℝ ∞ e.symm q) :
    ContDiffAt ℝ ∞ (fun q' ↦ generatingRightProjection f (e.symm q')) q :=
  (generatingRightProjection_smooth f hf).contDiffAt.comp q h

theorem generatingCoordinateLeft_eq_mfderiv (f : E × F → ℝ) (p : E × F)
    (hf : DifferentiableAt ℝ f p) :
    generatingCoordinateLeft f p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun x' : E ↦ f (x', p.2)) p.1 := by
  rw [generatingCoordinateLeft_eq_slice f p hf, mfderiv_eq_fderiv]

theorem generatingCoordinateRight_eq_mfderiv (f : E × F → ℝ) (p : E × F)
    (hf : DifferentiableAt ℝ f p) :
    generatingCoordinateRight f p = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ)
      (fun y' : F ↦ f (p.1, y')) p.2 := by
  rw [generatingCoordinateRight_eq_slice f p hf, mfderiv_eq_fderiv]
/-- The pointwise signed pair is in the existing literal cotangent relation,
not just in an abstract relation with inferred momentum slots. -/
theorem generatingCoordinatePair_mem_cotangentRelation (f : E × F → ℝ) (p : E × F)
    (hf : DifferentiableAt ℝ f p) :
    ((⟨p.1, generatingPartialLeft (E := E) f p.1 p.2⟩ : CotangentBundle E E),
     (⟨p.2, -generatingPartialRight (F := F) f p.1 p.2⟩ : CotangentBundle F F)) ∈
      generatingCotangentRelation (E := E) (F := F) f ∧
    generatingCoordinateLeft f p = generatingPartialLeft (E := E) f p.1 p.2 ∧
    generatingCoordinateRight f p = generatingPartialRight (F := F) f p.1 p.2 := by
  exact ⟨⟨rfl, rfl⟩, generatingCoordinateLeft_eq_mfderiv f p hf,
    generatingCoordinateRight_eq_mfderiv f p hf⟩

#print axioms generatingMixedHessian
#print axioms generatingMixedHessian_apply
#print axioms generatingLeftProjection_locallyInvertible
#print axioms generatingLocalSignedGraph_eq
#print axioms generatingSignedLocalMap_smoothAt
#print axioms generatingCoordinatePair_mem_cotangentRelation

end CannasHarness.Smooth
