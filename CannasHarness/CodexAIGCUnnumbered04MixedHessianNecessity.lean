import CannasHarness.CodexAIGCUnnumbered04MixedHessian

/-!
# Necessity of the mixed-Hessian condition for the left local inverse

Cannas da Silva, §4.2, printed p. 23 (PDF p. 31),
cannas-lsg-2006:p000031:b015–b018. This is the exact equivalence for
the real left projection, not yet a criterion for a symplectomorphism.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth

open Filter Topology
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A differentiable inverse on open source and target neighborhoods makes the
actual derivative bijective, by differentiating both inverse identities. -/
private theorem derivative_bijective_of_localInverse
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (p : A) (P : A →L[ℝ] B)
    (hf : HasFDerivAt f P p) (U : OpenPartialHomeomorph A B)
    (hU : (U : A → B) = f) (hp : p ∈ U.source) (hq : f p ∈ U.target)
    (hI : DifferentiableAt ℝ U.symm (f p)) :
    Function.Bijective P := by
  let Q := fderiv ℝ U.symm (f p)
  have hQ : HasFDerivAt U.symm Q (f p) := hI.hasFDerivAt
  have hleft : id =ᶠ[𝓝 p] U.symm ∘ f := by
    filter_upwards [U.open_source.mem_nhds hp] with z hz
    simpa only [Function.comp_apply, id_eq, ← hU] using (U.left_inv hz).symm
  have hright : id =ᶠ[𝓝 (f p)] f ∘ U.symm := by
    filter_upwards [U.open_target.mem_nhds hq] with z hz
    simpa only [Function.comp_apply, id_eq, ← hU] using (U.right_inv hz).symm
  have hx : U.symm (f p) = p := by
    rw [← hU]
    exact U.left_inv hp
  have hf' : HasFDerivAt f P (U.symm (f p)) := by rwa [hx]
  have hQP : Q.comp P = ContinuousLinearMap.id ℝ A :=
    ((hQ.comp p hf).congr_of_eventuallyEq hleft).unique (hasFDerivAt_id p)
  have hPQ : P.comp Q = ContinuousLinearMap.id ℝ B :=
    ((hf'.comp (f p) hQ).congr_of_eventuallyEq hright).unique (hasFDerivAt_id (f p))
  constructor
  · intro a b he
    have ha := congrArg (fun L : A →L[ℝ] A => L a) hQP
    have hb := congrArg (fun L : A →L[ℝ] A => L b) hQP
    change Q (P a) = a at ha
    change Q (P b) = b at hb
    rw [← ha, ← hb, he]
  · intro b
    refine ⟨Q b, ?_⟩
    exact congrArg (fun L : B →L[ℝ] B => L b) hPQ

/-- Necessity of mixed-Hessian invertibility for the actual left projection
in §4.2. A differentiable inverse at the image point suffices. -/
theorem generatingMixedHessian_invertible_of_localLeftInverse
    [CompleteSpace E] [CompleteSpace F] (f : E × F → ℝ) (p : E × F)
    (hf : ContDiff ℝ ∞ f)
    (U : OpenPartialHomeomorph (E × F) (E × (E →L[ℝ] ℝ)))
    (hU : (U : E × F → E × (E →L[ℝ] ℝ)) = generatingLeftProjection f)
    (hp : p ∈ U.source) (hq : generatingLeftProjection f p ∈ U.target)
    (hI : DifferentiableAt ℝ U.symm (generatingLeftProjection f p)) :
    ∃ B : F ≃L[ℝ] (E →L[ℝ] ℝ),
      (B : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p := by
  let L := generatingLeftProjection f
  let D := fderiv ℝ (generatingCoordinateLeft f) p
  let P := (ContinuousLinearMap.fst ℝ E F).prod D
  let C := generatingMixedHessian f p
  have hA : DifferentiableAt ℝ (generatingCoordinateLeft f) p :=
    ((generatingCoordinateLeft_smooth f hf).differentiable (by simp)) p
  have hd : HasFDerivAt L P p := hasFDerivAt_fst.prodMk hA.hasFDerivAt
  have hb := derivative_bijective_of_localInverse L p P hd U hU hp hq hI
  have hC (y : F) : C y = D (0, y) := generatingMixedHessian_apply f p hA y
  have hinj : Function.Injective C := by
    intro u v h
    have he : P (0, u) = P (0, v) :=
      Prod.ext rfl ((hC u).symm.trans (h.trans (hC v)))
    exact congrArg Prod.snd (hb.injective he)
  have hsurj : Function.Surjective C := by
    intro ξ
    obtain ⟨⟨x, y⟩, h⟩ := hb.surjective (0, ξ)
    have hx : x = 0 := congrArg Prod.fst h
    subst x
    exact ⟨y, (hC y).trans (congrArg Prod.snd h)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective C
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- §4.2, the exact mixed-Hessian criterion for the left projection to
admit a smooth local inverse in vector coordinates. -/
theorem generatingLeftProjection_locallyInvertible_iff
    [CompleteSpace E] [CompleteSpace F] (f : E × F → ℝ) (p : E × F)
    (hf : ContDiff ℝ ∞ f) :
    (∃ U : OpenPartialHomeomorph (E × F) (E × (E →L[ℝ] ℝ)),
      (U : E × F → E × (E →L[ℝ] ℝ)) = generatingLeftProjection f ∧
      p ∈ U.source ∧ generatingLeftProjection f p ∈ U.target ∧
      ContDiffAt ℝ ∞ U.symm (generatingLeftProjection f p)) ↔
    ∃ B : F ≃L[ℝ] (E →L[ℝ] ℝ),
      (B : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p := by
  constructor
  · rintro ⟨U, hU, hp, hq, hI⟩
    exact generatingMixedHessian_invertible_of_localLeftInverse f p hf U hU hp hq
      (hI.differentiableAt (by simp))
  · rintro ⟨B, hB⟩
    exact generatingLeftProjection_locallyInvertible f p hf B hB

#print axioms generatingMixedHessian_invertible_of_localLeftInverse
#print axioms generatingLeftProjection_locallyInvertible_iff

end CannasHarness.Smooth
