import CannasHarness.CodexAIGCChapter10ContactMoserCenteredInterpolation
import CannasHarness.CodexAIGCChapter10ContactDarbouxVerticalIFT
import CannasHarness.CodexAIGCChapter10SkewBasisExactBodyReplay

/-!
# Genuine pointwise linear contact frame

The actual nonzero coordinate covector and its skew exterior pairing,
nondegenerate on the covector kernel, are simultaneously sent to dz and
the printed alternating pairing. The dimension is a conclusion. The
kernel basis comes from the kernel-checked thin replay of the genuine
historical skew-form proof, and the transverse line uses the true Reeb
vector of the augmented pair. No local smooth chart is asserted here.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ContactDarbouxLinearNormalFrame

open CannasHarness.NativeMoserInverse (Dual)
open Ch10StandardContact Ch10ContactDarbouxVerticalIFT
open Ch10ContactMoserRankOne Ch10ContactMoserCenteredInterpolation

private theorem standard_fderiv_eval (n : ℕ) (p u v : Model n) :
    (fderiv ℝ (standardCovector n) p) u v = inner ℝ u.1.1 v.1.2 := by
  let L : Model n →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Axis n)).flip v.1.2).comp
      ((ContinuousLinearMap.fst ℝ (Axis n) (Axis n)).comp
        (ContinuousLinearMap.fst ℝ (DarbouxModel n) ℝ))
  have hForm : (fun x : Model n ↦ standardCovector n x v) =
      fun x ↦ L x + v.2 :=
    funext fun x ↦ (covector_apply n (alpha n) x v).trans (alpha_eval_inner n x v)
  have hD : HasFDerivAt (fun x : Model n ↦ standardCovector n x v) L p := by
    rw [hForm]
    exact L.hasFDerivAt.add_const _
  have hS := (standardCovector_contDiff n).differentiable (by simp) p
  have hEval := hS.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hU := congrArg (fun T : Model n →L[ℝ] ℝ ↦ T u) (hEval.unique hD)
  change (((standardCovector n p).comp (0 : Model n →L[ℝ] Model n) +
    (fderiv ℝ (standardCovector n) p).flip v) u) = L u at hU
  rw [ContinuousLinearMap.comp_zero,zero_add] at hU
  exact hU

/-- The direct exterior derivative of the actual printed covector. -/
theorem dCoordinate_standard_eval (n : ℕ) (p u v : Model n) :
    dCoordinate (standardCovector n) p u v =
      inner ℝ u.1.1 v.1.2 - inner ℝ v.1.1 u.1.2 := by
  change (fderiv ℝ (standardCovector n) p) u v -
    (fderiv ℝ (standardCovector n) p) v u = _
  rw [standard_fderiv_eval,standard_fderiv_eval]

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup W] [Module ℝ W]

/-- Restrict a genuine continuous pairing along an actual linear map. -/
private def pairAlong (B : CovariantPairing E) (j : W →ₗ[ℝ] E) : LinearMap.BilinForm ℝ W where
  toFun v := (B (j v)).toLinearMap.comp j
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change B (j (u+v)) (j w) = B (j u) (j w) + B (j v) (j w)
    rw [map_add,map_add]
    rfl
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    change B (j (c • u)) (j w) = c • B (j u) (j w)
    rw [map_smul,map_smul]
    rfl

variable [FiniteDimensional ℝ E]

private def contactSplit (a : Dual E) (R : E) (hR : a R = 1) :
    ((LinearMap.ker a.toLinearMap) × ℝ) ≃ₗ[ℝ] E := by
  let K := LinearMap.ker a.toLinearMap
  let L : (K × ℝ) →ₗ[ℝ] E :=
    { toFun := fun x ↦ (x.1 : E) + x.2 • R
      map_add' := by
        intro x y
        change ((x.1 : E)+(y.1 : E)) + (x.2+y.2) • R =
          (x.1 : E)+x.2 • R + ((y.1 : E)+y.2 • R)
        rw [add_smul]
        abel
      map_smul' := by
        intro c x
        change c • (x.1 : E) + (c*x.2) • R = c • ((x.1 : E)+x.2 • R)
        rw [smul_add,smul_smul] }
  have hL (x : K × ℝ) : a (L x) = x.2 := by
    change a ((x.1 : E) + x.2 • R) = x.2
    have hz : a (x.1 : E) = 0 := x.1.property
    rw [map_add,map_smul,hz,hR,zero_add,smul_eq_mul,mul_one]
  have hI : Function.Injective L := by
    intro x y h
    have h₂ : x.2 = y.2 := by simpa only [hL] using congrArg a h
    apply Prod.ext ?_ h₂
    apply Subtype.ext
    change (x.1 : E) + x.2 • R = (y.1 : E) + y.2 • R at h
    rw [h₂] at h
    exact add_right_cancel h
  have hS : Function.Surjective L := by
    intro x
    have hx : x - (a x) • R ∈ K := by
      change a (x - (a x) • R) = 0
      rw [map_sub,map_smul,hR,smul_eq_mul,mul_one,sub_self]
    refine ⟨(⟨_,hx⟩,a x),?_⟩
    change x - a x • R + a x • R = x
    exact sub_add_cancel _ _
  exact LinearEquiv.ofBijective L ⟨hI,hS⟩

set_option maxHeartbeats 1150000 in
/-- Genuine pointwise simultaneous normalization on the original
finite-dimensional real carrier, with no parity premise. -/
theorem exists_linear_contact_normal_frame (A : Dual E) (B : CovariantPairing E)
    (hB : RegularPair A B) :
    ∃ n : ℕ, Module.finrank ℝ E = 2*n+1 ∧
      ∃ e : Model n ≃L[ℝ] E,
        (∀ u : Model n, A (e u) = standardCovector n 0 u) ∧
        ∀ u v : Model n, B (e u) (e v) = dCoordinate (standardCovector n) 0 u v := by
  classical
  let K := LinearMap.ker A.toLinearMap
  let Ω : LinearMap.BilinForm ℝ K := pairAlong B K.subtype
  have hSkew (u v : K) : Ω u v = -Ω v u := hB.2.1 _ _
  obtain ⟨k,n,b,hrad,hxx,hyy,hxy⟩ := Ch10SkewBasisReplay.standard_form Ω hSkew
  have hk : k = 0 := by
    by_contra hk
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero hk⟩
    have hzero : b (Sum.inl i) = 0 := by
      apply Subtype.ext
      apply hB.2.2 (b (Sum.inl i) : E) (b (Sum.inl i)).2
      intro v hv
      exact hrad i ⟨v,hv⟩
    exact b.ne_zero _ hzero
  subst k
  let Z := Equiv.emptySum (Fin 0) (Fin n ⊕ Fin n)
  let bK : Module.Basis (Fin n ⊕ Fin n) ℝ K := b.reindex Z
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let bM : Module.Basis (Fin n ⊕ Fin n) ℝ (DarbouxModel n) := o.toBasis.prod o.toBasis
  let q := bM.equiv bK (Equiv.refl (Fin n ⊕ Fin n))
  have hqb (i : Fin n ⊕ Fin n) : q (bM i) = b (Sum.inr i) := by
    rw [Module.Basis.equiv_apply,Equiv.refl_apply]
    rw [Module.Basis.reindex_apply]
    rfl
  let J : DarbouxModel n →ₗ[ℝ] Model n :=
    LinearMap.inl ℝ (DarbouxModel n) ℝ
  let B₀ : LinearMap.BilinForm ℝ (DarbouxModel n) :=
    pairAlong (dCoordinate (standardCovector n) 0) J
  let B₁ : LinearMap.BilinForm ℝ (DarbouxModel n) := pairAlong B (K.subtype.comp q.toLinearMap)
  have hCmp : B₁ = B₀ := by
    apply bM.ext
    intro i
    apply bM.ext
    intro j
    change Ω (q (bM i)) (q (bM j)) =
      dCoordinate (standardCovector n) 0 (J (bM i)) (J (bM j))
    rw [hqb i,hqb j,dCoordinate_standard_eval]
    rcases i with i | i <;> rcases j with j | j
    · simpa [J,bM,o,Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd] using hxx i j
    · rw [hxy]
      simpa [J,bM,o] using (o.inner_eq_ite i j).symm
    · rw [hSkew,hxy]
      simpa [J,bM,o] using congrArg (fun r : ℝ ↦ -r) (o.inner_eq_ite j i).symm
    · simpa [J,bM,o,Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd] using hyy i j
  obtain ⟨R,hR⟩ := (augment_bijective hB).2 A
  have hReeb := reeb_of_augmented_eq hB hR
  let ee : Model n ≃ₗ[ℝ] E :=
    (LinearEquiv.prodCongr q (LinearEquiv.refl ℝ ℝ)).trans (contactSplit A R hReeb.1)
  let e : Model n ≃L[ℝ] E := ee.toContinuousLinearEquiv
  have hd : Module.finrank ℝ E = 2*n+1 := by
    have hd0 : Module.finrank ℝ (Model n) = Module.finrank ℝ E := ee.finrank_eq
    rw [Ch10ContactDarbouxGeneral.model_finrank] at hd0
    exact hd0.symm
  have he (u : Model n) : e u = (q u.1 : E) + u.2 • R := rfl
  refine ⟨n,hd,e,?_,?_⟩
  · intro u
    have hu : A (q u.1 : E) = 0 := (q u.1).property
    rw [he,map_add,map_smul,hu,hReeb.1,zero_add,smul_eq_mul,mul_one,covector_apply,alpha_eval_inner]
    simp
  · intro u v
    have hRight (x : E) : B x R = 0 := by rw [hB.2.1 x R,hReeb.2 x,neg_zero]
    have hSplit : B (e u) (e v) = B (q u.1 : E) (q v.1 : E) := by
      have hLeft (w : E) : B ((q u.1 : E)+u.2 • R) w = B (q u.1 : E) w := by
        rw [map_add,map_smul]
        change B (q u.1 : E) w + u.2 • B R w = _
        rw [hReeb.2 w,smul_zero,add_zero]
      rw [he u,he v,hLeft,map_add,map_smul,hRight,smul_zero,add_zero]
    have hp := congrArg (fun L : LinearMap.BilinForm ℝ (DarbouxModel n) ↦ L u.1 v.1) hCmp
    change B (q u.1 : E) (q v.1 : E) =
      dCoordinate (standardCovector n) 0 (u.1,0) (v.1,0) at hp
    rw [hSplit,hp,dCoordinate_standard_eval,dCoordinate_standard_eval]

end CannasHarness.Smooth.Ch10ContactDarbouxLinearNormalFrame
