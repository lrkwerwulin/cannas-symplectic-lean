import CannasHarness.Chapter08SmoothPrescribedNormalMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08PrescribedNormalAdditionGerm
open Ch09NativeNormalFiber Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative Ch08SmoothPrescribedNormalMap
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
variable (L : N→(E≃L[ℝ]E))
local notation "X" => OrthogonalNormalBundle S g
local instance : ChartedSpace E X := nativeAtlas S g
local instance : IsManifold IE ∞ X := native_manifold S g

def addition (A : TangentBundle IE M→M) : X→M := A ∘ prescribed S g L

def splitEquiv (p : N) : (F×fixedNormal S g p)≃L[ℝ]E :=
  (Ch09GeneralNormalAdditionGerm.splitEquiv S g p).trans (L p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem addition_zero (A : TangentBundle IE M→M) (hA0 : ∀ q : M,A ⟨q,0⟩=q) (p : N) :
    addition S g L A (orthogonalNormalPoint p 0)=S.inclusion p := by
  change A (prescribed S g L (orthogonalNormalPoint p 0))=_
  rw [prescribed_zero,hA0]

theorem domain_open (hL : SmoothAlongSubmanifold S L)
    (O : Set (TangentBundle IE M)) (hO : IsOpen O) :
    IsOpen (prescribed S g L ⁻¹' O) :=
  hO.preimage (prescribed_smooth S g L hL).continuous

theorem addition_smooth (hL : SmoothAlongSubmanifold S L)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M))
    (hA : ContMDiffOn (IE).tangent IE ∞ A O) :
    ContMDiffOn IE IE ∞ (addition S g L A) (prescribed S g L ⁻¹' O) :=
  hA.comp (prescribed_smooth S g L hL).contMDiffOn (fun _ h=>h)

/-- The ACTUAL original first jet after applying the prescribed L to
the actual normal vector. The tangential derivative is recovered from
A(q,0)=q; no derivative of L is discarded by assumption. -/
theorem joint_derivative (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    HasMFDerivAt ((IF).prod 𝓘(ℝ,fixedNormal S g p)) IE
      (addition S g L A ∘ (nativeTriv S g p).symm) (p,0) (splitEquiv S g L p).toContinuousLinearMap := by
  let C := fixedNormal S g p
  let t := nativeTriv S g p
  let f := addition S g L A
  let G := f ∘ t.symm
  have hP := domain_open S g L hL O hO
  have hzero : orthogonalNormalPoint (S := S) (g := g) p 0∈prescribed S g L ⁻¹' O := by
    change prescribed S g L (orthogonalNormalPoint p 0)∈O
    rw [prescribed_zero]
    exact hz _
  have hf : ContMDiffAt IE IE ∞ f (t.symm (p,0)) := by
    rw [Ch09GeneralNormalAdditionGerm.inverse_zero]
    exact (addition_smooth S g L hL A O hA).contMDiffAt (hP.mem_nhds hzero)
  have htarget : (p,(0:C))∈t.target := ⟨(data S g p).center,mem_univ _⟩
  have ht := t.contMDiffOn_invFun.contMDiffAt (t.open_target.mem_nhds htarget)
  have hG := (hf.comp (p,0) ht).mdifferentiableAt (by simp)
  have hbase : HasMFDerivAt IF IE (fun q : N=>G (q,0)) p
      (show F→L[ℝ]E from mfderiv IF IE S.inclusion p) := by
    apply S.closedEmbedding.1.1.mdifferentiableAt (by simp) |>.hasMFDerivAt |>.congr_of_eventuallyEq
    have hn : ∀ᶠ q : N in 𝓝 p,q∈(data S g p).domain :=
      (data S g p).open_domain.mem_nhds (data S g p).center
    filter_upwards [hn] with q hq
    change A (prescribed S g L (inverse S g p (data S g p) (q,0)))=S.inclusion q
    rw [inverse,dif_pos hq,map_zero]
    change A (⟨S.inclusion q,L q 0⟩ : TangentBundle IE M)=_
    rw [map_zero]
    exact hA0 _
  let B : C→L[ℝ]E := (L p).toContinuousLinearMap.comp (Ch09GeneralNormalAdditionGerm.fiberLift S g p)
  have hfiber : HasMFDerivAt 𝓘(ℝ,C) IE (fun v : C=>G (p,v)) 0 B := by
    have hB : HasMFDerivAt 𝓘(ℝ,C) IE B 0 B := B.hasFDerivAt.hasMFDerivAt
    have hout : HasMFDerivAt IE IE (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M))
        (B 0) (ContinuousLinearMap.id ℝ E) := by rw [B.map_zero]; exact hvert
    have hh := hout.comp (0:C) hB
    have he : (fun v : C=>G (p,v))=
        (fun v : C=>A (⟨S.inclusion p,B v⟩ : TangentBundle IE M)) := by
      funext v
      change A (prescribed S g L (t.symm (p,v)))=_
      rw [prescribed_fiber]
      rfl
    rw [he]
    apply hh.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have h := Ch09NativeProductDerivative.hasMFDerivAt_of_slices G p (0:C) hG
    (mfderiv IF IE S.inclusion p) B hbase hfiber
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  change (show E from mfderiv IF IE S.inclusion p z.1)+L p (Ch09GeneralNormalAdditionGerm.fiberLift S g p z.2)=
    L p ((show E from mfderiv IF IE S.inclusion p z.1)+Ch09GeneralNormalAdditionGerm.fiberLift S g p z.2)
  rw [map_add,hFix]

theorem exists_invertible_derivative (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    ∃ K : E≃L[ℝ]E,HasMFDerivAt IE IE (addition S g L A) (orthogonalNormalPoint p 0) K.toContinuousLinearMap := by
  let C := fixedNormal S g p
  let t := nativeTriv S g p
  let f := addition S g L A
  have htarget : (p,(0:C))∈t.target := ⟨(data S g p).center,mem_univ _⟩
  have ht : IsLocalDiffeomorphAt ((IF).prod 𝓘(ℝ,C)) IE ∞ t.symm (p,0) :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ t.symm htarget
  let T := ht.mfderivToContinuousLinearEquiv (by simp)
  let K := T.symm.trans (splitEquiv S g L p)
  have hzero : orthogonalNormalPoint (S := S) (g := g) p 0∈prescribed S g L ⁻¹' O := by
    change prescribed S g L (orthogonalNormalPoint p 0)∈O
    rw [prescribed_zero]
    exact hz _
  have hf : MDifferentiableAt IE IE f (orthogonalNormalPoint p 0) :=
    ((addition_smooth S g L hL A O hA).contMDiffAt
      ((domain_open S g L hL O hO).mem_nhds hzero)).mdifferentiableAt (by simp)
  have hDf : HasMFDerivAt IE IE f (t.symm (p,0)) (mfderiv IE IE f (orthogonalNormalPoint p 0)) := by
    rw [Ch09GeneralNormalAdditionGerm.inverse_zero]
    exact hf.hasMFDerivAt
  have hcomp := hDf.comp (p,0) (ht.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcmp := hasMFDerivAt_unique hcomp (joint_derivative S g L hL hFix A O hO hA hz hA0 p hvert)
  have he : (mfderiv IE IE f (orthogonalNormalPoint p 0) : E→L[ℝ]E)=K.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    have heq := congrArg (fun D : (F×C)→L[ℝ]E=>D (T.symm u)) hcmp
    change mfderiv IE IE f (orthogonalNormalPoint p 0) (T (T.symm u))=splitEquiv S g L p (T.symm u) at heq
    rw [T.apply_symm_apply] at heq
    exact heq
  exact ⟨K,hf.hasMFDerivAt.congr_mfderiv he⟩

/-- A genuine local diffeomorphism germ realizing the prescribed
original first jet on each original normal direction. -/
theorem isLocalDiffeomorphAt_zero (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    IsLocalDiffeomorphAt IE IE ∞ (addition S g L A) (orthogonalNormalPoint p 0) := by
  obtain ⟨K,hK⟩ := exists_invertible_derivative S g L hL hFix A O hO hA hz hA0 p hvert
  apply Ch09NativeInverseCriterion.isLocalDiffeomorphAt_of_hasMFDerivAt
    (domain_open S g L hL O hO) (addition S g L A) (addition_smooth S g L hL A O hA)
      (orthogonalNormalPoint p 0) _ K hK
  change prescribed S g L (orthogonalNormalPoint p 0)∈O
  rw [prescribed_zero]
  exact hz _

/-- The actual prescribed normal germ has original ambient first jet
L times the ACTUAL unmodified normal germ derivative. This is proved
by the true invertible native normal trivialization, not assumed. -/
theorem mfderiv_eq_prescribed_comp (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    (mfderiv IE IE (addition S g L A) (orthogonalNormalPoint p 0) : E→L[ℝ]E)=
      (L p).toContinuousLinearMap.comp
        (mfderiv IE IE (Ch09GeneralNormalAdditionGerm.addition S g A) (orthogonalNormalPoint p 0)) := by
  let C := fixedNormal S g p
  let t := nativeTriv S g p
  let f₀ := Ch09GeneralNormalAdditionGerm.addition S g A
  let f₁ := addition S g L A
  let z : X := orthogonalNormalPoint p 0
  have htarget : (p,(0:C))∈t.target := ⟨(data S g p).center,mem_univ _⟩
  have ht : IsLocalDiffeomorphAt ((IF).prod 𝓘(ℝ,C)) IE ∞ t.symm (p,0) :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ t.symm htarget
  let T := ht.mfderivToContinuousLinearEquiv (by simp)
  have hf₀ : MDifferentiableAt IE IE f₀ z :=
    (Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S g A O hO hA hz hA0 p hvert).mdifferentiableAt (by simp)
  have hf₁ : MDifferentiableAt IE IE f₁ z :=
    (isLocalDiffeomorphAt_zero S g L hL hFix A O hO hA hz hA0 p hvert).mdifferentiableAt (by simp)
  have hD₀ : HasMFDerivAt IE IE f₀ (t.symm (p,0)) (mfderiv IE IE f₀ z) := by
    rw [Ch09GeneralNormalAdditionGerm.inverse_zero]
    exact hf₀.hasMFDerivAt
  have hD₁ : HasMFDerivAt IE IE f₁ (t.symm (p,0)) (mfderiv IE IE f₁ z) := by
    rw [Ch09GeneralNormalAdditionGerm.inverse_zero]
    exact hf₁.hasMFDerivAt
  have h₀ := hasMFDerivAt_unique
    (hD₀.comp (p,0) (ht.mdifferentiableAt (by simp)).hasMFDerivAt)
    (Ch09GeneralNormalAdditionGerm.joint_derivative S g A O hO hA hz hA0 p hvert)
  have h₁ := hasMFDerivAt_unique
    (hD₁.comp (p,0) (ht.mdifferentiableAt (by simp)).hasMFDerivAt)
    (joint_derivative S g L hL hFix A O hO hA hz hA0 p hvert)
  apply ContinuousLinearMap.ext
  intro u
  have he₀ := congrArg (fun D : (F×C)→L[ℝ]E=>D (T.symm u)) h₀
  have he₁ := congrArg (fun D : (F×C)→L[ℝ]E=>D (T.symm u)) h₁
  change mfderiv IE IE f₀ z (T (T.symm u))=
    Ch09GeneralNormalAdditionGerm.splitEquiv S g p (T.symm u) at he₀
  change mfderiv IE IE f₁ z (T (T.symm u))=
    L p (Ch09GeneralNormalAdditionGerm.splitEquiv S g p (T.symm u)) at he₁
  rw [T.apply_symm_apply] at he₀ he₁
  exact he₁.trans (congrArg (L p) he₀).symm

#print axioms mfderiv_eq_prescribed_comp
#print axioms addition_zero
#print axioms domain_open
#print axioms addition_smooth
#print axioms joint_derivative
#print axioms exists_invertible_derivative
#print axioms isLocalDiffeomorphAt_zero
end CannasHarness.Smooth.Ch08PrescribedNormalAdditionGerm
