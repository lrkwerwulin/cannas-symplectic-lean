import CannasHarness.Chapter08RelativeNativeFirstJet
import CannasHarness.Chapter08NativeSymplecticPullback
import CannasHarness.Chapter07RelativeMoserComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08RelativeOpenMoserData
open Ch08NativeSymplecticPullback Ch09OpenAmbientDerivative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def sourceOpen (e : PartialDiffeomorph IE IE M M ∞) : TopologicalSpace.Opens M :=
  ⟨e.source,e.open_source⟩

def sourceMap (e : PartialDiffeomorph IE IE M M ∞) : sourceOpen e→M := fun x=>e x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem sourceMap_smooth (e : PartialDiffeomorph IE IE M M ∞) :
    ContMDiff IE IE ∞ (sourceMap e) := by
  intro x
  exact (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.property)).comp x
    contMDiff_subtype_val.contMDiffAt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem sourceMap_mfderiv (e : PartialDiffeomorph IE IE M M ∞) (p : sourceOpen e) :
    (mfderiv IE IE (sourceMap e) p : E→L[ℝ]E)=mfderiv IE IE e (p:M) := by
  have h:=mfderiv_comp p (e.mdifferentiableAt (by simp) p.property)
    (subtype_hasMFDerivAt (sourceOpen e) p).mdifferentiableAt
  rw [subtype_mfderiv] at h
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun A : E→L[ℝ]E=>A u) h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem sourceMap_invertible (e : PartialDiffeomorph IE IE M M ∞) (p : sourceOpen e) :
    (show E→L[ℝ]E from mfderiv IE IE (sourceMap e) p).IsInvertible := by
  rw [sourceMap_mfderiv]
  exact ⟨(e.isLocalDiffeomorphAt IE IE ∞ p.property).mfderivToContinuousLinearEquiv (by simp),rfl⟩

def sourcePullback (e : PartialDiffeomorph IE IE M M ∞) (w : SymplecticForm E M) :
    SymplecticForm E (sourceOpen e) :=
  symplecticPullback (sourceMap e) (sourceMap_smooth e) (sourceMap_invertible e) w

omit [T2Space M] in
theorem sourcePullback_form (e : PartialDiffeomorph IE IE M M ∞)
    (w : SymplecticForm E M) (p : sourceOpen e) :
    (sourcePullback e w).form p=(Form.pullback (E := E) e w.form) (p:M) := by
  change (w.form (e (p:M))).compContinuousLinearMap (mfderiv IE IE (sourceMap e) p)=_
  rw [sourceMap_mfderiv]
  rfl

def sourceSubmanifold [CompactSpace N] (S : ClosedSubmanifold F N E M)
    (e : PartialDiffeomorph IE IE M M ∞) (hi : range S.inclusion⊆e.source) :
    ClosedSubmanifold F N E (sourceOpen e) := by
  let i:=Ch09OpenAmbientDerivative.lift (sourceOpen e) S.inclusion (fun p=>hi (mem_range_self p))
  have hiSmooth : ContMDiff IF IE ∞ i :=
    Ch09OpenAmbientDerivative.lift_smooth _ _ _ S.closedEmbedding.1.1
  refine { inclusion:=i,closedEmbedding:=⟨?_,?_,?_⟩ }
  · exact Ch09OpenAmbientDerivative.lift_isImmersion _ _ _ S.closedEmbedding.1
  · intro p q hpq
    exact S.closedEmbedding.2.1 (congrArg Subtype.val hpq)
  · intro K hK
    exact (hK.isClosed.preimage hiSmooth.continuous).isCompact

theorem sourceSubmanifold_original [CompactSpace N] (S : ClosedSubmanifold F N E M)
    (e : PartialDiffeomorph IE IE M M ∞) (hi : range S.inclusion⊆e.source) (p : N) :
    ((sourceSubmanifold S e hi).inclusion p : M)=S.inclusion p := rfl

theorem source_forms_agree [CompactSpace N] (S : ClosedSubmanifold F N E M)
    (e : PartialDiffeomorph IE IE M M ∞) (hi : range S.inclusion⊆e.source)
    (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ p : N,Form.pullback (E := E) e w₁.form (S.inclusion p)=w₀.form (S.inclusion p)) :
    ∀ p : N,(restrict (sourceOpen e) w₀).form ((sourceSubmanifold S e hi).inclusion p)=
      (sourcePullback e w₁).form ((sourceSubmanifold S e hi).inclusion p) := by
  intro p
  rw [restrict_form,sourcePullback_form]
  exact (heq p).symm

/-- True native open-subset inclusion as a partial diffeomorphism.
Its inverse is derived from the actual open embedding and is genuinely
native smooth on the true target; it is not a given extension map. -/
def openInclusion (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph IE IE U M ∞ := by
  let a:=U.openPartialHomeomorphSubtypeCoe hU
  have hInv : ContMDiffOn IE IE ∞ a.invFun a.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U a.invFun a.target x).mp
    have hId : ContMDiffOn IE IE ∞ (fun y : M=>(a.invFun y : M)) a.target :=
      contMDiffOn_id.congr (fun y hy=>a.toPartialEquiv.right_inv hy)
    exact hId x hx
  exact {
    toPartialEquiv := a.toPartialEquiv
    open_source := a.open_source
    open_target := a.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hInv }

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem openInclusion_value (U : TopologicalSpace.Opens M) (hU : Nonempty U) (x : U) :
    openInclusion (E := E) U hU x=(x:M) := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem openInclusion_source (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (openInclusion (E := E) U hU).source=univ := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem openInclusion_target (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (openInclusion (E := E) U hU).target=U :=
  U.openPartialHomeomorphSubtypeCoe_target hU

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem openInclusion_inverse_derivative (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (x : M) (hx : x∈U) :
    (mfderiv IE IE (openInclusion (E := E) U hU).invFun x : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
  let a:=openInclusion (E := E) U hU
  have hx' : x∈a.target := (openInclusion_target (E := E) U hU).symm ▸ hx
  have hDiff : a.toOpenPartialHomeomorph.MDifferentiable IE IE :=
    ⟨a.mdifferentiableOn (by simp),a.symm.mdifferentiableOn (by simp)⟩
  have h:=hDiff.comp_symm_deriv hx'
  change (mfderiv IE IE (Subtype.val : U→M) (a.invFun x)).comp
    (mfderiv IE IE a.invFun x)=ContinuousLinearMap.id ℝ E at h
  rw [subtype_mfderiv] at h
  exact h

#print axioms sourceMap_smooth
#print axioms sourceMap_mfderiv
#print axioms sourceMap_invertible
#print axioms sourcePullback_form
#print axioms sourceSubmanifold_original
#print axioms source_forms_agree
#print axioms openInclusion_value
#print axioms openInclusion_source
#print axioms openInclusion_target
#print axioms openInclusion_inverse_derivative
end CannasHarness.Smooth.Ch08RelativeOpenMoserData
