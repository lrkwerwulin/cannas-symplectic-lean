import CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation
import CannasHarness.Chapter28CompactFixedTangentAverage
import CannasHarness.Chapter28ActualNormedSymplecticSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation
open CannasHarness.Chapter28ActualNormedSymplecticSlice

variable {E D H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group H] [TopologicalSpace H] [ChartedSpace D H]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D H E M) (p : M) (hp : ∀h : H,ψ.action h p=p)
variable (W : Submodule ℝ E)
  (hW : ∀ (h : H)(w : W),fixedTangentRepresentation ψ p hp h w.val∈W)

local notation "R" => (fixedTangentRepresentation ψ p hp)
local notation "Q" => (actualRestrictedLinearNormalRep R W hW)
local notation "IH" => 𝓘(ℝ,D)

def actualMarkedOriginalSliceRepresentation : H→*(W≃L[ℝ]W) := Q

theorem actualMarkedOriginalSliceRepresentation_val (h : H) (w : W) :
    (actualMarkedOriginalSliceRepresentation ψ p hp W hW h w).val=
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h) p : E→L[ℝ]E) w.val := rfl

variable [FiniteDimensional ℝ E]

/- Explicitly expose the parent instances of the existing canonical
operator norms on the original and restricted operator spaces. -/
local instance markedFullOperatorGroup : NormedAddCommGroup (E→L[ℝ]E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance markedFullOperatorSpace : NormedSpace ℝ (E→L[ℝ]E) :=
  ContinuousLinearMap.toNormedSpace
local instance markedSliceOperatorGroup : NormedAddCommGroup (W→L[ℝ]W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance markedSliceOperatorSpace : NormedSpace ℝ (W→L[ℝ]W) :=
  ContinuousLinearMap.toNormedSpace


private def actualMarkedSliceProjection : E→L[ℝ]W :=
  (W.projectionOnto (Classical.choose (Submodule.exists_isCompl W)) (Classical.choose_spec (Submodule.exists_isCompl W))).toContinuousLinearMap

private theorem actualMarkedSliceProjection_eq (w : W) :
    actualMarkedSliceProjection W w.val=w :=
  Submodule.projectionOnto_apply_left _ w

/-- Restriction of the ACTUAL invariant operator family is the
composition of fixed bounded linear operations. The auxiliary
projection has no effect on the original invariant slice, so
no invariant projection or extra smooth lift is assumed. -/
def actualMarkedSliceOperatorRead : (E→L[ℝ]E)→L[ℝ](W→L[ℝ]W) :=
  (ContinuousLinearMap.compL ℝ W E W (actualMarkedSliceProjection W)).comp
    ((ContinuousLinearMap.compL ℝ W E E).flip W.subtypeL)

theorem actualMarkedSliceOperatorRead_eq (h : H) :
    actualMarkedSliceOperatorRead W (R h).toContinuousLinearMap=
      (actualMarkedOriginalSliceRepresentation ψ p hp W hW h).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  change actualMarkedSliceProjection W (R h w.val)=Q h w
  exact actualMarkedSliceProjection_eq W (Q h w)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace H] [LieGroup 𝓘(ℝ,D) ∞ H]

/-- Actual full-H representation on the SAME marked transverse
W is C∞ in the genuine operator norm. This supplies the
smoothness needed for real native character rates. -/
theorem actualMarkedOriginalSliceOperator_contMDiff :
    ContMDiff IH 𝓘(ℝ,W→L[ℝ]W) ∞
      (fun h : H↦(actualMarkedOriginalSliceRepresentation ψ p hp W hW h).toContinuousLinearMap) := by
  have he : (fun h : H↦(actualMarkedOriginalSliceRepresentation ψ p hp W hW h).toContinuousLinearMap)=
    actualMarkedSliceOperatorRead W ∘ (fun h : H↦(R h).toContinuousLinearMap) :=
    funext (fun h↦(actualMarkedSliceOperatorRead_eq ψ p hp W hW h).symm)
  rw [he]
  have hA : ContMDiff 𝓘(ℝ,E→L[ℝ]E) 𝓘(ℝ,W→L[ℝ]W) ∞
      (actualMarkedSliceOperatorRead W : (E→L[ℝ]E)→(W→L[ℝ]W)) :=
    ContinuousLinearMap.contMDiff (actualMarkedSliceOperatorRead W)
  exact hA.comp (fixedTangentRepresentation_contMDiff ψ p hp)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace H] [LieGroup 𝓘(ℝ,D) ∞ H] in
theorem actualMarkedOriginalSlice_preserves_form (B : BilinForm ℝ E)
    (hB : ∀ (h : H)(x y : E), B (R h x) (R h y)=B x y)
    (h : H) (u v : W) :
    (B.restrict W) (actualMarkedOriginalSliceRepresentation ψ p hp W hW h u)
      (actualMarkedOriginalSliceRepresentation ψ p hp W hW h v)=(B.restrict W) u v :=
  hB h u.val v.val

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace H] [LieGroup 𝓘(ℝ,D) ∞ H] in
/-- Trivial action on the actual symplectic slice implies the
full original native tangent action is trivial when the true
orbit and paired dual summands are fixed. No weaker orbit-only
identity is substituted for this ambient identity. -/
theorem actualMarkedOriginalSlice_trivial_implies_ambient
    (B : BilinForm ℝ E) (U T : Submodule ℝ E)
    (hU : U⊔W=B.orthogonal U) (hUW : Disjoint U W) (hT : IsCompl T (B.orthogonal U))
    (h : H)
    (hUFix : ∀ x : U,R h x.val=x.val) (hTFix : ∀ x : T,R h x.val=x.val)
    (hWFix : ∀ w : W,actualMarkedOriginalSliceRepresentation ψ p hp W hW h w=w) :
    (R h).toContinuousLinearMap=ContinuousLinearMap.id ℝ E := by
  have hC := actualMarkedSymplecticSlice_isCompl B U W T hU hUW hT
  apply ContinuousLinearMap.ext
  intro x
  have hx : x∈U⊔(T⊔W) := hC.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  have hrW : R h w=w := congrArg Subtype.val (hWFix ⟨w,hw⟩)
  change R h (u+(t+w))=u+(t+w)
  rw [map_add,map_add,hUFix ⟨u,hu⟩,hTFix ⟨t,ht⟩,hrW]

end CannasHarness.Chapter28ActualMarkedOriginalSliceAction
