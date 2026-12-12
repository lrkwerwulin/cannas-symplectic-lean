import CannasHarness.Chapter28ActualMarkedOriginalSliceAction
import CannasHarness.Chapter28ActualMarkedSymplecticFiber
import CannasHarness.Chapter28ActualBochnerParameterAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedFullFiberAction
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Chapter28ActualMarkedSymplecticFiber
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualBochnerParameterAction

variable {D V E H M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [ChartedSpace D H]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D H E M) (p : M) (hp : ∀ h:H,ψ.action h p=p)
  (W T : Submodule ℝ E)
  (hW : ∀ (h:H)(w:W),fixedTangentRepresentation ψ p hp h w.val∈W)
  (hTF : ∀ (h:H)(t:T),fixedTangentRepresentation ψ p hp h t.val=t.val)

include hW hTF in
omit [FiniteDimensional ℝ E] in
/-- The whole original transverse parameter space is invariant under
the actual native derivative, including its original fixed dual slot. -/
theorem actualMarkedFullFiber_invariant (h : H) (y : (T⊔W:Submodule ℝ E)) :
    fixedTangentRepresentation ψ p hp h y.val∈T⊔W := by
  obtain ⟨t,ht,w,hw,he⟩ := Submodule.mem_sup.mp y.property
  rw [←he,map_add,hTF h ⟨t,ht⟩]
  exact Submodule.mem_sup.mpr ⟨t,ht,fixedTangentRepresentation ψ p hp h w,hW h ⟨w,hw⟩,rfl⟩

local notation "ρY" => (actualMarkedOriginalSliceRepresentation ψ p hp (T⊔W)
  (actualMarkedFullFiber_invariant ψ p hp W T hW hTF))
local notation "ρW" => (actualMarkedOriginalSliceRepresentation ψ p hp W hW)

variable (O : V→L[ℝ]E) (hO : Injective O) (B : BilinForm ℝ E) (hn : B.Nondegenerate)
  (hT : IsCompl T (B.orthogonal O.toLinearMap.range)) (hDis : Disjoint T W)

include hW hTF in
/-- The exact original signed pairing coordinates intertwine the
WHOLE native derivative with the trivial dual action and the true
original slice action, without independently choosing a linear model. -/
theorem actualMarkedFullFiber_action (h : H) (x : (V→L[ℝ]ℝ)×W) :
    ρY h (actualMarkedFiberEquiv O hO B hn W T hT hDis x)=
      actualMarkedFiberEquiv O hO B hn W T hT hDis (x.1,ρW h x.2) := by
  apply Subtype.ext
  rw [actualMarkedOriginalSliceRepresentation_val,actualMarkedFiberEquiv_value,
    actualMarkedFiberEquiv_value,map_add]
  let t := (actualMarkedCotangentEquiv O hO B hn T hT).symm x.1
  change fixedTangentRepresentation ψ p hp h t.val+fixedTangentRepresentation ψ p hp h x.2.val=
    t.val+(ρW h x.2).val
  rw [hTF h t,actualMarkedOriginalSliceRepresentation_val]
  rfl

variable (c : OpenPartialHomeomorph M E)
  (hC : ActualBochnerParameterCompatible ψ p hp (T⊔W) c)

include hW hTF in
omit [FiniteDimensional ℝ E] in
/-- The exact Bochner tube restriction uses this same actual linear
representation, not a separate action chosen for comparison. -/
theorem actualMarkedFullFiber_agrees_Bochner (h:H) (u:actualBochnerSliceOpen (T⊔W) c) :
    letI := actualBochnerParameterMulAction ψ p hp (T⊔W) c hC
    (h•u).val=ρY h u.val := by
  letI := actualBochnerParameterMulAction ψ p hp (T⊔W) c hC
  apply Subtype.ext
  rw [actualBochnerParameter_coordinates ψ p hp (T⊔W) c hC,
    actualMarkedOriginalSliceRepresentation_val]
  rfl

variable [LieGroup 𝓘(ℝ,D) ∞ H] [CompactSpace H] [IsManifold 𝓘(ℝ,E) ∞ M]

include hW hTF in
/-- Actual representation is continuous in continuous-operator norm;
this is the exact hypothesis required in the common convex tube. -/
theorem actualMarkedFullFiber_operatorContinuous :
    Continuous (fun h : H↦(ρY h).toContinuousLinearMap) :=
  (actualMarkedOriginalSliceOperator_contMDiff ψ p hp (T⊔W)
    (actualMarkedFullFiber_invariant ψ p hp W T hW hTF)).continuous

end CannasHarness.Chapter28ActualMarkedFullFiberAction
