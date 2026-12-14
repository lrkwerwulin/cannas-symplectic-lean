import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The actual tangent bundle restricted by a common smooth
marking, with the true pullback manifold structure rather than
the product topology on coordinate pairs. Its smooth maps are
identified by simultaneous smoothness of projection and ambient
lift. In this structure the derivative of the marking really is
a smooth bundle map. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IM M

abbrev ActualMarkedTangentBundle (i : C^∞⟮IZ,Z;IM,M⟯) :=
  Bundle.TotalSpace E ((i : Z→M) *ᵖ (TangentSpace IM))

def actualMarkedTangentLift (i : C^∞⟮IZ,Z;IM,M⟯) : ActualMarkedTangentBundle i→TM :=
  Bundle.Pullback.lift (i : Z→M)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Intrinsic smoothness criterion in the original pullback bundle;
the exact ambient chart is transported by its actual pullback
trivialization. No globally constant tangent-space chart is used. -/
theorem actual_markedTangentPullback_contMDiff_iff
    {A V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace A] [ChartedSpace H A]
    (IA : ModelWithCorners ℝ V H) (i : C^∞⟮IZ,Z;IM,M⟯) (f : A→ActualMarkedTangentBundle i) :
    ContMDiff IA ((IZ).prod IM) ∞ f ↔
      ContMDiff IA IZ ∞ (fun x ↦ (f x).proj) ∧
      ContMDiff IA (IM).tangent ∞ (actualMarkedTangentLift i ∘ f) := by
  let e (x : A) := trivializationAt E (TangentSpace IM) (i (f x).proj)
  have he (x : A) : (actualMarkedTangentLift i ∘ f) x ∈ (e x).source :=
    (e x).mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IM) (i (f x).proj))
  have hp (x : A) : f x ∈ ((e x).pullback i).source := he x
  have hAtlas (x : A) : MemTrivializationAtlas ((e x).pullback i) :=
    ⟨⟨e x,⟨FiberBundle.trivialization_mem_atlas E (TangentSpace IM) (i (f x).proj)⟩,rfl⟩⟩
  constructor
  · intro h
    have H : ContMDiff IA IZ ∞ (fun x ↦ (f x).proj) :=
      (Bundle.contMDiff_proj ((i : Z→M) *ᵖ (TangentSpace IM))).comp h
    refine ⟨H,fun x ↦ ?_⟩
    letI := hAtlas x
    apply ((e x).contMDiffAt_iff (he x)).2
    exact ⟨i.contMDiff.contMDiffAt.comp x (H x),(((e x).pullback i).contMDiffAt_iff (hp x)).1 (h x) |>.2⟩
  · rintro ⟨H,K⟩ x
    letI := hAtlas x
    exact (((e x).pullback i).contMDiffAt_iff (hp x)).2
      ⟨H x,((e x).contMDiffAt_iff (he x)).1 (K x) |>.2⟩

theorem actual_markedTangentLift_contMDiff (i : C^∞⟮IZ,Z;IM,M⟯) :
    ContMDiff ((IZ).prod IM) (IM).tangent ∞ (actualMarkedTangentLift i) :=
  ((actual_markedTangentPullback_contMDiff_iff ((IZ).prod IM) i id).1 contMDiff_id).2

local notation "TZ" => TangentBundle IZ Z

/-- The genuine derivative of the original marking as a total-space
map into the actual marked pullback tangent bundle. -/
def actualMarkedTangentDerivative (i : C^∞⟮IZ,Z;IM,M⟯) (t : TZ) : ActualMarkedTangentBundle i :=
  ⟨t.proj,(tangentMap IZ IM i t).2⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_markedTangentDerivative_fibre (i : C^∞⟮IZ,Z;IM,M⟯) (z : Z) (v : W) :
    actualMarkedTangentDerivative i ⟨z,v⟩ =
      ⟨z,(mfderiv IZ IM i z : W→L[ℝ]E) v⟩ := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_markedTangentDerivative_lift (i : C^∞⟮IZ,Z;IM,M⟯) (t : TZ) :
    actualMarkedTangentLift i (actualMarkedTangentDerivative i t) =
      tangentMap IZ IM i t := rfl

variable [IsManifold 𝓘(ℝ,W) ∞ Z]

theorem actual_markedTangentBundle_isManifold (i : C^∞⟮IZ,Z;IM,M⟯) :
    IsManifold ((IZ).prod IM) ∞ (ActualMarkedTangentBundle i) := inferInstance

theorem actual_markedTangentDerivative_contMDiff (i : C^∞⟮IZ,Z;IM,M⟯) :
    ContMDiff (IZ).tangent ((IZ).prod IM) ∞ (actualMarkedTangentDerivative i) := by
  apply (actual_markedTangentPullback_contMDiff_iff (IZ).tangent i (actualMarkedTangentDerivative i)).2
  refine ⟨Bundle.contMDiff_proj (TangentSpace IZ),?_⟩
  exact i.contMDiff.contMDiff_tangentMap (by simp)

#print axioms actual_markedTangentPullback_contMDiff_iff
#print axioms actual_markedTangentLift_contMDiff
#print axioms actual_markedTangentDerivative_fibre
#print axioms actual_markedTangentBundle_isManifold
#print axioms actual_markedTangentDerivative_contMDiff
end CannasHarness.Smooth.Ch30ActualMarkedBundles
