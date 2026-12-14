import CannasHarness.Chapter30ActualParametricFixedFibreJet
import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.NativeStabilizerTangent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Restrict the true ambient action to its literal stabilizer as a
topological subgroup. Old tangent group laws are reused unchanged.
The new joint continuity and the smooth lift use the actual ambient
tangent-fibre extension, not an atlas on the closed subgroup. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFixedFibreJet

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)

/-- The literal original left action, only repackaged for the old
native stabilizer derivative theorem. -/
@[implicit_reducible] def actualBookActionMulAction (a : SmoothAction D G E M) : MulAction G M where
  smul := a.action
  one_smul := a.one
  mul_smul := a.mul

def actualBookStabilizerCast (a : SmoothAction D G E M) (p : M) :
    letI : MulAction G M := actualBookActionMulAction a
    a.stabilizer p →* MulAction.stabilizer G p := by
  letI : MulAction G M := actualBookActionMulAction a
  exact
    { toFun := fun g ↦ ⟨g.val,g.property⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }

theorem actual_bookActionSlice_contMDiff (a : SmoothAction D G E M) (g : G) :
    ContMDiff IM IM ∞ (a.action g) :=
  a.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- The original stabilizer is closed, from the actual continuous
orbit map into the underlying Hausdorff manifold. -/
theorem actual_bookStabilizer_isClosed [T2Space M] (a : SmoothAction D G E M) (p : M) :
    IsClosed ((a.stabilizer p : Subgroup G) : Set G) := by
  change IsClosed {g : G | a.action g p = p}
  have hf : ContMDiff IG IM ∞ (fun g : G ↦ a.action g p) :=
    a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  exact isClosed_eq hf.continuous continuous_const

theorem actual_bookStabilizer_compact [T2Space M] [CompactSpace G]
    (a : SmoothAction D G E M) (p : M) : IsCompact ((a.stabilizer p : Subgroup G) : Set G) :=
  (actual_bookStabilizer_isClosed a p).isCompact

variable [FiniteDimensional ℝ E]

/-- The actual continuous-linear representation on the original
fibre, using the archived native derivative homomorphism. -/
def actualBookStabilizerFibreRep (a : SmoothAction D G E M) (p : M) :
    a.stabilizer p →* (E ≃L[ℝ] E) := by
  letI : MulAction G M := actualBookActionMulAction a
  let S : a.stabilizer p →* MulAction.stabilizer G p := actualBookStabilizerCast a p
  have hd (g : MulAction.stabilizer G p) : MDifferentiableAt IM IM (fun x : M ↦ g.val • x) p :=
    (actual_bookActionSlice_contMDiff a g.val).mdifferentiableAt (by simp)
  let ρ : a.stabilizer p →* (E≃ₗ[ℝ]E) :=
    (CannasHarness.NativeStabilizerTangent.tangentRepresentation IM p hd).comp S
  exact
    { toFun := fun g ↦ (ρ g).toContinuousLinearEquiv
      map_one' := by
        ext v
        exact DFunLike.congr_fun ρ.map_one v
      map_mul' := by
        intro g h
        ext v
        exact DFunLike.congr_fun (ρ.map_mul g h) v }

theorem actual_bookStabilizerFibreRep_apply (a : SmoothAction D G E M) (p : M)
    (g : a.stabilizer p) (v : E) :
    actualBookStabilizerFibreRep a p g v =
      (mfderiv IM IM (a.action g.val) p : E→L[ℝ]E) v := rfl

variable [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Joint continuity on the **actual topological stabilizer**,
with no assumption that all ambient group elements fix p. -/
theorem actual_bookStabilizerFibreRep_continuous (a : SmoothAction D G E M) (p : M) :
    Continuous (fun q : a.stabilizer p × E ↦ actualBookStabilizerFibreRep a p q.1 q.2) := by
  simpa only [actual_bookStabilizerFibreRep_apply] using
    actual_fixedParametricFibreJet_continuous
      (fun x : G×M ↦ a.action x.1 x.2) a.smooth p
      (Subtype.val : a.stabilizer p→G) continuous_subtype_val (fun g ↦ g.property)

/-- A genuine smooth parametrization in the ambient group gives
a jointly smooth fibre action, without claiming a subgroup atlas
was constructed. -/
theorem actual_bookStabilizerFibreRep_contMDiff_of_parameter {K V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K] [ChartedSpace V K]
    (a : SmoothAction D G E M) (p : M) (i : K→a.stabilizer p)
    (hi : ContMDiff 𝓘(ℝ,V) IG ∞ (fun k ↦ (i k).val)) :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,V) IM) IM ∞
      (fun q : K×E ↦ actualBookStabilizerFibreRep a p (i q.1) q.2) := by
  simpa only [actual_bookStabilizerFibreRep_apply] using
    actual_fixedParametricFibreJet_contMDiff
      (fun x : G×M ↦ a.action x.1 x.2) a.smooth p (fun k ↦ (i k).val) hi
      (fun k ↦ (i k).property)

#print axioms actual_bookStabilizer_compact
#print axioms actual_bookStabilizerFibreRep_apply
#print axioms actual_bookStabilizerFibreRep_continuous
#print axioms actual_bookStabilizerFibreRep_contMDiff_of_parameter
end CannasHarness.Smooth.Ch30ActualFixedFibreJet
