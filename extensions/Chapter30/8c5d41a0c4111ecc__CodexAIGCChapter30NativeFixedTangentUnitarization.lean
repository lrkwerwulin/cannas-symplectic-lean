import CannasHarness.CodexAIGCChapter30NativeIFTDisjointLocalization
import Mathlib.Algebra.Module.ULift

/-! Unitarize the actual fixed-point tangent representation without
changing the original manifold's model or its topology. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped ContDiff Manifold Topology InnerProductSpace
open Module Set Filter
open CannasHarness.Smooth.Ch30CartanPrincipal
open ContinuousLinearMap

namespace CannasHarness.Smooth.NativeCartanExcision

private def HaarAuxiliarySpace (E : Type*) := ULift.{0} E

private instance haarAuxiliarySpace_addCommGroup (E : Type*) [AddCommGroup E] :
    AddCommGroup (HaarAuxiliarySpace E) := inferInstanceAs (AddCommGroup (ULift.{0} E))

private instance haarAuxiliarySpace_module (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Module ℝ (HaarAuxiliarySpace E) := inferInstanceAs (Module ℝ (ULift.{0} E))

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {a : NativeCircleAction E M} {p : M}

/-- Carry the actual averaged invariant scalar product into the
original model's inner product by a true invertible linear map. The
temporary copied space is used only for linear algebra. -/
theorem exists_tangentHaarInnerFactor (hp : p ∈ a.fixedLocus) :
    ∃ T : E ≃L[ℝ] E, ∀ v w : E,
      ⟪T v,T w⟫_ℝ = circleTangentHaarInner a p v w := by
  let X := HaarAuxiliarySpace E
  let J : X ≃ₗ[ℝ] E := ULift.moduleEquiv
  let c : InnerProductSpace.Core ℝ X :=
    { inner := fun x y => circleTangentHaarInner a p (J x) (J y)
      conj_inner_symm := fun x y => (circleTangentHaarInnerCore a hp).conj_inner_symm (J x) (J y)
      re_inner_nonneg := fun x => (circleTangentHaarInnerCore a hp).re_inner_nonneg (J x)
      add_left := by
        intro x y z
        rw [map_add]
        exact (circleTangentHaarInnerCore a hp).add_left (J x) (J y) (J z)
      smul_left := by
        intro x y r
        change circleTangentHaarInner a p (J (r • x)) (J y) = _
        rw [map_smul]
        exact (circleTangentHaarInnerCore a hp).smul_left (J x) (J y) r
      definite := fun x hx => J.map_eq_zero_iff.mp ((circleTangentHaarInnerCore a hp).definite (J x) hx) }
  letI : InnerProductSpace.Core ℝ X := c
  letI : NormedAddCommGroup X := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ X := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ X)
  letI : FiniteDimensional ℝ X := FiniteDimensional.of_injective J.toLinearMap J.injective
  let B := stdOrthonormalBasis ℝ X
  let D := (stdOrthonormalBasis ℝ E).reindex (finCongr J.finrank_eq.symm)
  let T : E ≃ₗ[ℝ] E := J.symm.trans (B.repr.toLinearEquiv.trans D.repr.symm.toLinearEquiv)
  refine ⟨T.toContinuousLinearEquiv,fun v w => ?_⟩
  change ⟪D.repr.symm (B.repr (J.symm v)),D.repr.symm (B.repr (J.symm w))⟫_ℝ = _
  rw [D.repr.symm.inner_map_map,B.repr.inner_map_map]
  change circleTangentHaarInner a p (J (J.symm v)) (J (J.symm w)) = _
  rw [J.apply_symm_apply,J.apply_symm_apply]

/-- The actual fixed-point linear circle action conjugated by a true
linear equivalence, on the original vector model viewed as a manifold. -/
def conjugatedFixedTangentAction (hp : p ∈ a.fixedLocus) (T : E ≃L[ℝ] E) :
    NativeCircleAction E E where
  act := fun g v => T (a.translateD g p (T.symm v))
  unit := by
    intro x
    rw [fixedPoint_tangent_unit a p]
    exact T.apply_symm_apply x
  mul := by
    intro g h x
    rw [T.symm_apply_apply,fixedPoint_tangent_mul a hp g h]
    rfl
  smooth := by
    have hρ : ContMDiff ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,E →L[ℝ] E) ∞
        (fun z : Circle × E => a.translateD z.1 p) :=
      (fixedPoint_tangent_contMDiff a hp).comp contMDiff_fst
    exact T.contDiff.contMDiff.comp (hρ.clm_apply (T.symm.contDiff.contMDiff.comp contMDiff_snd))

omit [FiniteDimensional ℝ E] in
theorem conjugatedFixedTangent_translateD (hp : p ∈ a.fixedLocus)
    (T : E ≃L[ℝ] E) (g : Circle) (v w : E) :
    (conjugatedFixedTangentAction hp T).translateD g v w =
      T (a.translateD g p (T.symm w)) := by
  let L : E →L[ℝ] E := T.toContinuousLinearMap.comp
    ((a.translateD g p).comp T.symm.toContinuousLinearMap)
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) L v) w = _
  rw [mfderiv_eq_fderiv,L.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem conjugatedFixedTangent_orthogonal (hp : p ∈ a.fixedLocus) (T : E ≃L[ℝ] E)
    (hT : ∀ v w : E, ⟪T v,T w⟫_ℝ = circleTangentHaarInner a p v w)
    (g : Circle) (v w : E) :
    ⟪(conjugatedFixedTangentAction hp T).translateD g 0 v,
      (conjugatedFixedTangentAction hp T).translateD g 0 w⟫_ℝ = ⟪v,w⟫_ℝ := by
  rw [conjugatedFixedTangent_translateD hp T,conjugatedFixedTangent_translateD hp T,hT,
    circleTangentHaarInner_invariant a hp]
  rw [← hT,T.apply_symm_apply,T.apply_symm_apply]

end CannasHarness.Smooth.NativeCartanExcision
