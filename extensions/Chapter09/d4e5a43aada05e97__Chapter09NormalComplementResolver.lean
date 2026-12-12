import CannasHarness.Chapter09MetricNormalProjector
import Mathlib.LinearAlgebra.Projection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalComplementResolver
open Ch09MetricNormalProjector Ch09NormalCoordinateSolver
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def normalKernel (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) : Submodule ℝ E :=
  (pair G A).toLinearMap.ker

omit [FiniteDimensional ℝ E] in
/-- True tangent/metric-normal complement in arbitrary codimension. -/
theorem tangent_normal_isCompl (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) :
    IsCompl A.toLinearMap.range (normalKernel G A) := by
  apply isCompl_iff.mpr
  constructor
  · apply Submodule.disjoint_def.mpr
    intro v hv hn
    obtain ⟨u,rfl⟩ := hv
    have hz : gram G A u=0 := hn
    exact congrArg A ((gram_isInvertible G A hG hA).injective (hz.trans (map_zero _).symm)) |>.trans (map_zero _)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro v _
    apply Submodule.mem_sup.mpr
    refine ⟨A (tangentPart G A v),⟨tangentPart G A v,rfl⟩,normalProj G A v,?_,?_⟩
    · ext u
      exact normalProj_normal G A hG hA v u
    · rw [normalProj_apply,add_sub_cancel]

def splitEquiv (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) :
    (F×normalKernel G A)≃L[ℝ]E :=
  (((LinearEquiv.ofInjective A.toLinearMap hA).prodCongr
    (LinearEquiv.refl ℝ (normalKernel G A))).trans
      (Submodule.prodEquivOfIsCompl A.toLinearMap.range (normalKernel G A)
        (tangent_normal_isCompl G A hG hA))).toContinuousLinearEquiv

theorem splitEquiv_apply (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A)
    (z : F×normalKernel G A) : splitEquiv G A hG hA z=A z.1+(z.2:E) := rfl

def block (C : Submodule ℝ E) (A : F→L[ℝ]E) : (F×C)→L[ℝ]E :=
  A.coprod C.subtypeL

def coefficient (C : Submodule ℝ E) (A : F→L[ℝ]E) : E→L[ℝ]C :=
  (ContinuousLinearMap.snd ℝ F C).comp (block C A).inverse

/-- Smoothly varying normal lift from a FIXED complement; the inverse
coefficient map is built from an actual invertible full block. -/
def lift (C : Submodule ℝ E) (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) : C→L[ℝ]E :=
  (normalProj G A).comp C.subtypeL

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem coefficient_lift (C : Submodule ℝ E) (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hB : (block C A).IsInvertible) (c : C) :
    coefficient C A (lift C G A c)=c := by
  have h1 : (block C A).inverse (A (tangentPart G A (c:E)))=(tangentPart G A (c:E),0) := by
    have h := hB.inverse_apply_self (tangentPart G A (c:E),(0:C))
    change (block C A).inverse (A (tangentPart G A (c:E))+(0:E))=_ at h
    rw [add_zero] at h
    exact h
  have h2 : (block C A).inverse (c:E)=(0,c) := by
    have h := hB.inverse_apply_self ((0:F),c)
    change (block C A).inverse (A (0:F)+(c:E))=_ at h
    rw [A.map_zero,zero_add] at h
    exact h
  change ((block C A).inverse (normalProj G A (c:E))).2=c
  rw [normalProj_apply,map_sub,h2,h1]
  simp only [Prod.snd_sub,sub_zero]

omit [FiniteDimensional ℝ E] in
theorem lift_coefficient_of_normal (C : Submodule ℝ E) (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A)
    (hB : (block C A).IsInvertible) (v : E)
    (hv : ∀ u : F,G v (A u)=0) : lift C G A (coefficient C A v)=v := by
  let z := (block C A).inverse v
  have hz : A z.1+(z.2:E)=v := hB.self_apply_inverse v
  have h := congrArg (normalProj G A) hz
  rw [map_add,normalProj_tangent G A hG hA,zero_add,normalProj_of_normal G A v hv] at h
  exact h



/-- Actual linear fiber equivalence onto the metric-normal kernel;
both inverse directions were proved from the original Gram data. -/
def liftEquiv (C : Submodule ℝ E) (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A)
    (hB : (block C A).IsInvertible) : C≃L[ℝ]normalKernel G A :=
  ({ toFun := fun c=>⟨lift C G A c,by
        ext u
        exact normalProj_normal G A hG hA (c:E) u⟩
     invFun := fun v=>coefficient C A v.1
     left_inv := coefficient_lift C G A hB
     right_inv := fun v=>Subtype.ext (lift_coefficient_of_normal C G A hG hA hB v.1
       (fun u=>congrArg (fun ξ : StrongDual ℝ F=>ξ u) v.2))
     map_add' := fun c d=>Subtype.ext ((lift C G A).map_add c d)
     map_smul' := fun t c=>Subtype.ext ((lift C G A).map_smul t c) } :
    C≃ₗ[ℝ]normalKernel G A).toContinuousLinearEquiv

theorem liftEquiv_apply (C : Submodule ℝ E) (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A)
    (hB : (block C A).IsInvertible) (c : C) :
    (liftEquiv C G A hG hA hB c).1=lift C G A c := rfl

theorem liftEquiv_symm_apply (C : Submodule ℝ E) (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A)
    (hB : (block C A).IsInvertible) (v : normalKernel G A) :
    (liftEquiv C G A hG hA hB).symm v=coefficient C A v.1 := rfl
variable {D H X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D H}
  [TopologicalSpace X] [ChartedSpace H X]

theorem coefficient_contMDiffAt (C : Submodule ℝ E) {A : X→F→L[ℝ]E} {p : X}
    (hA : ContMDiffAt I 𝓘(ℝ,F→L[ℝ]E) ∞ A p) (hB : (block C (A p)).IsInvertible) :
    ContMDiffAt I 𝓘(ℝ,E→L[ℝ]C) ∞ (fun q=>coefficient C (A q)) p := by
  letI : CompleteSpace (F×C) := FiniteDimensional.complete ℝ (F×C)
  have hmap : ContDiff ℝ ∞ (fun B : F→L[ℝ]E=>block C B) := by
    rw [← contDiffOn_univ]
    apply contDiffOn_clm_apply.mpr
    intro z
    exact (contDiffOn_id.clm_apply contDiffOn_const).add contDiffOn_const
  have hblock : ContMDiffAt I 𝓘(ℝ,(F×C)→L[ℝ]E) ∞ (fun q=>block C (A q)) p :=
    hmap.contMDiff.contMDiffAt.comp p hA
  have hinv := (hB.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp p hblock
  exact contMDiffAt_const.clm_comp hinv

theorem lift_contMDiffAt (C : Submodule ℝ E)
    {G : X→E→L[ℝ]StrongDual ℝ E} {A : X→F→L[ℝ]E} {p : X}
    (hGs : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]StrongDual ℝ E) ∞ G p)
    (hAs : ContMDiffAt I 𝓘(ℝ,F→L[ℝ]E) ∞ A p)
    (hG : ∀ v : E,v≠0→0<G p v v) (hA : Function.Injective (A p)) :
    ContMDiffAt I 𝓘(ℝ,C→L[ℝ]E) ∞ (fun q=>lift C (G q) (A q)) p :=
  (normalProj_contMDiffAt hGs hAs hG hA).clm_comp contMDiffAt_const

#print axioms liftEquiv_apply
#print axioms liftEquiv_symm_apply
#print axioms tangent_normal_isCompl
#print axioms splitEquiv_apply
#print axioms coefficient_lift
#print axioms lift_coefficient_of_normal
#print axioms coefficient_contMDiffAt
#print axioms lift_contMDiffAt
end CannasHarness.Smooth.Ch09NormalComplementResolver
