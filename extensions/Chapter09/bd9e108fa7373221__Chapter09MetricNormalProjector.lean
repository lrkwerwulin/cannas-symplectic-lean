import CannasHarness.Chapter09NormalCoordinateSolver
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09MetricNormalProjector
open Ch09NormalCoordinateSolver
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def gram (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) : F→L[ℝ]StrongDual ℝ F :=
  (pair G A).comp A

/-- True positive Gram inversion, with no symplectic or half-dimension assumption. -/
theorem gram_isInvertible (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) : (gram G A).IsInvertible := by
  have hi : Function.Injective (gram G A) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro u hu
    change u=0
    by_contra hn
    have hAu : A u≠0 := fun hz=>hn (hA (hz.trans A.map_zero.symm))
    have hz := congrArg (fun ξ : StrongDual ℝ F=>ξ u) hu
    change G (A u) (A u)=0 at hz
    exact (hG (A u) hAu).ne' hz
  have hd : Module.finrank ℝ F=Module.finrank ℝ (StrongDual ℝ F) := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ F) := (Subspace.dual_finrank_eq).symm
      _ = _ := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq
  let e := ((gram G A).toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

def tangentPart (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) : E→L[ℝ]F :=
  (gram G A).inverse.comp (pair G A)

def normalProj (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) : E→L[ℝ]E :=
  ContinuousLinearMap.id ℝ E-A.comp (tangentPart G A)

omit [FiniteDimensional ℝ F] in
theorem normalProj_apply (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) (v : E) :
    normalProj G A v=v-A (tangentPart G A v) := rfl

theorem tangentPart_apply_tangent (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) (u : F) :
    tangentPart G A (A u)=u :=
  (gram_isInvertible G A hG hA).inverse_apply_self u

theorem normalProj_tangent (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) (u : F) :
    normalProj G A (A u)=0 := by
  rw [normalProj_apply,tangentPart_apply_tangent G A hG hA,sub_self]

/-- The actual projected vector satisfies every original orthogonality equation. -/
theorem normalProj_normal (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) (v : E) (u : F) :
    G (normalProj G A v) (A u)=0 := by
  have hz := congrArg (fun ξ : StrongDual ℝ F=>ξ u)
    ((gram_isInvertible G A hG hA).self_apply_inverse (pair G A v))
  change G (A (tangentPart G A v)) (A u)=G v (A u) at hz
  rw [normalProj_apply,map_sub,sub_apply,hz,sub_self]

omit [FiniteDimensional ℝ F] in
theorem normalProj_of_normal (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E) (v : E)
    (hv : ∀ u : F,G v (A u)=0) : normalProj G A v=v := by
  have h : pair G A v=0 := by
    ext u
    exact hv u
  rw [normalProj_apply]
  change v-A ((gram G A).inverse (pair G A v))=v
  rw [h,map_zero,map_zero,sub_zero]

theorem normalProj_idempotent (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) (v : E) :
    normalProj G A (normalProj G A v)=normalProj G A v :=
  normalProj_of_normal G A _ (normalProj_normal G A hG hA v)

theorem normalProj_range_eq_ker_pair (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) :
    (normalProj G A).toLinearMap.range=(pair G A).toLinearMap.ker := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    ext a
    exact normalProj_normal G A hG hA u a
  · intro hv
    refine ⟨v,normalProj_of_normal G A v ?_⟩
    intro u
    exact congrArg (fun ξ : StrongDual ℝ F=>ξ u) hv

theorem normalProj_ker_eq_tangent_range (G : E→L[ℝ]StrongDual ℝ E) (A : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hA : Function.Injective A) :
    (normalProj G A).toLinearMap.ker=A.toLinearMap.range := by
  ext v
  constructor
  · intro hv
    refine ⟨tangentPart G A v,?_⟩
    have he : v-A (tangentPart G A v)=0 := hv
    exact (sub_eq_zero.mp he).symm
  · rintro ⟨u,rfl⟩
    exact normalProj_tangent G A hG hA u

variable [FiniteDimensional ℝ E]
variable {D H X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D H}
  [TopologicalSpace X] [ChartedSpace H X]

/-- Smoothness of the true normal projector is derived from positive
Gram inversion, not supplied as a smooth-projection hypothesis. -/
theorem normalProj_contMDiffAt {G : X→E→L[ℝ]StrongDual ℝ E} {A : X→F→L[ℝ]E} {p : X}
    (hGs : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]StrongDual ℝ E) ∞ G p)
    (hAs : ContMDiffAt I 𝓘(ℝ,F→L[ℝ]E) ∞ A p)
    (hG : ∀ v : E,v≠0→0<G p v v) (hA : Function.Injective (A p)) :
    ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞ (fun q=>normalProj (G q) (A q)) p := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hp : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]StrongDual ℝ F) ∞ (fun q=>pair (G q) (A q)) p := by
    have hcomp : ContDiff ℝ ∞
        (fun z : (E→L[ℝ]StrongDual ℝ E)×(F→L[ℝ]E)=>pair z.1 z.2) := by
      rw [← contDiffOn_univ]
      apply contDiffOn_clm_apply.mpr
      intro v
      apply contDiffOn_clm_apply.mpr
      intro u
      exact (contDiffOn_fst.clm_apply contDiffOn_const).clm_apply
        (contDiffOn_snd.clm_apply contDiffOn_const)
    exact hcomp.contMDiff.contMDiffAt.comp p (hGs.prodMk_space hAs)
  have hgram := hp.clm_comp hAs
  have hinv := ((gram_isInvertible (G p) (A p) hG hA).contDiffAt_map_inverse
    (n := ∞)).contMDiffAt.comp p hgram
  exact contMDiffAt_const.sub (hAs.clm_comp (hinv.clm_comp hp))

#print axioms gram_isInvertible
#print axioms normalProj_apply
#print axioms tangentPart_apply_tangent
#print axioms normalProj_tangent
#print axioms normalProj_normal
#print axioms normalProj_of_normal
#print axioms normalProj_idempotent
#print axioms normalProj_range_eq_ker_pair
#print axioms normalProj_ker_eq_tangent_range
#print axioms normalProj_contMDiffAt
end CannasHarness.Smooth.Ch09MetricNormalProjector
