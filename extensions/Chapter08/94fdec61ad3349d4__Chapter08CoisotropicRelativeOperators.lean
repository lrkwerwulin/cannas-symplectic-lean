import CannasHarness.Chapter08CoisotropicRelativeAlgebra
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08CoisotropicRelativeOperators
open Ch08CoisotropicRelativeAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ E) := inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ E) := inferInstance
local instance opNorm : NormedAddCommGroup (E→L[ℝ]E) := inferInstance
local instance opSpace : NormedSpace ℝ (E→L[ℝ]E) := inferInstance
local instance pairNorm : NormedAddCommGroup (Pairing E) := inferInstance
local instance pairSpace : NormedSpace ℝ (Pairing E) := inferInstance

/-- Nondegeneracy, not a separately assumed equivalence, constructs the
actual continuous-linear inverse of a finite-dimensional pairing. -/
theorem pairing_isInvertible (A : Pairing E)
    (hA : ∀ u : E,(∀ v : E,A u v=0)→u=0) : A.IsInvertible := by
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    apply hA
    intro v
    exact congrArg (fun ξ : StrongDual ℝ E => ξ v) hu
  have hd : Module.finrank ℝ E = Module.finrank ℝ (StrongDual ℝ E) := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ E) := Subspace.dual_finrank_eq.symm
      _ = Module.finrank ℝ (StrongDual ℝ E) :=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  exact ⟨(A.toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv,rfl⟩

theorem relativeMap_isInvertible (A B : Pairing E) (P : E →L[ℝ] E) (T : Submodule ℝ E)
    (hAi : A.IsInvertible) (hBi : B.IsInvertible)
    (hAsk : ∀ u v : E,A u v = -A v u) (hBsk : ∀ u v : E,B u v = -B v u)
    (hP : ∀ x : E,P x∈T) (hPt : ∀ x∈T,P x=x)
    (hres : ∀ u∈T,∀ v∈T,A u v=B u v)
    (hco : ∀ u : E,(∀ v∈T,A u v=0)→u∈T) : (relativeMap A B P).IsInvertible := by
  have hi : Function.Injective (relativeMap A B P) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change relativeMap A B P x=0 at hx
    apply hAi.injective
    ext y
    have h := relativeMap_preserves A B P T hAi hBi hAsk hBsk hP hPt hres hco x y
    rw [hx,map_zero,zero_apply] at h
    simpa only [map_zero,zero_apply] using h.symm
  exact ⟨((relativeMap A B P).toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv,rfl⟩

def relativeEquiv (A B : Pairing E) (P : E →L[ℝ] E) (T : Submodule ℝ E)
    (hAi : A.IsInvertible) (hBi : B.IsInvertible)
    (hAsk : ∀ u v : E,A u v = -A v u) (hBsk : ∀ u v : E,B u v = -B v u)
    (hP : ∀ x : E,P x∈T) (hPt : ∀ x∈T,P x=x)
    (hres : ∀ u∈T,∀ v∈T,A u v=B u v)
    (hco : ∀ u : E,(∀ v∈T,A u v=0)→u∈T) : E≃L[ℝ]E :=
  Classical.choose (relativeMap_isInvertible A B P T hAi hBi hAsk hBsk hP hPt hres hco)

theorem relativeEquiv_map (A B : Pairing E) (P : E →L[ℝ] E) (T : Submodule ℝ E)
    (hAi : A.IsInvertible) (hBi : B.IsInvertible)
    (hAsk : ∀ u v : E,A u v = -A v u) (hBsk : ∀ u v : E,B u v = -B v u)
    (hP : ∀ x : E,P x∈T) (hPt : ∀ x∈T,P x=x)
    (hres : ∀ u∈T,∀ v∈T,A u v=B u v)
    (hco : ∀ u : E,(∀ v∈T,A u v=0)→u∈T) :
    (relativeEquiv A B P T hAi hBi hAsk hBsk hP hPt hres hco).toContinuousLinearMap = relativeMap A B P :=
  Classical.choose_spec (relativeMap_isInvertible A B P T hAi hBi hAsk hBsk hP hPt hres hco)

variable {D H X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D H} [TopologicalSpace X] [ChartedSpace H X]

theorem dualPre_smooth {P : X → E →L[ℝ] E} {x : X}
    (hP : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞ P x) :
    ContMDiffAt I 𝓘(ℝ,StrongDual ℝ E→L[ℝ]StrongDual ℝ E) ∞ (fun q => dualPre (P q)) x := by
  have h : ContDiff ℝ ∞ (fun Q : E→L[ℝ]E => dualPre Q) := by
    rw [← contDiffOn_univ]
    apply contDiffOn_clm_apply.mpr
    intro ξ
    apply contDiffOn_clm_apply.mpr
    intro v
    exact contDiffOn_const.clm_apply (contDiffOn_id.clm_apply contDiffOn_const)
  exact h.contMDiff.contMDiffAt.comp x hP

/-- Genuine parameter smoothness of the explicit relative map follows
only from smooth A,B,P and actual nondegeneracy at the base point. No
smooth choice of symplectic extensions is assumed. -/
theorem relativeMap_smooth {A B : X → Pairing E} {P : X → E→L[ℝ]E} {x : X}
    (hA : ContMDiffAt I 𝓘(ℝ,Pairing E) ∞ A x)
    (hB : ContMDiffAt I 𝓘(ℝ,Pairing E) ∞ B x)
    (hP : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞ P x)
    (hAi : (A x).IsInvertible) (hBi : (B x).IsInvertible) :
    ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞ (fun q => relativeMap (A q) (B q) (P q)) x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : FiniteDimensional ℝ (StrongDual ℝ E) := inferInstance
  letI : CompleteSpace (StrongDual ℝ E) := FiniteDimensional.complete ℝ _
  have hAi' := (hAi.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hA
  have hBi' := (hBi.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hB
  have hR : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun q => crossAdjust (A q) (B q) (P q)) x :=
    contMDiffAt_const.add (hBi'.clm_comp ((dualPre_smooth hP).clm_comp
      ((hA.sub hB).clm_comp (contMDiffAt_const.sub hP))))
  have hD : ContMDiffAt I 𝓘(ℝ,Pairing E) ∞
      (fun q => residual (A q) (B q) (P q)) x :=
    hA.sub ((dualPre_smooth hR).clm_comp (hB.clm_comp hR))
  have hC : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun q => halfCorrection (A q) (B q) (P q)) x := by
    have hc : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : X => (1/2:ℝ)) x := contMDiffAt_const
    apply (hc.smul (hAi'.clm_comp hD)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ => rfl)
  apply (hR.add hC).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)

#print axioms pairing_isInvertible
#print axioms relativeMap_isInvertible
#print axioms relativeEquiv_map
#print axioms dualPre_smooth
#print axioms relativeMap_smooth
end CannasHarness.Smooth.Ch08CoisotropicRelativeOperators
