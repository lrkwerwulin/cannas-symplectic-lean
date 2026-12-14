import CannasHarness.Chapter30MarkedAffineCompactEquivariance
import Mathlib.GroupTheory.Perm.Sign

namespace Cannas.ActualCoisotropicAffine.Raw

open Set
open scoped ContDiff

section Literal

variable {E N₀ N₁ G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [CompleteSpace N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  (A : E → (E × N₀) ≃L[ℝ] (E × N₁)) (x₀ : E) (U : Set E)
  (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hA : ContDiffOn ℝ ∞ (fun x => (A x : E × N₀ →L[ℝ] E × N₁)) U)
  (hMark : ∀ x ∈ U, ∀ t : E, A x (t,0) = (t,0))
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)

example :
    HasFDerivAt (fun q : E × N₀ => (q.1,0) + A q.1 (0,q.2))
      (A x₀ : E × N₀ →L[ℝ] E × N₁) (x₀,0) :=
  markedAffineJet_hasFDerivAt_zero A x₀
    ((hA x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)) (hMark x₀ hx₀)

example (q : E × N₀) :
    (markedAffineJet A q).1 = q.1 + (A q.1 (0,q.2)).1 := rfl

example (ω₀ : E × N₀ → (E × N₀) [⋀^Fin 2]→L[ℝ] ℝ)
    (ω₁ : E × N₁ → (E × N₁) [⋀^Fin 2]→L[ℝ] ℝ)
    (hForm : (ω₁ (x₀,0)).compContinuousLinearMap (A x₀ : E × N₀ →L[ℝ] E × N₁) =
      ω₀ (x₀,0)) :
    (ω₁ (markedAffineJet A (x₀,0))).compContinuousLinearMap
      (fderiv ℝ (markedAffineJet A) (x₀,0)) = ω₀ (x₀,0) :=
  markedAffineJet_twoForm_pullback_zero A x₀ ((hA x₀ hx₀).contDiffAt (hU.mem_nhds hx₀))
    (hMark x₀ hx₀) ω₀ ω₁ hForm

example (S₀ : Set (E × N₀)) (S₁ : Set (E × N₁))
    (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁) (h₀ : (x₀,0) ∈ S₀) (h₁ : (x₀,0) ∈ S₁) :
    ∃ e : OpenPartialHomeomorph (E × N₀) (E × N₁),
      (x₀,0) ∈ e.source ∧ (x₀,0) ∈ e.target ∧
      (e : E × N₀ → E × N₁) = markedAffineJet A ∧
      e.source ⊆ ((Prod.fst : E × N₀ → E) ⁻¹' U) ∩ S₀ ∧ e.target ⊆ S₁ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  exists_markedAffine_open_realization A hU hA hMark hx₀ hS₀ hS₁ h₀ h₁

example (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη₀ : Continuous (fun q : G × N₀ => η₀ q.1 q.2))
    (hCov : ∀ (g : G) (x : E), x ∈ U → ρ g x ∈ U → ∀ w : E × N₀,
      A (ρ g x) (splitLinearRepresentation ρ η₀ g w) =
        splitLinearRepresentation ρ η₁ g (A x w))
    (hFix : ∀ g : G, ρ g x₀ = x₀)
    (S₀ : Set (E × N₀)) (S₁ : Set (E × N₁))
    (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁) (h₀ : (x₀,0) ∈ S₀) (h₁ : (x₀,0) ∈ S₁) :
    ∃ e : OpenPartialHomeomorph (E × N₀) (E × N₁),
      (x₀,0) ∈ e.source ∧ (x₀,0) ∈ e.target ∧
      (e : E × N₀ → E × N₁) = markedAffineJet A ∧
      e.source ⊆ ((Prod.fst : E × N₀ → E) ⁻¹' U) ∩ S₀ ∧ e.target ⊆ S₁ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ g : G, MapsTo (splitLinearRepresentation ρ η₀ g) e.source e.source) ∧
      (∀ g : G, MapsTo (splitLinearRepresentation ρ η₁ g) e.target e.target) ∧
      (∀ g : G, ∀ q ∈ e.source,
        e (splitLinearRepresentation ρ η₀ g q) = splitLinearRepresentation ρ η₁ g (e q)) ∧
      (∀ g : G, ∀ q ∈ e.target,
        e.symm (splitLinearRepresentation ρ η₁ g q) = splitLinearRepresentation ρ η₀ g (e.symm q)) :=
  exists_markedAffine_equivariant_open_realization ρ η₀ η₁ A hU hA hMark hρ hη₀ hCov hx₀ hFix hS₀ hS₁ h₀ h₁

end Literal

section ActualNontrivialFiniteAction

private abbrev Two := Equiv.Perm (Fin 2)
local instance : TopologicalSpace Two := ⊥
local instance : DiscreteTopology Two := ⟨rfl⟩

private noncomputable def sg : Two →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sg_apply (g : Two) (x : ℝ) : sg g x = (↑(↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private theorem sg_swap (x : ℝ) : sg (Equiv.swap (0 : Fin 2) 1) x = -x := by
  rw [sg_apply, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem sg_cont : Continuous (fun q : Two × ℝ => sg q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr fun g => (sg g).continuous

private abbrev Plane := ℝ × ℝ

private noncomputable def Sh : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private noncomputable def ShInv : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) - (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem shApply (p : Plane) : Sh p = (p.1+p.2,p.2) := rfl
private theorem shInvApply (p : Plane) : ShInv p = (p.1-p.2,p.2) := rfl

private noncomputable def shear (_ : ℝ) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.equivOfInverse Sh ShInv
    (fun p => by rw [shApply,shInvApply]; simp)
    (fun p => by rw [shInvApply,shApply]; simp)

private theorem shear_apply (x : ℝ) (p : Plane) : shear x p = (p.1+p.2,p.2) := rfl

private theorem shear_cov (g : Two) (x : ℝ) (w : Plane) :
    shear (sg g x) (splitLinearRepresentation sg sg g w) =
      splitLinearRepresentation sg sg g (shear x w) := by
  simp only [splitLinearRepresentation_apply, shear_apply, sg_apply, mul_add]

example : markedAffineJet shear ((1:ℝ),2) = (3,2) := by
  change ((1:ℝ),0) + shear 1 (0,2) = _
  rw [shear_apply]
  norm_num

example : splitLinearRepresentation sg sg (Equiv.swap (0 : Fin 2) 1) ((3:ℝ),2) = (-3,-2) := by
  rw [splitLinearRepresentation_apply,sg_swap,sg_swap]

example :
    ∃ e : OpenPartialHomeomorph Plane Plane, (0:Plane) ∈ e.source ∧ (0:Plane) ∈ e.target ∧
      ((e : Plane → Plane) = markedAffineJet shear) ∧
      (∀ p ∈ e.source, -p ∈ e.source ∧ e (-p) = -e p) ∧
      (∀ p ∈ e.target, -p ∈ e.target ∧ e.symm (-p) = -e.symm p) := by
  obtain ⟨e,h₀,h₁,he,_,_,_,_,hinv₀,hinv₁,hcov₀,hcov₁⟩ :=
    exists_markedAffine_equivariant_open_realization sg sg sg shear
      (U := univ) isOpen_univ (x₀ := 0)
      (contDiffOn_const (c := (shear 0 : Plane →L[ℝ] Plane)))
      (fun x _ t => by rw [shear_apply,add_zero])
      sg_cont sg_cont (fun g x _ _ w => shear_cov g x w) (mem_univ _)
      (fun g => map_zero (sg g)) (S₀ := univ) (S₁ := univ) isOpen_univ isOpen_univ
      (mem_univ _) (mem_univ _)
  let k : Two := Equiv.swap (0 : Fin 2) 1
  have hneg (p : Plane) : splitLinearRepresentation sg sg k p = -p := by
    change splitLinearRepresentation sg sg (Equiv.swap (0 : Fin 2) 1) p = -p
    rw [splitLinearRepresentation_apply,sg_swap,sg_swap]
    exact Prod.ext rfl rfl
  refine ⟨e,h₀,h₁,he,?_,?_⟩
  · intro p hp
    exact ⟨by simpa only [hneg] using hinv₀ k hp,by simpa only [hneg] using hcov₀ k p hp⟩
  · intro p hp
    exact ⟨by simpa only [hneg] using hinv₁ k hp,by simpa only [hneg] using hcov₁ k p hp⟩

end ActualNontrivialFiniteAction

#print axioms markedAffineJet_onZero
#print axioms markedAffineJet_contDiffOn
#print axioms markedAffineJet_hasFDerivAt_zero
#print axioms markedAffineJet_twoForm_pullback_zero
#print axioms exists_markedAffine_open_realization
#print axioms compactLinearInvariantCore_subset
#print axioms compactLinearInvariantCore_mapsTo
#print axioms compactLinearInvariantCore_isOpen
#print axioms splitLinearRepresentation_continuous
#print axioms markedAffineJet_equivariant
#print axioms exists_markedAffine_equivariant_open_realization
#print axioms sg_swap
#print axioms shear_cov

end Cannas.ActualCoisotropicAffine.Raw
