import CannasHarness.Chapter28ActualCompactMomentSaturation
import CannasHarness.Chapter28ActualMarkedMoserEndpointLocalization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeTwoSidedMomentSaturation
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Chapter28ActualMarkedMoserEndpointLocalization

variable {E F M N V G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [CompactSpace N] [TopologicalSpace V] [T2Space V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Obtain the exact same open moment window on BOTH original
manifolds, preserving the literal partial diffeomorphism and
symplectic pullback. This does not presume the original chart was
already moment-saturated or replace its inverse map. -/
theorem exists_actualNativeTwoSidedMomentSaturation
    (μ:M→V) (ν:N→V) (hμ:Continuous μ) (hν:Continuous ν) (q:V)
    (C:PartialDiffeomorph IE IF M N ∞)
    (hMC:μ ⁻¹' ({q}:Set V)⊆C.source) (hNC:ν ⁻¹' ({q}:Set V)⊆C.target)
    (hMom:∀p∈C.source,ν (C p)=μ p)
    (A:Form E M 2) (B:Form F N 2)
    (hΩ:∀p∈C.source,Form.pullback (E:=E) (F:=F) (C:M→N) B p=A p)
    (ψ:G→M→M) (φ:G→N→N)
    (hInvM:∀g:G,∀p:M,μ (ψ g p)=μ p) (hInvN:∀g:G,∀y:N,ν (φ g y)=ν y)
    (hEq:∀g:G,∀p∈C.source,C (ψ g p)=φ g (C p)) :
    ∃O:Set V,∃D:PartialDiffeomorph IE IF M N ∞,
      IsOpen O ∧ q∈O ∧ D.source=μ ⁻¹' O ∧ D.target=ν ⁻¹' O ∧
      (∀p:M,D p=C p) ∧ (∀y:N,D.symm y=C.symm y) ∧
      (∀g:G,∀p∈D.source,ψ g p∈D.source ∧ D (ψ g p)=φ g (D p)) ∧
      (∀g:G,∀y∈D.target,φ g y∈D.target) ∧
      ∀p∈D.source,ν (D p)=μ p ∧ Form.pullback (E:=E) (F:=F) (D:M→N) B p=A p := by
  obtain ⟨Om,hom,hqm,hm⟩ := exists_actualMomentSaturatedOpenNeighborhood μ hμ C.source C.open_source q hMC
  obtain ⟨On,hon,hqn,hn⟩ := exists_actualMomentSaturatedOpenNeighborhood ν hν C.target C.open_target q hNC
  let O := Om∩On
  have hO : IsOpen O := hom.inter hon
  let D := actualNativePartialRestrict C (μ ⁻¹' O) (hO.preimage hμ)
  have hS : D.source=μ ⁻¹' O := by
    change C.source∩(μ ⁻¹' O)=μ ⁻¹' O
    exact Subset.antisymm inter_subset_right (fun p hp↦⟨hm (show μ p∈Om from hp.1),hp⟩)
  have hInverseMoment (x:N) (hx:x∈C.target) : μ (C.symm x)=ν x :=
    (hMom _ (C.symm.map_source hx)).symm.trans (congrArg ν (C.right_inv hx))
  have hT : D.target=ν ⁻¹' O := by
    change C.target∩((C.symm:N→M) ⁻¹' (μ ⁻¹' O))=ν ⁻¹' O
    ext y
    constructor
    · intro hy
      have hyM : μ (C.symm y)∈O := hy.2
      rwa [hInverseMoment y hy.1] at hyM
    · intro hy
      have hh : y∈C.target := hn (show ν y∈On from hy.2)
      refine ⟨hh,?_⟩
      change μ (C.symm y)∈O
      rw [hInverseMoment y hh]
      exact hy
  have hIn : D.source⊆C.source := by
    intro p hp
    exact hm (show μ p∈Om from (show p∈μ ⁻¹' O from hS ▸ hp).1)
  refine ⟨O,D,hO,⟨hqm,hqn⟩,hS,hT,(fun _↦rfl),(fun _↦rfl),?_,?_,?_⟩
  · intro g p hp
    have hpV : p∈μ ⁻¹' O := hS ▸ hp
    have he : μ p∈O := hpV
    have hh : μ (ψ g p)∈O := by rw [hInvM]; exact he
    exact ⟨hS.symm ▸ hh,hEq g p (hIn hp)⟩
  · intro g y hy
    have hyV : y∈ν ⁻¹' O := hT ▸ hy
    have he : ν y∈O := hyV
    have hh : ν (φ g y)∈O := by rw [hInvN]; exact he
    exact hT.symm ▸ hh
  · intro p hp
    exact ⟨hMom p (hIn hp),hΩ p (hIn hp)⟩

#print axioms exists_actualNativeTwoSidedMomentSaturation
end CannasHarness.Chapter28ActualNativeTwoSidedMomentSaturation
