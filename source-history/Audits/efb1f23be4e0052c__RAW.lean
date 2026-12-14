import CannasHarness.HW23RadialHalfPlaneModel
import CannasHarness.HW23ActualFixedPointExcision

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Topology Function Metric
open scoped Manifold ContDiff
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap
open CannasHarness.Smooth.HW23RadialHalfPlaneModel
open CannasHarness.Smooth.HW23ActualFixedPointTangent

theorem audit_actualExcisedHalfspaceOverlap
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [AddAction RadianCircle M] (r : ℝ) :
    let F : Set M := {p : M | ∀ g : RadianCircle, g +ᵥ p = p}
    let c := fun p : M => extChartAt 𝓘(ℝ,E) p
    let A : Set M := (⋃ p ∈ F, (c p).symm '' ball (c p p) r)ᶜ
    ∀ (a₀ : A) (H K : OpenPartialHomeomorph M (ℝ × ℝ))
      (hH : ∀ x ∈ H.source, x ∈ A ↔ 0 ≤ (H x).1)
      (hK : ∀ x ∈ K.source, x ∈ A ↔ 0 ≤ (K x).1)
      (_ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ × ℝ) ∞ H H.source)
      (_ : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E) ∞ H.symm H.target)
      (_ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ × ℝ) ∞ K K.source)
      (_ : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E) ∞ K.symm K.target),
      let I := radialHalfPlaneCorners
      let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
      R.source = {w : ClosedRadialHalfPlane | (w : ℝ × ℝ) ∈ H.target ∧ H.symm (w : ℝ × ℝ) ∈ K.source} ∧
      R.target = {z : ClosedRadialHalfPlane | (z : ℝ × ℝ) ∈ K.target ∧ K.symm (z : ℝ × ℝ) ∈ H.source} ∧
      (∀ w ∈ R.source,
        (R w : ℝ × ℝ) = K (H.symm (w : ℝ × ℝ)) ∧
        ((w : ℝ × ℝ).1 = 0 ↔ (R w : ℝ × ℝ).1 = 0)) ∧
      ContDiffOn ℝ ∞ (I ∘ R ∘ I.symm) (I '' R.source) ∧
      ContDiffOn ℝ ∞ (I ∘ R.symm ∘ I.symm) (I '' R.target) := by
  intro F c A a₀ H K hH hK hHs hHi hKs hKi
  let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
  let T := ambientHalfspaceTransition H K
  have hs : T.source = H.target ∩ H.symm ⁻¹' K.source :=
    ambientHalfspaceTransition_source H K
  have ht : T.target = K.target ∩ K.symm ⁻¹' H.source := H.symm.trans_target K
  obtain ⟨hS,hT,hOn,_,_,_⟩ := restrictedHalfspaceTransition_compatible a₀ H K hH hK hHs hHi hKs hKi
  obtain ⟨hM,hMi⟩ := restrictedHalfspaceTransition_modelSmooth a₀ H K hH hK hHs hHi hKs hKi
  have hS' : R.source = {w : ClosedRadialHalfPlane |
      (w : ℝ × ℝ) ∈ H.target ∧ H.symm (w : ℝ × ℝ) ∈ K.source} := by
    have hh : R.source = {w : ClosedRadialHalfPlane | (w : ℝ × ℝ) ∈ T.source} := hS
    rw [hs] at hh
    exact hh
  have hT' : R.target = {w : ClosedRadialHalfPlane |
      (w : ℝ × ℝ) ∈ K.target ∧ K.symm (w : ℝ × ℝ) ∈ H.source} := by
    have hh : R.target = {w : ClosedRadialHalfPlane | (w : ℝ × ℝ) ∈ T.target} := hT
    rw [ht] at hh
    exact hh
  exact ⟨hS',hT',hOn,hM,hMi⟩

#print axioms audit_actualExcisedHalfspaceOverlap
