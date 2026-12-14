import CannasHarness.Chapter24ActualWeightedPivotInverse

/-! Cannas da Silva §24.5, printed p.151: genuine open neighborhoods
for the exact forward and phase-corrected reverse affine lifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedPivotOpenInverse

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedPivotInverse

variable {n : ℕ}

/-- The forward and corrected reverse functions themselves form the
native open partial homeomorphism on genuinely nonvanishing overlap
neighborhoods. On these neighborhoods both directions are complex C¹;
the exact original germs are C∞ at the chosen points. -/
theorem actualWeightedPivot_openPartialHomeomorph (w : Fin n → ℕ) (i j : Fin n)
    (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j) (v₀ : Transverse i)
    (h₀ : (sliceVector i v₀).val j ≠ 0) :
    let F := actualWeightedPivotForward w i j v₀
    let G := actualWeightedPivotReverse w i j v₀
    ∃ e : OpenPartialHomeomorph (Transverse i) (Transverse j),
      v₀ ∈ e.source ∧ F v₀ ∈ e.target ∧
      (e : Transverse i → Transverse j) = F ∧ (e.symm : Transverse j → Transverse i) = G ∧
      e.source ⊆ {v | (sliceVector i v).val j ≠ 0} ∧
      e.target ⊆ {u | (sliceVector j u).val i ≠ 0} ∧
      ContDiffOn ℂ 1 F e.source ∧ ContDiffOn ℂ 1 G e.target := by
  let F := actualWeightedPivotForward w i j v₀
  let G := actualWeightedPivotReverse w i j v₀
  let u₀ := F v₀
  have hBase : G u₀ = v₀ := actualWeightedPivotReverse_base w i j hi hj v₀ h₀
  have hL := (actualWeightedPivot_local_inverse w i j hji hi hj v₀ h₀).1
  have hR := (actualWeightedPivot_local_inverse w i j hji hi hj v₀ h₀).2
  have hF : ContDiffAt ℂ 1 F v₀ :=
    (actualWeightedPivotForward_contDiffAt w i j hj v₀ h₀).of_le (by simp)
  have hG : ContDiffAt ℂ 1 G u₀ :=
    (actualWeightedPivotReverse_contDiffAt w i j hi hj v₀ h₀).of_le (by simp)
  have hv : ∀ᶠ v : Transverse i in 𝓝 v₀, (sliceVector i v).val j ≠ 0 :=
    (actualWeightedCrossPivotOverlap_open i j hji).mem_nhds h₀
  have hu : ∀ᶠ u : Transverse j in 𝓝 u₀, (sliceVector j u).val i ≠ 0 :=
    (actualWeightedCrossPivotOverlap_open j i hji.symm).mem_nhds
      (actualWeightedPivotReverseCenter_ne_zero w i j hj v₀ h₀)
  have hV : ∀ᶠ v : Transverse i in 𝓝 v₀,
      (sliceVector i v).val j ≠ 0 ∧ G (F v) = v ∧ ContDiffAt ℂ 1 F v :=
    hv.and (hL.and (hF.eventually (by simp)))
  have hU : ∀ᶠ u : Transverse j in 𝓝 u₀,
      (sliceVector j u).val i ≠ 0 ∧ F (G u) = u ∧ ContDiffAt ℂ 1 G u :=
    hu.and (hR.and (hG.eventually (by simp)))
  obtain ⟨U₀,hU₀,hUOpen,hUv⟩ := mem_nhds_iff.mp hV
  obtain ⟨V₀,hV₀,hVOpen,hVu⟩ := mem_nhds_iff.mp hU
  have hFd : ContDiffOn ℂ 1 F U₀ := fun v h => (hU₀ h).2.2.contDiffWithinAt
  have hGd : ContDiffOn ℂ 1 G V₀ := fun u h => (hV₀ h).2.2.contDiffWithinAt
  let U := U₀ ∩ F ⁻¹' V₀
  let V := V₀ ∩ G ⁻¹' U₀
  have hOpenU : IsOpen U := hFd.continuousOn.isOpen_inter_preimage hUOpen hVOpen
  have hOpenV : IsOpen V := hGd.continuousOn.isOpen_inter_preimage hVOpen hUOpen
  have hFU : MapsTo F U V := by
    intro v h
    refine ⟨h.2,?_⟩
    change G (F v) ∈ U₀
    rw [(hU₀ h.1).2.1]
    exact h.1
  have hGV : MapsTo G V U := by
    intro u h
    refine ⟨h.2,?_⟩
    change F (G u) ∈ V₀
    rw [(hV₀ h.1).2.1]
    exact h.1
  have hD₁ : ContDiffOn ℂ 1 F U := hFd.mono inter_subset_left
  have hD₂ : ContDiffOn ℂ 1 G V := hGd.mono inter_subset_left
  let e : OpenPartialHomeomorph (Transverse i) (Transverse j) :=
    { toFun := F
      invFun := G
      source := U
      target := V
      map_source' := hFU
      map_target' := hGV
      left_inv' := fun _ h => (hU₀ h.1).2.1
      right_inv' := fun _ h => (hV₀ h.1).2.1
      open_source := hOpenU
      open_target := hOpenV
      continuousOn_toFun := hD₁.continuousOn
      continuousOn_invFun := hD₂.continuousOn }
  have hv₀ : v₀ ∈ U := ⟨hUv,hVu⟩
  have hu₀ : u₀ ∈ V := ⟨hVu,by
    change G u₀ ∈ U₀
    rw [hBase]
    exact hUv⟩
  exact ⟨e,hv₀,hu₀,rfl,rfl,fun _ h => (hU₀ h.1).1,fun _ h => (hV₀ h.1).1,hD₁,hD₂⟩

#print axioms actualWeightedPivot_openPartialHomeomorph

end CannasHarness.Chapter24ActualWeightedPivotOpenInverse
