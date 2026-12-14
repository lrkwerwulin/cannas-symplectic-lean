import CannasHarness.Chapter30MarkedActualNormalizedTransitionShear

/-! For genuine normalized product charts the true native ambient
transition has the signed block shear derivative at the common
center. On the actual zero slice its derivative is identity,
without pretending that the coordinate transition is itself identity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

variable {μ : V → F} {q : V} {j : K →L[ℝ] V}
variable {a₀ a₁ : OpenPartialHomeomorph V (F × K)} {R₀ R₁ : F →L[ℝ] V}

/-- On the literal zero-level transition, the vertical native
derivative is identity. This is a first-order, not a pointwise
equality of the level coordinate maps. -/
theorem marked_actual_normalized_zero_slice_transition_jet
    (C₀ : MarkedNormalizedActualMomentChart μ q a₀ R₀ j)
    (C₁ : MarkedNormalizedActualMomentChart μ q a₁ R₁ j)
    (Δ : F →L[ℝ] K) (hΔ : ∀ w, j (Δ w) = R₀ w-R₁ w) :
    let τ := markedNativeLevelCoordinateOverlap a₀ a₁ μ (t:=0) (s:=0)
      C₀.momentCoordinate C₁.momentCoordinate rfl
    (0 : K) ∈ τ.source ∧ (0 : K) ∈ τ.target ∧ τ 0 = 0 ∧ τ.symm 0 = 0 ∧
      HasFDerivAt τ (ContinuousLinearMap.id ℝ K) 0 ∧
      HasFDerivAt τ.symm (ContinuousLinearMap.id ℝ K) 0 := by
  let τ := markedNativeLevelCoordinateOverlap a₀ a₁ μ (t:=0) (s:=0)
    C₀.momentCoordinate C₁.momentCoordinate rfl
  let T := a₀.symm.trans a₁
  have hQ : a₀.symm (0,0) = q := by rw [← C₀.centerValue,a₀.left_inv C₀.centerMem]
  have hMem : (0 : K) ∈ τ.source :=
    ⟨C₀.centerValue ▸ a₀.map_source C₀.centerMem,
      Eq.mpr (congrArg (fun z : V => z ∈ a₁.source) hQ) C₁.centerMem⟩
  have hZ : τ (0 : K) = 0 := by
    change (a₁ (a₀.symm (0,0))).2 = 0
    rw [hQ,C₁.centerValue]
  have hMem' : (0 : K) ∈ τ.target := hZ ▸ τ.map_source hMem
  have hZ' : τ.symm (0 : K) = 0 := (congrArg (fun v : K => τ.symm v) hZ.symm).trans (τ.left_inv hMem)
  let U := ContinuousLinearMap.inr ℝ F K
  let P := ContinuousLinearMap.snd ℝ F K
  have hT : HasFDerivAt T (markedMomentKernelShear Δ).toContinuousLinearMap (0,0) :=
    marked_actual_normalized_transition_hasFDerivAt C₀ C₁ Δ hΔ
  have hI : HasFDerivAt T.symm (markedMomentKernelShear Δ).symm.toContinuousLinearMap (0,0) :=
    marked_actual_normalized_transition_inverse_hasFDerivAt C₀ C₁ Δ hΔ
  have hD :
      P.comp ((markedMomentKernelShear Δ).toContinuousLinearMap.comp U) = ContinuousLinearMap.id ℝ K := by
    apply ContinuousLinearMap.ext
    intro k
    change k+Δ 0 = k
    rw [map_zero,add_zero]
  have hD' :
      P.comp ((markedMomentKernelShear Δ).symm.toContinuousLinearMap.comp U) = ContinuousLinearMap.id ℝ K := by
    apply ContinuousLinearMap.ext
    intro k
    change k-Δ 0 = k
    rw [map_zero,sub_zero]
  refine ⟨hMem,hMem',hZ,hZ',?_,?_⟩
  · have hU : HasFDerivAt U U (0 : K) := U.hasFDerivAt
    have hTU : HasFDerivAt (T ∘ U) ((markedMomentKernelShear Δ).toContinuousLinearMap.comp U) (0 : K) :=
      hT.comp 0 hU
    have hP : HasFDerivAt P P (T (U 0)) := P.hasFDerivAt
    have hActual : HasFDerivAt (fun k : K => P (T (U k)))
        (P.comp ((markedMomentKernelShear Δ).toContinuousLinearMap.comp U)) (0 : K) :=
      hP.comp (f := fun k : K => T (U k)) 0 hTU
    rw [hD] at hActual
    exact hActual
  · have hU : HasFDerivAt U U (0 : K) := U.hasFDerivAt
    have hTU : HasFDerivAt (T.symm ∘ U)
        ((markedMomentKernelShear Δ).symm.toContinuousLinearMap.comp U) (0 : K) :=
      hI.comp 0 hU
    have hP : HasFDerivAt P P (T.symm (U 0)) := P.hasFDerivAt
    have hActual : HasFDerivAt (fun k : K => P (T.symm (U k)))
        (P.comp ((markedMomentKernelShear Δ).symm.toContinuousLinearMap.comp U)) (0 : K) :=
      hP.comp (f := fun k : K => T.symm (U k)) 0 hTU
    rw [hD'] at hActual
    exact hActual

end Cannas.ActualCoisotropicAffine
