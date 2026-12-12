import CannasHarness.Chapter27OriginalCircleSignedSquareNormalForm
import CannasHarness.Chapter27OriginalCircleFiniteCriticalValues
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace
open CannasHarness CannasHarness.Smooth
open CannasHarness.Smooth.Ch27MorseFixed CannasHarness.Smooth.Ch27MorseGenerator
open CannasHarness.Smooth.Ch27HaarNormal CannasHarness.Smooth.Ch27HaarNormalSpectrum
open CannasHarness.Smooth.Ch27OriginalSignedSpaces CannasHarness.Smooth.Ch27OriginalSpectralIndex
open CannasHarness.Smooth.Ch27MetricHessian CannasHarness.Smooth.Ch27MetricCopy
open CannasHarness.Smooth.Ch27NonlinearNormal CannasHarness.Smooth.Ch27OriginalSignedNormal
open CannasHarness.Smooth.Ch27OriginalCriticalValues CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Chapter28CompactFixedTangentAverage
namespace RawSignedNormal
section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem raw_actual_haar_normal_is_signed_sup {G : Type}
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [CompleteSpace E]
    (R : G →* (E ≃L[ℝ] E)) (hR : Continuous (fun a => (R a).toContinuousLinearMap))
    (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (hker : ∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R)
    (hComm : ∀ a u, actualMetricHessian g B (R a u) = R a (actualMetricHessian g B u)) :
    actualHaarNormal R hR = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB :=
  actual_haar_normal_eq_signed_sup R hR g B hB hker hComm

theorem raw_true_mixed_hessian_zero (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (u : negativeHessianSpace g B hB) (v : positiveHessianSpace g B hB) :
    B (u : E) (v : E) = 0 := actual_signed_spaces_hessian_orthogonal g B hB u v

theorem raw_actual_signed_inverse_sum (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB)
    (z : MetricCopy (actualNegativeSquareMetric g B hB) × MetricCopy (actualPositiveSquareMetric g B hB)) :
    ((actualNormalSignedSquareEquiv g B hB N hN).symm z : E) = (z.1.val : E)+(z.2.val : E) :=
  actualNormalSignedSquareEquiv_symm_val g B hB N hN z

theorem raw_actual_half_hessian_norm_squares (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB)
    (z : MetricCopy (actualNegativeSquareMetric g B hB) × MetricCopy (actualPositiveSquareMetric g B hB)) :
    (1/2 : ℝ) * B ((actualNormalSignedSquareEquiv g B hB N hN).symm z : E)
      ((actualNormalSignedSquareEquiv g B hB N hN).symm z : E) = ‖z.2‖^2 - ‖z.1‖^2 :=
  actual_normal_half_hessian_signed_squares g B hB N hN z
end Linear

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_same_original_Hessian_and_native_signed_coordinates
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ a : G, ψ.action a p = p,
    ∃ c : OpenPartialHomeomorph M E, p ∈ c.source ∧ c p = 0 ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let F := fixedVectorSubspace R
      let B := fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0
      let g := actualHaarMetric R hR
      OriginalCircleQuadraticNormalForm ψ μ X p hpFix c ∧
      ∃ hB : ∀ u v : E, B u v = B v u,
        let Wm := MetricCopy (actualNegativeSquareMetric g B hB)
        let Wp := MetricCopy (actualPositiveSquareMetric g B hB)
        Module.finrank ℝ Wm = nativeNegativeIndex g B hB ∧
        Module.finrank ℝ Wp = nativePositiveIndex g B hB ∧
        Module.finrank ℝ Wm ≠ 1 ∧ Module.finrank ℝ Wp ≠ 1 ∧
        ∃ e : OpenPartialHomeomorph M (F × (Wm × Wp)),
          p ∈ e.source ∧ e p = 0 ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × (Wm × Wp)) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ,F × (Wm × Wp)) 𝓘(ℝ,E) ∞ e.symm e.target ∧
          (∀ q ∈ e.source, μ q X = μ p X + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2) ∧
          ∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔ (e q).2.1 = 0 ∧ (e q).2.2 = 0 := by
  obtain ⟨hpFix,c,hpc,hc0,hNF,hB,_hNS,hm,hp',hm1,hp1,e,hep,he0,_hes,hE,hEI,hVal,hCrit⟩ :=
    exists_original_circle_signed_square_normal_form ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,c,hpc,hc0,hNF,hB,hm,hp',hm1,hp1,e,hep,he0,hE,hEI,hVal,hCrit⟩

theorem raw_original_whole_target_signed_inverse_formula
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ (F Vm Vp : Type) (_ : NormedAddCommGroup F) (_ : NormedAddCommGroup Vm)
      (_ : NormedAddCommGroup Vp),
      ∃ e : OpenPartialHomeomorph M (F × (Vm × Vp)), p ∈ e.source ∧
        ∀ z ∈ e.target, μ (e.symm z) X = μ p X + ‖z.2.2‖^2 - ‖z.2.1‖^2 := by
  obtain ⟨_hpFix,_c,_hpc,_hc0,_hNF,_hB,_hNS,_hm,_hp',_hm1,_hp1,e,hep,_he0,_hes,_hE,_hEI,hVal,_hCrit⟩ :=
    exists_original_circle_signed_square_normal_form ψ w μ hμ hdim X hX p hp
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,e,hep,?_⟩
  intro z hz
  have hh := hVal (e.symm z) (e.map_target hz)
  rwa [e.right_inv hz] at hh

theorem raw_original_critical_value_image_finite [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    ((fun q => μ q X) '' momentCriticalSet (E := E) μ X).Finite :=
  original_circle_critical_values_finite ψ w μ hμ hdim X hX

theorem raw_original_critical_connected_component_value
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p q : momentCriticalSet (E := E) μ X) (hq : q ∈ connectedComponent p) :
    μ (q : M) X = μ (p : M) X :=
  original_circle_critical_component_constant ψ w μ hμ hdim X hX p q hq

theorem raw_critical_band_no_other_actual_critical_values [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ ε : ℝ, 0 < ε ∧
      ((fun q => μ q X) '' momentCriticalSet (E := E) μ X) ∩ Icc (μ p X-ε) (μ p X+ε) = {μ p X} :=
  original_circle_isolated_critical_band ψ w μ hμ hdim X hX (μ p X) ⟨p,hp,rfl⟩

theorem raw_actual_critical_band_endpoints_regular [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ q : M, (μ q X = μ p X-ε ∨ μ q X = μ p X+ε) → q ∉ momentCriticalSet (E := E) μ X := by
  obtain ⟨ε,hε,hIso⟩ := raw_critical_band_no_other_actual_critical_values ψ w μ hμ hdim X hX p hp
  refine ⟨ε,hε,?_⟩
  intro q hq hCrit
  have hVal : μ q X ∈ ((fun y => μ y X) '' momentCriticalSet (E := E) μ X) ∩
      Icc (μ p X-ε) (μ p X+ε) := by
    refine ⟨⟨q,hCrit,rfl⟩,?_⟩
    rcases hq with h | h <;> rw [h] <;> constructor <;> linarith
  rw [hIso,mem_singleton_iff] at hVal
  rcases hq with h | h <;> linarith
end Original

#print axioms raw_actual_haar_normal_is_signed_sup
#print axioms raw_true_mixed_hessian_zero
#print axioms raw_actual_signed_inverse_sum
#print axioms raw_actual_half_hessian_norm_squares
#print axioms raw_same_original_Hessian_and_native_signed_coordinates
#print axioms raw_original_whole_target_signed_inverse_formula
#print axioms raw_original_critical_value_image_finite
#print axioms raw_original_critical_connected_component_value
#print axioms raw_critical_band_no_other_actual_critical_values
#print axioms raw_actual_critical_band_endpoints_regular
end RawSignedNormal
