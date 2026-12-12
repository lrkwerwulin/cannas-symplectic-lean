import CannasHarness.Chapter27OriginalCircleQuadraticNormalForm
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch27NonlinearNormal
open CannasHarness.Smooth.Ch27Congruence CannasHarness.Smooth.Ch27HaarNormal
open CannasHarness.Smooth.Ch27MorseFixed CannasHarness.Smooth.Ch27MorseGenerator
open CannasHarness.Chapter28CompactFixedTangentAverage
namespace RawNonlinearNormal
local instance rawNonlinearOperatorGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance rawNonlinearOperatorSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
section Model
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem raw_actual_normal_coefficient_smooth (U : Set E) (hU : IsOpen U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (actualNormalTaylorCoefficient F N f) (normalTaylorDomain U F N) :=
  actualNormalTaylorCoefficient_contDiffOn U hU F N f hf

theorem raw_actual_function_representation (U : Set E) (hU : IsOpen U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (q : F × N) (hq : q ∈ normalTaylorDomain U F N)
    (hc : fderiv ℝ f (q.1 : E) = 0) :
    f ((q.1 : E)+(q.2 : E)) - f (q.1 : E) =
      (actualNormalTaylorCoefficient F N f q : N →L[ℝ] N →L[ℝ] ℝ) q.2 q.2 :=
  actualNormalTaylorCoefficient_represents U hU F N f hf q hq hc

theorem raw_constructed_literal_nonlinear_chart
    (U : Set E) (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hc : ∀ x : F, (x : E) ∈ U → fderiv ℝ f (x : E) = 0)
    (hND : ∀ u : N, (∀ v : N, fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) = 0) → u = 0) :
    ∃ S : symmetricBilinears (E := N) → N →L[ℝ] N,
      ∃ e : OpenPartialHomeomorph (F × N) (F × N),
        0 ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        EqOn e (fun q => (q.1,S (actualNormalTaylorCoefficient F N f q) q.2)) e.source ∧
        HasFDerivAt (e : F × N → F × N) (ContinuousLinearMap.id ℝ (F × N)) 0 ∧
        ∀ q ∈ e.source, f ((q.1 : E)+(q.2 : E)) = f 0 + (1/2 : ℝ) *
          fderiv ℝ (fderiv ℝ f) 0 ((e q).2 : E) ((e q).2 : E) := by
  obtain ⟨_r,_hr,_hconst,S,_hS0,e,he0,_heZ,_hes,he,hi,_hSA,heq,hD,_hfst,_hzero,hQuad⟩ :=
    exists_actual_constant_quadratic_normal_chart U hU h0 F N f hf hc hND
  exact ⟨S,e,he0,he,hi,heq,hD,hQuad⟩

omit [FiniteDimensional ℝ E] in
theorem raw_constructed_fixed_ball_constant (U : Set E) (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (F : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hc : ∀ x : F, (x : E) ∈ U → fderiv ℝ f (x : E) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : F) r, (x : E) ∈ U ∧ f (x : E) = f 0 :=
  exists_actual_fixed_ball_constant U hU h0 F f hf hc
end Model

section Derivative
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem raw_derivative_not_assumed (T : P × Q → Q →L[ℝ] Q)
    (hT : ContDiffAt ℝ ∞ T 0) (h0 : T 0 = ContinuousLinearMap.id ℝ Q) :
    HasFDerivAt (fun q : P × Q => (q.1,T q q.2)) (ContinuousLinearMap.id ℝ (P × Q)) 0 :=
  actual_nonlinear_map_hasFDerivAt_identity T hT h0
end Derivative

section Original
variable {D V G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

theorem raw_original_literal_native_chart
    (ψ : SmoothAction D G V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := V) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ c : OpenPartialHomeomorph M V, p ∈ c.source ∧ c p = 0 ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let F := fixedVectorSubspace R
      let N := actualHaarNormal R hR
      ∃ d : OpenPartialHomeomorph M (F × N),
        p ∈ d.source ∧ d p = 0 ∧ d.source ⊆ c.source ∧
        ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,F × N) ∞ d d.source ∧
        ContMDiffOn 𝓘(ℝ,F × N) 𝓘(ℝ,V) ∞ d.symm d.target ∧
        (∀ q ∈ d.source, q ∈ momentCriticalSet (E := V) μ X ↔ (d q).2 = 0) ∧
        ∀ q ∈ d.source, μ q X = μ p X + (1/2 : ℝ) *
          fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0 ((d q).2 : V) ((d q).2 : V) := by
  obtain ⟨hpFix,c,hpc,hc0,hNF⟩ := exists_original_circle_constant_quadratic_chart ψ w μ hμ hdim X hX p hp
  obtain ⟨_he,_hi,d,hdp,hd0,hds,hd,hdi,_hSym,_hND,hQuad,hCrit⟩ := hNF
  exact ⟨hpFix,c,hpc,hc0,d,hdp,hd0,hds,hd,hdi,hCrit,hQuad⟩

theorem raw_original_entire_inverse_target_formula
    (ψ : SmoothAction D G V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := V) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ c : OpenPartialHomeomorph M V,
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let F := fixedVectorSubspace R
      let N := actualHaarNormal R hR
      ∃ d : OpenPartialHomeomorph M (F × N), p ∈ d.source ∧
        ContMDiffOn 𝓘(ℝ,F × N) 𝓘(ℝ,V) ∞ d.symm d.target ∧
        ∀ z ∈ d.target, μ (d.symm z) X = μ p X + (1/2 : ℝ) *
          fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0 (z.2 : V) (z.2 : V) := by
  obtain ⟨hpFix,c,_hpc,_hc0,hNF⟩ := exists_original_circle_constant_quadratic_chart ψ w μ hμ hdim X hX p hp
  obtain ⟨_he,_hi,d,hdp,_hd0,_hds,_hd,hdi,_hSym,_hND,hQuad,_hCrit⟩ := hNF
  refine ⟨hpFix,c,d,hdp,hdi,?_⟩
  intro z hz
  have hh := hQuad (d.symm z) (d.map_target hz)
  rwa [d.right_inv hz] at hh

theorem raw_original_actual_half_hessian_symmetric_nondegenerate
    (ψ : SmoothAction D G V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := V) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ c : OpenPartialHomeomorph M V,
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let N := actualHaarNormal R hR
      let B := fderiv ℝ (fderiv ℝ (fun y => μ (c.symm y) X)) 0
      (∀ u v : N, B (u : V) (v : V) = B (v : V) (u : V)) ∧
      ∀ u : N, (∀ v : N, (1/2 : ℝ) * B (u : V) (v : V) = 0) → u = 0 := by
  obtain ⟨hpFix,c,_hpc,_hc0,hNF⟩ := exists_original_circle_constant_quadratic_chart ψ w μ hμ hdim X hX p hp
  obtain ⟨_he,_hi,_d,_hdp,_hd0,_hds,_hd,_hdi,hSym,hND,_hQuad,_hCrit⟩ := hNF
  exact ⟨hpFix,c,hSym,hND⟩

theorem raw_original_critical_neighborhood_constant
    (ψ : SmoothAction D G V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := V) μ X) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U,
      q ∈ momentCriticalSet (E := V) μ X → μ q X = μ p X := by
  obtain ⟨hpFix,c,_hpc,_hc0,hNF⟩ := exists_original_circle_constant_quadratic_chart ψ w μ hμ hdim X hX p hp
  obtain ⟨_he,_hi,d,hdp,_hd0,_hds,_hd,_hdi,_hSym,_hND,hQuad,hCrit⟩ := hNF
  refine ⟨d.source,d.open_source,hdp,?_⟩
  intro q hq hc
  have hz := (hCrit q hq).mp hc
  have hh := hQuad q hq
  rw [hz] at hh
  simpa only [ZeroMemClass.coe_zero,map_zero,zero_apply,mul_zero,add_zero] using hh

theorem raw_original_critical_values_inherited_topology
    (ψ : SmoothAction D G V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    IsLocallyConstant (fun q : momentCriticalSet (E := V) μ X => μ (q : M) X) :=
  original_circle_critical_values_locallyConstant ψ w μ hμ hdim X hX
end Original
#print axioms raw_actual_normal_coefficient_smooth
#print axioms raw_actual_function_representation
#print axioms raw_constructed_literal_nonlinear_chart
#print axioms raw_constructed_fixed_ball_constant
#print axioms raw_derivative_not_assumed
#print axioms raw_original_literal_native_chart
#print axioms raw_original_entire_inverse_target_formula
#print axioms raw_original_actual_half_hessian_symmetric_nondegenerate
#print axioms raw_original_critical_neighborhood_constant
#print axioms raw_original_critical_values_inherited_topology
end RawNonlinearNormal
