import CannasHarness.Chapter27OriginalMomentHessianKernel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology Matrix
open scoped Manifold ContDiff
namespace CannasOriginalHessianRaw
open CannasHarness.Smooth
open Ch27ActualPullback Ch27ActualMomentCoordinates Ch27OriginalMomentHessian
open Ch27MorseGenerator Ch27MorseFixed Ch27MorseHessian
open CannasHarness.Chapter28CompactFixedTangentAverage

section Pullback
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
--1: native original smooth form, genuinely different source model F.
theorem raw_actual_form_pullback {k : ℕ} (A : Form E M k) (hA : Form.IsSmooth A)
    (f : F → M) {U : Set F} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f U) (x : F) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y : F =>
      (show F [⋀^Fin k]→L[ℝ] ℝ from Form.pullback (E := F) f A y)) x :=
  actual_local_pullback_contDiffAt A hA f hU hf x hx
end Pullback

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

--2: original native moment input, NO local omega/field/Hessian hypotheses.
theorem raw_actual_fixed_hessian (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (X : D) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ∀ u v : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v =
        originalInverseChartForm w e 0 ![nativeLinearGenerator (fixedTangentRepresentation ψ p hp) X u,v] := by
  obtain ⟨e,hpE,he0,_he,_hi,_hInv,_hEq,_hW,_hND,_hc,_hD,hval⟩ :=
    exists_original_fixed_point_hessian ψ w μ hμ p hp X
  exact ⟨e,hpE,he0,hval⟩

--3: actual original omega pullback C-infinity, not a smooth-W input.
theorem raw_actual_omega_smooth (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (X : D) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContDiffAt ℝ ∞ (originalInverseChartForm w e) 0 ∧
      ∀ u : E, (∀ v : E, originalInverseChartForm w e 0 ![u,v] = 0) → u = 0 := by
  obtain ⟨e,hpE,he0,_he,_hi,_hInv,_hEq,hW,hND,_hc,_hD,_hval⟩ :=
    exists_original_fixed_point_hessian ψ w μ hμ p hp X
  exact ⟨e,hpE,he0,hW,hND⟩

--4: actual first and second native derivatives; criticality derived.
theorem raw_actual_differential_family (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (X : D) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      fderiv ℝ (fun y => μ (e.symm y) X) 0 = 0 ∧
      HasFDerivAt (fderiv ℝ (fun y => μ (e.symm y) X))
        (contractionHessianOperator (originalInverseChartForm w e 0)
          (nativeLinearGenerator (fixedTangentRepresentation ψ p hp) X)) 0 := by
  obtain ⟨e,hpE,he0,_he,_hi,_hInv,_hEq,_hW,_hND,hc,hD,_hval⟩ :=
    exists_original_fixed_point_hessian ψ w μ hμ p hp X
  exact ⟨e,hpE,he0,hc,hD⟩

--5: original critical-set topology and genuine Hessian kernel on the SAME e.
theorem raw_same_chart_critical_hessian [PreconnectedSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : (show E →L[ℝ] ℝ from
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ q ∈ e.source, (show E →L[ℝ] ℝ from
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q) = 0 ↔
        ∀ g : G, fixedTangentRepresentation ψ p hpFix g (e q) = e q) ∧
      ∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
        ∀ g : G, fixedTangentRepresentation ψ p hpFix g u = u := by
  obtain ⟨hpFix,e,hpE,he0,he,hi,hl,_hval,hker⟩ :=
    exists_original_circle_hessian_kernel ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,he,hi,hl,hker⟩

--6: keeps the literal symplectic-action data; no toric dimension/effectivity premise.
theorem raw_original_symplectic_circle_data [PreconnectedSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (_hψ : ψ.IsSymplectic w) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧
      ∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
        u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix) := by
  obtain ⟨hpFix,e,hpE,_he0,_he,_hi,_hl,_hval,hker⟩ :=
    exists_original_circle_hessian_kernel ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,hker⟩
end Original

#print axioms raw_actual_form_pullback
#print axioms raw_actual_fixed_hessian
#print axioms raw_actual_omega_smooth
#print axioms raw_actual_differential_family
#print axioms raw_same_chart_critical_hessian
#print axioms raw_original_symplectic_circle_data
end CannasOriginalHessianRaw
