import CannasHarness.Chapter07RelativeMoserComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRelativeMoserCompleteIndependentGate
open CannasHarness.Smooth Ch07RelativeMoserComplete Ch07ActualRelativeMoserFlow
open Ch07RelativePencilTransport Ch07RelativeChartMoserEquations Ch07GlobalPencilTransport
open Ch16BanyagaPencil Ch07PencilChartEquations Ch10GrayNativeContactCoordinates
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_literal_original_7_4 (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    moserRelativeStatement S w₀ w₁ := moser_relative_theorem_7_4 S w₀ w₁

theorem raw_full_native_neighborhoods_and_original_polarity
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ e : OpenPartialHomeomorph M M,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ q : N,e (S.inclusion q)=S.inclusion q) ∧
      ContMDiffOn IE IE ∞ e e.source ∧ ContMDiffOn IE IE ∞ e.symm e.target ∧
      ∀ p∈e.source,Form.pullback (E := E) e w₁.form p=w₀.form p :=
  moser_relative_theorem_7_4 S w₀ w₁ heq

theorem raw_actual_partial_and_native_open_inverse
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ q : N,e (S.inclusion q)=S.inclusion q) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) :=
  moser_relative_native_open_endpoint S w₀ w₁ heq

theorem raw_empty_original_source_without_form_agreement [IsEmpty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    LocallySymplectomorphicRelative S w₀ w₁ :=
  moser_relative_theorem_7_4 S w₀ w₁ (fun q=>isEmptyElim q)

theorem raw_actual_both_native_open_inverse_identities
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (e : PartialDiffeomorph IE IE M M ∞)
      (ψ : (⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)),
      (∀ p,ψ.symm (ψ p)=p) ∧ (∀ p,ψ (ψ.symm p)=p) ∧
      ∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x := by
  obtain ⟨e,_,_,hPull,⟨ψ⟩⟩ := moser_relative_native_open_endpoint S w₀ w₁ heq
  exact ⟨e,ψ,ψ.symm_apply_apply,ψ.apply_symm_apply,hPull⟩

theorem raw_empty_source_actual_native_open_endpoint [IsEmpty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ q : N,e (S.inclusion q)=S.inclusion q) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) :=
  moser_relative_native_open_endpoint S w₀ w₁ (fun q=>isEmptyElim q)

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_same_initial_domain_all_closed_times
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) (t : ℝ) (ht : t∈timeInterval)
    (x : M) (hx : x∈D.initialDomain) :
    (pencil w₀ w₁ t).pullback (D.isotopy.atTime t) x=w₀.form x :=
  actual_relative_pencil_transport S w₀ w₁ D t ht x hx

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_exact_original_time_one_polarity
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) (x : M) (hx : x∈(endpoint S w₀ w₁ D).source) :
    Form.pullback (E := E) (endpoint S w₀ w₁ D) w₁.form x=w₀.form x :=
  endpoint_pullback S w₀ w₁ D x hx

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_source_target_and_true_inverse
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) :
    (endpoint S w₀ w₁ D).source=D.initialDomain ∧
      (endpoint S w₀ w₁ D).target=(D.isotopy.atTime 1) '' D.initialDomain ∧
      ∀ x : M,(endpoint S w₀ w₁ D).invFun x=(D.isotopy.atTime 1).symm x :=
  ⟨endpoint_source S w₀ w₁ D,endpoint_target S w₀ w₁ D,endpoint_inverse S w₀ w₁ D⟩

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_native_open_subset_diffeomorphism
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) :
    Nonempty ((⟨(endpoint S w₀ w₁ D).source,(endpoint S w₀ w₁ D).open_source⟩ : TopologicalSpace.Opens M)
      ≃ₘ⟮IE,IE⟯
    (⟨(endpoint S w₀ w₁ D).target,(endpoint S w₀ w₁ D).open_target⟩ : TopologicalSpace.Opens M)) :=
  ⟨endpoint_open_diffeomorph S w₀ w₁ D⟩

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_local_variational_derivative_zero
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) (x : M) (hx : x∈D.initialDomain)
    (u v : E) (t : ℝ) (ht : t∈Ioo (0 : ℝ) 1) :
    HasDerivAt (observed w₀ w₁ D.isotopy x u v) 0 t :=
  Ch07RelativePencilTransport.observed_hasDerivAt_zero S w₀ w₁ D x hx u v ht

omit [T2Space M] [SigmaCompactSpace M] in
theorem raw_native_local_primitive_positive_time_sign
    (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (V : Set M) (hV : IsOpen V) (hα : Form.IsSmoothOn α V)
    (hd : ∀ q∈V,α.exteriorDerivative q=(w₁.form-w₀.form) q)
    (p : M) (hp : p∈V) (t : ℝ) (a b : E) :
    fderiv ℝ (fun q : ℝ×E=>Ch07TwoFormVariation.twoToBilin (chartPencil w₀ w₁ p q))
      (t,chartAt E p p) (1,0) a b=
      fderiv ℝ (chartCovector α p) (chartAt E p p) a b-
        fderiv ℝ (chartCovector α p) (chartAt E p p) b a :=
  chart_time_exact_at_center w₀ w₁ α V hV hα hd p hp t a b

#print axioms raw_literal_original_7_4
#print axioms raw_full_native_neighborhoods_and_original_polarity
#print axioms raw_actual_partial_and_native_open_inverse
#print axioms raw_empty_original_source_without_form_agreement
#print axioms raw_actual_both_native_open_inverse_identities
#print axioms raw_empty_source_actual_native_open_endpoint
#print axioms raw_same_initial_domain_all_closed_times
#print axioms raw_exact_original_time_one_polarity
#print axioms raw_actual_source_target_and_true_inverse
#print axioms raw_actual_native_open_subset_diffeomorphism
#print axioms raw_actual_local_variational_derivative_zero
#print axioms raw_native_local_primitive_positive_time_sign
end CannasRelativeMoserCompleteIndependentGate
