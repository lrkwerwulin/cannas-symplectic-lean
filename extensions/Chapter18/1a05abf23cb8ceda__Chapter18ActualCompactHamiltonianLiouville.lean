import CannasHarness.Chapter18ActualHamiltonianFlowPreservesSymplectic
import CannasHarness.Chapter06ActualGlobalTwoTimeFlow
import CannasHarness.Chapter30ActualSymplectomorphismLiouvilleMeasure

/-! Original compact-manifold Hamiltonian flow, and its exact
normalized-volume and book Liouville invariance at all times. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation
open Ch06ActualTimeFlow Ch30ActualTopWedge

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

omit [FiniteDimensional ℝ E] in
theorem actual_stationary_native_section_is_smoothTimeField
    (X : (x : M)→TangentSpace IE x)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    SmoothTimeField (fun (_ : ℝ) x => X x) :=
  hX.comp contMDiff_fst

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
private theorem actual_global_stationary_ode
    (X : (x : M)→TangentSpace IE x) (P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x)) (s : ℝ) :
    ActualOriginalHamiltonianFlowODE (fun q : ℝ×M => P.eval q.1 s q.2) X := by
  intro t x
  exact P.derivative s x t (mem_univ t)

variable [T2Space M]

/-- Native two-time flow maps with their actual smooth inverses. -/
theorem actual_global_hamiltonian_flow_isSymplectomorphism
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M)))
    (P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x)) (s t : ℝ) :
    IsSymplectomorphism w w (P.diffeo (actual_stationary_native_section_is_smoothTimeField X hX) t s) := by
  let Φ : ℝ×M→M := fun q => P.eval q.1 s q.2
  have hΦ : ContMDiff IP IE ∞ Φ :=
    P.jointly.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  change Form.pullback (fun x : M => Φ (t,x)) w.form=w.form
  exact actual_original_hamiltonian_flow_pullback_eq w H hH X hHam Φ hΦ
    (actual_global_stationary_ode X P s) s (P.diagonal s) t

/-- On the original compact smooth manifold, build an actual global
Hamiltonian flow; no flow existence or tensor evolution is an input. -/
theorem exists_actual_compact_hamiltonian_symplectic_flow [CompactSpace M]
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    ∃ P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x), ∀ s t : ℝ,
      IsSymplectomorphism w w (P.diffeo (actual_stationary_native_section_is_smoothTimeField X hX) t s) := by
  obtain ⟨P⟩ := exists_actual_global_time_flow_compact _ (actual_stationary_native_section_is_smoothTimeField X hX)
  exact ⟨P,actual_global_hamiltonian_flow_isSymplectomorphism w H hH X hHam hX P⟩

end Native

section OriginalLiouville
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The same genuine time diffeomorphisms preserve the actual
normalized signed top form and the original chart-density measure. -/
theorem actual_global_hamiltonian_flow_preserves_book_liouville [LindelofSpace M]
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M)))
    (P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x)) (s t : ℝ) :
    let φ := P.diffeo (actual_stationary_native_section_is_smoothTimeField X hX) t s
    IsSymplectomorphism w w φ ∧
    Form.pullback φ (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
    Measure.map φ η.measure=η.measure := by
  let φ := P.diffeo (actual_stationary_native_section_is_smoothTimeField X hX) t s
  have hφ : IsSymplectomorphism w w φ :=
    actual_global_hamiltonian_flow_isSymplectomorphism w H hH X hHam hX P s t
  exact ⟨hφ,actual_original_symplectomorphism_preserves_normalized_top_volume w w φ hφ,
    actual_original_symplectomorphism_liouville_map_eq w w η η φ hφ⟩

theorem exists_actual_compact_hamiltonian_liouville_flow [CompactSpace M]
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    ∃ P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x), ∀ s t : ℝ,
      let φ := P.diffeo (actual_stationary_native_section_is_smoothTimeField X hX) t s
      IsSymplectomorphism w w φ ∧
      Form.pullback φ (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
      Measure.map φ η.measure=η.measure := by
  obtain ⟨P⟩ := exists_actual_global_time_flow_compact _ (actual_stationary_native_section_is_smoothTimeField X hX)
  exact ⟨P,actual_global_hamiltonian_flow_preserves_book_liouville w η H hH X hHam hX P⟩

end OriginalLiouville

#print axioms actual_stationary_native_section_is_smoothTimeField
#print axioms actual_global_hamiltonian_flow_isSymplectomorphism
#print axioms exists_actual_compact_hamiltonian_symplectic_flow
#print axioms actual_global_hamiltonian_flow_preserves_book_liouville
#print axioms exists_actual_compact_hamiltonian_liouville_flow
end CannasHarness.Smooth.Ch18ActualFlowPreservation
