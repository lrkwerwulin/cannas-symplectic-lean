import CannasHarness.Chapter18ActualTimeHamiltonianGlobalPreservation

/-! Actual complete noncompact Hamiltonian motion from spatially
compact support on each bounded time interval. The hypothesis is
on the scalar function, not on the vector field or the flow.
Each true time map fixes the exterior of an actual compact set. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation
open Ch06ActualTimeFlow Ch30ActualTopWedge

/-- Uniform spatial support of H on each compact time window. A
single fixed compact subset for all t is not required. -/
def ActualHamiltonianFunctionSupportOnTimeWindows {M : Type*} [TopologicalSpace M]
    (H : ℝ×M→ℝ) : Prop :=
  ∀ a b : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ t∈Icc a b, ∀ x∉K, H (t,x)=0

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

omit [IsManifold IE ∞ M] in
theorem actual_hamiltonian_spatial_derivative_zero_off_closed_carrier
    (H : ℝ×M→ℝ) (t : ℝ) (K : Set M) (hK : IsClosed K)
    (hH : ∀ z∉K, H (t,z)=0) (x : M) (hx : x∉K) :
    mfderiv IE IR (fun z : M => H (t,z)) x=0 := by
  have he : (fun z : M => H (t,z)) =ᶠ[𝓝 x] (fun _ : M => (0:ℝ)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
    exact hH z hz
  rw [he.mfderiv_eq (I:=IE) (I':=IR),mfderiv_const]

variable [FiniteDimensional ℝ E]

theorem actual_hamiltonian_field_zero_off_closed_function_carrier
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) {V : ActualTimeField E M}
    (hHam : ActualTimeHamiltonianEquation w H V)
    (t : ℝ) (K : Set M) (hK : IsClosed K) (hH : ∀ z∉K, H (t,z)=0)
    (x : M) (hx : x∉K) :
    V t x=0 := by
  apply w.isSymplectic.2.2 x (V t x)
  intro u
  rw [hHam t x u,actual_hamiltonian_spatial_derivative_zero_off_closed_carrier (E:=E) H t K hK hH x hx]
  rfl

variable [T2Space M]

theorem actual_hamiltonian_function_support_gives_time_field_support
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) {V : ActualTimeField E M}
    (hHam : ActualTimeHamiltonianEquation w H V)
    (hH : ActualHamiltonianFunctionSupportOnTimeWindows H) :
    ActualTimeSupportOnCompactIntervals V := by
  intro a b
  obtain ⟨K,hK,hZ⟩ := hH a b
  exact ⟨K,hK,fun t ht x hx => actual_hamiltonian_field_zero_off_closed_function_carrier
    w H hHam t K hK.isClosed (hZ t ht) x hx⟩

omit [FiniteDimensional ℝ E] in
theorem actual_time_flow_fixed_at_stationary_point_on_window
    {V : ActualTimeField E M} (hV : SmoothTimeField V) (P : ActualGlobalTimeFlow V)
    {a b s t : ℝ} (hs : s∈Ioo a b) (ht : t∈Ioo a b)
    (x : M) (hZ : ∀ r∈Ioo a b, V r x=0) :
    P.eval t s x=x := by
  have hc : ActualTimeSolutionOn V (Ioo a b) (fun _ : ℝ => x) := by
    apply (timeSolution_iff_direction V (Ioo a b) (fun _ : ℝ => x)).2
    intro r hr
    refine ⟨(hasMFDerivAt_const (I:=IR) (I':=IE) x r).mdifferentiableAt,?_⟩
    rw [mfderiv_const,hZ r hr]
    rfl
  have hp : ActualTimeSolutionOn V (Ioo a b) (fun r => P.eval r s x) :=
    fun r _ => P.derivative s x r (mem_univ r)
  exact (native_time_solution_unique V hV hs (fun _ => x) (fun r => P.eval r s x)
    hc hp (P.diagonal s x).symm ht).symm

omit [FiniteDimensional ℝ E] in
/-- Two-sided fixation and saturation with the actual compact
carrier for a slightly larger time window, by ODE uniqueness. -/
theorem actual_time_flow_maps_have_common_compact_carrier
    {V : ActualTimeField E M} (hV : SmoothTimeField V) (P : ActualGlobalTimeFlow V)
    (hSup : ActualTimeSupportOnCompactIntervals V) (s t : ℝ) :
    ∃ K : Set M, IsCompact K ∧
      (∀ x∉K, P.eval t s x=x ∧ P.eval s t x=x) ∧
      (∀ x, P.eval t s x∈K ↔ x∈K) ∧
      IsCompact (closure {x : M | P.eval t s x≠x}) := by
  let a := min s t-1
  let b := max s t+1
  have hl : a<min s t := sub_lt_self _ zero_lt_one
  have hr : max s t<b := lt_add_of_pos_right _ zero_lt_one
  have hs : s∈Ioo a b := ⟨hl.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hr⟩
  have ht : t∈Ioo a b := ⟨hl.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hr⟩
  obtain ⟨K,hK,hZ⟩ := hSup a b
  have hFix (x : M) (hx : x∉K) : P.eval t s x=x ∧ P.eval s t x=x := by
    have hz (r : ℝ) (hr' : r∈Ioo a b) : V r x=0 := hZ r (Ioo_subset_Icc_self hr') x hx
    exact ⟨actual_time_flow_fixed_at_stationary_point_on_window hV P hs ht x hz,
      actual_time_flow_fixed_at_stationary_point_on_window hV P ht hs x hz⟩
  refine ⟨K,hK,hFix,?_,?_⟩
  · intro x
    constructor
    · intro hx
      by_contra h
      exact h ((hFix x h).1 ▸ hx)
    · intro hx
      by_contra h
      have hInv : P.eval s t (P.eval t s x)=x :=
        (P.composition hV s t s x).trans (P.diagonal s x)
      have he : P.eval t s x=x := (hFix (P.eval t s x) h).2.symm.trans hInv
      exact h (by rw [he]; exact hx)
  · apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (hFix x h).1

/-- Actual all-real-time flow, with original symplectic equation and
compactly supported time maps, with NO compactness hypothesis on M. -/
theorem exists_actual_noncompact_time_hamiltonian_symplectic_flow
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField E M} (hHam : ActualTimeHamiltonianEquation w H V)
    (hV : SmoothTimeField V) (hSup : ActualHamiltonianFunctionSupportOnTimeWindows H) :
    ∃ P : ActualGlobalTimeFlow V, ∀ s t : ℝ, IsSymplectomorphism w w (P.diffeo hV t s) ∧
      IsCompact (closure {x : M | P.eval t s x≠x}) := by
  have hVs := actual_hamiltonian_function_support_gives_time_field_support w H hHam hSup
  obtain ⟨P⟩ := exists_actual_global_time_flow V hV hVs
  exact ⟨P,fun s t => ⟨actual_time_hamiltonian_global_flow_isSymplectomorphism w H hH hHam hV P s t,
    (actual_time_flow_maps_have_common_compact_carrier hV P hVs s t).elim (fun _ ha => ha.2.2.2)⟩⟩

end Native

section OriginalMeasure
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

/-- Literal Def.30.1 whole Liouville measure (not an abstract
volume or a local density), on the true supported noncompact flow. -/
theorem exists_actual_noncompact_time_hamiltonian_liouville_flow
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField ES M} (hHam : ActualTimeHamiltonianEquation w H V)
    (hV : SmoothTimeField V) (hSup : ActualHamiltonianFunctionSupportOnTimeWindows H) :
    ∃ P : ActualGlobalTimeFlow V, ∀ s t : ℝ, IsSymplectomorphism w w (P.diffeo hV t s) ∧
      Form.pullback (P.eval t s) (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
      Measure.map (P.eval t s) η.measure=η.measure ∧
      ∃ K : Set M, IsCompact K ∧ (∀ x∉K, P.eval t s x=x ∧ P.eval s t x=x) ∧
        (∀ x, P.eval t s x∈K ↔ x∈K) ∧ IsCompact (closure {x : M | P.eval t s x≠x}) := by
  have hVs := actual_hamiltonian_function_support_gives_time_field_support w H hHam hSup
  obtain ⟨P⟩ := exists_actual_global_time_flow V hV hVs
  refine ⟨P,fun s t => ?_⟩
  obtain ⟨hφ,hΩ,hη⟩ := actual_time_hamiltonian_global_flow_preserves_original_liouville w η H hH hHam hV P s t
  exact ⟨hφ,hΩ,hη,actual_time_flow_maps_have_common_compact_carrier hV P hVs s t⟩

/-- Original autonomous complete branch on a possibly noncompact
manifold, with exact fixation off the same support of the given H. -/
theorem exists_actual_noncompact_compactly_supported_hamiltonian_liouville_flow
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (H : M→ℝ) (hH : ContMDiff IE IR ∞ H) (hSup : HasCompactSupport H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (hX : ContMDiff IE (IE).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle IE M))) :
    ∃ P : ActualGlobalTimeFlow (fun (_ : ℝ) x => X x), ∀ s t : ℝ,
      Form.pullback (P.eval t s) w.form=w.form ∧
      Form.pullback (P.eval t s) (actualOriginalSmoothSymplecticVolume w)=actualOriginalSmoothSymplecticVolume w ∧
      Measure.map (P.eval t s) η.measure=η.measure ∧
      (∀ x∉tsupport H, P.eval t s x=x) := by
  let G : ℝ×M→ℝ := fun q => H q.2
  let V : ActualTimeField ES M := fun _ x => X x
  have hG : ContMDiff IP IR ∞ G := hH.comp contMDiff_snd
  have hV : SmoothTimeField V := actual_stationary_native_section_is_smoothTimeField X hX
  have hGsup : ActualHamiltonianFunctionSupportOnTimeWindows G := by
    intro _ _
    exact ⟨tsupport H,hSup,fun _ _ _ hx => image_eq_zero_of_notMem_tsupport (f:=H) hx⟩
  have hGh : ActualTimeHamiltonianEquation w G V := fun _ x u => hHam x u
  obtain ⟨P,hP⟩ := exists_actual_noncompact_time_hamiltonian_liouville_flow w η G hG hGh hV hGsup
  refine ⟨P,fun s t => ?_⟩
  obtain ⟨h2,hΩ,hη,_⟩ := hP s t
  refine ⟨h2,hΩ,hη,?_⟩
  intro x hx
  have hZ : X x=0 :=
    actual_hamiltonian_field_zero_off_closed_function_carrier w G hGh 0 (tsupport H)
      (isClosed_tsupport H) (fun _ hp => image_eq_zero_of_notMem_tsupport (f:=H) hp) x hx
  have hc : ActualTimeSolutionOn V univ (fun _ : ℝ => x) := by
    apply (timeSolution_iff_direction V univ (fun _ : ℝ => x)).2
    intro r _
    refine ⟨(hasMFDerivAt_const (I:=IR) (I':=IE) x r).mdifferentiableAt,?_⟩
    change (mfderiv IR IE (fun _ : ℝ => x) r) (1:ℝ)=X x
    rw [mfderiv_const,hZ]
    rfl
  exact (P.unique hV s x (fun _ => x) hc rfl t).symm

end OriginalMeasure
#print axioms actual_hamiltonian_spatial_derivative_zero_off_closed_carrier
#print axioms actual_hamiltonian_field_zero_off_closed_function_carrier
#print axioms actual_hamiltonian_function_support_gives_time_field_support
#print axioms actual_time_flow_fixed_at_stationary_point_on_window
#print axioms actual_time_flow_maps_have_common_compact_carrier
#print axioms exists_actual_noncompact_time_hamiltonian_symplectic_flow
#print axioms exists_actual_noncompact_time_hamiltonian_liouville_flow
#print axioms exists_actual_noncompact_compactly_supported_hamiltonian_liouville_flow
end CannasHarness.Smooth.Ch18ActualFlowPreservation
