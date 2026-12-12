import CannasHarness.Chapter30ActualFiniteSliceMomentDensity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal
open CannasHarness CannasHarness.Smooth CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace ActualFiniteIsotropyDHAudit

section Geometry
variable {G X M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

theorem raw_literal_original_finite_stabilizer_slice_cover
    (s : X→M) (hs : Continuous s) (z : X)
    [Finite (MulAction.stabilizer G (s z))]
    [MulAction (MulAction.stabilizer G (s z)) X]
    [ContinuousConstSMul (MulAction.stabilizer G (s z)) X]
    (hFix : ∀ a : MulAction.stabilizer G (s z),a•z=z)
    (hEquiv : ∀ (a : MulAction.stabilizer G (s z)) (x : X),s (a•x)=a.val • s x)
    (C : OpenPartialHomeomorph (G×X) M) (hz : ((1:G),z)∈C.source)
    (hC : EqOn (fun p : G×X => p.1 • s p.2) C C.source) :
    ∃ W : Set X, IsOpen W ∧ z∈W ∧
      IsOpen (actualSliceOrbitImage (G:=G) s W) ∧
      (∀ g : G,g•s z∈actualSliceOrbitImage (G:=G) s W) ∧
      IsCoveringMap (actualSliceOrbitProjection (G:=G) s W) := by
  obtain ⟨W,hInv,hW,hzW,hO,hCov⟩ :=
    exists_actual_finite_slice_original_orbit_cover (MulAction.stabilizer G (s z)) s hs z
      rfl hFix hEquiv C hz hC
  letI := actualFiniteSliceDeckAction (MulAction.stabilizer G (s z)) W hInv
  exact ⟨W,hW,hzW,hO,fun g => ⟨(g,z),⟨mem_univ _,hzW⟩,rfl⟩,hCov.isCoveringMap⟩
end Geometry

section Native
variable {M P : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates 4) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace P] [ChartedSpace (RealCoordinates 4) P]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ P] [MeasurableSpace P] [BorelSpace P]
local notation "ES" => RealCoordinates 4
local notation "IE" => 𝓘(ℝ,ES)

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace P] [BorelSpace P] in
theorem raw_native_cover_pullback_constructed (q : P→M) (hq : IsLocalDiffeomorph IE IE ∞ q)
    (w : SymplecticForm ES M) :
    ((Form.pullback q w.form : Form ES P 2)).IsSmooth ∧
      ((Form.pullback q w.form : Form ES P 2)).IsClosed ∧
        ((Form.pullback q w.form : Form ES P 2)).IsNondegenerate :=
  actual_native_local_diff_pullback_isSymplectic q hq w

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace P] [BorelSpace P] in
theorem raw_native_lift_true_moment_map
    (a : SmoothAction D G ES P) (b : SmoothAction D G ES M)
    (q : P→M) (hq : IsLocalDiffeomorph IE IE ∞ q)
    (ha : ∀ g p,q (a.action g p)=b.action g (q p))
    (w : SymplecticForm ES M) (hw : b.IsSymplectic w)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap b w μ) :
    ∃ wup : SymplecticForm ES P, wup.form=Form.pullback q w.form ∧ IsMomentMap a wup (fun p => μ (q p)) := by
  exact ⟨actualNativeLocalDiffPullbackSymplectic q hq w,rfl,
    (actual_native_symplectic_cover_lifts_original_hamiltonian a b q hq ha w hw μ hμ).2⟩

theorem raw_original_open_liouville_is_literal_restriction
    (w : SymplecticForm ES M) (η : LiouvilleMeasure (n:=2) w) (O : Opens M) :
    ∃ η₀ : LiouvilleMeasure (n:=2) (actual_dh_original_open_symplectic (n:=2) w O),
      Measure.map (Subtype.val : O→M) η₀.measure=η.measure.restrict O :=
  ⟨actual_dh_original_open_liouville (n:=2) w η O,actual_dh_original_open_liouville_map (n:=2) w η O⟩

variable {K : Type*} [Group K] [Fintype K] [T2Space P] [MulAction K P]

theorem raw_true_original_open_moment_Borel_weighted
    (w : SymplecticForm ES M) (η : LiouvilleMeasure (n:=2) w) (O : Opens M) [LindelofSpace O]
    (q : P→O) (hq : IsLocalDiffeomorph IE IE ∞ q) (hC : IsQuotientCoveringMap q K)
    (ηup : LiouvilleMeasure (n:=2) (actualNativeLocalDiffPullbackSymplectic q hq
      (actual_dh_original_open_symplectic (n:=2) w O)))
    (μ : M→ℝ) (hμ : Measurable μ) (A : Set ℝ) (r : ℝ→ℝ≥0∞)
    (h : (Measure.map (fun p => μ (q p).val) ηup.measure).restrict A=
      ((volume : Measure ℝ).restrict A).withDensity r)
    (B : Set ℝ) (hB : MeasurableSet B) (hBA : B⊆A) :
    η.measure (μ ⁻¹' B∩(O:Set M))=
      ∫⁻ t in B,r t/(Fintype.card K:ℝ≥0∞) ∂volume := by
  have he := actual_original_open_finite_cover_DH_density (n:=2)
    w η O q hq hC ηup μ hμ volume A r h
  have heB := congrArg (fun a : Measure ℝ => a B) he
  rw [Measure.restrict_apply hB,inter_eq_left.mpr hBA,Measure.map_apply hμ hB,
    Measure.restrict_apply (hμ hB),withDensity_apply _ hB,Measure.restrict_restrict_of_subset hBA] at heB
  exact heB
end Native

#print axioms raw_literal_original_finite_stabilizer_slice_cover
#print axioms raw_native_cover_pullback_constructed
#print axioms raw_native_lift_true_moment_map
#print axioms raw_original_open_liouville_is_literal_restriction
#print axioms raw_true_original_open_moment_Borel_weighted
end ActualFiniteIsotropyDHAudit
