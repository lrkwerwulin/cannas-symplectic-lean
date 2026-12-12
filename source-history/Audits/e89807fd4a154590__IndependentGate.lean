import CannasHarness.Chapter30ActualOriginalSignedPhaseLevelTangentComparison

/-! Literal inherited subtype topology, genuine tangent kernel, and
original signed regular phase model without supplied atlas,
quotient tangent equivalence, slice rank, or cover moment equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas.Raw
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualPhaseTangentReduction
open Ch30FiniteCoverVolume

section Level
variable {B F X : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,F)
local notation "K" => ActualStandardLevelCoordinates B F
local notation "IK" => 𝓘(ℝ,K)

theorem raw_fixed_slice_chart_topology
    (f : X→F) (hf : ContMDiff IB IF ∞ f) (c : F)
    (hRank : ∀ p : {x : X // f x=c},Surjective (mfderiv IB IF f p.val : B→L[ℝ]F))
    (p : {x : X // f x=c}) :
    let hDim := actual_native_fixed_level_standard_finrank f c hRank
    letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
    let a := actualNativeFixedLevelAmbientSplit f hf c hRank hDim p
    let b := chartAt K p
    b.source=(Subtype.val : {x : X // f x=c}→X) ⁻¹' a.source ∧
    b.target=(fun k : K=>(c,k)) ⁻¹' a.target ∧
    (∀ y : {x : X // f x=c}, b y=(a y.val).2) ∧
    ∀ k∈b.target,(b.symm k).val=a.symm (c,k) := by
  let hDim := actual_native_fixed_level_standard_finrank f c hRank
  letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
  let a := actualNativeFixedLevelAmbientSplit f hf c hRank hDim p
  let b := chartAt K p
  have he := (actual_native_fixed_level_ambient_split_spec f hf c hRank hDim p).2
  exact ⟨rfl,rfl,fun _=>rfl,fun k hk=>
    actual_fixed_level_chart_inverse_coe f c a.toOpenPartialHomeomorph he p k hk⟩

theorem raw_actual_slice_geometry_with_jet
    (f : X→F) (hf : ContMDiff IB IF ∞ f) (c : F)
    (hRank : ∀ p : {x : X // f x=c},Surjective (mfderiv IB IF f p.val : B→L[ℝ]F)) :
    ∃ A : ChartedSpace K {x : X // f x=c},
      letI := A
      IsManifold IK ∞ {x : X // f x=c} ∧
      ContMDiff IK IB ∞ (Subtype.val : {x : X // f x=c}→X) ∧
      ∀ p : {x : X // f x=c},
        let J : K→L[ℝ]B := mfderiv IK IB (Subtype.val : {x : X // f x=c}→X) p
        Injective J ∧ J.toLinearMap.range=(mfderiv IB IF f p.val : B→L[ℝ]F).toLinearMap.ker := by
  let hDim := actual_native_fixed_level_standard_finrank f c hRank
  let A := actualNativeFixedLevelChartedSpace f hf c hRank hDim
  exact ⟨A,actual_native_fixed_level_isManifold f hf c hRank hDim,
    actual_native_fixed_level_inclusion_smooth f hf c hRank hDim,
    fun p=>actual_native_fixed_level_inclusion_jet_range f hf c hRank hDim p⟩

#print axioms raw_fixed_slice_chart_topology
#print axioms raw_actual_slice_geometry_with_jet
end Level

section Original
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,K)

theorem raw_original_phase_reduced_tangent_comparison
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) (c : TD) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    let f := μ∘(Subtype.val : O→M)∘q
    let m : X→TD := μ∘s
    ∃ (hHam : IsMomentMap Ψ wUp f) (A : ChartedSpace K {x : X // m x=c}),
      letI := A
      IsManifold IK ∞ {x : X // m x=c} ∧
      ContMDiff IK IB ∞ (Subtype.val : {x : X // m x=c}→X) ∧
      ∀ x : {x : X // m x=c},
        let p : G×X := ((1:G),x.val)
        ∃ e : ActualNativePhaseReducedTangent Ψ wUp f hHam p ≃ₗ[ℝ] K,
          ∀ u : actualNativePhaseLevelJetModule (E:=ES) f p,
            (mfderiv IK IB (Subtype.val : {x : X // m x=c}→X) x : K→L[ℝ]B)
                (e (Submodule.Quotient.mk u)) =
              (mfderiv IS IB (Prod.snd : G×X→X) p : ES→L[ℝ]B) u.val :=
  actual_original_signed_phase_smooth_level_and_tangent_comparison
    (n:=n) ψ w hω μ hμ hmul O s q hq hPhase c

#print axioms raw_original_phase_reduced_tangent_comparison
end Original
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas.Raw
