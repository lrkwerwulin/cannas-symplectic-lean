import CannasHarness.Chapter30ActualOriginalDeckBetaIsotropyRefinement

/-! Start from the real phase covering, not a chosen stabilizer
refinement. Directly audit the actual H cosets, equimass of all
Borel pieces, and the exact divisor on the actual open of the
original orbit quotient. No freeness or effectivity is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement.Independent
open Ch30FiniteCoverVolume Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralSliceIsotropy Ch30ActualInvariantBeta
open Ch30ActualLiteralImageLevelOrbitQuotient

section Raw
variable {K E L Q : Type*} [Group K] [MulAction K L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
  [TopologicalSpace Q] [MeasurableSpace L] [MeasurableSpace Q] {m : ℕ}
local notation "EU" => RealCoordinates (2*m)

def RawBetaRefinement (β : SymplecticForm E L) (a b : EU≃L[ℝ]E)
    (u x : L) (V : Opens L) (p : L→Q) : Prop :=
  let H := MulAction.stabilizer K x
  ∃ (U : ActualFiniteIsotropyNeighborhood K x) (A : Opens Q)
    (hA : p '' (U.carrier:Set L)=(A:Set Q)),
    let σ := actualBetaNativeWindowMeasure β a u V
    let τ := actualBetaNativeWindowMeasure β b x U.carrier
    let P := actualShrunkenOrbitMap p U.carrier A hA
    (U.carrier:Set L)⊆V ∧ p x∈A ∧
    p ⁻¹' (A:Set Q)⊆(V:Set L) ∧
    IsOpenQuotientMap P ∧
    (letI := actualIsotropyNeighborhoodAction U
     ∀ y z,P y=P z ↔ y∈MulAction.orbit H z) ∧
    (⋃ r : K ⧸ H,actualStabilizerCosetSheet H (U.carrier:Set L) r)=p ⁻¹' (A:Set Q) ∧
    Pairwise (Disjoint on actualStabilizerCosetSheet H (U.carrier:Set L)) ∧
    (∀ r,IsOpen (actualStabilizerCosetSheet H (U.carrier:Set L) r)) ∧
    (∀ B : Set Q,MeasurableSet B →
      (∀ r : K ⧸ H,σ (actualStabilizerCosetSheet H (p ⁻¹' B ∩ (U.carrier:Set L)) r)=τ (p ⁻¹' B)) ∧
      σ (p ⁻¹' (B∩(A:Set Q)))=(Nat.card (K ⧸ H):ℝ≥0∞)*τ (p ⁻¹' B)) ∧
    Measure.comap (Subtype.val : A→Q)
        ((Nat.card K : ℝ≥0∞)⁻¹ • Measure.map p σ) =
      (Nat.card H : ℝ≥0∞)⁻¹ •
        Measure.map P (Measure.comap (Subtype.val : U.carrier→L) τ)

theorem raw_beta_changed_center_measure_and_cosets (β : SymplecticForm E L) (a b : EU≃L[ℝ]E)
    (u x : L) (V : Opens L) (p : L→Q) (h : ActualBetaIsotropyRefinement K β a b u V p x) :
    RawBetaRefinement (K:=K) β a b u x V p := by
  obtain ⟨U,A,hA,hU,_,hx,hM⟩ := h
  exact ⟨U,A,hA,hU,hx,hM.inside_coarse,hM.actual_open_quotient,hM.exact_smaller_orbits,
    hM.exact_sheets,hM.disjoint_sheets,hM.open_sheets,
    fun B hB=>⟨fun r=>(hM.equal_sheet_masses B hB r).2,hM.total_mass_index B hB⟩,
    hM.same_on_literal_open⟩
end Raw

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X] [T2Space X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "IB" => 𝓘(ℝ,B)

theorem raw_actual_original_phase_cover_refined_normalization
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O)
    (hQ : IsLocalDiffeomorph ((ID).prod (IB)) IS ∞ q)
    (hE : (Subtype.val : O→M)∘q=fun t=>ψ.action t.1 (s t.2))
    (K : Subgroup G) [Finite K] [MulAction K X]
    (hC : letI := actualDiagonalSliceAction (S:=X) K; IsQuotientCoveringMap q K)
    (hS : ∀ k : K,ContMDiff IB IB ∞ (fun x : X=>k•x))
    (c : TD) (u : ActualNativeFixedLevel (μ∘s) c) (hU : ψ.stabilizer (s u.val)=K) :
    let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X := ⟨O,s,q,hQ,hE⟩
    letI := W.levelChart μ c hμ hmul
    letI : IsManifold IK ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
    letI := W.deckLevelAction K μ hμ c hC
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI : MeasurableSpace Q := borel Q
    letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
    let p : W.Level μ c→Q := fun x=>actualOriginalLiteralFixedLevelOrbitClass μ hμ c
      ⟨s x.val,x.property⟩
    ∃ (β : SymplecticForm KS (W.Level μ c)) (m : ℕ) (a : RealCoordinates (2*m)≃L[ℝ]KS)
      (V : Opens (W.Level μ c)),
      β.form=Form.pullback (E:=KS) (s∘(Subtype.val : W.Level μ c→X)) η.form ∧ u∈V ∧
      ∀ x∈V,(MulAction.stabilizer K x).map K.subtype=ψ.stabilizer (s x.val) ∧
        ∀ b : RealCoordinates (2*m)≃L[ℝ]KS,RawBetaRefinement (K:=K) β a b u x V p := by
  let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X := ⟨O,s,q,hQ,hE⟩
  letI := W.levelChart μ c hμ hmul
  letI : IsManifold IK ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
  letI := W.deckLevelAction K μ hμ c hC
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI : MeasurableSpace Q := borel Q
  letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
  obtain ⟨β,m,a,V,hβ,hu,_,_,h⟩ :=
    exists_actual_original_deck_beta_isotropy_refinement W K hC μ hμ c hω hmul hS u hU
  refine ⟨β,m,a,V,hβ,hu,fun x hx=>⟨(h x hx).1,fun b=>?_⟩⟩
  exact raw_beta_changed_center_measure_and_cosets β a b u x V (W.originalOrbitAnchor μ hμ c)
    ((h x hx).2 b)

#print axioms raw_beta_changed_center_measure_and_cosets
#print axioms raw_actual_original_phase_cover_refined_normalization
#print axioms actual_finite_stabilizer_index_weight
end CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement.Independent
