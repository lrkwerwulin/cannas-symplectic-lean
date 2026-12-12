import CannasHarness.Chapter09WeinsteinCotangentHistoricalBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasWeinsteinCotangentIndependentGate
open CannasHarness.Smooth Ch09CanonicalZeroSection Ch09CotangentTubePullback
open Ch09WeinsteinCotangentEndpoint Ch09WeinsteinCotangentOpen Ch09WeinsteinCotangentHistoricalBridge
open Ch08NativeSymplecticPullback
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "B" => CotangentModel F
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

theorem raw_original9_3_no_Nonempty (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    OriginalWeinsteinCotangentOpen S w:=weinstein_cotangent_theorem_9_3 S w hLag

theorem raw_true_native_symplectomorphism (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,zero p∈U) (_ : ∀ p : N,S.inclusion p∈V)
      (φ : U≃ₘ⟮IC,IE⟯V),
      (∀ p : N,(φ ⟨zero p,hz p⟩ : M)=S.inclusion p) ∧
      IsSymplectomorphism (restrict U (canonicalSymplectic (F := F) (N := N))) (restrict V w) φ :=
  weinstein_cotangent_symplectomorphism S w hLag

theorem raw_both_actual_native_inverse_identities (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,zero p∈U) (_ : ∀ p : N,S.inclusion p∈V)
      (φ : U≃ₘ⟮IC,IE⟯V),
      (∀ p : N,(φ ⟨zero p,hz p⟩ : M)=S.inclusion p) ∧
      (∀ q : U,Form.pullback (E := B) φ (restrict V w).form q=(restrict U canonicalSymplectic).form q) ∧
      (∀ q : U,φ.symm (φ q)=q) ∧ (∀ y : V,φ (φ.symm y)=y) :=
  weinstein_cotangent_native_inverse S w hLag

theorem raw_empty_original9_3 [IsEmpty N] (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    OriginalWeinsteinCotangentOpen S w:=weinstein_cotangent_theorem_9_3 S w hLag

theorem raw_exact_historical_API_nonempty [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) :
    weinsteinCotangentNeighborhoodStatement S w:=historical_api_from_original9_3 S w

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] in
theorem raw_actual_historical_empty_obstruction [IsEmpty N] [Nonempty M]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) : ¬weinsteinCotangentNeighborhoodStatement S w:=
  historical_empty_representation_obstruction S w hLag

theorem raw_literal_negative_d_lambda (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,zero p∈U) (_ : ∀ p : N,S.inclusion p∈V)
      (φ : U≃ₘ⟮IC,IE⟯V),
      (∀ p : N,(φ ⟨zero p,hz p⟩ : M)=S.inclusion p) ∧
      ∀ q : U,(show B [⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := B) φ (restrict V w).form q)=
        (show B [⋀^Fin 2]→L[ℝ]ℝ from -(tautologicalForm (E := F) (M := N)).exteriorDerivative (q:C)) := by
  obtain ⟨U,V,hz,hi,φ,hFix,hPB⟩:=weinstein_cotangent_theorem_9_3 S w hLag
  refine ⟨U,V,hz,hi,φ,hFix,?_⟩
  intro q
  have h:=hPB q
  rw [restrict_form] at h
  exact h

omit [FiniteDimensional ℝ F] [CompactSpace N] in
theorem raw_whole_ambient_tautological_zero (p : N) :
    tautologicalForm (E := F) (M := N) (zero p)=0:=tautological_at_zero p

omit [FiniteDimensional ℝ F] [CompactSpace N] in
theorem raw_actual_zero_canonical_pullback :
    Form.pullback (E := F) (zero (F := F) (N := N)) (canonicalCotangentForm (E := F) (M := N))=0:=
  zero_pullback_canonical

omit [FiniteDimensional ℝ F] [CompactSpace N] in
theorem raw_native_zero_immersion : IsImmersion (E := B) (F := F) (zero (F := F) (N := N)):=
  ⟨zero_smooth,zero_injective_derivative⟩

omit [SigmaCompactSpace M] in
theorem raw_both_real_tube_source_Lagrangians (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (e : PartialDiffeomorph IC IE C M ∞) (hz : ∀ p : N,zero p∈e.source)
    (he : ∀ p : N,e (zero p)=S.inclusion p) :
    IsLagrangianSubmanifold (restrict (tubeOpen e) (canonicalSymplectic (F := F) (N := N))) (tubeZeroSubmanifold e hz) ∧
      IsLagrangianSubmanifold (tubePullback e w) (tubeZeroSubmanifold e hz) :=
  ⟨canonical_tube_zero_lagrangian e hz,original_tube_zero_lagrangian S w hLag e hz he⟩

theorem raw_partial_endpoint_from_original_only [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    ∃ e : PartialDiffeomorph IC IE C M ∞,
      (∀ p : N,zero p∈e.source ∧ S.inclusion p∈e.target ∧ e (zero p)=S.inclusion p) ∧
      ∀ q∈e.source,Form.pullback (E := B) e w.form q=canonicalCotangentForm (E := F) (M := N) q:=
  exists_weinstein_cotangent_partial S w hLag

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_tube_map_derivative_invertible (e : PartialDiffeomorph IC IE C M ∞)
    (q : tubeOpen e) : (show B→L[ℝ]E from mfderiv IC IE (tubeMap e) q).IsInvertible:=
  tubeMap_invertible e q

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_tube_pullback_genuinely_symplectic (e : PartialDiffeomorph IC IE C M ∞)
    (w : SymplecticForm E M) :
    (tubePullback e w).form.IsSmooth ∧ (tubePullback e w).form.IsClosed ∧ (tubePullback e w).form.IsNondegenerate :=
  (tubePullback e w).isSymplectic

#print axioms raw_original9_3_no_Nonempty
#print axioms raw_true_native_symplectomorphism
#print axioms raw_both_actual_native_inverse_identities
#print axioms raw_empty_original9_3
#print axioms raw_exact_historical_API_nonempty
#print axioms raw_actual_historical_empty_obstruction
#print axioms raw_literal_negative_d_lambda
#print axioms raw_whole_ambient_tautological_zero
#print axioms raw_actual_zero_canonical_pullback
#print axioms raw_native_zero_immersion
#print axioms raw_both_real_tube_source_Lagrangians
#print axioms raw_partial_endpoint_from_original_only
#print axioms raw_actual_tube_map_derivative_invertible
#print axioms raw_actual_tube_pullback_genuinely_symplectic
end CannasWeinsteinCotangentIndependentGate
