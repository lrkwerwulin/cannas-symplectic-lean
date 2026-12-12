import CannasHarness.Chapter30ActualRegularBookFiniteOrbitCover

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30FiniteStabilizerChart
open CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace CannasActualRegularFiniteOrbitAudit

section PureNative
variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [FiniteDimensional ℝ E]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

theorem raw_actual_invariant_left_inverse_of_orbit_differential
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun q : G×M=>q.1 • q.2))
    (hi : Injective (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p)) :
    ∃ P : E→L[ℝ]D, (∀ u : D,P (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p u)=u) ∧
      ∀ (a : MulAction.stabilizer G p) v,P (actualStabilizerNativeJet (E:=E) p a v)=P v := by
  obtain ⟨P,hP,hInv⟩ := exists_actual_native_orbit_projection p ha hi
  exact ⟨P,DFunLike.congr_fun hP,fun a=>DFunLike.congr_fun (hInv a)⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M]
theorem raw_actual_smooth_transverse_slice_native_inclusion
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun q : G×M=>q.1 • q.2))
    (hi : Injective (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p)) :
    ∃ A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p,
      A.inclusion A.origin=p ∧
      HasMFDerivAt 𝓘(ℝ,A.normal) IE A.inclusion A.origin A.normal.subtypeL ∧
      (∀ (a : MulAction.stabilizer G p) z,A.inclusion (A.actionPoint a z)=a.val • A.inclusion z) := by
  obtain ⟨A⟩ := exists_actual_finite_native_transverse_data p ha hi
  exact ⟨A,A.inclusion_origin,A.inclusion_has_native_derivative,A.inclusion_equivariant⟩
end PureNative

section Original
variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
variable [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_original_regular_moment_open_orbit_product_germ
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M→TD)
    (hm : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hr : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) :
    letI := actualBookRegularAction ψ
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p)
        (C : PartialDiffeomorph 𝓘(ℝ,D×A.normal) IE (G×A.slice) M ∞),
      ((1:G),A.origin)∈C.source ∧ C (1,A.origin)=p ∧
        EqOn (fun q : G×A.slice=>ψ.action q.1 (A.inclusion q.2)) C C.source := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,C,ho,he⟩ := exists_actual_book_regular_finite_orbit_germ ψ w μ hm p hr
  have hEq : EqOn (fun q : G×A.slice=>ψ.action q.1 (A.inclusion q.2)) C C.source := he
  refine ⟨A,C,ho,?_,hEq⟩
  rw [←hEq ho]
  change ψ.action 1 (A.inclusion A.origin)=p
  rw [A.inclusion_origin,ψ.one]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space M]

theorem raw_actual_regular_original_finite_cover_contains_all_orbit_points
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M→TD)
    (hm : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hr : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) :
    letI := actualBookRegularAction ψ
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p) (W : Set A.slice),
      IsOpen W ∧ A.origin∈W ∧ IsOpen (actualSliceOrbitImage (G:=G) A.inclusion W) ∧
        ψ.orbit p⊆actualSliceOrbitImage (G:=G) A.inclusion W ∧
        IsCoveringMap (actualSliceOrbitProjection (G:=G) A.inclusion W) := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,W,hInv,hW,hz,hO,hOrb,hCov⟩ := exists_actual_book_regular_finite_orbit_cover ψ w μ hm p hr
  letI := actualBookRegularSliceAction ψ p A
  letI := actualFiniteSliceDeckAction (ψ.stabilizer p) W hInv
  exact ⟨A,W,hW,hz,hO,fun _ ⟨g,he⟩=>he ▸ hOrb g,hCov.isCoveringMap⟩
end Original

#print axioms raw_actual_invariant_left_inverse_of_orbit_differential
#print axioms raw_actual_smooth_transverse_slice_native_inclusion
#print axioms raw_original_regular_moment_open_orbit_product_germ
#print axioms raw_actual_regular_original_finite_cover_contains_all_orbit_points
end CannasActualRegularFiniteOrbitAudit
