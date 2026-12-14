import CannasHarness.Chapter28ActualFiniteBookRangeTransport
import CannasHarness.Chapter28ActualUnmarkedSupportedActiveSpan

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalUnmarkedFiniteBookActiveFace
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualUnmarkedPrimitiveConditionalSupports
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter28ActualUnmarkedSupportedActiveSpan
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- From the finite half-space presentation of the original moment
in its exact period-one coordinates, derive convexity on the native
moment range, then global support from its own primitive columns.
The original central fiber's preconnectedness is explicit. No
initial marking or assumption that the book rows form a basis. -/
theorem actualOriginalUnmarkedFiniteBook_activeSpan_supports
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) (μ : M → D★)
    (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (ν : F → (N → ℝ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) = finiteHalfspacePolytope ν bound rows)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★))) :
    Convex ℝ (range μ) ∧ μ ⁻¹' ({μ p} : Set D★) = ψ.orbit p ∧
      actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p) =
        fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) ∧
      ∃ (K : Type) (hK : Fintype K) (φ : K → ψ.stabilizer p →ₜ* Circle),
        letI : Fintype K := hK
        ∃ L : ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ,
          let a := actualUnmarkedPrimitiveCharacterColumn L
          ∀ (k : K) (q : M), μ q (actualUnmarkedPrimitiveAmbientVelocity a k) ≤
            μ p (actualUnmarkedPrimitiveAmbientVelocity a k) := by
  have hCv : Convex ℝ (range μ) := actualOriginalMomentRange_convex_of_finiteBookReadout μ ν bound rows hImage
  obtain ⟨K,hK,φ,L,hFiber,hSupport⟩ :=
    exists_actualOriginalUnmarkedPrimitive_supports_of_convexPreconnected ψ p Ω μ hμ hω hEff hToric hCv hConn
  letI : Fintype K := hK
  have hSpan := actualOriginalUnmarkedSupportedActiveSpan_eq_fullLine ψ p Ω μ hμ L ν bound rows hImage hSupport
  exact ⟨hCv,hFiber,hSpan,⟨K,hK,φ,L,hSupport⟩⟩

/-- For the actual equality face of the same finite presentation,
the direction space is exactly the annihilator of the original
full stabilizer line and its codimension is that line's dimension.
The face and its directions are not changed or manufactured. -/
theorem actualOriginalUnmarkedFiniteBook_activeFace_direction_codimension
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) (μ : M → D★)
    (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (ν : F → (N → ℝ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) = finiteHalfspacePolytope ν bound rows)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★))) :
    let x := actualOriginalActiveFaceMoment μ p
    let H := fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
    actualFiniteActiveFaceDirection ν bound rows x = H.dualAnnihilator ∧
      Fintype.card N - finrank ℝ (actualFiniteActiveFaceDirection ν bound rows x) = finrank ℝ H := by
  let x := actualOriginalActiveFaceMoment μ p
  let H := fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
  change actualFiniteActiveFaceDirection ν bound rows x = H.dualAnnihilator ∧
    Fintype.card N - finrank ℝ (actualFiniteActiveFaceDirection ν bound rows x) = finrank ℝ H
  have hx : x ∈ finiteHalfspacePolytope ν bound rows := hImage ▸ mem_range_self p
  have hSpan : actualFiniteActiveNormalSpan ν bound rows x = H :=
    (actualOriginalUnmarkedFiniteBook_activeSpan_supports ψ p Ω μ hμ hω hEff hToric
      ν bound rows hImage hConn).2.2.1
  have hDirection := actualFiniteActiveFaceDirection_eq_annihilator ν bound rows x hx
  have hCodim := actualFiniteActiveFace_finrank_add_normalSpan ν bound rows x hx
  rw [hSpan] at hDirection hCodim
  rw [Module.finrank_pi ℝ] at hCodim
  exact ⟨hDirection, by omega⟩

#print axioms actualOriginalUnmarkedFiniteBook_activeSpan_supports
#print axioms actualOriginalUnmarkedFiniteBook_activeFace_direction_codimension
end CannasHarness.Chapter28ActualOriginalUnmarkedFiniteBookActiveFace
