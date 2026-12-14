import CannasHarness.HW23ActualBorelLiftedTriangleSquare
import Mathlib.Data.Complex.Basic

/-! RAW: actual complex singular cochain, prescribed genuine seam, three full
projected cofaces, and a merely vertical fourth edge. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelLiftedTriangleSquare.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelSquareStair
open CannasHarness.Smooth.HW23ActualSingularSignedSquare
open CannasHarness.Smooth.HW23ActualTriangleSquareClock
open CannasHarness.Ch17ActualKodairaThurston

theorem raw_actual_borel_triangle_vertical_normalized_edges
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*} (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i)) (covers : ∀ b, ∃ i, b ∈ opens i)
    (S : KTSingularSimplex (OrbitSpace G P) 2)
    (L : C(squareGlobalEntry,BorelSpace G P E))
    (hL : ∀ q, borelProjection G P E (L q) = S (triangleSquareClock q.val))
    (c : KTSingularSimplex (BorelSpace G P E) 1 → ℂ)
    (hc : (FreeAbelianGroup.lift c).comp (ktSingularBoundaryTwo (BorelSpace G P E)) = 0)
    (hv : ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ s, borelProjection G P E (e s) = b) → c e = 0) :
    let π : C(BorelSpace G P E,OrbitSpace G P) :=
      ⟨borelProjection G P E,borelProjection_continuous G P E⟩
    ∃ M : C(I × I,BorelSpace G P E),
      (∀ z, π (M z) = S (triangleSquareClock z)) ∧
      (∀ t : I, M (t,0) = L ⟨(t,0),Or.inl ⟨t.property,mem_singleton _⟩⟩) ∧
      (∀ t : I, M (0,t) = L ⟨(0,t),Or.inr ⟨mem_singleton _,t.property⟩⟩) ∧
      (∀ t : I, π (M (t,1)) = S (ktSingularVertex 2 2)) ∧
      π.comp (signedSquareBottom M) = ktSingularFace S 2 ∧
      π.comp (signedSquareRight M) = ktSingularFace S 0 ∧
      π.comp (signedSquareLeft M) = ktSingularFace S 1 ∧
      c (signedSquareBottom M) + c (signedSquareRight M) - c (signedSquareLeft M) = 0 := by
  obtain ⟨Q,hbal⟩ := actualBorelTriangleSquare_lift_normalized_balance
    G P E opens charts covers S L hL c hc hv
  obtain ⟨hb,hl⟩ := actualBorelTriangleSquare_entry_values Q
  obtain ⟨hf₂,hf₀,_,hf₁⟩ := actualBorelTriangleSquare_projected_edges Q
  exact ⟨Q.square,Q.projects,hb,hl,actualBorelTriangleSquare_top_vertical Q,hf₂,hf₀,hf₁,hbal⟩

#print axioms raw_actual_borel_triangle_vertical_normalized_edges
end CannasHarness.Smooth.HW23ActualBorelLiftedTriangleSquare.Raw
