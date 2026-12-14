import CannasHarness.HW23ActualBorelTriangleEntry
import CannasHarness.HW23ActualBorelLiftChoice

/-! HW23(2c), footnote 20: every vertically normalized closed relative
edge cochain descends to an actual closed relative cochain on the orbit space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelRelativeDescent

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelLiftChoice
open CannasHarness.Smooth.HW23ActualBorelTriangleEntry
open CannasHarness.Smooth.HW23ActualBorelLiftedTriangleSquare
open CannasHarness.Smooth.HW23ActualSingularSignedSquare
open CannasHarness.Ch17ActualKodairaThurston

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- Every honest base singular edge has an honest singular edge above it,
on exactly the same continuous parameter, not just with the prescribed endpoints. -/
theorem actualBorelProjection_covers_edges (e₀ : E)
    (a : KTSingularSimplex (OrbitSpace G P) 1) :
    ∃ e : KTSingularSimplex (BorelSpace G P E) 1,
      (actualBorelEdgeProjection G P E).comp e = a := by
  obtain ⟨q,hq⟩ := actualBorelLiftPoint_nonempty G P E e₀ (a (ktSingularVertex 1 0))
  obtain ⟨e,_,he⟩ := actualBorelProjection_lift_singularEdge G P E opens charts covers a q hq
  exact ⟨e,he⟩

include opens charts covers in
/-- Genuine normalized relative cochain descent, with exact cocycle signs
and exact pullback on every original edge. Relative vanishing is tested on
the entire continuous edge, not just on the two endpoints. -/
theorem actualBorelNormalizedRelativeEdge_descends
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)
    {K : Type*} [AddCommGroup K] (A : Set (OrbitSpace G P))
    (c : ActualEdgeCochain (BorelSpace G P E) K) (hc : actualEdgeCocycle c)
    (hA : ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
      (∀ t, borelProjection G P E (e t) ∈ A) → c e = 0)
    (hv : ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ t, borelProjection G P E (e t) = b) → c e = 0) :
    ∃ d : ActualEdgeCochain (OrbitSpace G P) K,
      actualEdgeCocycle d ∧
      (∀ a : KTSingularSimplex (OrbitSpace G P) 1, (∀ t, a t ∈ A) → d a = 0) ∧
      actualEdgePullback (actualBorelEdgeProjection G P E) d = c := by
  classical
  let π := actualBorelEdgeProjection G P E
  have hsurj (a : KTSingularSimplex (OrbitSpace G P) 1) :
      ∃ e : KTSingularSimplex (BorelSpace G P E) 1, π.comp e = a :=
    actualBorelProjection_covers_edges G P E opens charts covers e₀ a
  choose ell hell using hsurj
  let d : ActualEdgeCochain (OrbitSpace G P) K := fun a ↦ c (ell a)
  have hval (a : KTSingularSimplex (OrbitSpace G P) 1)
      (e : KTSingularSimplex (BorelSpace G P E) 1) (he : π.comp e = a) : d a = c e :=
    actualBorelNormalizedEdge_lift_choice_independent G P E opens charts covers D e₀ h₀ h₁
      (ell a) e ((hell a).trans he.symm) c hc hv
  refine ⟨d,?_,?_,funext fun e ↦ hval (π.comp e) e rfl⟩
  · intro S
    obtain ⟨L,⟨Q⟩⟩ := actualBorelTriangleSquare_from_common_corner G P E opens charts covers e₀ S
    have hfaces : π.comp (signedSquareBottom Q.square) = ktSingularFace S 2 ∧
        π.comp (signedSquareRight Q.square) = ktSingularFace S 0 ∧
        π.comp (signedSquareTop Q.square) = ktSingularConstant 1 (S (ktSingularVertex 2 2)) ∧
        π.comp (signedSquareLeft Q.square) = ktSingularFace S 1 :=
      actualBorelTriangleSquare_projected_edges Q
    obtain ⟨hb,hr,_,hl⟩ := hfaces
    have hSigned := actualBorelTriangleSquare_normalized_balance Q c
      ((actualEdgeCocycle_iff_actual_boundary c).mp hc) hv
    rw [hval _ _ hr,hval _ _ hl,hval _ _ hb]
    calc
      c (signedSquareRight Q.square) - c (signedSquareLeft Q.square) +
          c (signedSquareBottom Q.square) =
        c (signedSquareBottom Q.square) + c (signedSquareRight Q.square) -
          c (signedSquareLeft Q.square) := by abel
      _ = 0 := hSigned
  · intro a ha
    change c (ell a) = 0
    apply hA
    intro t
    have ht : borelProjection G P E (ell a t) = a t := DFunLike.congr_fun (hell a) t
    rw [ht]
    exact ha t

#print axioms actualBorelProjection_covers_edges
#print axioms actualBorelNormalizedRelativeEdge_descends
end CannasHarness.Smooth.HW23ActualBorelRelativeDescent
