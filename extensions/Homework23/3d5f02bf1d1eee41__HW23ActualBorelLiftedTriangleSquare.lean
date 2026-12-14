import CannasHarness.HW23ActualBorelGivenSquareLift
import CannasHarness.HW23ActualTriangleSquareClock

/-! HW23(2c), footnote 20: lift the collapsed-square clock of a true base
singular triangle with prescribed bottom/left lift. Its top is vertical,
not assumed constant upstairs. The induced edge balance is explicitly conditional. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelLiftedTriangleSquare

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelSquareStair
open CannasHarness.Smooth.HW23ActualBorelGivenSquareLift
open CannasHarness.Smooth.HW23ActualSingularSignedSquare
open CannasHarness.Smooth.HW23ActualTriangleSquareClock
open CannasHarness.Ch17ActualKodairaThurston

section Literal

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E]

/-- Actual lifted square with its literal projection and entire prescribed seam. -/
structure ActualBorelLiftedTriangleSquare (S : KTSingularSimplex (OrbitSpace G P) 2)
    (L : C(squareGlobalEntry,BorelSpace G P E)) where
  square : C(I × I,BorelSpace G P E)
  projects : ∀ z, borelProjection G P E (square z) = S (triangleSquareClock z)
  entry : square.comp givenSquareEntryIncl = L

variable {G P E}

/-- The actual two given paths survive pointwise, not just at their endpoints. -/
theorem actualBorelTriangleSquare_entry_values
    {S : KTSingularSimplex (OrbitSpace G P) 2} {L : C(squareGlobalEntry,BorelSpace G P E)}
    (Q : ActualBorelLiftedTriangleSquare G P E S L) :
    (∀ t : I, Q.square (t,0) = L ⟨(t,0),Or.inl ⟨t.property,mem_singleton _⟩⟩) ∧
    (∀ t : I, Q.square (0,t) = L ⟨(0,t),Or.inr ⟨mem_singleton _,t.property⟩⟩) := by
  exact ⟨fun t ↦ DFunLike.congr_fun Q.entry ⟨(t,0),Or.inl ⟨t.property,mem_singleton _⟩⟩,
    fun t ↦ DFunLike.congr_fun Q.entry ⟨(0,t),Or.inr ⟨mem_singleton _,t.property⟩⟩⟩

/-- The whole original top path remains in the literal fiber over vertex 2.
No equality of any two upstairs points of that top path is asserted. -/
theorem actualBorelTriangleSquare_top_vertical
    {S : KTSingularSimplex (OrbitSpace G P) 2} {L : C(squareGlobalEntry,BorelSpace G P E)}
    (Q : ActualBorelLiftedTriangleSquare G P E S L) (t : I) :
    borelProjection G P E (Q.square (t,1)) = S (ktSingularVertex 2 2) :=
  (Q.projects (t,1)).trans (congrArg S (triangleSquareClock_top t))

/-- Projection of each entire lifted singular edge is the original corresponding
coface, and the fourth edge projects to the literal constant edge. -/
theorem actualBorelTriangleSquare_projected_edges
    {S : KTSingularSimplex (OrbitSpace G P) 2} {L : C(squareGlobalEntry,BorelSpace G P E)}
    (Q : ActualBorelLiftedTriangleSquare G P E S L) :
    let π : C(BorelSpace G P E,OrbitSpace G P) :=
      ⟨borelProjection G P E,borelProjection_continuous G P E⟩
    π.comp (signedSquareBottom Q.square) = ktSingularFace S 2 ∧
    π.comp (signedSquareRight Q.square) = ktSingularFace S 0 ∧
    π.comp (signedSquareTop Q.square) = ktSingularConstant 1 (S (ktSingularVertex 2 2)) ∧
    π.comp (signedSquareLeft Q.square) = ktSingularFace S 1 := by
  let π : C(BorelSpace G P E,OrbitSpace G P) :=
    ⟨borelProjection G P E,borelProjection_continuous G P E⟩
  have hπ : π.comp Q.square = S.comp triangleSquareClock :=
    ContinuousMap.ext Q.projects
  change signedSquareBottom (π.comp Q.square) = ktSingularFace S 2 ∧
    signedSquareRight (π.comp Q.square) = ktSingularFace S 0 ∧
    signedSquareTop (π.comp Q.square) = ktSingularConstant 1 (S (ktSingularVertex 2 2)) ∧
    signedSquareLeft (π.comp Q.square) = ktSingularFace S 1
  rw [hπ]
  exact triangleSquareClock_edges S

/-- A genuine closed cochain that vanishes on *all vertical edges* obeys the
signed triangle balance for these three actual lifted edges. -/
theorem actualBorelTriangleSquare_normalized_balance
    {S : KTSingularSimplex (OrbitSpace G P) 2} {L : C(squareGlobalEntry,BorelSpace G P E)}
    (Q : ActualBorelLiftedTriangleSquare G P E S L)
    {K : Type*} [AddCommGroup K] (c : KTSingularSimplex (BorelSpace G P E) 1 → K)
    (hc : (FreeAbelianGroup.lift c).comp (ktSingularBoundaryTwo (BorelSpace G P E)) = 0)
    (hv : ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ s, borelProjection G P E (e s) = b) → c e = 0) :
    c (signedSquareBottom Q.square) + c (signedSquareRight Q.square) -
      c (signedSquareLeft Q.square) = 0 := by
  have ht : c (signedSquareTop Q.square) = 0 := by
    apply hv (signedSquareTop Q.square) (S (ktSingularVertex 2 2))
    intro s
    rw [signedSquareTop_eval]
    exact actualBorelTriangleSquare_top_vertical Q (ktSingularEdgeClock s)
  have h := actualSignedSquare_cocycle Q.square c hc
  rwa [ht,sub_zero] at h

end Literal

section WithPrincipalCharts

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- Lift the actual composed collapsed clock through the established whole-square
lift, with a given original Borel lift on the entire bottom/left entry. -/
theorem actualBorelTriangleSquare_lift
    (S : KTSingularSimplex (OrbitSpace G P) 2)
    (L : C(squareGlobalEntry,BorelSpace G P E))
    (hL : ∀ q, borelProjection G P E (L q) = S (triangleSquareClock q.val)) :
    Nonempty (ActualBorelLiftedTriangleSquare G P E S L) := by
  obtain ⟨M,hM,hEntry⟩ := actualBorelProjection_lift_given_square G P E opens charts covers
    (S.comp triangleSquareClock) L hL
  exact ⟨⟨M,hM,hEntry⟩⟩

include opens charts covers in
/-- The qualifying lifted edges are obtained from the same actual square with
the same prescribed seam; no independence of choices is asserted here. -/
theorem actualBorelTriangleSquare_lift_normalized_balance
    (S : KTSingularSimplex (OrbitSpace G P) 2)
    (L : C(squareGlobalEntry,BorelSpace G P E))
    (hL : ∀ q, borelProjection G P E (L q) = S (triangleSquareClock q.val))
    {K : Type*} [AddCommGroup K] (c : KTSingularSimplex (BorelSpace G P E) 1 → K)
    (hc : (FreeAbelianGroup.lift c).comp (ktSingularBoundaryTwo (BorelSpace G P E)) = 0)
    (hv : ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ s, borelProjection G P E (e s) = b) → c e = 0) :
    ∃ Q : ActualBorelLiftedTriangleSquare G P E S L,
      c (signedSquareBottom Q.square) + c (signedSquareRight Q.square) -
        c (signedSquareLeft Q.square) = 0 := by
  obtain ⟨Q⟩ := actualBorelTriangleSquare_lift G P E opens charts covers S L hL
  exact ⟨Q,actualBorelTriangleSquare_normalized_balance Q c hc hv⟩

end WithPrincipalCharts

#print axioms actualBorelTriangleSquare_entry_values
#print axioms actualBorelTriangleSquare_top_vertical
#print axioms actualBorelTriangleSquare_projected_edges
#print axioms actualBorelTriangleSquare_normalized_balance
#print axioms actualBorelTriangleSquare_lift
#print axioms actualBorelTriangleSquare_lift_normalized_balance
end CannasHarness.Smooth.HW23ActualBorelLiftedTriangleSquare
