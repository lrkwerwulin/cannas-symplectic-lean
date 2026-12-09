import CannasHarness.CodexAIGCUnnumbered25InvariantWedge
import CannasHarness.CodexAIGCUnnumbered17TopFormLinearity
import CannasHarness.CodexAIGCUnnumbered17L2GlobalStokes

/-! Cannas da Silva §25.3, physical p.166 b007–011. Actual oriented
integration after smooth descent on a compact boundaryless 2-manifold.
Smooth descent remains an explicit hypothesis. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open MeasureTheory

namespace CannasHarness.Smooth.Ch25IntegratedWedge

open Ch25ConnectionAffine Ch25InvariantWedge
open Ch17TopFormLinearity Ch17CompactTopIntegral Ch17HodgeOverlap Ch17EuclideanStokes

abbrev SurfaceModel := EuclideanSpace ℝ (Fin 2)

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] 

/-- Smooth unique descent of the paired wedge. No placeholder for the
integral or the wedge is part of this assumption. -/
def HasPairedWedgeDescent (ψ : SmoothAction D G E M) (π : M → B)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) : Prop :=
  ∀ a b : differenceForms ψ,
    ∃! β : Form SurfaceModel B 2,
      β.IsSmooth ∧ Form.pullback (E := E) π β = pairedWedge κ a.1 b.1

variable {ψ : SmoothAction D G E M} {π : M → B}
  {κ : D →L[ℝ] D →L[ℝ] ℝ}

/-- The unique descended smooth two-form, bundled for actual linear integration. -/
def descendedWedge (h : HasPairedWedgeDescent ψ π κ) (a b : differenceForms ψ) :
    SmoothForms (E := SurfaceModel) (M := B) 2 :=
  ⟨Classical.choose (h a b).exists, (Classical.choose_spec (h a b).exists).1⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem descendedWedge_pullback (h : HasPairedWedgeDescent ψ π κ)
    (a b : differenceForms ψ) :
    Form.pullback (E := E) π (descendedWedge h a b).1 = pairedWedge κ a.1 b.1 :=
  (Classical.choose_spec (h a b).exists).2

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem wedge_skew (hs : ∀ x y, κ x y = κ y x)
    (a b : differenceForms ψ) :
    pairedWedge κ b.1 a.1 = -pairedWedge κ a.1 b.1 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0, w 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  change Form.eval₂ (pairedWedge κ b.1 a.1) p (w 0) (w 1) =
    -Form.eval₂ (pairedWedge κ a.1 b.1) p (w 0) (w 1)
  rw [pairedWedge_eval, pairedWedge_eval, hs (b.1 p (w 0)) (a.1 p (w 1)),
    hs (b.1 p (w 1)) (a.1 p (w 0))]
  ring

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem descendedWedge_skew (h : HasPairedWedgeDescent ψ π κ)
    (hs : ∀ x y, κ x y = κ y x) (a b : differenceForms ψ) :
    descendedWedge h b a = -descendedWedge h a b := by
  apply Subtype.ext
  let β := -descendedWedge h a b
  have hβ : Form.pullback (E := E) π β.1 = pairedWedge κ b.1 a.1 := by
    rw [wedge_skew hs a b, ← descendedWedge_pullback h a b]
    funext p
    ext w
    rfl
  obtain ⟨γ,hγ,hu⟩ := h b a
  exact (hu _ ⟨(descendedWedge h b a).2, descendedWedge_pullback h b a⟩).trans
    (hu _ ⟨β.2,hβ⟩).symm

variable [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B] [T2Space B] [CompactSpace B]

/-- The actual Atiyah–Bott integral on the affine tangent model; its
definition is independent of the connection base point. -/
def variationIntegral (_ho : PositiveAtlas (l2Frame 1) B)
    (h : HasPairedWedgeDescent ψ π κ) (a b : differenceForms ψ) : ℝ :=
  compactTopIntegral (volume : Measure SurfaceModel) (l2Frame 1) (descendedWedge h a b).1

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem variationIntegral_skew (ho : PositiveAtlas (l2Frame 1) B)
    (h : HasPairedWedgeDescent ψ π κ) (hs : ∀ x y, κ x y = κ y x)
    (a b : differenceForms ψ) :
    variationIntegral ho h b a = - variationIntegral ho h a b := by
  change compactTopIntegralLinear (volume : Measure SurfaceModel) (l2Frame 1)
      (descendedWedge h b a) =
    -compactTopIntegralLinear (volume : Measure SurfaceModel) (l2Frame 1) (descendedWedge h a b)
  rw [descendedWedge_skew h hs]
  exact map_neg (compactTopIntegralLinear (volume : Measure SurfaceModel) (l2Frame 1)) (descendedWedge h a b)

/-- The literal weak nondegeneracy assertion of b010, with the genuine
pairing and integral. This is a typed proposition rather than a proof.
The coefficient pairing is symmetric, Ad-invariant and nondegenerate. -/
def variationIntegral_weakNondegenerateStatement (ho : PositiveAtlas (l2Frame 1) B)
    (h : HasPairedWedgeDescent ψ π κ) : Prop :=
  IsPrincipalBundle (F := SurfaceModel) ψ π → IsAdInvariant (G := G) κ →
    (∀ x y, κ x y = κ y x) → (∀ x, (∀ y, κ x y = 0) → x = 0) →
      ∀ a : differenceForms ψ, (∀ b : differenceForms ψ,
        variationIntegral ho h a b = 0) → a = 0

end CannasHarness.Smooth.Ch25IntegratedWedge

#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.descendedWedge_pullback
#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.variationIntegral
#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.variationIntegral_weakNondegenerateStatement
#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.descendedWedge_skew
#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.variationIntegral_skew
