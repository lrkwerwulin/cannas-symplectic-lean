import CannasHarness.CodexAIGCUnnumbered25IntegratedWedge

/-! §25.3, physical p.166 b011: the actual integral is bilinear. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open MeasureTheory

namespace CannasHarness.Smooth.Ch25IntegratedWedge

open Ch25ConnectionAffine Ch25InvariantWedge
open Ch17TopFormLinearity Ch17HodgeOverlap Ch17EuclideanStokes

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B]
  {ψ : SmoothAction D G E M} {π : M → B} {κ : D →L[ℝ] D →L[ℝ] ℝ}

private theorem descendedWedge_unique (h : HasPairedWedgeDescent ψ π κ)
    (a b : differenceForms ψ) (β : SmoothForms (E := SurfaceModel) (M := B) 2)
    (hβ : Form.pullback (E := E) π β.1 = pairedWedge κ a.1 b.1) :
    descendedWedge h a b = β := by
  apply Subtype.ext
  obtain ⟨γ,hγ,hu⟩ := h a b
  exact (hu _ ⟨(descendedWedge h a b).2, descendedWedge_pullback h a b⟩).trans
    (hu _ ⟨β.2,hβ⟩).symm

private theorem eq_form_two {a b : Form E M 2}
    (h : ∀ (p : M) (u v : E), Form.eval₂ a p u v = Form.eval₂ b p u v) :
    a = b := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  exact h p (w 0) (w 1)

private theorem descendedWedge_add_left (h : HasPairedWedgeDescent ψ π κ)
    (a a' b : differenceForms ψ) :
    descendedWedge h (a + a') b = descendedWedge h a b + descendedWedge h a' b := by
  apply descendedWedge_unique
  have hp : Form.pullback (E := E) π (descendedWedge h a b + descendedWedge h a' b).1 =
    Form.pullback (E := E) π (descendedWedge h a b).1 +
      Form.pullback (E := E) π (descendedWedge h a' b).1 := by
    funext p
    ext w
    rfl
  rw [hp, descendedWedge_pullback h, descendedWedge_pullback h]
  apply eq_form_two
  intro p u v
  change Form.eval₂ (pairedWedge κ a.1 b.1) p u v +
      Form.eval₂ (pairedWedge κ a'.1 b.1) p u v =
    Form.eval₂ (pairedWedge κ (a.1 + a'.1) b.1) p u v
  simp only [pairedWedge_eval]
  change κ (a.1 p u) (b.1 p v) - κ (a.1 p v) (b.1 p u) +
      (κ (a'.1 p u) (b.1 p v) - κ (a'.1 p v) (b.1 p u)) =
    κ (a.1 p u + a'.1 p u) (b.1 p v) - κ (a.1 p v + a'.1 p v) (b.1 p u)
  simp only [map_add, add_apply]
  ring

private theorem descendedWedge_smul_left (h : HasPairedWedgeDescent ψ π κ)
    (r : ℝ) (a b : differenceForms ψ) :
    descendedWedge h (r • a) b = r • descendedWedge h a b := by
  apply descendedWedge_unique
  have hp : Form.pullback (E := E) π (r • descendedWedge h a b).1 =
    r • Form.pullback (E := E) π (descendedWedge h a b).1 := by
    funext p
    ext w
    rfl
  rw [hp, descendedWedge_pullback h]
  apply eq_form_two
  intro p u v
  change r * Form.eval₂ (pairedWedge κ a.1 b.1) p u v =
    Form.eval₂ (pairedWedge κ (r • a.1) b.1) p u v
  simp only [pairedWedge_eval]
  change r * (κ (a.1 p u) (b.1 p v) - κ (a.1 p v) (b.1 p u)) =
    κ (r • a.1 p u) (b.1 p v) - κ (r • a.1 p v) (b.1 p u)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

variable [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B] [T2Space B] [CompactSpace B]

/-- The actual canonical integral, as a linear map in its first argument. -/
def variationIntegralLeft (h : HasPairedWedgeDescent ψ π κ) (b : differenceForms ψ) :
    differenceForms ψ →ₗ[ℝ] ℝ := by
  let L : differenceForms ψ →ₗ[ℝ] SmoothForms (E := SurfaceModel) (M := B) 2 :=
    { toFun := fun a => descendedWedge h a b
      map_add' := fun a a' => descendedWedge_add_left h a a' b
      map_smul' := fun r a => descendedWedge_smul_left h r a b }
  exact (compactTopIntegralLinear (volume : Measure SurfaceModel) (l2Frame 1)).comp L

theorem variationIntegralLeft_apply (ho : PositiveAtlas (l2Frame 1) B)
    (h : HasPairedWedgeDescent ψ π κ) (a b : differenceForms ψ) :
    variationIntegralLeft h b a = variationIntegral ho h a b := rfl

/-- A bundled bilinear pairing realizing the actual integral of b008.
Linearity in the second argument follows from the proven skew symmetry. -/
def variationIntegralBilinear (ho : PositiveAtlas (l2Frame 1) B)
    (h : HasPairedWedgeDescent ψ π κ) (hs : ∀ x y, κ x y = κ y x) :
    differenceForms ψ →ₗ[ℝ] differenceForms ψ →ₗ[ℝ] ℝ := by
  let L := fun b => variationIntegralLeft h b
  refine LinearMap.flip {toFun := L, map_add' := ?_, map_smul' := ?_}
  · intro b c
    ext a
    change variationIntegral ho h a (b + c) =
      variationIntegral ho h a b + variationIntegral ho h a c
    rw [variationIntegral_skew ho h hs (b+c) a, variationIntegral_skew ho h hs b a,
      variationIntegral_skew ho h hs c a]
    change -(L a (b+c)) = -(L a b) + -(L a c)
    rw [map_add, neg_add]
  · intro r b
    ext a
    change variationIntegral ho h a (r • b) = r • variationIntegral ho h a b
    rw [variationIntegral_skew ho h hs (r • b) a, variationIntegral_skew ho h hs b a]
    change -(L a (r • b)) = r • (-(L a b))
    rw [map_smul, smul_neg]

theorem variationIntegralBilinear_apply (ho : PositiveAtlas (l2Frame 1) B)
    (h : HasPairedWedgeDescent ψ π κ) (hs : ∀ x y, κ x y = κ y x)
    (a b : differenceForms ψ) :
    variationIntegralBilinear ho h hs a b = variationIntegral ho h a b := rfl

end CannasHarness.Smooth.Ch25IntegratedWedge

#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.variationIntegralLeft
#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.variationIntegralBilinear
#print axioms CannasHarness.Smooth.Ch25IntegratedWedge.variationIntegralBilinear_apply
