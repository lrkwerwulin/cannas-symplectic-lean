import CannasHarness.CodexAIGCChapter26InvariantExtension
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality
import CannasHarness.CodexAIGCUnnumbered17TopFormLinearity

/-! §26.2 PDF173:b003–007: the actual exterior derivative restricts to
left-invariant forms and transports to a square-zero cochain operator.
Its signed Chevalley formula is a separate comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch26InvariantExtension
open Ch17HodgeOverlap Ch17TopFormLinearity

section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- In the literal real manifold form model, two exterior derivatives
vanish in every degree on smooth forms. -/
theorem realExteriorDerivative_sq {k : ℕ} (α : Form E M k) (hα : α.IsSmooth) :
    α.exteriorDerivative.exteriorDerivative = 0 := by
  funext p
  let e := chartAt E p
  have hp : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have h : extDerivWithin (Form.inChart α.exteriorDerivative p) e.target (e p) = 0 := by
    rw [extDerivWithin_congr' (realExteriorDerivative_inChart α hα p) hp]
    exact extDerivWithin_extDerivWithin_eqOn (hα p)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      e.open_target.uniqueDiffOn
      ⟨hp, subset_closure (by rwa [e.open_target.interior_eq])⟩
  unfold Form.exteriorDerivative
  change (extDerivWithin (Form.inChart α.exteriorDerivative p) e.target (e p)).compContinuousLinearMap _ = _
  rw [h]
  rfl
end General

section Group
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

/-- Actual real exterior derivative commutes with left translation. -/
theorem leftTranslation_exteriorDerivative {k : ℕ} (α : Form D G k) (hα : α.IsSmooth) (g : G) :
    (Form.pullback (E := D) (fun p => g*p) α).exteriorDerivative =
      Form.pullback (E := D) (fun p => g*p) α.exteriorDerivative := by
  have h : ContMDiff ID ID ∞ (fun p : G => g*p) := contMDiff_const.mul contMDiff_id
  funext p
  exact Ch02Cotangent.exteriorDerivative_pullback_real _ h α hα p

theorem leftInvariant_exteriorDerivative {k : ℕ} (α : Form D G k) (hs : α.IsSmooth)
    (hi : α.LeftInvariant) : α.exteriorDerivative.LeftInvariant := by
  intro g
  rw [← leftTranslation_exteriorDerivative α hs g, hi g]

private def extendSmoothLinear (k : ℕ) :
    Ch26ChevalleyCochain D k →ₗ[ℝ] SmoothForms (E := D) (M := G) k where
  toFun a := ⟨extendLeftInvariant a, extendLeftInvariant_smooth a⟩
  map_add' a b := by apply Subtype.ext; funext p; ext v; rfl
  map_smul' r a := by apply Subtype.ext; funext p; ext v; rfl

private def evalSmoothAtOne (k : ℕ) :
    SmoothForms (E := D) (M := G) k →ₗ[ℝ] Ch26ChevalleyCochain D k where
  toFun α := α.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real linear cochain operator obtained by extending, differentiating
the genuine manifold form, then evaluating at the unit. -/
def invariantTransportDifferential (k : ℕ) :
    Ch26ChevalleyCochain D k →ₗ[ℝ] Ch26ChevalleyCochain D (k+1) :=
  (evalSmoothAtOne (G := G) (k+1)).comp
    ((smoothExteriorDerivative rfl).comp (extendSmoothLinear k))

theorem invariantTransportDifferential_apply {k : ℕ} (a : Ch26ChevalleyCochain D k) :
    invariantTransportDifferential (G := G) k a = (extendLeftInvariant (G := G) a).exteriorDerivative 1 := rfl

/-- Transport is a literal commuting diagram, since the derivative is
again invariant and identity evaluation has a genuine inverse. -/
theorem extend_invariantTransportDifferential {k : ℕ} (a : Ch26ChevalleyCochain D k) :
    extendLeftInvariant (G := G) (invariantTransportDifferential (G := G) k a) =
      (extendLeftInvariant (G := G) a).exteriorDerivative := by
  rw [invariantTransportDifferential_apply]
  exact extendLeftInvariant_eq_of_invariant _ (leftInvariant_exteriorDerivative _
    (extendLeftInvariant_smooth a) (extendLeftInvariant_invariant a))

theorem invariantTransportDifferential_square_zero (k : ℕ) :
    (invariantTransportDifferential (D := D) (G := G) (k+1)).comp
      (invariantTransportDifferential (G := G) k) = 0 := by
  apply LinearMap.ext
  intro a
  change invariantTransportDifferential (G := G) (k+1)
    (invariantTransportDifferential (G := G) k a) = 0
  rw [invariantTransportDifferential_apply, extend_invariantTransportDifferential,
    realExteriorDerivative_sq _ (extendLeftInvariant_smooth a)]
  rfl

#print axioms realExteriorDerivative_sq
#print axioms leftTranslation_exteriorDerivative
#print axioms extend_invariantTransportDifferential
#print axioms invariantTransportDifferential_square_zero
end Group
end CannasHarness.Smooth.Ch26InvariantExtension
