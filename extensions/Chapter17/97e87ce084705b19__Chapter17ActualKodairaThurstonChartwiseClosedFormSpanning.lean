import CannasHarness.Chapter17ActualKodairaThurstonClosedFormDeckCharacter
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-! Spanning of the degree-one classes in the verified ordinary chartwise
closed/exact model on the original Kodaira–Thurston quotient. The result is
not an identification with a bundled de Rham or singular-homology type. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

/-- Factor an actual additive deck character through the exact old
abelianization map to the integer (a,c,d) coordinates. -/
def ktDeckCharacterIntegralFactor (χ : PrintedGamma →* Multiplicative ℝ) : Triple →+ ℝ := by
  let k : MultiplicativeTriple →* Multiplicative ℝ :=
    (Abelianization.lift χ).comp actual_printedGamma_abelianization.symm.toMonoidHom
  exact
    { toFun := fun n => (k (Multiplicative.ofAdd n)).toAdd
      map_zero' := congrArg Multiplicative.toAdd k.map_one
      map_add' := fun n m => congrArg Multiplicative.toAdd (k.map_mul
        (Multiplicative.ofAdd n) (Multiplicative.ofAdd m)) }

theorem ktDeckCharacterIntegralFactor_of (χ : PrintedGamma →* Multiplicative ℝ) (γ : PrintedGamma) :
    ktDeckCharacterIntegralFactor χ (deckReadout γ).toAdd = (χ γ).toAdd := by
  change (Abelianization.lift χ
    (actual_printedGamma_abelianization.symm (deckReadout γ))).toAdd = (χ γ).toAdd
  rw [← actual_printedGamma_abelianization_apply γ,actual_printedGamma_abelianization.symm_apply_apply,
    Abelianization.lift_apply_of]

def ktIntegralCharacterWeights (ℓ : Triple →+ ℝ) : KTFormWeights :=
  (ℓ (1,0,0),ℓ (0,1,0),ℓ (0,0,1))

theorem ktIntegralCharacter_value (ℓ : Triple →+ ℝ) (n : Triple) :
    ℓ n = ktFormPairing (ktIntegralCharacterWeights ℓ) (ktIntegralTripleCast n) := by
  have h : n.1 • ((1,0,0) : Triple) + n.2.1 • ((0,1,0) : Triple) + n.2.2 • ((0,0,1) : Triple) = n := by
    apply Prod.ext
    · change n.1 • (1 : ℤ) + n.2.1 • (0 : ℤ) + n.2.2 • (0 : ℤ) = n.1
      simp
    · apply Prod.ext
      · change n.1 • (0 : ℤ) + n.2.1 • (1 : ℤ) + n.2.2 • (0 : ℤ) = n.2.1
        simp
      · change n.1 • (0 : ℤ) + n.2.1 • (0 : ℤ) + n.2.2 • (1 : ℤ) = n.2.2
        simp
  calc
    _ = ℓ (n.1 • ((1,0,0) : Triple) + n.2.1 • ((0,1,0) : Triple) + n.2.2 • ((0,0,1) : Triple)) :=
      congrArg ℓ h.symm
    _ = _ := by
      rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
      simp [ktFormPairing,ktIntegralCharacterWeights,ktIntegralTripleCast,mul_comm]

/-- Subtract the matching literal coordinate primitive from the true
radial primitive; the real function upstairs is now exactly invariant. -/
theorem ktPrimitiveMinusCoordinate_isDeckInvariant (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α)
    (γ : PrintedGamma) (z : Phase) :
    let c := ktIntegralCharacterWeights (ktDeckCharacterIntegralFactor
      (ktActualOneFormDeckCharacter α hs hc))
    ktClosedCoverRadialPrimitive α (γ • z) - ktRealCoordinateCovector c (γ • z) =
      ktClosedCoverRadialPrimitive α z - ktRealCoordinateCovector c z := by
  intro c
  let χ := ktActualOneFormDeckCharacter α hs hc
  let F := ktClosedCoverRadialPrimitive α
  have he : F (γ • z) - F z = (χ γ).toAdd := (ktActualOneFormDeckCharacter_value_at α hs hc γ z).symm
  have hγ : (χ γ).toAdd = ktFormPairing c (ktIntegralTripleCast (deckReadout γ).toAdd) :=
    (ktDeckCharacterIntegralFactor_of χ γ).symm.trans
      (ktIntegralCharacter_value (ktDeckCharacterIntegralFactor χ) (deckReadout γ).toAdd)
  have hl := ktCoordinateCovector_deck_difference c z γ
  rw [map_sub] at hl
  linarith [he, hγ, hl]

/-- No new quotient: a deck invariant function descends through the
actual original orbit relation on the very same quotient. -/
def ktDeckInvariantFunctionDescend (G : Phase → ℝ) (hg : ∀ γ : PrintedGamma, ∀ z, G (γ • z) = G z) :
    ActualKTQuotient → ℝ :=
  Quotient.lift G fun x y h => by
    obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp h
    exact (congrArg G hγ).symm.trans (hg γ y)

@[simp] theorem ktDeckInvariantFunctionDescend_projection
    (G : Phase → ℝ) (hg : ∀ γ : PrintedGamma, ∀ z, G (γ • z) = G z) (z : Phase) :
    ktDeckInvariantFunctionDescend G hg (ktProjection z) = G z := rfl

theorem ktDeckInvariantFunctionDescend_contMDiff
    (G : Phase → ℝ) (hg : ∀ γ : PrintedGamma, ∀ z, G (γ • z) = G z)
    (hG : ContDiff ℝ ∞ G) :
    ContMDiff KTRealAtlasModel KTRealScalarModel ∞ (ktDeckInvariantFunctionDescend G hg) := by
  intro q
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  have hq : q ∈ (ktComplexChart x).source := ⟨x,ktLocalCube_self x,hx⟩
  have hR : ContMDiffAt KTRealAtlasModel KTRealPhaseModel ∞ (ktActualLiftedCoordinate x) q :=
    (ktActualLiftedCoordinate_contMDiffAt x hq).of_le le_top
  have he : ktDeckInvariantFunctionDescend G hg =ᶠ[𝓝 q] G ∘ ktActualLiftedCoordinate x := by
    filter_upwards [(ktComplexChart x).open_source.mem_nhds hq] with r hr
    exact (congrArg (ktDeckInvariantFunctionDescend G hg) (ktActualLiftedCoordinate_projects x hr)).symm
  exact (hG.contMDiff.contMDiffAt.comp q hR).congr_of_eventuallyEq he

theorem ktActualChartFormCoefficients_sub (α β : KTNativeOneForm) (x : Phase) (w : KTComplex) :
    ktActualChartFormCoefficients (fun q => α q - β q) x w =
      ktActualChartFormCoefficients α x w - ktActualChartFormCoefficients β x w := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [ktActualChartFormCoefficients,ContinuousLinearMap.comp_apply,sub_apply]

/-- Every closed smooth actual one-form differs from a real combination of
the three genuine coordinate forms by one globally smooth exact form.
The primitive has the required actual derivative in every original chart. -/
theorem ktActualClosedFormChartwise_spanned (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) :
    ∃ (c : KTFormWeights) (f : ActualKTQuotient → ℝ),
      ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f ∧
        KTAtlasIsPrimitive f (fun q => α q - ktActualCoordinateForm c q) := by
  let F := ktClosedCoverRadialPrimitive α
  let χ := ktActualOneFormDeckCharacter α hs hc
  let c := ktIntegralCharacterWeights (ktDeckCharacterIntegralFactor χ)
  let G : Phase → ℝ := fun z => F z - ktRealCoordinateCovector c z
  have hg (γ : PrintedGamma) (z : Phase) : G (γ • z) = G z :=
    ktPrimitiveMinusCoordinate_isDeckInvariant α hs hc γ z
  obtain ⟨hF,hD⟩ := ktActualOneFormCoverLift_primitive α hs hc
  have hG : ContDiff ℝ ∞ G := hF.sub (ktRealCoordinateCovector c).contDiff
  let f := ktDeckInvariantFunctionDescend G hg
  refine ⟨c,f,ktDeckInvariantFunctionDescend_contMDiff G hg hG,?_⟩
  intro x w hw
  have he : f ∘ (ktComplexChart x).symm = G ∘ ktRealCoordinates := by
    funext s
    change f ((ktComplexChart x).symm s) = G (ktRealCoordinates s)
    rw [ktComplexChart_symm_apply]
    rfl
  let z := ktRealCoordinates w
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hR := ((ktRealCoordinates_realContDiff ω).differentiable hn w).hasFDerivAt
  have hG' : HasFDerivAt G (ktActualOneFormCoverLift α z - ktRealCoordinateCovector c) z := by
    exact (hD z).sub (ktRealCoordinateCovector c).hasFDerivAt
  have dif := hG'.comp w hR
  rw [← he] at dif
  refine ⟨dif.differentiableAt,dif.fderiv.trans ?_⟩
  rw [ktActualChartFormCoefficients_sub]
  have ha := ktActualOneFormCoverLift_recovers_chart α x hw
  have hb : (ktRealCoordinateCovector c).comp (fderiv ℝ ktRealCoordinates w) =
      ktActualChartFormCoefficients (ktActualCoordinateForm c) x w :=
    ((ktRealCoordinateCovector c).hasFDerivAt.comp w hR).fderiv.symm.trans
      (ktActualCoordinateChartCoefficients_eq_fderiv c x hw).symm
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply,sub_apply]
  exact congrArg₂ (· - ·) (congrArg (fun D : KTComplex →L[ℝ] ℝ => D u) ha)
    (congrArg (fun D : KTComplex →L[ℝ] ℝ => D u) hb)

theorem ktOriginalThreeForms_span_mod_chartwise_exactness (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) :
    ∃ (a b c : ℝ) (f : ActualKTQuotient → ℝ),
      ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f ∧
      KTAtlasIsPrimitive f (fun q => α q -
        (a • ktActualDX1 q + b • ktActualDY2 q + c • ktActualDY1 q)) := by
  obtain ⟨w,f,hf,h⟩ := ktActualClosedFormChartwise_spanned α hs hc
  refine ⟨w.1,w.2.1,w.2.2,f,hf,?_⟩
  have he : (fun q => α q - ktActualCoordinateForm w q : KTNativeOneForm) =
      fun q => α q - (w.1 • ktActualDX1 q + w.2.1 • ktActualDY2 q + w.2.2 • ktActualDY1 q) :=
    funext fun q => congrArg (fun c => α q - c) (ktActualCoordinateForm_linear_combination w q)
  exact he ▸ h

#print axioms ktDeckCharacterIntegralFactor_of
#print axioms ktIntegralCharacter_value
#print axioms ktPrimitiveMinusCoordinate_isDeckInvariant
#print axioms ktDeckInvariantFunctionDescend_contMDiff
#print axioms ktActualClosedFormChartwise_spanned
#print axioms ktOriginalThreeForms_span_mod_chartwise_exactness

end CannasHarness.Ch17ActualKodairaThurston
