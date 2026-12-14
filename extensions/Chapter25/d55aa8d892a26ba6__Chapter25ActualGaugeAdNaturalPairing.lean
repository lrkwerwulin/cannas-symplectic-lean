import CannasHarness.Chapter25ActualCompactLieGaugePairing
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Natural normalization of the actual compact adjoint pairing in
Cannas §25.3 b004: change of structure group with a pulled-back seed, and
inner gauge independence of the seed before averaging. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Manifold Function MeasureTheory
open scoped ContDiff Manifold
open LinearMap (BilinForm)

namespace CannasHarness.Smooth.Ch25CompactAdjoint

open Chapter28ActualCompactFullHaarProjection Chapter28ActualStockHaarSliceMetric

variable {D E G H : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ,E) ∞ H]

local notation "IG" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- On the actual identity tangent spaces, the derivative of a smooth
monoid homomorphism intertwines the derivatives of conjugation. -/
theorem identityTangentAd_natural (φ : G →* H)
    (hφ : ContMDiff IG IH ∞ φ) (g : G) (x : D) :
    let dφ : D →L[ℝ] E := mfderiv IG IH φ (1 : G)
    dφ (adjointAtOne (D := D) g x) = adjointAtOne (D := E) (φ g) (dφ x) := by
  let cG : G → G := fun h ↦ g * h * g⁻¹
  let cH : H → H := fun h ↦ φ g * h * (φ g)⁻¹
  have hg : ContMDiff IG IG ∞ cG := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hh : ContMDiff IH IH ∞ cH := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have dG := mfderiv_comp (I := IG) (I' := IG) (I'' := IH) (1 : G)
    (hφ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have dH := mfderiv_comp (I := IG) (I' := IH) (I'' := IH) (1 : G)
    (hh.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
  have he : φ ∘ cG = cH ∘ φ := by
    funext y
    simp [cG,cH]
  rw [he, show cG (1 : G) = 1 by simp [cG]] at dG
  rw [map_one] at dH
  exact DFunLike.congr_fun (dG.symm.trans dH) x

variable [CompactSpace G] [CompactSpace H]
local instance fromBorel : MeasurableSpace G := borel G
local instance toBorel : MeasurableSpace H := borel H
local instance fromBorelSpace : BorelSpace G := ⟨rfl⟩
local instance toBorelSpace : BorelSpace H := ⟨rfl⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- A genuine smooth surjective structure-group homomorphism pushes
the whole normalized Haar measure forward, including disconnected groups. -/
theorem compactLieGaugeHaar_preserving (φ : G →* H)
    (hφ : ContMDiff IG IH ∞ φ) (hs : Surjective φ) :
    MeasurePreserving φ (compactLieGaugeHaar (D := D)) (compactLieGaugeHaar (D := E)) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) IG ∞
  letI : IsTopologicalGroup H := topologicalGroup_of_lieGroup (G := H) IH ∞
  letI : (compactLieGaugeHaar (D := D) (G := G)).IsHaarMeasure := by
    unfold compactLieGaugeHaar actualCompactWholeHaar
    infer_instance
  letI : (compactLieGaugeHaar (D := E) (G := H)).IsHaarMeasure := by
    unfold compactLieGaugeHaar actualCompactWholeHaar
    infer_instance
  exact φ.measurePreserving hφ.continuous hs
    ((compactLieGaugeHaar_univ (D := D) (G := G)).trans
      (compactLieGaugeHaar_univ (D := E) (G := H)).symm)

/-- Average after pulling the seed back by the real derivative, or
average first and pull back the result: the same continuous form results. -/
theorem compactLieGaugeAverage_natural (φ : G →* H)
    (hφ : ContMDiff IG IH ∞ φ) (hs : Surjective φ)
    (B : BilinForm ℝ E) (x y : D) :
    let dφ : D →L[ℝ] E := mfderiv IG IH φ (1 : G)
    compactLieGaugeAverage (G := G) (B.compl₁₂ dφ.toLinearMap dφ.toLinearMap) x y =
      compactLieGaugeAverage (G := H) B (dφ x) (dφ y) := by
  letI : IsTopologicalGroup H := topologicalGroup_of_lieGroup (G := H) IH ∞
  dsimp only
  rw [compactLieGaugeAverage_apply,compactLieGaugeAverage_apply]
  let dφ : D →L[ℝ] E := mfderiv IG IH φ (1 : G)
  let f : H → ℝ := fun h ↦ B (adjointAtOne (D := E) h⁻¹ (dφ x))
    (adjointAtOne (D := E) h⁻¹ (dφ y))
  let ν : Measure G := compactLieGaugeHaar (D := D)
  let μ : Measure H := compactLieGaugeHaar (D := E)
  have hμ : MeasurePreserving φ ν μ := compactLieGaugeHaar_preserving φ hφ hs
  have hf : Continuous f := (actualFiniteRealBilinear_continuous B).comp
    (((identityTangentAd_pointwiseContinuous (dφ x)).comp continuous_inv).prodMk
     ((identityTangentAd_pointwiseContinuous (dφ y)).comp continuous_inv))
  calc
    _ = ∫ g : G, f (φ g) ∂ν := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro g
      change B (dφ (adjointAtOne (D := D) g⁻¹ x)) (dφ (adjointAtOne (D := D) g⁻¹ y)) =
        B (adjointAtOne (D := E) (φ g)⁻¹ (dφ x)) (adjointAtOne (D := E) (φ g)⁻¹ (dφ y))
      rw [← map_inv,identityTangentAd_natural φ hφ g⁻¹ x,identityTangentAd_natural φ hφ g⁻¹ y]
    _ = ∫ h : H, f h ∂μ := by
      rw [← hμ.map_eq]
      exact (integral_map hμ.measurable.aemeasurable hf.aestronglyMeasurable).symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup IH ∞ H] [CompactSpace H] in
/-- Inner gauge changes may be made to an arbitrary positive symmetric
seed before averaging; the resulting normalized pairing is unchanged. -/
theorem compactLieGaugeAverage_conjugateSeed (g : G)
    (B : BilinForm ℝ D) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x : D, x ≠ 0 → 0 < B x x) :
    let T := (show D →L[ℝ] D from identityTangentAd g).toLinearMap
    compactLieGaugeAverage (G := G) (B.compl₁₂ T T) = compactLieGaugeAverage (G := G) B := by
  ext x y
  let φ := (MulAut.conj g).toMonoidHom
  have hφ : ContMDiff IG IG ∞ φ :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hh := compactLieGaugeAverage_natural φ hφ (MulAut.conj g).surjective B x y
  exact hh.trans ((compactLieGaugeAverage_properties (G := G) B hSym hPos).2.2 g x y)

#print axioms identityTangentAd_natural
#print axioms compactLieGaugeHaar_preserving
#print axioms compactLieGaugeAverage_natural
#print axioms compactLieGaugeAverage_conjugateSeed
end CannasHarness.Smooth.Ch25CompactAdjoint

