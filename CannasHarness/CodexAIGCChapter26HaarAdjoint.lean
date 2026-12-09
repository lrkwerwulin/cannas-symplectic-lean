import CannasHarness.CodexAIGCChapter26PerfectKilling
import CannasHarness.CodexAIGCChapter26ComomentForward
import CannasHarness.CodexAIGCChapter21AdjointRepresentations
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! §26.3 PDF175:b003: averaging a positive scalar product over the actual
normalized Haar measure on the compact group. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold InnerProductSpace
open MeasureTheory Set TopologicalSpace
namespace CannasHarness.Smooth.Ch26CEH1

section Average
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Haar measure normalized on the actual whole compact group. -/
def whiteheadCompactHaar : Measure G := Measure.haarMeasure (⊤ : PositiveCompacts G)

omit [T2Space G] in
theorem whiteheadCompactHaar_univ : whiteheadCompactHaar (G := G) univ = 1 := by
  rw [← PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

variable (ρ : G →* (E ≃ₗ[ℝ] E))
  (hc : ∀ x : E, Continuous (fun g : G => ρ g x)) (B : LinearMap.BilinForm ℝ E)

private def coeff (x y : E) (g : G) : ℝ := B (ρ g⁻¹ x) (ρ g⁻¹ y)

include hc in
omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem coeff_continuous (x y : E) : Continuous (coeff ρ B x y) := by
  let C : E →L[ℝ] E →L[ℝ] ℝ :=
    (LinearMap.llcomp ℝ E (E →ₗ[ℝ] ℝ) (E →L[ℝ] ℝ) (LinearMap.toContinuousLinearMap.toLinearMap :
      (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ)) B).toContinuousLinearMap
  exact ((C.continuous.comp ((hc x).comp continuous_inv)).clm_apply
    ((hc y).comp continuous_inv))

include hc in
omit [T2Space G] in
private theorem coeff_integrable (x y : E) : Integrable (coeff ρ B x y) whiteheadCompactHaar := by
  letI : (whiteheadCompactHaar (G := G)).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  exact (coeff_continuous ρ hc B x y).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- Haar averaged bilinear form, integrating the inverse representation to use
left invariance directly, with no unimodularity assumption. -/
def whiteheadHaarAverage : LinearMap.BilinForm ℝ E where
  toFun x :=
    { toFun y := ∫ g, coeff ρ B x y g ∂whiteheadCompactHaar
      map_add' y z := by
        simp only [coeff, map_add]
        exact integral_add (coeff_integrable ρ hc B x y) (coeff_integrable ρ hc B x z)
      map_smul' r y := by
        change (∫ g, coeff ρ B x (r • y) g ∂whiteheadCompactHaar) = _
        simp only [coeff, map_smul, RingHom.id_apply, integral_smul]
        }
  map_add' x y := by
    ext z
    change (∫ g, coeff ρ B (x+y) z g ∂whiteheadCompactHaar) =
      (∫ g, coeff ρ B x z g ∂whiteheadCompactHaar) +
      (∫ g, coeff ρ B y z g ∂whiteheadCompactHaar)
    simp only [coeff, map_add, LinearMap.add_apply]
    exact integral_add (coeff_integrable ρ hc B x z) (coeff_integrable ρ hc B y z)
  map_smul' r x := by
    ext y
    change (∫ g, coeff ρ B (r • x) y g ∂whiteheadCompactHaar) =
      r • ∫ g, coeff ρ B x y g ∂whiteheadCompactHaar
    simp only [coeff, map_smul, LinearMap.smul_apply, integral_smul]

omit [T2Space G] in
theorem whiteheadHaarAverage_symm (hs : B.IsSymm) :
    (whiteheadHaarAverage ρ hc B).IsSymm := by
  constructor
  intro x y
  change (∫ g, coeff ρ B x y g ∂whiteheadCompactHaar) = _
  congr 1
  funext g
  exact hs.eq _ _

omit [T2Space G] in
theorem whiteheadHaarAverage_pos (hp : ∀ v ≠ 0, 0 < B v v) (x : E) (hx : x ≠ 0) :
    0 < whiteheadHaarAverage ρ hc B x x := by
  letI : (whiteheadCompactHaar (G := G)).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hp' (g : G) : 0 < coeff ρ B x x g := by
    apply hp
    intro hg
    apply hx
    exact (ρ g⁻¹).injective (by simpa using hg)
  change 0 < (∫ g, coeff ρ B x x g ∂whiteheadCompactHaar)
  rw [integral_pos_iff_support_of_nonneg (fun g => (hp' g).le) (coeff_integrable ρ hc B x x)]
  have hs : Function.support (coeff ρ B x x) = univ := eq_univ_of_forall fun g => ne_of_gt (hp' g)
  rw [hs, whiteheadCompactHaar_univ]
  exact zero_lt_one

omit [T2Space G] in
theorem whiteheadHaarAverage_invariant (k : G) (x y : E) :
    whiteheadHaarAverage ρ hc B (ρ k x) (ρ k y) = whiteheadHaarAverage ρ hc B x y := by
  letI : (whiteheadCompactHaar (G := G)).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  change (∫ g, coeff ρ B (ρ k x) (ρ k y) g ∂whiteheadCompactHaar) =
    ∫ g, coeff ρ B x y g ∂whiteheadCompactHaar
  have he : (fun g => coeff ρ B (ρ k x) (ρ k y) g) = fun g => coeff ρ B x y (k⁻¹ * g) := by
    funext g
    simp only [coeff, mul_inv_rev, inv_inv, map_mul, LinearEquiv.mul_apply]
  rw [he, integral_mul_left_eq_self]

end Average

#print axioms whiteheadCompactHaar_univ
#print axioms whiteheadHaarAverage_symm
#print axioms whiteheadHaarAverage_pos
#print axioms whiteheadHaarAverage_invariant

section Native
open Ch25Curvature Ch21Adjoint
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [hLie : LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]

private def seedBasis := Module.finBasis ℝ D

private def seed : LinearMap.BilinForm ℝ D where
  toFun x :=
    { toFun y := ∑ i, (seedBasis (D := D)).repr x i * (seedBasis (D := D)).repr y i
      map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' r y := by simp [← Finset.mul_sum, mul_left_comm] }
  map_add' x y := by
    ext z
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext y
    simp [mul_assoc, Finset.mul_sum]

private theorem seed_symm : (seed (D := D)).IsSymm :=
  ⟨fun x y => by
    change (∑ i, (seedBasis (D := D)).repr x i * (seedBasis (D := D)).repr y i) =
      ∑ i, (seedBasis (D := D)).repr y i * (seedBasis (D := D)).repr x i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

private theorem seed_pos (x : D) (hx : x ≠ 0) : 0 < seed x x := by
  have he : ∃ i, (seedBasis (D := D)).repr x i ≠ 0 := by
    by_contra! h
    exact hx ((seedBasis (D := D)).repr.injective (Finsupp.ext fun i => by simpa using h i))
  obtain ⟨i, hi⟩ := he
  have hn (j) : 0 ≤ (seedBasis (D := D)).repr x j * (seedBasis (D := D)).repr x j :=
    mul_self_nonneg _
  exact (mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (f := fun j => (seedBasis (D := D)).repr x j *
      (seedBasis (D := D)).repr x j) (fun j _ => hn j) (Finset.mem_univ i))

omit [FiniteDimensional ℝ D] [CompactSpace G] in
private theorem continuous_adjoint_eval (x : D) :
    Continuous (fun g : G => adjointRepresentation (D := D) g x) := by
  exact connectionAdjointCLM_contMDiff.continuous.clm_apply continuous_const

include hLie in
omit [FiniteDimensional ℝ D] [CompactSpace G] in
private theorem topGroupOfLie : IsTopologicalGroup G where
  continuous_mul := by
    have h : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun p : G × G => p.1 * p.2) :=
      contMDiff_fst.mul contMDiff_snd
    exact h.continuous
  continuous_inv := (contMDiff_id.inv : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (fun g : G => g⁻¹)).continuous
local instance ch26HaarAdMeasurable : MeasurableSpace G := borel G
local instance ch26HaarAdBorel : BorelSpace G := ⟨rfl⟩

/-- Actual Haar averaging on the book's compact Lie group, applied to the
actual representation given by differentiation of conjugation. -/
theorem exists_positive_adjointInvariant_bilinForm :
    ∃ B : LinearMap.BilinForm ℝ D, B.IsSymm ∧ (∀ x ≠ 0, 0 < B x x) ∧
      ∀ (g : G) (x y : D), B (adjointCLM g x) (adjointCLM g y) = B x y := by
  letI ch26HaarAdTopGroup : IsTopologicalGroup G := topGroupOfLie (D := D)
  let ρ : G →* (D ≃ₗ[ℝ] D) := adjointRepresentation
  exact ⟨whiteheadHaarAverage ρ continuous_adjoint_eval seed,
    whiteheadHaarAverage_symm ρ continuous_adjoint_eval seed seed_symm,
    whiteheadHaarAverage_pos ρ continuous_adjoint_eval seed seed_pos,
    whiteheadHaarAverage_invariant ρ continuous_adjoint_eval seed⟩

omit [CompactSpace G] in
theorem native_adjointInvariant_infinitesimal (B : LinearMap.BilinForm ℝ D)
    (hB : ∀ (g : G) (x y : D), B (adjointCLM g x) (adjointCLM g y) = B x y)
    (x y z : D) : B (lieBracketAtUnit (G := G) x y) z +
      B y (lieBracketAtUnit (G := G) x z) = 0 := by
  let C : D →L[ℝ] D →L[ℝ] ℝ :=
    (LinearMap.llcomp ℝ D (D →ₗ[ℝ] ℝ) (D →L[ℝ] ℝ) (LinearMap.toContinuousLinearMap.toLinearMap :
      (D →ₗ[ℝ] ℝ) →ₗ[ℝ] (D →L[ℝ] ℝ)) B).toContinuousLinearMap
  let a (v : D) (t : ℝ) : D := adjointCLM (unitVelocityCurve (G := G) x t) v
  have hd (v : D) : HasDerivAt (a v) (lieBracketAtUnit (G := G) x v) 0 := by
    rw [← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G)]
    exact connectionAdjoint_curve_eval_hasDerivAt x v
  have ha0 (v : D) : a v 0 = v := by
    change adjointCLM (unitVelocityCurve (G := G) x 0) v = v
    rw [unitVelocityCurve_zero]
    exact congrArg (fun f : D →L[ℝ] D => f v) (adjointMap_one (G := G))
  have hp := ((C.hasFDerivAt.comp 0 (hd y).hasFDerivAt).clm_apply (hd z).hasFDerivAt).hasDerivAt
  have hp' : HasDerivAt (fun t => B (a y t) (a z t))
      (B (a y 0) (lieBracketAtUnit (G := G) x z) +
        B (lieBracketAtUnit (G := G) x y) (a z 0)) 0 := by
    change HasDerivAt (fun t => C (a y t) (a z t))
      (C (a y 0) (lieBracketAtUnit (G := G) x z) +
        C (lieBracketAtUnit (G := G) x y) (a z 0)) 0
    simpa only [Function.comp_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hp
  have he : (fun t => B (a y t) (a z t)) = fun _ : ℝ => B y z :=
    funext fun _ => hB _ _ _
  have hz : HasDerivAt (fun t => B (a y t) (a z t)) 0 0 := by
    rw [he]
    exact hasDerivAt_const (x := (0 : ℝ)) (B y z)
  have heq := hp'.unique hz
  rw [ha0, ha0, add_comm] at heq
  exact heq

theorem nativeTraceKilling_nondegenerate_of_compact_perfect
    (hperfect : IsSemisimple (D := D) (G := G)) :
    (nativeTangentTraceKilling (D := D) (G := G)).Nondegenerate := by
  obtain ⟨B, hs, hp, hi⟩ := exists_positive_adjointInvariant_bilinForm (D := D) (G := G)
  exact nativeTraceKilling_nondegenerate_of_positive_invariant B hs hp
    (native_adjointInvariant_infinitesimal B hi) hperfect

/-- The exact Chapter 26 Whitehead statement for the actual tangent Lie
algebra of the compact group, with the book's perfectness convention. -/
theorem whiteheadStatement_verified : whiteheadStatement (D := D) (G := G) := by
  constructor
  · intro h
    exact ⟨lieH1Vanishes_iff_perfect.mpr h,
      lieH2Vanishes_of_nativeKilling_nondegenerate
        (nativeTraceKilling_nondegenerate_of_compact_perfect h)⟩
  · exact perfect_of_lieH1H2Vanish

#print axioms whiteheadStatement_verified

#print axioms native_adjointInvariant_infinitesimal
#print axioms nativeTraceKilling_nondegenerate_of_compact_perfect

#print axioms exists_positive_adjointInvariant_bilinForm
end Native
end CannasHarness.Smooth.Ch26CEH1
