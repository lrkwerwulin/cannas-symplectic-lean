import CannasHarness.NativeHaarChart
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Manifold
namespace CannasHarness.NativeActualHaarChart
open NativeStabilizerTangent NativeStabilizerContinuous NativeInvariantNeighborhood NativeHaarChart

variable {G M F K P : Type*} [Group G] [MulAction G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace K]
  (J : ModelWithCorners ℝ P K) [TopologicalSpace G] [ChartedSpace K G]
  (p : M)
  (hs : ContMDiff (J.prod (𝓘(ℝ, F))) (𝓘(ℝ, F)) 1 (fun q : G × M ↦ q.1 • q.2))

set_option quotPrecheck false in
local notation "L" => ↥(MulAction.stabilizer G p)
local notation "I" => 𝓘(ℝ, F)
set_option quotPrecheck false in
local notation "C" => invariantCore (G := L) (chartAt F p).source

def stabRep : L →* (F ≃L[ℝ] F) where
  toFun g := LinearEquiv.toContinuousLinearEquiv
    (show F ≃ₗ[ℝ] F from
      tangentRepresentation I p (fun k : L ↦ slice_mdifferentiableAt I J p hs k.val) g)
  map_one' := by
    ext v
    change tangentRepresentation I p (fun k : L ↦ slice_mdifferentiableAt I J p hs k.val) 1 v = v
    rw [map_one]
    rfl
  map_mul' g h := by
    ext v
    change tangentRepresentation I p (fun k : L ↦ slice_mdifferentiableAt I J p hs k.val) (g*h) v =
      tangentRepresentation I p (fun k : L ↦ slice_mdifferentiableAt I J p hs k.val) g
        (tangentRepresentation I p (fun k : L ↦ slice_mdifferentiableAt I J p hs k.val) h v)
    rw [map_mul, LinearEquiv.mul_apply]

/-- Operator-norm continuity, upgraded from the verified continuity on each vector. -/
theorem continuous_stabRep [IsManifold I 1 M] [IsManifold J 1 G] :
    Continuous (fun g : L ↦ (stabRep J p hs g).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro v
  exact tangentRepresentation_orbit_continuous I J p hs
    (fun k : L ↦ slice_mdifferentiableAt I J p hs k.val) v

/-- Joint continuity of the actual integrand on the common chart domain. -/
theorem continuous_actual_integrand [IsTopologicalGroup G]
    [IsManifold I 1 M] [IsManifold J 1 G] :
    Continuous (fun q : L × C ↦ chartIntegrand (stabRep J p hs) (centeredChart p) q.2 q.1) := by
  have ha : Continuous (fun q : L × C ↦ orbitInCore q.2 q.1⁻¹) := by
    apply Continuous.subtype_mk
    exact hs.continuous.comp
      ((continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hχ : Continuous (centeredChart (G := L) (V := F) p) := by
    exact (continuousOn_iff_continuous_restrict.mp
      ((chartAt F p).continuousOn.mono (invariantCore_subset _))).sub continuous_const
  exact ((continuous_stabRep J p hs).comp continuous_fst).clm_apply (hχ.comp ha)

variable [CompactSpace G] [IsTopologicalGroup G] [T2Space M]

theorem exists_actual_average [IsManifold I 1 M] [IsManifold J 1 G] :
    letI : MeasurableSpace L := borel L
    ∃ (μ : Measure L) (φ : C → F),
      μ univ = 1 ∧
      (∀ x : C, Integrable (chartIntegrand (stabRep J p hs) (centeredChart p) x) μ) ∧
      (∀ x : C, φ x = averagedCoordinate (stabRep J p hs) (centeredChart p) μ x) ∧
      (∀ (x : C) (g : L), φ (orbitInCore x g) = stabRep J p hs g (φ x)) ∧
      (∀ x : C, x.val = p → φ x = 0) := by
  letI : CompactSpace L := stabilizer_compact p (hs.continuous.comp (continuous_id.prodMk continuous_const))
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  let μ : Measure L := NativeInvariantMetric.compactHaar
  let φ := averagedCoordinate (stabRep J p hs) (centeredChart p) μ
  refine ⟨μ, φ, NativeInvariantMetric.compactHaar_mass, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro x
    have h := (continuous_actual_integrand J p hs).comp
      (continuous_id.prodMk (continuous_const (y := x)))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro x g
    exact averagedCenteredChart_equivariant (stabRep J p hs) p μ x g
  · intro x hx
    let x₀ : C := ⟨p, fun g ↦ (show g.val • p = p from g.property).symm ▸ mem_chart_source F p⟩
    have h : x = x₀ := Subtype.ext hx
    rw [h]
    exact averagedCenteredChart_at_fixed (stabRep J p hs) p μ (fun g : L ↦ g.property)

end CannasHarness.NativeActualHaarChart
