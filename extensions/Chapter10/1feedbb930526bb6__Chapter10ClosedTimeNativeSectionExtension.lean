import CannasHarness.Chapter06ClosedTimeChartLocalization
import CannasHarness.Chapter06TimeChartPushback
import CannasHarness.Chapter06TimeSectionSuspension
import CannasHarness.CodexAIGCChapter06FiniteChartCutoffs
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Closed-time extension of a genuine native tangent section

On a compact Hausdorff finite-dimensional smooth manifold, a vector
field smooth on the closed time strip in the actual chart derivatives
extends to an all-real smooth suspended tangent section. The chart
cutoffs, compact supports, local Borel extensions, inverse-chart
differentials, and finite normalization are all constructed or proved.
No prior open-time extension, partition, or overlap provider is assumed.

This is the extension prerequisite for Cannas, Theorem 10.5 (Gray).
It is not by itself a proof of Gray isotopy or the flow calculation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Bundle
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch10ClosedTimeNativeSectionExtension

open Ch06ClosedTimeChartLocalization Ch06TimeChartPushback
  Ch06TimeSectionSuspension Ch06FiniteChartCutoffs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IS" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓘(ℝ, E))
local notation "IP" => 𝓘(ℝ, ℝ × E)

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

local instance productManifold : IsManifold IP ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

/-- A faithful closed-strip chart criterion has a genuine all-real
extension as a native space-time tangent section with unit time part. -/
theorem exists_native_closed_time_section_extension
    (X : ℝ → (x : M) → TangentSpace IE x)
    (hX : ∀ p : M, ContDiffOn ℝ ∞
      (fun z : ℝ × E =>
        mfderiv IE IE (chartAt E p) ((chartAt E p).symm z.2)
          (X z.1 ((chartAt E p).symm z.2)))
      (Icc (0 : ℝ) 1 ×ˢ (chartAt E p).target)) :
    ∃ W : ℝ → (x : M) → TangentSpace IE x,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M, W t x = X t x) ∧
      ContMDiff IP 𝓘(ℝ, ℝ × E).tangent ∞
        (fun z : ℝ × M =>
          (⟨z, (1, W z.1 z.2)⟩ : TangentBundle IP (ℝ × M))) := by
  classical
  obtain ⟨P, C, hpos⟩ := exists_finite_chart_cutoffs (E := E) (M := M)
  let D (x : M) := ∑ p ∈ P, chartWeight p (C p) x
  have hDpos (x : M) : 0 < D x := hpos x
  have hD : ContMDiff IE IR ∞ D :=
    ContMDiff.sum (fun p _ => chartWeight_smooth p (C p))
  have hlocal (p : M) : ∃ g : ℝ × E → E, ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ (chartAt E p).target,
        g (t, y) = (C p).β y •
          mfderiv IE IE (chartAt E p) ((chartAt E p).symm y)
            (X t ((chartAt E p).symm y))) ∧
      ∀ t y, y ∉ (C p).K → g (t, y) = 0 :=
    exists_extended_chart_contribution (chartAt E p).open_target
      (C p).compact (C p).inside (C p).β (C p).smooth (C p).zeroOutside _ (hX p)
  choose g hg heq hzero using hlocal
  let V (p : M) (t : ℝ) (x : M) : TangentSpace IE x := chartPushback p (g p) t x
  have hV (p : M) : ContMDiff IS 𝓘(ℝ, E).tangent ∞
      (fun z : ℝ × M => (⟨z.2, V p z.1 z.2⟩ : TangentBundle IE M)) :=
    chartPushback_smooth p (g p) (hg p) (C p).K (C p).compact
      (C p).inside (hzero p)
  have hVeq (p : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : M) :
      V p t x = chartWeight p (C p) x • X t x := by
    by_cases hx : x ∈ (chartAt E p).source
    · rw [chartWeight_eq (C p) hx]
      apply chartPushback_coordinate_readout (g p) (C p).β X hx
      have hread := heq p t ht (chartAt E p x) ((chartAt E p).map_source hx)
      change g p (t, chartAt E p x) = (C p).β (chartAt E p x) •
        mfderiv IE IE (chartAt E p) ((chartAt E p).symm (chartAt E p x))
          (X t ((chartAt E p).symm (chartAt E p x))) at hread
      rw [(chartAt E p).left_inv hx] at hread
      exact hread
    · simp only [V, chartPushback, if_neg hx, chartWeight, zero_smul]
  let W (t : ℝ) (x : M) : TangentSpace IE x := (D x)⁻¹ • ∑ p ∈ P, V p t x
  refine ⟨W, ?_, ?_⟩
  · intro t ht x
    have hsum : (∑ p ∈ P, V p t x) = D x • X t x := by
      simp_rw [hVeq _ t ht x]
      exact Finset.sum_smul.symm
    change (D x)⁻¹ • (∑ p ∈ P, V p t x) = X t x
    rw [hsum, smul_smul, inv_mul_cancel₀ (hDpos x).ne', one_smul]
  · let S (p : M) (z : ℝ × M) : TangentSpace IP z := (0, V p z.1 z.2)
    have hS (p : M) : ContMDiff IP 𝓘(ℝ, ℝ × E).tangent ∞
        (fun z : ℝ × M => (⟨z, S p z⟩ : TangentBundle IP (ℝ × M))) :=
      suspended_smooth (fun _ => 0) (V p) contMDiff_const (hV p)
    have hsum : ContMDiff IP 𝓘(ℝ, ℝ × E).tangent ∞
        (fun z : ℝ × M =>
          (⟨z, ∑ p ∈ P, S p z⟩ : TangentBundle IP (ℝ × M))) :=
      ContMDiff.sum_section (fun p _ => hS p)
    have hscale : ContMDiff IP IR ∞ (fun z : ℝ × M => (D z.2)⁻¹) := by
      rw [modelWithCornersSelf_prod]
      exact (hD.inv₀ (fun x => (hDpos x).ne')).comp contMDiff_snd
    have hclock : ContMDiff IP 𝓘(ℝ, ℝ × E).tangent ∞
        (fun z : ℝ × M => (⟨z, (1, (0 : TangentSpace IE z.2))⟩ :
          TangentBundle IP (ℝ × M))) :=
      suspended_smooth (fun _ => 1) (fun _ _ => 0) contMDiff_const
        ((contMDiff_zeroSection ℝ (TangentSpace IE)).comp contMDiff_snd)
    have h := hclock.add_section (hscale.smul_section hsum)
    convert h using 1
    funext z
    apply congrArg (fun v : TangentSpace IP z =>
      (⟨z, v⟩ : TangentBundle IP (ℝ × M)))
    change ((1 : ℝ), W z.1 z.2) =
      ((1 : ℝ), (0 : TangentSpace IE z.2)) +
        (D z.2)⁻¹ • ∑ p ∈ P, ((0 : ℝ), V p z.1 z.2)
    have hpair : ∀ Q : Finset M, (∑ p ∈ Q, ((0 : ℝ), V p z.1 z.2)) =
        ((0 : ℝ), ∑ p ∈ Q, V p z.1 z.2) := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => rfl
      | insert p Q hp ih =>
        simp only [Finset.sum_insert hp, ih]
        ext <;> simp
    rw [hpair P]
    ext <;> simp [W]

end CannasHarness.Smooth.Ch10ClosedTimeNativeSectionExtension
