import CannasHarness.Chapter05NegativeChordDifferential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualBilliardArea
open Ch05GeneratedAreaCalculus Ch05ActualChordGenerating Ch05NegativeChordDifferential
open Ch05NativeArclengthCharts Ch05OriginalChiAnnulus Ch05OriginalChiCircle
open Ch05ArclengthReturnSmoothCharts

/-- Actual native chart-area pullback, proved via the REAL negative
chord primitive. Neither generating equations, mixed Hessian, twist,
nor a primitive witness is an input; smoothness here is the separate
already-constructed actual chart representation. -/
theorem actual_local_return_area_from_smooth_chart
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart ci).source)
    (ht : chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart ci x) ∈ (arclengthChart co).target)
    (hL : ContDiffAt ℝ ∞ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co) x) :
    ∀ v w : ℝ × ℝ,
      planeArea (fderiv ℝ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co) x v)
        (fderiv ℝ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co) x w) = planeArea v w := by
  let L := actualLocalReturn K hK hs χ hχ hb hu hp hId ci co
  let Y : ℝ × ℝ → ℝ := fun y => (L y).1
  let W : ℝ × ℝ → ℝ := fun y => (L y).2
  let S : ℝ × ℝ → ℝ := fun p => ch05NegativeChord χ p.1 p.2
  let P : ℝ × ℝ → ℝ × ℝ := fun y => (y.1, Y y)
  let A : ℝ × ℝ → ℝ := fun y => S (P y)
  have hY : ContDiffAt ℝ ∞ Y x := ContDiffAt.comp (f := L) (g := Prod.fst) x contDiffAt_fst hL
  have hW : ContDiffAt ℝ ∞ W x := ContDiffAt.comp (f := L) (g := Prod.snd) x contDiffAt_snd hL
  have hgeom := actual_local_return_chord_components K hK hs χ hχ hb hu hp hId ci co x hx ht
  have hS : ContDiffAt ℝ ∞ S (P x) := negativeChord_contDiffAt χ hχ (P x) hgeom.1
  have hA : ContDiffAt ℝ ∞ A x := hS.comp x (contDiffAt_fst.prodMk hY)
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (arclengthChart ci).source := (arclengthChart ci).open_source.mem_nhds hx
  have hret : ContinuousAt (fun y => chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart ci y)) x :=
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).continuous.continuousAt.comp ((arclengthChart ci).continuousAt hx)
  have htgt : ∀ᶠ y in 𝓝 x,
      chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart ci y) ∈ (arclengthChart co).target :=
    hret ((arclengthChart co).open_target.mem_nhds ht)
  have hinf : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hdiff : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 L y := (hL.of_le hinf).eventually (by norm_num)
  have hprim : ∀ᶠ y in 𝓝 x, ∀ v : ℝ × ℝ,
      fderiv ℝ A y v = y.2 * v.1 - W y * fderiv ℝ Y y v := by
    filter_upwards [hsrc, htgt, hdiff] with y hys hyt hyd
    have hc := actual_local_return_chord_components K hK hs χ hχ hb hu hp hId ci co y hys hyt
    have hdY : HasFDerivAt Y (fderiv ℝ Y y) y :=
      ((ContDiffAt.comp (f := L) (g := Prod.fst) y contDiffAt_fst hyd).differentiableAt (by norm_num)).hasFDerivAt
    have hdS : HasFDerivAt S (fderiv ℝ S (P y)) (P y) :=
      ((negativeChord_contDiffAt χ hχ (P y) hc.1).differentiableAt (by simp)).hasFDerivAt
    have hdP : HasFDerivAt P ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ Y y)) y :=
      hasFDerivAt_fst.prodMk hdY
    have hdA : HasFDerivAt A (fderiv ℝ S (P y) ∘L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ Y y))) y :=
      hdS.comp y hdP
    intro v
    rw [hdA.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ S (y.1, Y y) (v.1, fderiv ℝ Y y v) = _
    rw [negativeChord_fderiv_formula χ hχ _ hc.1]
    change ch05ChordComponent χ y.1 (Y y) (deriv χ y.1) * v.1 -
      ch05ChordComponent χ y.1 (Y y) (deriv χ (Y y)) * fderiv ℝ Y y v = _
    rw [hc.2.1, hc.2.2]
  exact planeArea_pullback_of_actual_primitive A Y W x hA hY hW hprim

/-- The ORIGINAL actual chi billiard return preserves ds wedge dalpha
in genuine native valid quotient charts at EVERY input. This final
result has NO smooth-return, generating relation, twist, primitive, or
area premise. It uses the independently constructed native smooth map. -/
theorem actual_chi_billiard_preserves_area
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, x ∈ (arclengthChart (x.1 - 1 / 2)).source ∧
      chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart (x.1 - 1 / 2) x) ∈
        (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (actualLocalReturn K hK hs χ hχ hb hu hp hId (x.1 - 1 / 2) (a - 1 / 2)) x ∧
      ∀ v w : ℝ × ℝ,
        planeArea (fderiv ℝ (actualLocalReturn K hK hs χ hχ hb hu hp hId (x.1 - 1 / 2) (a - 1 / 2)) x v)
          (fderiv ℝ (actualLocalReturn K hK hs χ hχ hb hu hp hId (x.1 - 1 / 2) (a - 1 / 2)) x w) = planeArea v w := by
  obtain ⟨a, hsx, ht, hsm⟩ := actual_chi_return_smooth_in_native_charts K hK hs χ hχ hb hu hp hId x hx
  exact ⟨a, hsx, ht, hsm, actual_local_return_area_from_smooth_chart K hK hs χ hχ hb hu hp hId _ _ x hsx ht hsm⟩

#print axioms actual_local_return_area_from_smooth_chart
#print axioms actual_chi_billiard_preserves_area
end CannasHarness.Smooth.Ch05ActualBilliardArea
