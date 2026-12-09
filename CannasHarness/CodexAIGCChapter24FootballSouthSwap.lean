import CannasHarness.CodexAIGCChapter24FootballArbitraryPhaseRadius

noncomputable section
open Set Filter Topology
open scoped Real
namespace CannasHarness.Smooth.Ch24Football

theorem footballQSwap_swap (k l : ℕ) (C : ℝ) (q : FootballQ k l C) :
    footballQSwap l k C (footballQSwap k l C q) = q := by
  induction q using Quotient.inductionOn with
  | _ z =>
    change footballQ_mk k l C (footballLevelSwap l k C (footballLevelSwap k l C z)) =
      footballQ_mk k l C z
    exact congrArg (footballQ_mk k l C) (Subtype.ext (Prod.swap_swap z.val))

theorem footballQSwap_north_to_south (k l : ℕ) (C : ℝ) (hk : 0 < k)
    (x : footballGaugeDisk l C) :
    footballQSwap k l C (footballNorthOrbitMap k l C hk x) =
      footballSouthOrbitMap l k C hk x := by
  change footballQSwap k l C _ = (footballQSwap l k C).symm _
  apply (footballQSwap l k C).injective
  rw [footballQSwap_swap,Homeomorph.apply_symm_apply]

theorem footballQSwap_south_to_north (k l : ℕ) (C : ℝ) (hl : 0 < l)
    (x : footballGaugeDisk k C) :
    footballQSwap k l C (footballSouthOrbitMap k l C hl x) =
      footballNorthOrbitMap l k C hl x :=
  (footballQSwap k l C).apply_symm_apply _

/-- Transport every actual lift segment to the other chart of the swapped
model. The real gauge curve is unchanged, as are the exact length and
the joining quotient endpoints. -/
theorem footballFiniteGaugePath_swap (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    {x y : FootballQ k l C} {L : ℝ} (h : FootballFiniteGaugePath k l C hk hl x y L) :
    FootballFiniteGaugePath l k C hl hk (footballQSwap k l C x) (footballQSwap k l C y) L := by
  induction h with
  | north a b γ hab hd hg =>
      rw [footballQSwap_north_to_south,footballQSwap_north_to_south]
      exact FootballFiniteGaugePath.south a b γ hab hd hg
  | south a b γ hab hd hg =>
      rw [footballQSwap_south_to_north,footballQSwap_south_to_north]
      exact FootballFiniteGaugePath.north a b γ hab hd hg
  | join hp hq ihp ihq => exact FootballFiniteGaugePath.join ihp ihq

theorem footballFiniteGaugePath_swap_iff (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (x y : FootballQ k l C) (L : ℝ) :
    FootballFiniteGaugePath k l C hk hl x y L ↔
      FootballFiniteGaugePath l k C hl hk (footballQSwap k l C x) (footballQSwap k l C y) L := by
  refine ⟨footballFiniteGaugePath_swap k l C hk hl,?_⟩
  intro h
  simpa only [footballQSwap_swap] using footballFiniteGaugePath_swap l k C hl hk h

theorem footballFiniteGaugeLengthInf_swap (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (x y : FootballQ k l C) :
    footballFiniteGaugeLengthInf k l C hk hl x y =
      footballFiniteGaugeLengthInf l k C hl hk (footballQSwap k l C x) (footballQSwap k l C y) := by
  unfold footballFiniteGaugeLengthInf
  congr 1
  ext L
  exact footballFiniteGaugePath_swap_iff k l C hk hl x y L

/-- Any south representative, including the south tip itself: the same
actual radial ray is minimizing after the exact coordinate/weight swap. -/
theorem footballFiniteGaugePath_anySouthRay_min (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (y : footballGaugeDisk k C) :
    IsLeast {L : ℝ | FootballFiniteGaugePath k l C hk hl
      (footballSouthOrbitMap k l C hl (footballNorthTipRep k C hC))
      (footballSouthOrbitMap k l C hl y) L}
      (footballRadialPrimitive l k C ‖y.val‖) := by
  have He : {L : ℝ | FootballFiniteGaugePath k l C hk hl
      (footballSouthOrbitMap k l C hl (footballNorthTipRep k C hC))
      (footballSouthOrbitMap k l C hl y) L} =
    {L : ℝ | FootballFiniteGaugePath l k C hl hk
      (footballNorthOrbitMap l k C hl (footballNorthTipRep k C hC))
      (footballNorthOrbitMap l k C hl y) L} := by
    ext L
    exact (footballFiniteGaugePath_swap_iff k l C hk hl _ _ L).trans (by
      rw [footballQSwap_south_to_north,footballQSwap_south_to_north]
      rfl)
  rw [He]
  exact footballFiniteGaugePath_anyNorthRay_min l k C hl hk hC y

theorem footballFiniteGaugeLengthInf_southTip (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (y : footballGaugeDisk k C) :
    footballFiniteGaugeLengthInf k l C hk hl
      (footballSouthOrbitMap k l C hl (footballNorthTipRep k C hC))
      (footballSouthOrbitMap k l C hl y) =
      footballRadialPrimitive l k C ‖y.val‖ := by
  rw [footballFiniteGaugeLengthInf_swap,footballQSwap_south_to_north,footballQSwap_south_to_north,
    footballFiniteGaugeLengthInf_northTip,footballOrbitRadius_north]

def footballSouthAngularSample (k l : ℕ) (C : ℝ) (hl : 0 < l) (hC : 0 < C)
    (θ r : ℝ) : FootballQ k l C :=
  (footballQSwap k l C).symm (footballNorthAngularSample l k C hl hC θ r)

theorem footballSouthAngularSample_actual (k l : ℕ) (C : ℝ)
    (hl : 0 < l) (hC : 0 < C) (θ r : ℝ) (hr : (k : ℝ)*r^2 < C) :
    footballSouthAngularSample k l C hl hC θ r =
      footballSouthOrbitMap k l C hl ⟨footballAngularCurve r θ, by
        change (k : ℝ) * Complex.normSq (footballAngularCurve r θ) < C
        rwa [footballAngularCurve_normSq]⟩ := by
  unfold footballSouthAngularSample footballNorthAngularSample
  rw [dif_pos hr]
  rfl

theorem footballSouthAngularSample_leastPeriod (k l : ℕ) (C : ℝ) (hl : 0 < l) (hC : 0 < C)
    (hkl : k.Coprime l) (r : ℝ) (hr : (k : ℝ)*r^2 < C) (hr0 : 0 < r) (s : ℝ) :
    IsLeast {h : ℝ | 0 < h ∧
      footballSouthAngularSample k l C hl hC (s+h) r = footballSouthAngularSample k l C hl hC s r}
      (2*π/(l:ℝ)) := by
  unfold footballSouthAngularSample footballNorthAngularSample
  simp only [dif_pos hr,(footballQSwap k l C).symm.injective.eq_iff]
  exact footballAngularOrbit_leastPeriod l k C hl hkl.symm r hr hr0 s

theorem footballSouth_circumference_finiteRadius_limit (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (θ : ℝ) :
    Tendsto (fun r : ℝ =>
      footballGaugeCurveLength l k C (footballAngularCurve r) 0 (2*π/(l:ℝ)) /
      footballFiniteGaugeLengthInf k l C hk hl
        (footballSouthOrbitMap k l C hl (footballNorthTipRep k C hC))
        (footballSouthAngularSample k l C hl hC θ r))
      (𝓝[>] 0) (𝓝 (2*π/(l:ℝ))) := by
  have H := footballGauge_circumference_finiteRadius_limit l k C hl hk hC θ
  refine H.congr' (Filter.Eventually.of_forall fun r => ?_)
  change _ = footballGaugeCurveLength l k C (footballAngularCurve r) 0 (2*π/(l:ℝ)) /
      footballFiniteGaugeLengthInf k l C hk hl _ (footballSouthAngularSample k l C hl hC θ r)
  rw [footballFiniteGaugeLengthInf_swap k l C hk hl,
    footballQSwap_south_to_north]
  unfold footballSouthAngularSample
  rw [Homeomorph.apply_symm_apply]

#print axioms footballQSwap_swap
#print axioms footballQSwap_north_to_south
#print axioms footballQSwap_south_to_north
#print axioms footballFiniteGaugePath_swap
#print axioms footballFiniteGaugePath_swap_iff
#print axioms footballFiniteGaugeLengthInf_swap
#print axioms footballFiniteGaugePath_anySouthRay_min
#print axioms footballFiniteGaugeLengthInf_southTip
#print axioms footballSouthAngularSample_actual
#print axioms footballSouthAngularSample_leastPeriod
#print axioms footballSouth_circumference_finiteRadius_limit
end CannasHarness.Smooth.Ch24Football
