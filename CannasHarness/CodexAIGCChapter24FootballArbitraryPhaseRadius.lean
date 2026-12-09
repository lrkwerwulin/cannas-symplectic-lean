import CannasHarness.CodexAIGCChapter24FootballGlobalFinitePath

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Real
namespace CannasHarness.Smooth.Ch24Football

/-- Straight radial lift along an arbitrary fixed unit direction. -/
def footballRay (e : Circle) (t : ℝ) : ℂ := t • (e : ℂ)

theorem footballRay_deriv (e : Circle) (t : ℝ) :
    HasDerivAt (footballRay e) (e : ℂ) t := by
  have h : HasDerivAt (fun z : ℂ => z * (e : ℂ)) (e : ℂ) (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const (e : ℂ)
  exact h.comp_ofReal

private theorem ray_normSq (e : Circle) (t : ℝ) : Complex.normSq (footballRay e t) = t^2 := by
  change Complex.normSq ((t : ℂ) * (e : ℂ)) = _
  rw [map_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal, pow_two]

private theorem ray_end (w : ℂ) : footballRay (Circle.exp w.arg) ‖w‖ = w := by
  change (‖w‖ : ℂ) * (Circle.exp w.arg : ℂ) = w
  rw [Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I w

theorem footballRay_speed (k l : ℕ) (C : ℝ) (e : Circle) (t : ℝ)
    (hk : 0 < k) (ht : (l : ℝ) * t^2 < C) :
    footballGaugeSpeed k l C (footballRay e) t = Real.sqrt (footballGaugeRadialA k l C t) := by
  let w := footballRay e t
  let ρ := footballGaugeRadius k l C w
  have hN : Complex.normSq w = t^2 := ray_normSq e t
  have hw : w ∈ footballGaugeDisk l C := by
    change (l : ℝ) * Complex.normSq w < C
    rwa [hN]
  have hρ := (footballGauge_on_level k l C w hk hw).1
  have hA := footballGauge_A_formula k l C w hk hw
  rw [hN] at hA
  have H : footballA k l ρ w = footballGaugeRadialA k l C t := hA
  have hp := footballHorizontal_polar k l ρ t e 1 0 hk hρ
  unfold footballGaugeSpeed
  rw [(footballRay_deriv e t).deriv]
  congr 1
  rw [footballGaugeBilinear_horizontal k l C w (e : ℂ) (e : ℂ) hk hw]
  change realDot₂
    (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w (e : ℂ)))
    (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w (e : ℂ))) = _
  rw [← H]
  simpa [w,footballRay] using hp

private theorem sq_le_sq_Icc {r t : ℝ} (ht : t ∈ Icc 0 r) : t^2 ≤ r^2 := by
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
    mul_nonneg (ht.1.trans ht.2) (sub_nonneg.mpr ht.2)]

theorem footballRay_length (k l : ℕ) (C r : ℝ) (e : Circle)
    (hk : 0 < k) (hr : (l : ℝ)*r^2 < C) (hr0 : 0 ≤ r) :
    footballGaugeCurveLength k l C (footballRay e) 0 r = footballRadialPrimitive k l C r := by
  unfold footballGaugeCurveLength footballRadialPrimitive
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr0] at ht
  apply footballRay_speed k l C e t hk
  exact (mul_le_mul_of_nonneg_left (sq_le_sq_Icc ht) (by positivity : 0 ≤ (l : ℝ))).trans_lt hr

/-- A radius function on the actual path class: infimum of lengths of all
finite genuine gauge-lift paths between the two actual quotient points. -/
def footballFiniteGaugeLengthInf (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l)
    (x y : FootballQ k l C) : ℝ :=
  sInf {L : ℝ | FootballFiniteGaugePath k l C hk hl x y L}

def footballNorthTipRep (l : ℕ) (C : ℝ) (hC : 0 < C) : footballGaugeDisk l C :=
  ⟨0, by change (l : ℝ) * Complex.normSq 0 < C; simpa using hC⟩

/-- The exact length minimum from the north tip to ANY north gauge
representative, attained by the true complex radial ray to that point. -/
theorem footballFiniteGaugePath_anyNorthRay_min (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (y : footballGaugeDisk l C) :
    IsLeast {L : ℝ | FootballFiniteGaugePath k l C hk hl
      (footballNorthOrbitMap k l C hk (footballNorthTipRep l C hC))
      (footballNorthOrbitMap k l C hk y) L}
      (footballRadialPrimitive k l C ‖y.val‖) := by
  let r := ‖y.val‖
  let e := Circle.exp y.val.arg
  let γ := footballRay e
  let x := footballNorthTipRep l C hC
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : (l : ℝ)*r^2 < C := by
    change (l : ℝ)*‖y.val‖^2 < C
    rw [Complex.sq_norm]
    exact y.property
  have hmap : MapsTo γ (Icc 0 r) (footballGaugeDisk l C) := by
    intro t ht
    change (l : ℝ) * Complex.normSq (footballRay e t) < C
    rw [ray_normSq]
    exact (mul_le_mul_of_nonneg_left (sq_le_sq_Icc ht) (by positivity : 0 ≤ (l : ℝ))).trans_lt hr
  have hdiff : ContDiff ℝ 1 γ := contDiff_id.smul contDiff_const
  have hx : (⟨γ 0,hmap ⟨le_rfl,hr0⟩⟩ : footballGaugeDisk l C) = x :=
    Subtype.ext (zero_smul ℝ (e : ℂ))
  have hy : (⟨γ r,hmap ⟨hr0,le_rfl⟩⟩ : footballGaugeDisk l C) = y :=
    Subtype.ext (ray_end y.val)
  constructor
  · have h := FootballFiniteGaugePath.north (k := k) (l := l) (C := C)
      (hk := hk) (hl := hl) 0 r γ hr0 hdiff hmap
    rw [hx,hy,footballRay_length k l C r e hk hr hr0] at h
    exact h
  · intro L hL
    have H := footballFiniteGaugePath_clipped_bound k l C r hk hl hr hr0 hL
    unfold footballClippedPotential at H
    rw [footballOrbitRadius_north,footballOrbitRadius_north] at H
    change footballRadialPrimitive k l C (min r r) -
      footballRadialPrimitive k l C (min ‖(0:ℂ)‖ r) ≤ L at H
    rw [min_self,norm_zero,min_eq_left hr0] at H
    simpa [footballRadialPrimitive] using H

theorem footballFiniteGaugeLengthInf_northTip (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (y : footballGaugeDisk l C) :
    footballFiniteGaugeLengthInf k l C hk hl
      (footballNorthOrbitMap k l C hk (footballNorthTipRep l C hC))
      (footballNorthOrbitMap k l C hk y) =
      footballRadialPrimitive k l C (footballOrbitRadius k l C (footballNorthOrbitMap k l C hk y)) := by
  rw [footballOrbitRadius_north]
  have H := footballFiniteGaugePath_anyNorthRay_min k l C hk hl hC y
  exact le_antisymm (csInf_le ⟨_,H.2⟩ H.1) (le_csInf ⟨_,H.1⟩ H.2)

/-- Total radial parameterization for the limiting theorem. Outside the
open disk it returns the north tip; it agrees with the actual angular orbit
on every admissible radius, in particular eventually as r tends to zero. -/
def footballNorthAngularSample (k l : ℕ) (C : ℝ) (hk : 0 < k) (hC : 0 < C)
    (θ r : ℝ) : FootballQ k l C :=
  if h : (l : ℝ)*r^2 < C then footballAngularOrbit k l C hk r h θ
  else footballNorthOrbitMap k l C hk (footballNorthTipRep l C hC)

theorem footballNorthAngularSample_lengthInf (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (θ r : ℝ)
    (hr : (l : ℝ)*r^2 < C) (hr0 : 0 ≤ r) :
    footballFiniteGaugeLengthInf k l C hk hl
      (footballNorthOrbitMap k l C hk (footballNorthTipRep l C hC))
      (footballNorthAngularSample k l C hk hC θ r) =
      footballRadialPrimitive k l C r := by
  have hw : footballAngularCurve r θ ∈ footballGaugeDisk l C := by
    change (l : ℝ)*Complex.normSq (footballAngularCurve r θ) < C
    rwa [footballAngularCurve_normSq]
  unfold footballNorthAngularSample
  rw [dif_pos hr]
  change footballFiniteGaugeLengthInf k l C hk hl _ (footballNorthOrbitMap k l C hk ⟨footballAngularCurve r θ,hw⟩) = _
  rw [footballFiniteGaugeLengthInf_northTip k l C hk hl hC, footballOrbitRadius_north]
  congr 1
  exact (sq_eq_sq₀ (norm_nonneg _) hr0).mp
    ((Complex.sq_norm _).trans (footballAngularCurve_normSq r θ))

/-- Circumference to the verified finite-gauge-path radius, not a
tangent-cone assertion or an identification with another path category. -/
theorem footballGauge_circumference_finiteRadius_limit (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (θ : ℝ) :
    Tendsto (fun r : ℝ =>
      footballGaugeCurveLength k l C (footballAngularCurve r) 0 (2*π/(k:ℝ)) /
      footballFiniteGaugeLengthInf k l C hk hl
        (footballNorthOrbitMap k l C hk (footballNorthTipRep l C hC))
        (footballNorthAngularSample k l C hk hC θ r))
      (𝓝[>] 0) (𝓝 (2*π/(k:ℝ))) := by
  refine (footballGauge_circumference_radialLength_limit k l C hk hC).congr' ?_
  have ho : IsOpen {r : ℝ | (l : ℝ)*r^2 < C} := isOpen_lt (by fun_prop) continuous_const
  have hz : (0:ℝ) ∈ {r : ℝ | (l : ℝ)*r^2 < C} := by simpa using hC
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, (l : ℝ)*r^2 < C := nhdsWithin_le_nhds (ho.mem_nhds hz)
  filter_upwards [he,self_mem_nhdsWithin] with r hr hpos
  have hpos' : 0 < r := hpos
  rw [footballNorthAngularSample_lengthInf k l C hk hl hC θ r hr hpos'.le,
    footballRadialCurve_length k l C r hk hr hpos'.le]
  rfl

#print axioms footballRay_deriv
#print axioms footballRay_speed
#print axioms footballRay_length
#print axioms footballFiniteGaugePath_anyNorthRay_min
#print axioms footballFiniteGaugeLengthInf_northTip
#print axioms footballNorthAngularSample_lengthInf
#print axioms footballGauge_circumference_finiteRadius_limit
end CannasHarness.Smooth.Ch24Football
