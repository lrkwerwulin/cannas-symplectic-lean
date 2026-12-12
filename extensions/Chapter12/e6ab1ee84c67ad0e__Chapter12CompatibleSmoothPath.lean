import CannasHarness.Chapter12CompatiblePolarRetraction
import CannasHarness.Chapter13SmoothMetricConvexity

/-! # Cannas Proposition 12.8 with a reproducible native smooth polar path
Print p71/PDF79 b003–004. This reproof fills a physically missing source
provider, not new numbered coverage. The interpolation is the book's
actual convex family of the two compatible metrics, and the canonical
native polar operator is jointly C∞ on the full closed time slab,
including its endpoints. An auxiliary total real-time choice clamps
outside [0,1]; no smoothness across the outer clamped seams is claimed.
Closedness is not used, so the same proof also gives the almost-
symplectic version. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch12CompatibleSmoothPath
open Ch12CompatiblePolarRetraction Ch13SmoothMetricConvexity
  Ch13AlmostSymplecticComplete Ch13AlmostSymplecticNativeFiber
  Ch13NativeMetricOperator Ch13AlmostSymplecticCharts Ch13PairingOperator
  Ch13PolarOperatorRoot Ch13FixedPolar Ch13VariableMetricPolar
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Each time slice is a genuine smooth positive native tangent metric.
Clamping only supplies a total real-time family outside the book interval. -/
def metricAt (g₀ g₁ : SmoothRiemannianMetric E M) (t : ℝ) : SmoothRiemannianMetric E M :=
  smoothConvexMetric g₀ g₁ (fun _ => (projIcc 0 1 zero_le_one t : ℝ))
    (fun _ => (projIcc 0 1 zero_le_one t).property) contMDiff_const

omit [FiniteDimensional ℝ E] in
/-- Inside the original interval this is precisely the printed affine
formula, on every actual tangent fiber. -/
theorem metricAt_apply (g₀ g₁ : SmoothRiemannianMetric E M) {t : ℝ}
    (ht : t ∈ timeInterval) (q : M) (u v : TangentSpace IE q) :
    ((metricAt g₀ g₁ t).metric q).bilinear u v =
      (1-t) * (g₀.metric q).bilinear u v + t * (g₁.metric q).bilinear u v := by
  change (1-(projIcc 0 1 zero_le_one t : ℝ)) * (g₀.metric q).bilinear u v +
    (projIcc 0 1 zero_le_one t : ℝ) * (g₁.metric q).bilinear u v = _
  rw [projIcc_of_mem zero_le_one ht]

/-- Polynomial chart operator before restricting time. Positivity is
asserted only on the original interval. -/
def affineChartG (g₀ g₁ : SmoothRiemannianMetric E M) (p : M) (z : ℝ × E) : Op (Hilbert E) :=
  (1-z.1) • chartG g₀ p z.2 + z.1 • chartG g₁ p z.2

/-- The actual Riesz operator of the interpolated native metric is the
same affine chart operator. No chart-smoothness provider is assumed. -/
theorem chartG_metricAt (g₀ g₁ : SmoothRiemannianMetric E M) (p : M)
    {t : ℝ} (ht : t ∈ timeInterval) (y : E) :
    chartG (metricAt g₀ g₁ t) p y = affineChartG g₀ g₁ p (t,y) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (operatorOfBilinear (chartMetricBilin (metricAt g₀ g₁ t) p y) u) v =
    inner ℝ (((1-t) • chartG g₀ p y + t • chartG g₁ p y) u) v
  simp only [add_apply,smul_apply,inner_add_left,
    real_inner_smul_left]
  rw [operatorOfBilinear_pair]
  change chartMetricBilin (metricAt g₀ g₁ t) p y u v =
    (1-t) * inner ℝ (operatorOfBilinear (chartMetricBilin g₀ p y) u) v +
      t * inner ℝ (operatorOfBilinear (chartMetricBilin g₁ p y) u) v
  rw [operatorOfBilinear_pair,operatorOfBilinear_pair]
  exact metricAt_apply g₀ g₁ ht _ _ _

variable [T2Space M]

/-- The real metric interpolation is jointly C∞ in time and the native
chart variables, including the one-sided endpoints of the time slab. -/
theorem affineChartG_smooth (g₀ g₁ : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (affineChartG g₀ g₁ p) (timeInterval ×ˢ (chartAt E p).target) := by
  let S := timeInterval ×ˢ (chartAt E p).target
  have h₀ : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartG g₀ p z.2) S :=
    (chartG_smooth g₀ p).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartG g₁ p z.2) S :=
    (chartG_smooth g₁ p).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  exact ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul h₀).add
    (contDiff_fst.contDiffOn.smul h₁)

/-- The smooth matrix root theorem applies to the actual chart metric
and the actual two-form, not to a supplied family of complex structures. -/
theorem polarChartPath_smooth (w : Form E M 2) (hw : w.IsSmooth)
    (hN : w.IsNondegenerate) (g₀ g₁ : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × E => metricPolarJ (affineChartG g₀ g₁ p z) (chartW w p z.2))
      (timeInterval ×ˢ (chartAt E p).target) := by
  apply metricPolarJ_contDiffOn (affineChartG_smooth g₀ g₁ p)
    ((chartW_smooth w hw p).comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  · intro z hz
    rw [← chartG_metricAt g₀ g₁ p hz.1 z.2]
    exact chartG_positive (metricAt g₀ g₁ z.1) p hz.2
  · intro z hz
    exact (chartW_skew_and_injective w hN p hz.2).1
  · intro z hz
    exact (chartW_skew_and_injective w hN p hz.2).2

/-- The actual native polar family. All its real-time members are
compatible; the joint smooth assertion is on the printed interval. -/
def polarPath (w : Form E M 2) (hw : w.IsSmooth) (hN : w.IsNondegenerate)
    (g₀ g₁ : SmoothRiemannianMetric E M) (t : ℝ) : AlmostComplexStructure E M :=
  nativePolarComplex w hw hN (metricAt g₀ g₁ t)

theorem polarPath_jointSmooth (w : Form E M 2) (hw : w.IsSmooth) (hN : w.IsNondegenerate)
    (g₀ g₁ : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × E => TangentEndomorphism.inChart (polarPath w hw hN g₀ g₁ z.1).endomorphism p z.2)
      (timeInterval ×ˢ (chartAt E p).target) := by
  let L := modelEquiv (E := E)
  have hleft : ContDiffOn ℝ ∞ (fun _ : ℝ × E => L.symm.toContinuousLinearMap)
      (timeInterval ×ˢ (chartAt E p).target) := contDiffOn_const
  have hright : ContDiffOn ℝ ∞ (fun _ : ℝ × E => L.toContinuousLinearMap)
      (timeInterval ×ˢ (chartAt E p).target) := contDiffOn_const
  have h := hleft.clm_comp ((polarChartPath_smooth w hw hN g₀ g₁ p).clm_comp hright)
  apply h.congr
  intro z hz
  change TangentEndomorphism.inChart (nativePolarJ w (metricAt g₀ g₁ z.1)) p z.2 = _
  rw [nativePolarJ_inChart w hN (metricAt g₀ g₁ z.1) p z.2 hz.2]
  unfold chartPolarModel
  rw [chartG_metricAt g₀ g₁ p hz.1 z.2]

/-- Smooth compatible paths need no closedness. The endpoint metrics
are obtained from the original compatibility witnesses. -/
theorem almostSymplecticCompatiblePath (w : Form E M 2) (hw : w.IsAlmostSymplectic)
    (J₀ J₁ : AlmostComplexStructure E M)
    (h₀ : J₀.IsCompatibleWithForm w) (h₁ : J₁.IsCompatibleWithForm w) :
    ∃ J : ℝ → AlmostComplexStructure E M,
      J 0 = J₀ ∧ J 1 = J₁ ∧ (∀ t : ℝ, (J t).IsCompatibleWithForm w) ∧
      ∀ p : M, ContDiffOn ℝ ∞
        (fun z : ℝ × E => TangentEndomorphism.inChart (J z.1).endomorphism p z.2)
        (timeInterval ×ˢ (chartAt E p).target) := by
  obtain ⟨g₀,hg₀⟩ := h₀
  obtain ⟨g₁,hg₁⟩ := h₁
  refine ⟨polarPath w hw.1 hw.2 g₀ g₁,?_,?_,?_,?_⟩
  · apply nativePolarComplex_of_compatible w hw.1 hw.2 J₀
    intro q u v
    rw [metricAt_apply g₀ g₁ (show (0 : ℝ) ∈ timeInterval from ⟨le_rfl,zero_le_one⟩)]
    simpa only [sub_zero,one_mul,zero_mul,add_zero] using hg₀ q u v
  · apply nativePolarComplex_of_compatible w hw.1 hw.2 J₁
    intro q u v
    rw [metricAt_apply g₀ g₁ (show (1 : ℝ) ∈ timeInterval from ⟨zero_le_one,le_rfl⟩)]
    simpa only [sub_self,zero_mul,one_mul,zero_add] using hg₁ q u v
  · intro t
    exact nativePolarComplex_compatible w hw.1 hw.2 (metricAt g₀ g₁ t)
  · exact polarPath_jointSmooth w hw.1 hw.2 g₀ g₁

/-- The exact historical statement of original Proposition12.8,
including joint C∞ coordinates at both closed-time endpoints. -/
theorem proposition12_8 (w : SymplecticForm E M) (J₀ J₁ : AlmostComplexStructure E M) :
    compatibleAlmostComplexPathStatement w J₀ J₁ := by
  intro h₀ h₁
  obtain ⟨J,h0,h1,hC,hS⟩ := almostSymplecticCompatiblePath w.form w.isAlmostSymplectic J₀ J₁ h₀ h₁
  exact ⟨J,h0,h1,fun t _ => hC t,hS⟩

end CannasHarness.Smooth.Ch12CompatibleSmoothPath
