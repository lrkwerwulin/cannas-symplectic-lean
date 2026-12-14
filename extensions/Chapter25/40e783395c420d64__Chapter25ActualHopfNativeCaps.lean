import CannasHarness.Chapter25ActualHopfNativeRoundMap
import CannasHarness.Chapter25ActualHopfCapTrivializations

/-! Both actual positive-pivot Hopf sections on the original open caps
are smooth for the genuine stereographic sphere atlases. This is not a
new section or a proof of smoothness of the whole cap product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeCaps
open Set Function Complex ComplexConjugate Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11OriginalHopfPositive (Ambient)

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
local instance : IsManifold 𝓘(ℝ,X3) ∞ HopfS3 := hopfS3_real_isManifold
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ HopfS2 := bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IW" => 𝓘(ℝ,ComplexPair)

def hopfCapOpen (i : Fin 2) : TopologicalSpace.Opens HopfS2 :=
  ⟨cap i, actualCaps_open i⟩

def hopfCapTotalOpen (i : Fin 2) : TopologicalSpace.Opens HopfS3 :=
  ⟨actualHopfRound ⁻¹' cap i, actualCapTotal_open i⟩

def actualCapStereo (i : Fin 2) : OpenPartialHomeomorph HopfS2 ℂ :=
  if i = 0 then bookNorthSphereChart else bookSouthSphereChart

theorem actualCapStereo_source (i : Fin 2) : (actualCapStereo i).source = cap i := by
  by_cases hi : i = 0
  · rw [actualCapStereo, if_pos hi, bookNorthSphereChart_source]
    ext b
    change (-1 < baseHeight b) ↔ 0 < 1 + capSign i * baseHeight b
    simp only [capSign, if_pos hi, one_mul]
    constructor <;> intro h <;> linarith
  · rw [actualCapStereo, if_neg hi, bookSouthSphereChart_source]
    ext b
    change (baseHeight b < 1) ↔ 0 < 1 + capSign i * baseHeight b
    simp only [capSign, if_neg hi, neg_one_mul]
    constructor <;> intro h <;> linarith

theorem actualCapStereo_atlas (i : Fin 2) : actualCapStereo i ∈ atlas ℂ HopfS2 := by
  by_cases hi : i = 0
  · exact Or.inl (if_pos hi)
  · exact Or.inr (if_neg hi)

theorem actualCapStereo_contMDiff (i : Fin 2) :
    ContMDiff IB IB ∞ (fun b : hopfCapOpen i => actualCapStereo i b.val) := by
  intro b
  have h : b.val ∈ (actualCapStereo i).source :=
    (actualCapStereo_source i).symm ▸ b.property
  exact (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i)) h).comp b
    (contMDiff_subtype_val (U := hopfCapOpen i)).contMDiffAt

theorem actualCapStereo_formula (i : Fin 2) (b : HopfS2) :
    actualCapStereo i b =
      conj (capNumerator i b) / ((1 + capSign i * baseHeight b : ℝ) : ℂ) := by
  by_cases hi : i = 0
  · rw [actualCapStereo, if_pos hi, bookNorthSphereChart_apply]
    simp only [capNumerator,capSign,if_pos hi,one_mul,Complex.star_def,Complex.conj_conj]
    rfl
  · rw [actualCapStereo, if_neg hi, bookSouthSphereChart_apply]
    simp only [capNumerator,capSign,if_neg hi,neg_one_mul,sub_eq_add_neg]
    rfl

theorem actualCapStereo_denominator (i : Fin 2) (b : hopfCapOpen i) :
    bookRoundSphereDenominator (actualCapStereo i b.val) =
      2 / (1 + capSign i * baseHeight b.val) := by
  by_cases hi : i = 0
  · have hb : -1 < bookSphereHeight b.val := by
      have h : 0 < 1 + capSign i * baseHeight b.val := b.property
      simp only [capSign,if_pos hi,one_mul] at h
      change -1 < baseHeight b.val
      linarith
    rw [actualCapStereo,if_pos hi,capSign,if_pos hi,one_mul]
    exact bookNorthSphereCoord_denominator hb
  · have hb : -1 < bookSphereHeight (bookSphereHalfTurn b.val) := by
      have h : 0 < 1 + capSign i * baseHeight b.val := b.property
      simp only [capSign,if_neg hi,neg_one_mul] at h
      rw [bookSphereHalfTurn_height]
      change -1 < -baseHeight b.val
      linarith
    rw [actualCapStereo,if_neg hi,capSign,if_neg hi,neg_one_mul]
    change bookRoundSphereDenominator (bookNorthSphereCoord (bookSphereHalfTurn b.val)) = _
    rw [bookNorthSphereCoord_denominator hb,bookSphereHalfTurn_height]
    rfl

/-- The actual positive section radius in either true stereographic chart. -/
def actualCapStereoRadius (w : ℂ) : ℝ :=
  Real.exp (Real.log ((bookRoundSphereDenominator w)⁻¹) / 2)

theorem actualCapStereoRadius_contDiff : ContDiff ℝ ∞ actualCapStereoRadius := by
  have hq : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun c : ℂ => Complex.normSq c)
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hd : ContDiff ℝ ∞ bookRoundSphereDenominator := contDiff_const.add hq
  apply contDiff_iff_contDiffAt.mpr
  intro w
  have hn : bookRoundSphereDenominator w ≠ 0 := (bookRoundSphereDenominator_pos w).ne'
  exact (((hd.contDiffAt.inv hn).log (inv_ne_zero hn)).div_const 2).exp

theorem actualCapRadius_stereo (i : Fin 2) (b : hopfCapOpen i) :
    capRadius i b.val = actualCapStereoRadius (actualCapStereo i b.val) := by
  have h : 0 < 1 + capSign i * baseHeight b.val := b.property
  have he : (bookRoundSphereDenominator (actualCapStereo i b.val))⁻¹ =
      (1 + capSign i * baseHeight b.val)/2 := by
    rw [actualCapStereo_denominator i b]
    field_simp [h.ne']
  rw [capRadius,actualCapStereoRadius,he,← Real.log_sqrt (div_nonneg h.le (by norm_num)),
    Real.exp_log (Real.sqrt_pos.2 (div_pos h (by norm_num)))]

theorem actualCapOff_stereo (i : Fin 2) (b : hopfCapOpen i) :
    capOff i b.val = (capRadius i b.val : ℂ) * conj (actualCapStereo i b.val) := by
  let d := 1 + capSign i * baseHeight b.val
  let r := capRadius i b.val
  have hd : 0 < d := b.property
  have hr : 0 < r := capRadius_pos i b
  have hsq : r^2 = d/2 := Real.sq_sqrt (div_nonneg hd.le (by norm_num))
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsqc : (d : ℂ) = 2 * (r : ℂ)^2 := by
    exact_mod_cast (show d = 2 * r^2 by linarith)
  rw [capOff,actualCapStereo_formula,map_div₀,Complex.conj_conj,Complex.conj_ofReal]
  change capNumerator i b.val / (2 * (r : ℂ)) =
    (r : ℂ) * (capNumerator i b.val / (d : ℂ))
  rw [hsqc]
  field_simp [hrc]

private def originalCapVectorInStereo (i : Fin 2) (w : ℂ) : ComplexPair :=
  let r : ℂ := (actualCapStereoRadius w : ℂ)
  if i = 0 then ![r, r * conj w] else ![r * conj w,r]

theorem actualCapSection_stereo_ambient (i : Fin 2) (b : hopfCapOpen i) :
    (actualCapSection i b).val = originalCapVectorInStereo i (actualCapStereo i b.val) := by
  change capVector i b.val = _
  simp only [capVector,originalCapVectorInStereo,← actualCapRadius_stereo i b,actualCapOff_stereo i b]

private theorem actualCapVectorInStereo_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (originalCapVectorInStereo i) := by
  have hr : ContDiff ℝ ∞ (fun w : ℂ => (actualCapStereoRadius w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp actualCapStereoRadius_contDiff
  have hc : ContDiff ℝ ∞ (fun w : ℂ => conj w) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
  have hrc := hr.mul hc
  apply contDiff_pi.mpr
  intro j
  by_cases hi : i = 0
  · fin_cases j
    · simpa [originalCapVectorInStereo, hi] using hr
    · simpa [originalCapVectorInStereo, hi] using hrc
  · fin_cases j
    · simpa [originalCapVectorInStereo, hi] using hrc
    · simpa [originalCapVectorInStereo, hi] using hr

section Corestrict
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Into the actual stereographic S³, an ambient-smooth continuous map
is smooth. The ambient expression extends each actual stereographic readout. -/
theorem hopfS3_contMDiffAt_of_val {f : M → HopfS3} (x : M)
    (hc : ContinuousAt f x)
    (hf : ContMDiffAt I IW ∞ (fun y : M => (f y).val) x) :
    ContMDiffAt I IT ∞ f x := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  let e := chartAt X3 (f x)
  have hx : f x ∈ e.source := mem_chart_source X3 (f x)
  obtain ⟨s,hs,he⟩ : ∃ (s : ℝ) (hs : s^2 = 1), e = hopfS3Stereo s hs :=
    chart_mem_atlas X3 (f x)
  rw [he] at hx
  change hopfRealSphereHomeomorph (f x) ∈ (actualStereo s hs).source at hx
  rw [actual_stereo_source] at hx
  have hd := (actual_pole_domain_characterization s hs (hopfRealSphereHomeomorph (f x))).1 hx
  have hD : IsOpen {p | 1 - s * actualHeight p ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul actualHeight.continuous))
      continuous_const
  have hF := (actual_stereo_ambient_smooth s).contDiffAt (hD.mem_nhds hd)
  have hread : extChartAt IT (f x) ∘ f =
      fun y : M => actualStereoAmbient s (hopfRealify (f y).val) := by
    change e.extend IT ∘ f = _
    rw [he]
    rfl
  rw [hread]
  have hg : ContMDiffAt I 𝓘(ℝ,Ambient) ∞ (fun y : M => hopfRealify (f y).val) x :=
    hopfRealify.contMDiff.contMDiffAt.comp x hf
  exact hF.contMDiffAt.comp x hg

end Corestrict

theorem actualCapSection_contMDiff (i : Fin 2) :
    ContMDiff IB IT ∞ (fun b : hopfCapOpen i => actualCapSection i b) := by
  have hF : ContMDiff IB IW ∞ (fun b : hopfCapOpen i => (actualCapSection i b).val) := by
    have he : (fun b : hopfCapOpen i => (actualCapSection i b).val) =
        originalCapVectorInStereo i ∘ (fun b : hopfCapOpen i => actualCapStereo i b.val) :=
      funext (actualCapSection_stereo_ambient i)
    rw [he]
    exact (actualCapVectorInStereo_contDiff i).contMDiff.comp (actualCapStereo_contMDiff i)
  intro b
  exact hopfS3_contMDiffAt_of_val b (actualCapSection_continuous i).continuousAt hF.contMDiffAt

/-- Both original right inverses have their actual smooth structure on
the same literal cap subtype, not merely a coordinate representative. -/
theorem actualCapSection_smooth_right_inverse (i : Fin 2) :
    ContMDiff IB IT ∞ (fun b : hopfCapOpen i => actualCapSection i b) ∧
      ∀ b : hopfCapOpen i, actualHopfRound (actualCapSection i b) = b.val :=
  ⟨actualCapSection_contMDiff i, actualCapSection_projection i⟩

#print axioms actualCapStereo_source
#print axioms actualCapStereo_contMDiff
#print axioms actualCapRadius_stereo
#print axioms actualCapOff_stereo
#print axioms hopfS3_contMDiffAt_of_val
#print axioms actualCapSection_smooth_right_inverse
end CannasHarness.Chapter25ActualHopfNativeCaps
