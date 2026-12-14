import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthShrinkingArcContactAction
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Positive boundary action on the genuine original source circle. The actual
oriented Cayley seam covers the circle except its antipode; the missing point
has zero mass. The density is the literal pullback of the original contact
form, not the absolute value of a signed action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

theorem native_original_round_boundary_isClosed_isCompact {r : ℝ} (hr : 0<r) :
    IsClosed (nativeRoundBoundary r) ∧ IsCompact (nativeRoundBoundary r) := by
  have hc : Continuous (fun z : P=>z.1^2+z.2^2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hCl : IsClosed (nativeRoundBoundary r) := isClosed_eq hc continuous_const
  exact ⟨hCl,(native_hofer_round_closed_disk_isCompact hr.le).of_isClosed_subset hCl
    (fun _ hp=>(show _ = _ from hp).le)⟩

theorem native_original_Cayley_arc_range {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (hq : ‖q‖=1) :
    range (nativeHoferOriginalCayleySeamArc r ρ q)=
      nativeRoundBoundary r \ {Complex.equivRealProdCLM (-(q*(r:ℂ)))} := by
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  have hB := native_cayley_cartesian_bijective_boundary hr hρ q hq
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    have h := hB.mapsTo (show (((0,t):P)).1=0 from rfl)
    exact ⟨h.1,h.2⟩
  · rintro ⟨hx,hn⟩
    obtain ⟨⟨s,t⟩,hs,he⟩ := hB.surjOn ⟨hx,hn⟩
    change s=0 at hs
    subst s
    exact ⟨t,show e t=x from he⟩

private theorem native_Cayley_normal_factor_integrable
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) :
    Integrable (nativeHoferCayleySeamNormalFactor r ρ) := by
  let k := nativeCayleyScale r ρ
  let a := fun t : ℝ=>Real.arctan (k*t)
  let b := fun t : ℝ=>k*(1+(k*t)^2)⁻¹
  have hk : 0<k := native_cayley_scale_pos hr hρ
  have hA (t : ℝ) : HasDerivAt a (b t) t := by
    have hm : HasDerivAt (fun x : ℝ=>k*x) k t := hasDerivAt_const_mul k
    have hf := (Real.hasDerivAt_arctan' (k*t)).comp t hm
    change HasDerivAt a (((1+(k*t)^2)⁻¹)*k) t at hf
    rwa [show b t=((1+(k*t)^2)⁻¹)*k from mul_comm _ _]
  have hi : InjOn a univ := (Real.arctan_injective.comp (mul_right_injective₀ hk.ne')).injOn
  have hSub : a '' (univ : Set ℝ) ⊆ Icc (-(Real.pi/2)) (Real.pi/2) := by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  have hB : IntegrableOn (fun _ : ℝ=>(2*r:ℝ)) (a '' (univ : Set ℝ)) :=
    (continuous_const.integrableOn_Icc).mono_set hSub
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun t _=>(hA t).hasDerivWithinAt) hi (fun _ : ℝ=>2*r)).mp hB
  rw [integrableOn_univ] at h
  apply h.congr
  exact Eventually.of_forall (fun t=>by
    have hb : 0≤b t := by dsimp [b]; positivity
    change |b t| • (2*r)=_
    rw [abs_of_nonneg hb,smul_eq_mul]
    dsimp only [b,nativeHoferCayleySeamNormalFactor,k]
    have hK : nativeCayleyScale r ρ * (2*r)=ρ := by
      unfold nativeCayleyScale
      exact div_mul_cancel₀ _ (by positivity)
    rw [mul_right_comm,hK,div_eq_mul_inv])

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeHoferOriginalCircleContactMeasure (α : Form E M 1) (u : P→M)
    (e : ℝ→P) : Measure P :=
  Measure.map e ((volume : Measure ℝ).withDensity
    (fun t=>ENNReal.ofReal (nativeHoferOriginalArcContactDensity α u e t)))

theorem actual_native_bishop_original_circle_contact_density
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (n : ℕ) (b : P) {ρ : ℝ} (hρ : 0<ρ) :
    let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
    let c := nativeHoferOriginalArcContactDensity α (F.projection n) e
    Continuous e ∧ Continuous c ∧ (∀ t,0≤c t) ∧ Integrable c := by
  let q := nativeCayleyRadialDir b
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  let c := nativeHoferOriginalArcContactDensity α (F.projection n) e
  let T := nativeCayleyDiskChart r ρ q
  let a := fun z=>F.height n (T z)-(F.boundaryHeight n-(0:ℝ))
  let ν := nativeHoferRoundOutwardUnit r
  let g := fun x=>fderiv ℝ (F.height n) x (ν x)
  have he := actual_native_bishop_original_Cayley_seam_arc_positive_orientation hr hρ q
    (native_cayley_radial_dir_unit b)
  have hc := actual_native_bishop_original_arc_density_is_scaled_height_slope
    F hr hα hX hJJ n b ρ hρ (0:ℝ)
  have hDL : c=fun t=>fderiv ℝ a ((0,t):P) domainS := hc.2
  have hg (x : P) (hx : x∈nativeRoundBoundary r) :
      ContinuousAt g x ∧ HasFDerivAt (F.height n) (fderiv ℝ (F.height n) x) x := by
    have hd := F.roundClosed_subset n (show x∈nativeHoferRoundClosedDisk r from
      (show nativeHoferRadiusSq x=r^2 from hx).le)
    have hD := (F.height_smooth n x hd).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hd)
    exact ⟨(hD.continuousAt_fderiv (by simp)).clm_apply
        (continuous_const.smul continuous_id).continuousAt,
      (hD.differentiableAt (by simp)).hasFDerivAt⟩
  have h0 (t : ℝ) : 0≤c t := by
    let z := ((0,t):P)
    let U := nativeHoferCRClosedLeft
    have hz : z.1=0 := rfl
    have hDiff : HasFDerivAt a (fderiv ℝ a z) z := by
      have HD := (hg (e t) (he.2.1 (mem_univ t))).2
      exact ((HD.comp z (native_cayley_left_hasFDerivAt hr hρ q z hz.le)).sub_const _).differentiableAt.hasFDerivAt
    have hMax : IsMaxOn a U z := by
      intro w hw
      let Tz := T z
      have hB : Tz∈nativeRoundBoundary r := he.2.1 (mem_univ t)
      have hA : a z=0 := by
        change F.height n Tz-(F.boundaryHeight n-0)=0
        rw [F.disk_constant_height n Tz hB,sub_zero,sub_self]
      rw [hA]
      have h := actual_native_bishop_original_round_height_le_boundary F hr hα hX hPos n (T w)
        (actual_native_bishop_Cayley_closed_left_maps_true_disk hr ρ hρ b hw)
      dsimp [a]
      linarith
    have hCone : -domainS∈posTangentConeAt U z := by
      apply mem_posTangentConeAt_of_frequently_mem
      apply Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0<s := hs
      change (0:ℝ)+s*(-(1:ℝ))≤0
      linarith
    have hS := hMax.localize.hasFDerivWithinAt_nonpos hDiff.hasFDerivWithinAt hCone
    change (fderiv ℝ a z) (-domainS)≤0 at hS
    rw [map_neg,neg_nonpos] at hS
    rw [hDL]
    exact hS
  have hEq (t : ℝ) : c t=nativeHoferCayleySeamNormalFactor r ρ t*g (e t) := by
    let z := ((0,t):P)
    have hT := native_cayley_left_hasFDerivAt hr hρ q z (by exact le_rfl)
    have ha := (((hg (e t) (he.2.1 (mem_univ t))).2.comp z hT).sub_const (F.boundaryHeight n-0)).fderiv
    obtain ⟨_,_,_,_,_,hRad⟩ := actual_native_Cayley_seam_first_axis_is_positive_outward_unit
      hr hρ q (native_cayley_radial_dir_unit b) z rfl
    rw [hDL]
    change fderiv ℝ a z domainS=_
    rw [show fderiv ℝ a z=_ from ha,ContinuousLinearMap.comp_apply,←hT.fderiv,hRad,map_smul]
    rfl
  have hCe : Continuous e := continuous_iff_continuousAt.mpr
    (fun t=>((he.2.2.2 t).2).continuousAt)
  have hCc : Continuous c := hDL.symm ▸ (show Continuous (fun t=>fderiv ℝ a ((0,t):P) domainS) from hc.1)
  have hGC : ContinuousOn (fun p=>‖g p‖) (nativeRoundBoundary r) :=
    fun x hx=>(hg x hx).1.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := (native_original_round_boundary_isClosed_isCompact hr).2.bddAbove_image hGC
  refine ⟨hCe,hCc,h0,?_⟩
  apply ((native_Cayley_normal_factor_integrable hr hρ).mul_const (max C 0)).mono'
    hCc.aestronglyMeasurable
  filter_upwards with t
  have hφ := (native_hofer_Cayley_seam_normal_factor_pos_le r ρ t hρ).1.le
  have hG : ‖g (e t)‖≤C := hC ⟨e t,he.2.1 (mem_univ t),rfl⟩
  rw [hEq,norm_mul,Real.norm_of_nonneg hφ]
  exact mul_le_mul_of_nonneg_left (hG.trans (le_max_left _ _)) hφ

theorem actual_native_bishop_original_circle_contact_measure
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (n : ℕ) (b : P) {ρ : ℝ} (hρ : 0<ρ) :
    let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
    let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) e
    IsFiniteMeasure μ ∧ μ (nativeRoundBoundary r)ᶜ=0 ∧
    (∀ p : P,μ {p}=0) ∧
    (∀ ε≥0,μ (e '' Icc (-ε) ε)=
      ENNReal.ofReal (nativeHoferOriginalArcContactAction α (F.projection n) e ε)) := by
  let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
  let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) e
  let c := nativeHoferOriginalArcContactDensity α (F.projection n) e
  obtain ⟨hE,_,h0,hC⟩ := actual_native_bishop_original_circle_contact_density F hr hα hX hJJ hPos n b hρ
  have he := actual_native_bishop_original_Cayley_seam_arc_positive_orientation hr hρ
    (nativeCayleyRadialDir b) (native_cayley_radial_dir_unit b)
  have hSet (s : Set P) (hs : MeasurableSet s) :
      μ s=∫⁻ t in e ⁻¹' s,ENNReal.ofReal (c t) := by
    rw [show μ=Measure.map e (volume.withDensity (fun t=>ENNReal.ofReal (c t))) from rfl,
      Measure.map_apply hE.measurable hs,withDensity_apply _ (hE.measurable hs)]
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · rw [hSet univ MeasurableSet.univ,preimage_univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hC (Eventually.of_forall h0)]
    exact ENNReal.ofReal_lt_top
  · rw [hSet _ (native_original_round_boundary_isClosed_isCompact hr).1.measurableSet.compl]
    have hx : e ⁻¹' (nativeRoundBoundary r)ᶜ=(∅ : Set ℝ) := by
      ext t
      exact ⟨fun ht=>(ht (he.2.1 (mem_univ t))).elim,False.elim⟩
    rw [hx]
    simp
  · intro p
    rw [hSet _ (measurableSet_singleton p)]
    have hSub : (e ⁻¹' ({p}:Set P)).Subsingleton := by
      intro x hx y hy
      exact he.1 ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)
    have hZero : (volume : Measure ℝ) (e ⁻¹' ({p}:Set P))=0 := hSub.countable.measure_zero _
    rw [Measure.restrict_eq_zero.mpr hZero,lintegral_zero_measure]
  · intro ε hε
    have hMeas : MeasurableSet (e '' Icc (-ε) ε) :=
      (isCompact_Icc.image hE).isClosed.measurableSet
    rw [hSet _ hMeas,he.1.preimage_image]
    have hOrd : -ε≤ε := by linarith
    have hAe (d : ℝ→ℝ) : (∫ t in Icc (-ε) ε,d t)=∫ t in -ε..ε,d t := by
      rw [intervalIntegral.integral_of_le hOrd,integral_Icc_eq_integral_Ioc]
    rw [←ofReal_integral_eq_lintegral_ofReal hC.integrableOn (Eventually.of_forall h0),
      hAe,nativeHoferOriginalArcContactAction]

#print axioms native_original_round_boundary_isClosed_isCompact
#print axioms native_original_Cayley_arc_range
#print axioms actual_native_bishop_original_circle_contact_density
#print axioms actual_native_bishop_original_circle_contact_measure
end CannasHarness.Smooth.Ch11HoferNativeBubble

