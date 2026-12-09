import CannasHarness.CodexAIGCChapter17NativeScalarPoissonEnergy
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Actual local L² realizations of the compact scalar energy completion.
All scalar normalizations are true Lebesgue means. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 10
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter MeasureTheory Module
open scoped ContDiff Manifold Topology InnerProductSpace

namespace CannasHarness.Smooth.Ch17NativeScalarLocalPotential
open Ch17FlatTwoGaffney Ch17TopFormLinearity Ch17NativeCubePoincare
  Ch17NativeScalarPoissonEnergy Ch17NativeDeRhamOneFinite

/-- Fixed coordinate cube of positive side length whose entire closed
cube lies in the domain of the inverse chart. -/
structure NativeScalarLocalCube (M : Type*) [TopologicalSpace M] [ChartedSpace K M] where
  center : M
  origin : Fin 4 → ℝ
  side : ℝ
  side_pos : 0 < side
  closed_subset : nativeScalarClosedCube origin side ⊆ (chartAt K center).target

namespace NativeScalarLocalCube
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

def region (P : NativeScalarLocalCube M) : Set K := euclideanGridBox 4 1 P.origin P.side

def closedRegion (P : NativeScalarLocalCube M) : Set K := nativeScalarClosedCube P.origin P.side

def measure (P : NativeScalarLocalCube M) : Measure K :=
  (volume : Measure K).restrict P.region

theorem closedRegion_compact (P : NativeScalarLocalCube M) :
    IsCompact P.closedRegion := by
  exact (isCompact_Icc : IsCompact (ordinaryShiftedClosedCube 4 P.origin P.side)).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous

theorem region_measurable (P : NativeScalarLocalCube M) : MeasurableSet P.region :=
  euclideanGridBox_measurable 4 1 P.origin P.side

theorem region_subset_closedRegion (P : NativeScalarLocalCube M) :
    P.region ⊆ P.closedRegion := by
  unfold region euclideanGridBox closedRegion nativeScalarClosedCube
  rw [Nat.cast_one,one_mul]
  apply image_mono
  intro x hx
  have h := mem_univ_pi.mp hx
  exact ⟨fun i => (h i).1.le,fun i => (h i).2⟩

theorem closedRegion_nonempty (P : NativeScalarLocalCube M) :
    P.closedRegion.Nonempty := by
  refine ⟨WithLp.toLp 2 P.origin,P.origin,?_,rfl⟩
  exact ⟨le_rfl,fun i => le_add_of_nonneg_right P.side_pos.le⟩

theorem region_integral_eq_closedRegion (P : NativeScalarLocalCube M) (F : K → ℝ) :
    (∫ y in P.region, F y) = ∫ y in P.closedRegion, F y := by
  unfold region euclideanGridBox closedRegion nativeScalarClosedCube
  rw [Nat.cast_one,one_mul,euclidean_toLp_setIntegral,euclidean_toLp_setIntegral,
    ordinaryHalfOpenCube_integral_eq_closed]

instance (P : NativeScalarLocalCube M) : IsFiniteMeasure P.measure where
  measure_univ_lt_top := by
    rw [measure,Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono P.region_subset_closedRegion)
      P.closedRegion_compact.measure_lt_top

/-- A continuous ambient function is L² for the actual cube restriction. -/
theorem memLp_of_continuous (P : NativeScalarLocalCube M)
    {E : Type*} [NormedAddCommGroup E] {F : K → E} (hF : Continuous F) :
    MemLp F 2 P.measure := by
  obtain ⟨C,hC⟩ := (P.closedRegion_compact.image hF).isBounded.exists_norm_le
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure K)) P.region_measurable] with y hy
  exact hC (F y) ⟨y,P.region_subset_closedRegion hy,rfl⟩

theorem memLp_of_continuousOn_closedRegion (P : NativeScalarLocalCube M)
    {E : Type*} [NormedAddCommGroup E] {F : K → E} (hF : ContinuousOn F P.closedRegion) :
    MemLp F 2 P.measure := by
  have hfm : AEStronglyMeasurable F P.measure :=
    (hF.mono P.region_subset_closedRegion).aestronglyMeasurable P.region_measurable
  obtain ⟨C,hC⟩ := (P.closedRegion_compact.image_of_continuousOn hF).isBounded.exists_norm_le
  apply MemLp.of_bound hfm C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure K)) P.region_measurable] with y hy
  exact hC (F y) ⟨y,P.region_subset_closedRegion hy,rfl⟩

theorem ae_eq_of_eqOn (P : NativeScalarLocalCube M) {E : Type*} {F G : K → E}
    (h : EqOn F G P.region) : F =ᵐ[P.measure] G := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure K)) P.region_measurable] with y hy
  exact h hy


theorem region_real_volume (P : NativeScalarLocalCube M) :
    (volume : Measure K).real P.region = P.side^4 := by
  let v := P.origin
  let r := P.side
  have h := euclidean_toLp_setIntegral 4 (ordinaryHalfOpenCube 4 v r) (fun _ => (1:ℝ))
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  unfold region euclideanGridBox
  rw [Nat.cast_one,one_mul,h]
  let u : Fin 4 → ℝ := fun i => v i + r
  change (volume (univ.pi (fun i => Ioc (v i) (u i)))).toReal = r^4
  have hle : v ≤ u := fun _ => le_add_of_nonneg_right P.side_pos.le
  rw [Real.volume_pi_Ioc_toReal hle]
  simp [u]

theorem measure_real_univ (P : NativeScalarLocalCube M) : P.measure.real univ = P.side^4 := by
  change ((volume : Measure K).restrict P.region univ).toReal = _
  rw [Measure.restrict_apply_univ]
  exact P.region_real_volume

end NativeScalarLocalCube

section Coverage
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

private theorem localClosedCube_subset_ball (q : K) {r : ℝ} (hr : 0 < r) :
    nativeScalarClosedCube (nativeGridOrigin q r) r ⊆ Metric.closedBall q r := by
  rintro _ ⟨y,hy,rfl⟩
  let x : K := WithLp.toLp 2 y
  have H (i : Fin 4) : |(x-q) i| ≤ r/2 := by
    have hi : q i-r/2 ≤ y i := hy.1 i
    have hj : y i ≤ q i-r/2+r := hy.2 i
    change |y i-q i| ≤ r/2
    exact abs_le.2 ⟨by linarith,by linarith⟩
  change dist x q ≤ r
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 4, (r/2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hh := (sq_le_sq₀ (abs_nonneg ((x-q) i)) (by positivity : 0 ≤ r/2)).2 (H i)
      simpa only [sq_abs] using hh
    _ = _ := by simp; ring

/-- Every point admits a genuine chart cube with interior containing
its chart coordinate, and with the entire closure in that chart. -/
theorem nativeScalarLocalCube_exists_at (p : M) :
    ∃ P : NativeScalarLocalCube M,
      P.center = p ∧ chartAt K p p ∈ interior P.region := by
  let q := chartAt K p p
  have hq : q ∈ (chartAt K p).target :=
    (chartAt K p).map_source (mem_chart_source K p)
  obtain ⟨s,hs,hB⟩ := Metric.mem_nhds_iff.mp ((chartAt K p).open_target.mem_nhds hq)
  let r := s/2
  have hr : 0 < r := half_pos hs
  have hS : Metric.closedBall q r ⊆ (chartAt K p).target := by
    intro x hx
    exact hB (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hs)))
  let P : NativeScalarLocalCube M :=
    ⟨p,nativeGridOrigin q r,r,hr,(localClosedCube_subset_ball q hr).trans hS⟩
  refine ⟨P,rfl,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset (Metric.ball_mem_nhds q (half_pos hr))
    (nativeFourBallCore_subset_grid q (r := r) (h := r) (N := 1) (by simp))


end Coverage

section Generic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

local notation "Z" => SmoothForms (E := K) (M := M) 0
local notation "O" => SmoothForms (E := K) (M := M) 1
local notation "CL" => (K →L[ℝ] ℝ)

def nativeScalarChartFunction (P : NativeScalarLocalCube M) (f : Z) : K → ℝ :=
  nativeZeroFormFunction f.val ∘ (chartAt K P.center).symm

/-- The literal coordinate scalar after removing the real cube mean. -/
def nativeScalarChartMeanFree (P : NativeScalarLocalCube M) (f : Z) : K → ℝ :=
  fun y => nativeScalarChartFunction P f y -
    nativeScalarChartCubeMean f P.center P.origin P.side

/-- The actual Fréchet derivative before completion, on the chosen chart. -/
def nativeScalarChartDerivative (P : NativeScalarLocalCube M) (f : Z) : K → CL :=
  fderiv ℝ (nativeScalarChartFunction P f)

private theorem nativeScalarLocalCube_extension (P : NativeScalarLocalCube M) (f : Z) :
    ∃ F : K → ℝ, ContDiff ℝ ∞ F ∧
      ∀ x ∈ P.closedRegion, F =ᶠ[𝓝 x] nativeScalarChartFunction P f :=
  nativeScalarChart_exists_smooth_extension f P.center P.closedRegion_compact P.closed_subset

theorem nativeScalarChartFunction_memLp (P : NativeScalarLocalCube M) (f : Z) :
    MemLp (nativeScalarChartFunction P f) 2 P.measure := by
  obtain ⟨F,hF,hEq⟩ := nativeScalarLocalCube_extension P f
  have h := P.ae_eq_of_eqOn (fun y hy => (hEq y (P.region_subset_closedRegion hy)).eq_of_nhds)
  exact (memLp_congr_ae h).mp (P.memLp_of_continuous hF.continuous)

theorem nativeScalarChartMeanFree_memLp (P : NativeScalarLocalCube M) (f : Z) :
    MemLp (nativeScalarChartMeanFree P f) 2 P.measure :=
  (nativeScalarChartFunction_memLp P f).sub (memLp_const _)

theorem nativeScalarChartDerivative_memLp (P : NativeScalarLocalCube M) (f : Z) :
    MemLp (nativeScalarChartDerivative P f) 2 P.measure := by
  obtain ⟨F,hF,hEq⟩ := nativeScalarLocalCube_extension P f
  have h : fderiv ℝ F =ᵐ[P.measure] nativeScalarChartDerivative P f :=
    P.ae_eq_of_eqOn (fun y hy => (hEq y (P.region_subset_closedRegion hy)).fderiv_eq)
  exact (memLp_congr_ae h).mp (P.memLp_of_continuous
    (hF.continuous_fderiv (by simp)))

private theorem nativeScalarChartFunction_integrable (P : NativeScalarLocalCube M) (f : Z) :
    Integrable (nativeScalarChartFunction P f) P.measure :=
  (nativeScalarChartFunction_memLp P f).integrable (by norm_num)

private theorem nativeScalarChartMean_add (P : NativeScalarLocalCube M) (f g : Z) :
    nativeScalarChartCubeMean (f+g) P.center P.origin P.side =
      nativeScalarChartCubeMean f P.center P.origin P.side +
      nativeScalarChartCubeMean g P.center P.origin P.side := by
  change (∫ y, nativeScalarChartFunction P f y + nativeScalarChartFunction P g y ∂P.measure) /
      P.side^4 = (∫ y, nativeScalarChartFunction P f y ∂P.measure) / P.side^4 +
        (∫ y, nativeScalarChartFunction P g y ∂P.measure) / P.side^4
  rw [integral_add (nativeScalarChartFunction_integrable P f) (nativeScalarChartFunction_integrable P g),
    add_div]

private theorem nativeScalarChartMean_smul (P : NativeScalarLocalCube M) (r : ℝ) (f : Z) :
    nativeScalarChartCubeMean (r • f) P.center P.origin P.side =
      r * nativeScalarChartCubeMean f P.center P.origin P.side := by
  change (∫ y, r * nativeScalarChartFunction P f y ∂P.measure) / P.side^4 =
    r * ((∫ y, nativeScalarChartFunction P f y ∂P.measure) / P.side^4)
  rw [integral_const_mul,mul_div_assoc]

private theorem nativeScalarChartMeanFree_add (P : NativeScalarLocalCube M) (f g : Z) :
    nativeScalarChartMeanFree P (f+g) = nativeScalarChartMeanFree P f + nativeScalarChartMeanFree P g := by
  funext y
  unfold nativeScalarChartMeanFree
  rw [nativeScalarChartMean_add]
  change (nativeScalarChartFunction P f y + nativeScalarChartFunction P g y) - _ =
    (nativeScalarChartFunction P f y - _) + (nativeScalarChartFunction P g y - _)
  ring

private theorem nativeScalarChartMeanFree_smul (P : NativeScalarLocalCube M) (r : ℝ) (f : Z) :
    nativeScalarChartMeanFree P (r • f) = r • nativeScalarChartMeanFree P f := by
  funext y
  unfold nativeScalarChartMeanFree
  rw [nativeScalarChartMean_smul]
  change r * nativeScalarChartFunction P f y - _ = r * (nativeScalarChartFunction P f y - _)
  ring

private theorem nativeScalarChartDifferentiableAt (P : NativeScalarLocalCube M) (f : Z)
    (y : K) (hy : y ∈ P.region) :
    DifferentiableAt ℝ (nativeScalarChartFunction P f) y := by
  obtain ⟨F,hF,hEq⟩ := nativeScalarLocalCube_extension P f
  exact (hF.differentiable (by simp) y).congr_of_eventuallyEq
    (hEq y (P.region_subset_closedRegion hy)).symm

/-- The genuinely square-integrable mean-zero coordinate scalar. -/
def nativeScalarChartToL2 (P : NativeScalarLocalCube M) :
    Z →ₗ[ℝ] Lp ℝ 2 P.measure where
  toFun f := (nativeScalarChartMeanFree_memLp P f).toLp _
  map_add' f g := by
    change (nativeScalarChartMeanFree_memLp P (f+g)).toLp (nativeScalarChartMeanFree P (f+g)) =
      (nativeScalarChartMeanFree_memLp P f).toLp _ + (nativeScalarChartMeanFree_memLp P g).toLp _
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.EventuallyEq.of_eq (nativeScalarChartMeanFree_add P f g))
  map_smul' r f := by
    change (nativeScalarChartMeanFree_memLp P (r • f)).toLp (nativeScalarChartMeanFree P (r • f)) =
      r • (nativeScalarChartMeanFree_memLp P f).toLp _
    rw [← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.EventuallyEq.of_eq (nativeScalarChartMeanFree_smul P r f))

/-- The genuinely square-integrable chart derivative, as a field of
continuous covectors (operator norm). -/
def nativeScalarChartDerivativeToL2 (P : NativeScalarLocalCube M) :
    Z →ₗ[ℝ] Lp CL 2 P.measure where
  toFun f := (nativeScalarChartDerivative_memLp P f).toLp _
  map_add' f g := by
    change (nativeScalarChartDerivative_memLp P (f+g)).toLp (nativeScalarChartDerivative P (f+g)) =
      (nativeScalarChartDerivative_memLp P f).toLp _ + (nativeScalarChartDerivative_memLp P g).toLp _
    rw [← MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply P.ae_eq_of_eqOn
    intro y hy
    change fderiv ℝ (nativeScalarChartFunction P f + nativeScalarChartFunction P g) y = _
    exact fderiv_add (nativeScalarChartDifferentiableAt P f y hy)
      (nativeScalarChartDifferentiableAt P g y hy)
  map_smul' r f := by
    change (nativeScalarChartDerivative_memLp P (r • f)).toLp (nativeScalarChartDerivative P (r • f)) =
      r • (nativeScalarChartDerivative_memLp P f).toLp _
    rw [← MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    apply P.ae_eq_of_eqOn
    intro y hy
    change fderiv ℝ (fun x => r • nativeScalarChartFunction P f x) y = _
    exact fderiv_const_smul (nativeScalarChartDifferentiableAt P f y hy) r

private theorem lpTwo_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ y, ‖f y‖^2 ∂μ := by
  rw [Lp.norm_toLp,toReal_eLpNorm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ENNReal) ≠ 0) (by simp)
      hf.aestronglyMeasurable]
  have hn : 0 ≤ ∫ y, ‖f y‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [show (2 : ENNReal).toReal = 2 by norm_num]
  simp only [Real.rpow_two]
  rw [show (2:ℝ)⁻¹ = (1:ℝ)/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hn]

/-- Uniform bound for the real L² norm of the actual mean-normalized
scalar in terms of the global Dirichlet energy. -/
theorem nativeScalarChartToL2_bound (G : NativeScalarEnergyData M) (P : NativeScalarLocalCube M) :
    ∃ C > 0, ∀ f : Z, ‖nativeScalarChartToL2 P f‖^2 ≤ C * ‖nativeScalarGradient G f‖^2 := by
  obtain ⟨C,hC,h⟩ := nativeScalarChartCubePoincare G P.center P.origin P.side_pos P.closed_subset
  refine ⟨C,hC,fun f => ?_⟩
  change ‖(nativeScalarChartMeanFree_memLp P f).toLp (nativeScalarChartMeanFree P f)‖^2 ≤ _
  rw [lpTwo_norm_sq]
  simpa only [NativeScalarLocalCube.measure,NativeScalarLocalCube.region,nativeScalarChartMeanFree,
    nativeScalarChartFunction,Function.comp_apply,Real.norm_eq_abs,sq_abs] using h f

/-- Uniform bound for the full coordinate derivative in real L². -/
theorem nativeScalarChartDerivativeToL2_bound (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) :
    ∃ a > 0, ∀ f : Z, a * ‖nativeScalarChartDerivativeToL2 P f‖^2 ≤
      ‖nativeScalarGradient G f‖^2 := by
  obtain ⟨a,ha,h⟩ := nativeScalarChartDerivative_L2_sq_le_energy G P.center
    P.closedRegion_compact P.closedRegion_nonempty P.closed_subset
  refine ⟨a,ha,fun f => ?_⟩
  change a * ‖(nativeScalarChartDerivative_memLp P f).toLp (nativeScalarChartDerivative P f)‖^2 ≤ _
  rw [lpTwo_norm_sq]
  change a * (∫ y in P.region, ‖nativeScalarChartDerivative P f y‖^2) ≤ _
  rw [P.region_integral_eq_closedRegion]
  exact h f


private theorem norm_le_from_norm_sq {E W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W]
    (e : E) (w : W) {C : ℝ} (hC : 0 ≤ C) (h : ‖e‖^2 ≤ C * ‖w‖^2) :
    ‖e‖ ≤ Real.sqrt C * ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hC]
  exact h

private theorem transferredCauchy {V E W : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →ₗ[ℝ] E) (D : V →ₗ[ℝ] W)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ f : V, ‖L f‖ ≤ C * ‖D f‖)
    (f : ℕ → V) (hf : CauchySeq (fun n => D (f n))) :
    CauchySeq (fun n => L (f n)) := by
  obtain ⟨b,_,hDist,hb0⟩ := cauchySeq_iff_le_tendsto_0.1 hf
  apply cauchySeq_of_le_tendsto_0 (fun n => C * b n)
  · intro n m N hNn hNm
    have h₁ : dist (L (f n)) (L (f m)) ≤ C * dist (D (f n)) (D (f m)) := by
      simp only [dist_eq_norm,← map_sub]
      exact hb (f n - f m)
    exact h₁.trans (mul_le_mul_of_nonneg_left (hDist n m N hNn hNm) hC)
  · simpa only [mul_zero] using tendsto_const_nhds.mul hb0

/-- Smooth approximants which are Cauchy in the native global energy
have both actual local L² limits, with the scalar sequence mean-normalized. -/
theorem nativeScalarChartL2_limits (G : NativeScalarEnergyData M) (P : NativeScalarLocalCube M)
    (f : ℕ → Z) (hf : CauchySeq (fun n => nativeScalarGradient G (f n))) :
    ∃ (u : Lp ℝ 2 P.measure) (g : Lp CL 2 P.measure),
      Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g) := by
  obtain ⟨C,hC,hu⟩ := nativeScalarChartToL2_bound G P
  obtain ⟨a,ha,hg⟩ := nativeScalarChartDerivativeToL2_bound G P
  have h₁ (v : Z) : ‖nativeScalarChartToL2 P v‖ ≤ Real.sqrt C * ‖nativeScalarGradient G v‖ :=
    norm_le_from_norm_sq _ _ hC.le (hu v)
  have h₂ (v : Z) : ‖nativeScalarChartDerivativeToL2 P v‖ ≤
      Real.sqrt (a⁻¹) * ‖nativeScalarGradient G v‖ := by
    apply norm_le_from_norm_sq _ _ (inv_nonneg.mpr ha.le)
    have hh := mul_le_mul_of_nonneg_left (hg v) (inv_nonneg.mpr ha.le)
    rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hh
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete
    (transferredCauchy (nativeScalarChartToL2 P) (nativeScalarGradient G)
      (Real.sqrt_nonneg _) h₁ f hf)
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete
    (transferredCauchy (nativeScalarChartDerivativeToL2 P) (nativeScalarGradient G)
      (Real.sqrt_nonneg _) h₂ f hf)
  exact ⟨u,g,hu,hg⟩


private theorem limit_eq_from_global {V E W : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →ₗ[ℝ] E) (D : V →ₗ[ℝ] W) (C : ℝ)
    (hb : ∀ f : V, ‖L f‖ ≤ C * ‖D f‖) {f f' : ℕ → V} {u u' : E} {w : W}
    (h : Tendsto (fun n => D (f n)) atTop (𝓝 w))
    (h' : Tendsto (fun n => D (f' n)) atTop (𝓝 w))
    (hu : Tendsto (fun n => L (f n)) atTop (𝓝 u))
    (hu' : Tendsto (fun n => L (f' n)) atTop (𝓝 u')) : u = u' := by
  have h₁ : Tendsto (fun n => ‖L (f n) - L (f' n)‖) atTop (𝓝 ‖u-u'‖) :=
    (hu.sub hu').norm
  have h₂ : Tendsto (fun n => C * ‖D (f n) - D (f' n)‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using tendsto_const_nhds.mul ((h.sub h').norm)
  have hz : ‖u-u'‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' h₁ h₂ (fun n => by simpa only [map_sub] using hb (f n - f' n))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

/-- The mean-gauged scalar and covector L² limits are determined by the
global completed-energy element, independent of all approximations. -/
theorem nativeScalarChartL2_limits_unique (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) {f f' : ℕ → Z} {w : NativeOneL2 G}
    {u u' : Lp ℝ 2 P.measure} {g g' : Lp CL 2 P.measure}
    (hf : Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 w))
    (hf' : Tendsto (fun n => nativeScalarGradient G (f' n)) atTop (𝓝 w))
    (hu : Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u))
    (hu' : Tendsto (fun n => nativeScalarChartToL2 P (f' n)) atTop (𝓝 u'))
    (hg : Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g))
    (hg' : Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f' n)) atTop (𝓝 g')) :
    u = u' ∧ g = g' := by
  obtain ⟨C,hC,h₁⟩ := nativeScalarChartToL2_bound G P
  obtain ⟨a,ha,h₂⟩ := nativeScalarChartDerivativeToL2_bound G P
  have hU (v : Z) : ‖nativeScalarChartToL2 P v‖ ≤ Real.sqrt C * ‖nativeScalarGradient G v‖ :=
    norm_le_from_norm_sq _ _ hC.le (h₁ v)
  have hD (v : Z) : ‖nativeScalarChartDerivativeToL2 P v‖ ≤
      Real.sqrt (a⁻¹) * ‖nativeScalarGradient G v‖ := by
    apply norm_le_from_norm_sq _ _ (inv_nonneg.mpr ha.le)
    have hh := mul_le_mul_of_nonneg_left (h₂ v) (inv_nonneg.mpr ha.le)
    rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hh
  constructor
  · exact limit_eq_from_global (nativeScalarChartToL2 P) (nativeScalarGradient G) (Real.sqrt C)
      hU (f := f) (f' := f') hf hf' hu hu'
  · exact limit_eq_from_global (nativeScalarChartDerivativeToL2 P) (nativeScalarGradient G)
      (Real.sqrt (a⁻¹)) hD (f := f) (f' := f') hf hf' hg hg'

/-- Each element of the actual completed Dirichlet space has a local
scalar/covector pair reached by one and the same smooth scalar sequence. -/
theorem nativeScalarEnergy_local_L2_realization (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (w : nativeScalarEnergySubspace G) :
    ∃ (f : ℕ → Z) (u : Lp ℝ 2 P.measure) (g : Lp CL 2 P.measure),
      Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 w.val) ∧
      Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g) := by
  classical
  have hw : w.val ∈ closure ((nativeScalarGradient G).range : Set (NativeOneL2 G)) := w.property
  obtain ⟨vs,hvs,ht⟩ := mem_closure_iff_seq_limit.mp hw
  choose f hf using hvs
  have ht' : Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 w.val) :=
    ht.congr (fun n => (hf n).symm)
  obtain ⟨u,g,hu,hg⟩ := nativeScalarChartL2_limits G P f ht'.cauchySeq
  exact ⟨f,u,g,ht',hu,hg⟩

/-- In particular the genuine native weak scalar Poisson correction has
an actual local L² potential and coordinate derivative limit. -/
theorem nativeScalarPoisson_local_L2_realization (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (A : O) :
    ∃ (f : ℕ → Z) (u : Lp ℝ 2 P.measure) (g : Lp CL 2 P.measure),
      Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 (nativeScalarWeakGradient G A)) ∧
      Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g) := by
  exact nativeScalarEnergy_local_L2_realization G P
    ⟨nativeScalarWeakGradient G A,nativeScalarWeakGradient_mem_energy G A⟩


private theorem compactSupport_of_vanish {F : K → ℝ} {S : Set K} (hS : IsCompact S)
    (h : ∀ x ∉ S, F x = 0) : HasCompactSupport F := by
  apply hS.of_isClosed_subset (isClosed_tsupport F)
  apply closure_minimal _ hS.isClosed
  intro x hx
  by_contra hn
  exact hx (h x hn)

/-- Actual integration by parts on the cube for a smooth normalized
potential. Tests are genuine globally smooth functions supported in the
interior, not value-only boundary conditions. -/
theorem nativeScalarChartSmooth_integrationByParts (P : NativeScalarLocalCube M)
    (f : Z) (φ : K → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ interior P.region) (v : K) :
    (∫ x, nativeScalarChartDerivative P f x v * φ x ∂P.measure) =
      - ∫ x, nativeScalarChartMeanFree P f x * fderiv ℝ φ x v ∂P.measure := by
  obtain ⟨F,hF,hE⟩ := nativeScalarLocalCube_extension P f
  let m := nativeScalarChartCubeMean f P.center P.origin P.side
  let F₀ (x : K) := F x - m
  have hF₀ : ContDiff ℝ ∞ F₀ := hF.sub contDiff_const
  have hφzero (x : K) (hx : x ∉ tsupport φ) : φ x = 0 :=
    by
      by_contra h
      exact hx (subset_tsupport φ h)
  have hdφzero (x : K) (hx : x ∉ tsupport φ) : fderiv ℝ φ x v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]
  have hFdC : Continuous (fun x => fderiv ℝ F₀ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hF₀.continuous_fderiv (by simp))
  have hφdC : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  let Q₁ (x : K) := fderiv ℝ F₀ x v * φ x
  let Q₂ (x : K) := F₀ x * fderiv ℝ φ x v
  let Q₀ (x : K) := F₀ x * φ x
  have h₁ (x : K) (hx : x ∉ tsupport φ) : Q₁ x = 0 := by
    simp only [Q₁,hφzero x hx,mul_zero]
  have h₂ (x : K) (hx : x ∉ tsupport φ) : Q₂ x = 0 := by
    simp only [Q₂,hdφzero x hx,mul_zero]
  have h₀ (x : K) (hx : x ∉ tsupport φ) : Q₀ x = 0 := by
    simp only [Q₀,hφzero x hx,mul_zero]
  have hi₁ : Integrable Q₁ (volume : Measure K) :=
    (hFdC.mul hφ.continuous).integrable_of_hasCompactSupport (compactSupport_of_vanish hφc h₁)
  have hi₂ : Integrable Q₂ (volume : Measure K) :=
    (hF₀.continuous.mul hφdC).integrable_of_hasCompactSupport (compactSupport_of_vanish hφc h₂)
  have hi₀ : Integrable Q₀ (volume : Measure K) :=
    (hF₀.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (compactSupport_of_vanish hφc h₀)
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hF₀.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  have hv (x : K) (hx : x ∉ P.region) : x ∉ tsupport φ :=
    fun h => hx (interior_subset (hφs h))
  have hd : EqOn (fun x => nativeScalarChartDerivative P f x v * φ x) Q₁ P.region := by
    intro x hx
    change fderiv ℝ (nativeScalarChartFunction P f) x v * φ x =
      fderiv ℝ (fun y => F y - m) x v * φ x
    rw [fderiv_sub_const,(hE x (P.region_subset_closedRegion hx)).fderiv_eq]
  have hf : EqOn (fun x => nativeScalarChartMeanFree P f x * fderiv ℝ φ x v) Q₂ P.region := by
    intro x hx
    change (nativeScalarChartFunction P f x - m) * fderiv ℝ φ x v = (F x - m) * fderiv ℝ φ x v
    rw [(hE x (P.region_subset_closedRegion hx)).eq_of_nhds]
  change (∫ x in P.region, nativeScalarChartDerivative P f x v * φ x) =
    - ∫ x in P.region, nativeScalarChartMeanFree P f x * fderiv ℝ φ x v
  rw [setIntegral_congr_fun P.region_measurable hd,setIntegral_congr_fun P.region_measurable hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h₁ x (hv x hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h₂ x (hv x hx))]
  change (∫ x, Q₂ x) = - ∫ x, Q₁ x at hi
  linarith

/-- Evaluation of a local covector field in a fixed vector is continuous
as a real linear map on actual L² spaces. -/
def nativeScalarLocalDirection (P : NativeScalarLocalCube M) (v : K) :
    Lp CL 2 P.measure →L[ℝ] Lp ℝ 2 P.measure :=
  (ContinuousLinearMap.apply ℝ ℝ v).compLpL 2 P.measure

private theorem nativeScalarLocalDirection_ae (P : NativeScalarLocalCube M) (v : K)
    (g : Lp CL 2 P.measure) :
    nativeScalarLocalDirection P v g =ᵐ[P.measure] fun x => g x v := by
  exact (ContinuousLinearMap.apply ℝ ℝ v).coeFn_compLpL g

/-- The actual integral product pairing on real L² is continuous in
both variables, by the pinned Hölder pairing (no ad hoc topology). -/
def nativeScalarLocalL2Pair (P : NativeScalarLocalCube M) :
    Lp ℝ 2 P.measure →L[ℝ] Lp ℝ 2 P.measure →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing P.measure 2 2

theorem nativeScalarLocalL2Pair_eq_integral (P : NativeScalarLocalCube M)
    (u v : Lp ℝ 2 P.measure) :
    nativeScalarLocalL2Pair P u v = ∫ x, u x * v x ∂P.measure :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral u v

private theorem nativeScalarLocalL2Pair_test (P : NativeScalarLocalCube M)
    (u : Lp ℝ 2 P.measure) (φ : K → ℝ) (hφ : MemLp φ 2 P.measure) :
    nativeScalarLocalL2Pair P u (hφ.toLp φ) = ∫ x, u x * φ x ∂P.measure := by
  rw [nativeScalarLocalL2Pair_eq_integral]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx]


/-- The normalization removes the actual Lebesgue integral, not merely an
arbitrary choice of additive constant. -/
theorem nativeScalarChartMeanFree_integral_zero (P : NativeScalarLocalCube M) (f : Z) :
    ∫ x, nativeScalarChartMeanFree P f x ∂P.measure = 0 := by
  let m := nativeScalarChartCubeMean f P.center P.origin P.side
  let I := ∫ y, nativeScalarChartFunction P f y ∂P.measure
  have hm : m = I / P.side^4 := rfl
  change (∫ x, nativeScalarChartFunction P f x - m ∂P.measure) = 0
  rw [integral_sub (nativeScalarChartFunction_integrable P f) (integrable_const m),
    integral_const,smul_eq_mul,P.measure_real_univ,hm]
  change I - P.side^4 * (I / P.side^4) = 0
  have hz : P.side^4 ≠ 0 := pow_ne_zero _ P.side_pos.ne'
  rw [mul_comm (P.side^4),div_mul_cancel₀ I hz,sub_self]

/-- The resulting local scalar limit has genuine zero mean. -/
theorem nativeScalarChartL2_limit_integral_zero (P : NativeScalarLocalCube M) (f : ℕ → Z)
    (u : Lp ℝ 2 P.measure)
    (hu : Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u)) :
    ∫ x, u x ∂P.measure = 0 := by
  let h₁ : MemLp (fun _ : K => (1:ℝ)) 2 P.measure := memLp_const 1
  let I (v : Lp ℝ 2 P.measure) := nativeScalarLocalL2Pair P v (h₁.toLp _)
  have hI : Continuous I := (nativeScalarLocalL2Pair P).continuous.clm_apply continuous_const
  have hx (v : Lp ℝ 2 P.measure) : I v = ∫ x, v x ∂P.measure := by
    unfold I
    rw [nativeScalarLocalL2Pair_test]
    simp only [mul_one]
  rw [← hx]
  apply tendsto_nhds_unique ((hI.tendsto u).comp hu)
  apply tendsto_const_nhds.congr
  intro n
  change 0 = I (nativeScalarChartToL2 P (f n))
  symm
  rw [hx,← nativeScalarChartMeanFree_integral_zero P (f n)]
  apply integral_congr_ae
  exact (nativeScalarChartMeanFree_memLp P (f n)).coeFn_toLp

/-- The actual weak derivative identity passes to the two L² limits.
The same scalar and covector pair works for all smooth interior tests
and all constant directions in the real coordinate chart. -/
theorem nativeScalarLocalL2_weakDerivative (P : NativeScalarLocalCube M) (f : ℕ → Z)
    (u : Lp ℝ 2 P.measure) (g : Lp CL 2 P.measure)
    (hu : Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g))
    (φ : K → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ interior P.region) (v : K) :
    (∫ x, g x v * φ x ∂P.measure) = - ∫ x, u x * fderiv ℝ φ x v ∂P.measure := by
  let q : K → ℝ := fun x => fderiv ℝ φ x v
  have hq : Continuous q := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (hφ.continuous_fderiv (by simp))
  let hφ₂ := P.memLp_of_continuous hφ.continuous
  let hq₂ := P.memLp_of_continuous hq
  let Φ := hφ₂.toLp φ
  let Q := hq₂.toLp q
  let vG := nativeScalarLocalDirection P v
  let L (z : Lp ℝ 2 P.measure) : ℝ := nativeScalarLocalL2Pair P z Φ
  let R (z : Lp ℝ 2 P.measure) : ℝ := nativeScalarLocalL2Pair P z Q
  have hLc : Continuous L :=
    (nativeScalarLocalL2Pair P).continuous.clm_apply continuous_const
  have hRc : Continuous R :=
    (nativeScalarLocalL2Pair P).continuous.clm_apply continuous_const
  have hLid (n : ℕ) :
      L (vG (nativeScalarChartDerivativeToL2 P (f n))) =
        ∫ x, nativeScalarChartDerivative P (f n) x v * φ x ∂P.measure := by
    unfold L Φ
    rw [nativeScalarLocalL2Pair_test]
    apply integral_congr_ae
    let d := nativeScalarChartDerivativeToL2 P (f n)
    filter_upwards [nativeScalarLocalDirection_ae P v d,
      (nativeScalarChartDerivative_memLp P (f n)).coeFn_toLp] with x h₁ h₂
    change vG d x * φ x = _
    change d x = nativeScalarChartDerivative P (f n) x at h₂
    rw [h₁,h₂]
  have hRid (n : ℕ) :
      R (nativeScalarChartToL2 P (f n)) =
        ∫ x, nativeScalarChartMeanFree P (f n) x * q x ∂P.measure := by
    unfold R Q
    rw [nativeScalarLocalL2Pair_test]
    apply integral_congr_ae
    filter_upwards [(nativeScalarChartMeanFree_memLp P (f n)).coeFn_toLp] with x hx
    change ⇑(nativeScalarChartToL2 P (f n)) x = _ at hx
    rw [hx]
  have he (n : ℕ) : L (vG (nativeScalarChartDerivativeToL2 P (f n))) =
      - R (nativeScalarChartToL2 P (f n)) := by
    rw [hLid,hRid]
    exact nativeScalarChartSmooth_integrationByParts P (f n) φ hφ hφc hφs v
  have hL := (hLc.tendsto (vG g)).comp ((vG.continuous.tendsto g).comp hg)
  have hR := ((hRc.tendsto u).comp hu).neg
  have hEq : L (vG g) = - R u := tendsto_nhds_unique hL (hR.congr (fun n => (he n).symm))
  unfold L R Φ Q at hEq
  rw [nativeScalarLocalL2Pair_test,nativeScalarLocalL2Pair_test] at hEq
  have ht : (∫ x, vG g x * φ x ∂P.measure) = ∫ x, g x v * φ x ∂P.measure := by
    apply integral_congr_ae
    filter_upwards [nativeScalarLocalDirection_ae P v g] with x hx
    rw [hx]
  exact ht.symm.trans hEq

/-- A genuine local weak scalar realization of the compact Poisson
correction, with simultaneous convergence in the global and both local
L² spaces, and the weak derivative condition in ordinary coordinates. -/
theorem nativeScalarPoisson_local_weakPotential (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (A : O) :
    ∃ (f : ℕ → Z) (u : Lp ℝ 2 P.measure) (g : Lp CL 2 P.measure),
      Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 (nativeScalarWeakGradient G A)) ∧
      Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g) ∧
      ∀ (φ : K → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ interior P.region → ∀ v : K,
        (∫ x, g x v * φ x ∂P.measure) = - ∫ x, u x * fderiv ℝ φ x v ∂P.measure := by
  obtain ⟨f,u,g,hf,hu,hg⟩ := nativeScalarPoisson_local_L2_realization G P A
  exact ⟨f,u,g,hf,hu,hg,nativeScalarLocalL2_weakDerivative P f u g hu hg⟩


section IntrinsicTest
open Ch17NativeHarmonicOneFinite Ch17NativeFiniteCover Ch17EuclideanStokes
  Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar Ch17HodgePositivity
  Ch17IntegratedAdjoint Ch17TopFormChartIntegral Ch17CompactTopIntegral
  Ch17NativeChartDensity Ch17HodgeStar Ch30CartanPrincipal

/-- An actual compactly supported chart test lifts to a genuine smooth
zero-form. Its value and exterior derivative vanish off the lifted support. -/
theorem nativeScalarInteriorTest_exists_lift (P : NativeScalarLocalCube M)
    (φ : K → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior P.region) :
    ∃ V : Z,
      (∀ y ∈ (chartAt K P.center).target, nativeScalarChartFunction P V y = φ y) ∧
      (∀ x ∉ (chartAt K P.center).symm '' tsupport φ, V.val x = 0) ∧
      (∀ x ∉ (chartAt K P.center).symm '' tsupport φ,
        (nativeScalarDifferential V).val x = 0) := by
  let e := chartAt K P.center
  let H := e.symm '' tsupport φ
  have ht : tsupport φ ⊆ e.target :=
    hs.trans (interior_subset.trans (P.region_subset_closedRegion.trans P.closed_subset))
  have hHc : IsCompact H := hc.image_of_continuousOn (e.symm.continuousOn.mono ht)
  have hHs : H ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (ht hy)
  obtain ⟨χ,hχ,hχsupp,hχone,_⟩ := exists_compactChart_cutoff P.center hHc hHs
  let F (x : M) := χ x * φ (e x)
  have hsmooth : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ F := by
    intro x
    by_cases hx : x ∈ e.source
    · have he : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ e x :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas P.center) hx
      have hφ' : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ φ (e x) :=
        contMDiffAt_iff_contDiffAt.mpr hφ.contDiffAt
      exact (hχ x).mul (hφ'.comp x he)
    · have hnx := (notMem_tsupport_iff_eventuallyEq).mp (fun h => hx (hχsupp h))
      have he : F =ᶠ[𝓝 x] (fun _ : M => (0:ℝ)) := by
        filter_upwards [hnx] with y hy
        change χ y * φ (e y) = 0
        change χ y = 0 at hy
        rw [hy,zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq he
  have hzero (x : M) (hx : x ∉ H) : F x = 0 := by
    by_cases hxE : x ∈ e.source
    · have hz : φ (e x) = 0 := by
        by_contra hne
        exact hx ⟨e x,subset_tsupport φ hne,e.left_inv hxE⟩
      change χ x * φ (e x) = 0
      rw [hz,mul_zero]
    · have hz : χ x = 0 := by
        by_contra hne
        exact hxE (hχsupp (subset_tsupport χ hne))
      change χ x * φ (e x) = 0
      rw [hz,zero_mul]
  have hsrc (x : M) (hx : x ∈ e.source) : F x = φ (e x) := by
    by_cases hH : x ∈ H
    · have hh : χ x = 1 := hχone hH
      change χ x * φ (e x) = _
      rw [hh,one_mul]
    · rw [hzero x hH]
      by_contra hn
      exact hH ⟨e x,subset_tsupport φ (Ne.symm hn),e.left_inv hx⟩
  obtain ⟨hF,hD⟩ := nativeOneFunctionZeroForm_differential F hsmooth
  let V : Z := ⟨nativeOneFunctionZeroForm F,hF⟩
  refine ⟨V,?_,?_,?_⟩
  · intro y hy
    change F (e.symm y) = φ y
    rw [hsrc _ (e.map_target hy),e.right_inv hy]
  · intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    change F x = 0
    exact hzero x hx
  · intro x hx
    have he : F =ᶠ[𝓝 x] (fun _ : M => (0:ℝ)) := by
      filter_upwards [hHc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hzero y hy
    have hDf : (show CL from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) F x) = 0 :=
      he.mfderiv_eq.trans mfderiv_const
    change (nativeOneFunctionZeroForm F).exteriorDerivative x = 0
    rw [hD]
    change ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)
      (show CL from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) F x) = 0
    refine (congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)) hDf).trans ?_
    apply ContinuousAlternatingMap.ext
    intro v
    rfl


local notation "frame" => (l2Frame 3)
local notation "Alt" => NativeAlt K
local notation "λ₄" => (volume : Measure K)

private theorem localTopIntegrate_testSupport (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (φ : K → ℝ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior P.region)
    (T : Form K M 4) (hT : T.IsSmooth)
    (hz : ∀ x ∉ (chartAt K P.center).symm '' tsupport φ, T x = 0) :
    compactTopIntegral λ₄ frame T = ∫ y, topFormCoefficient frame T P.center y ∂P.measure := by
  let e := chartAt K P.center
  let H := e.symm '' tsupport φ
  have hR : P.region ⊆ e.target := P.region_subset_closedRegion.trans P.closed_subset
  have ht : tsupport φ ⊆ e.target := hs.trans (interior_subset.trans hR)
  have hHc : IsCompact H := hc.image_of_continuousOn (e.symm.continuousOn.mono ht)
  have hHs : H ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (ht hy)
  rw [compactTopIntegral_eq_singleChart λ₄ frame G.positiveAtlas T hT P.center hHc hHs hz]
  change (∫ y in e.target, topFormCoefficient frame T P.center y) =
    ∫ y in P.region, topFormCoefficient frame T P.center y
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hR
  intro y hy
  have hNot : e.symm y ∉ H := by
    rintro ⟨z,hz,he⟩
    have he' : z = y := by
      have h' := congrArg e he
      rw [e.right_inv (ht hz),e.right_inv hy.1] at h'
      exact h'
    exact hy.2 (interior_subset (hs (he' ▸ hz)))
  have hz' := hz (e.symm y) hNot
  unfold topFormCoefficient Form.inChart Form.pullback
  change (T (e.symm y)).compContinuousLinearMap _ _ = 0
  rw [hz']
  rfl

private theorem localStar_zero_at (G : NativeScalarEnergyData M)
    (B : Form K M 1) (x : M) (hz : B x = 0) :
    manifoldHodgeStar frame (rfl : 1+3=4) G.metric B x = 0 := by
  unfold manifoldHodgeStar starInChart
  have h₁ : Form.inChart B x (chartAt K x x) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    change B ((chartAt K x).symm (chartAt K x x)) _ = 0
    rw [(chartAt K x).left_inv (mem_chart_source K x),hz]
    rfl
  rw [h₁]
  simp [coordinateHodgeStar]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private def localScalarAlt : CL →L[ℝ] Alt 1 :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := K) (F := ℝ) (0 : Fin 1)).toLinearIsometry).toContinuousLinearMap

private def localScalarTopEval : Alt 4 →L[ℝ] ℝ :=
  ContinuousAlternatingMap.apply ℝ K ℝ frame

private def localScalarChartStarTest (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (φ : K → ℝ) (y : K) : Alt 3 :=
  coordinateHodgeStar frame (rfl : 1+3=4)
    (gramOfMetric frame (metricInChart G.metric P.center y)) (localScalarAlt (fderiv ℝ φ y))

/-- Literal native bilinear flux coefficient of a compactly supported
chart test. The functional sends a covector to its Hodge pairing with
the test differential, including the actual metric volume density. -/
def nativeScalarChartTestFlux (G : NativeScalarEnergyData M) (P : NativeScalarLocalCube M)
    (φ : K → ℝ) (y : K) : CL →L[ℝ] ℝ :=
  localScalarTopEval.comp (((wedgeCAMCLM frame : Alt 1 →L[ℝ] Alt 3 →L[ℝ] Alt 4).flip
    (localScalarChartStarTest G P φ y)).comp localScalarAlt)

theorem nativeScalarChartTestFlux_continuousOn (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (φ : K → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (nativeScalarChartTestFlux G P φ) (chartAt K P.center).target := by
  let S := (chartAt K P.center).target
  let W : Alt 3 →L[ℝ] Alt 1 →L[ℝ] Alt 4 :=
    (wedgeCAMCLM frame : Alt 1 →L[ℝ] Alt 3 →L[ℝ] Alt 4).flip
  have hP : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hA : ContDiffOn ℝ ∞ (fun y => localScalarAlt (fderiv ℝ φ y)) S :=
    localScalarAlt.contDiff.comp_contDiffOn hP.contDiffOn
  have hS : ContDiffOn ℝ ∞ (localScalarChartStarTest G P φ) S :=
    coordinateHodgeStar_smooth_of_metric frame (rfl : 1+3=4) (metricInChart G.metric P.center)
      (fun y => localScalarAlt (fderiv ℝ φ y)) S (G.metricSmooth P.center) hA
  have hW : ContinuousOn (fun y => W (localScalarChartStarTest G P φ y)) S :=
    W.continuous.comp_continuousOn hS.continuousOn
  exact continuousOn_const.clm_comp (hW.clm_comp continuousOn_const)

theorem nativeScalarChartTestFlux_memLp (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (φ : K → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    MemLp (nativeScalarChartTestFlux G P φ) 2 P.measure := by
  exact P.memLp_of_continuousOn_closedRegion (E := CL →L[ℝ] ℝ)
    ((nativeScalarChartTestFlux_continuousOn G P φ hφ).mono P.closed_subset)

private theorem nativeScalarChartOne_eval (P : NativeScalarLocalCube M) (f : Z)
    {y : K} (hy : y ∈ (chartAt K P.center).target) :
    Form.inChart (nativeScalarDifferential f).val P.center y =
      localScalarAlt (nativeScalarChartDerivative P f y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact nativeScalarDifferential_chart_eval f P.center hy v

private theorem nativeScalarChartTestDeriv_eq (P : NativeScalarLocalCube M)
    (φ : K → ℝ) (V : Z)
    (hV : ∀ y ∈ (chartAt K P.center).target, nativeScalarChartFunction P V y = φ y)
    {y : K} (hy : y ∈ (chartAt K P.center).target) :
    nativeScalarChartDerivative P V y = fderiv ℝ φ y := by
  have he : nativeScalarChartFunction P V =ᶠ[𝓝 y] φ := by
    filter_upwards [(chartAt K P.center).open_target.mem_nhds hy] with z hz
    exact hV z hz
  exact he.fderiv_eq

/-- Actual native Dirichlet pairing against a chart lift equals the
literal weighted flux integral of the ordinary coordinate derivative. -/
theorem nativeScalarChartTest_gradient_pair (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (φ : K → ℝ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior P.region) (V f : Z)
    (hV : ∀ y ∈ (chartAt K P.center).target, nativeScalarChartFunction P V y = φ y)
    (hDz : ∀ x ∉ (chartAt K P.center).symm '' tsupport φ, (nativeScalarDifferential V).val x = 0) :
    ⟪nativeScalarGradient G f,nativeScalarGradient G V⟫_ℝ =
      ∫ y, nativeScalarChartTestFlux G P φ y (nativeScalarChartDerivative P f y) ∂P.measure := by
  let A := nativeScalarDifferential f
  let B := nativeScalarDifferential V
  let Y := manifoldHodgeStar frame (rfl : 1+3=4) G.metric B.val
  let T := formWedgeTo frame (rfl : 1+3=4) A.val Y
  have hY : Y.IsSmooth :=
    manifoldHodgeStar_isSmooth frame G.positiveAtlas _ G.metric G.metricSmooth B.val B.property
  have hT : T.IsSmooth := formWedgeTo_isSmooth frame (rfl : 1+3=4) _ _ A.property hY
  have hz (x : M) (hx : x ∉ (chartAt K P.center).symm '' tsupport φ) : T x = 0 := by
    have hYz : Y x = 0 := localStar_zero_at G B.val x (hDz x hx)
    change wedgeCAM frame (A.val x) (Y x) = 0
    rw [hYz]
    exact map_zero ((wedgeCAMCLM frame : Alt 1 →L[ℝ] Alt 3 →L[ℝ] Alt 4) (A.val x))
  change ⟪nativeSmoothOneToL2 G A,nativeSmoothOneToL2 G B⟫_ℝ = _
  rw [nativeSmoothOneToL2_inner]
  change compactTopIntegral λ₄ frame T = _
  rw [localTopIntegrate_testSupport G P φ hc hs T hT hz]
  apply integral_congr_ae
  apply P.ae_eq_of_eqOn
  intro y hy
  have ht := P.closed_subset (P.region_subset_closedRegion hy)
  change Form.inChart (formWedge frame A.val Y) P.center y frame = _
  rw [formWedge_inChart,manifoldHodgeStar_inChart frame G.positiveAtlas _ G.metric B.val P.center ht,
    starInChart,nativeScalarChartOne_eval P f ht,nativeScalarChartOne_eval P V ht,
    nativeScalarChartTestDeriv_eq P φ V hV ht]
  rfl


/-- The actual smooth scalar source in the chart, multiplied by the
intrinsic Riemannian volume density (Euclidean Lebesgue convention). -/
def nativeScalarChartVolumeSource (G : NativeScalarEnergyData M) (P : NativeScalarLocalCube M)
    (A : O) (y : K) : ℝ :=
  nativeScalarChartFunction P (nativeScalarPoissonSource G A) y *
    nativeRiemannianChartDensity frame G.metric P.center y

private theorem localScalarZero_eval (P : NativeScalarLocalCube M) (f : Z)
    (y : K) (v : Fin 0 → K) :
    Form.inChart f.val P.center y v = nativeScalarChartFunction P f y := by
  unfold nativeScalarChartFunction nativeZeroFormFunction Form.inChart Form.pullback
  change f.val ((chartAt K P.center).symm y) _ = f.val ((chartAt K P.center).symm y) _
  apply congrArg _
  funext i
  exact Fin.elim0 i

/-- The literal native compact Poisson source paired with a chart test
is the actual metric-volume-weighted chart source integral. -/
theorem nativeScalarChartTest_source_pair (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (A : O) (φ : K → ℝ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior P.region) (V : Z)
    (hV : ∀ y ∈ (chartAt K P.center).target, nativeScalarChartFunction P V y = φ y)
    (hz : ∀ x ∉ (chartAt K P.center).symm '' tsupport φ, V.val x = 0) :
    compactHodgePairing λ₄ frame (rfl : 0+4=4) G.metric V.val (nativeScalarPoissonSource G A).val =
      ∫ y, φ y * nativeScalarChartVolumeSource G P A y ∂P.measure := by
  classical
  let R := nativeScalarPoissonSource G A
  let Y := manifoldHodgeStar frame (rfl : 0+4=4) G.metric R.val
  let T := formWedgeTo frame (rfl : 0+4=4) V.val Y
  have hY : Y.IsSmooth := manifoldHodgeStar_isSmooth frame G.positiveAtlas _
    G.metric G.metricSmooth R.val R.property
  have hT : T.IsSmooth := formWedgeTo_isSmooth frame (rfl : 0+4=4) _ _ V.property hY
  have hz' (x : M) (hx : x ∉ (chartAt K P.center).symm '' tsupport φ) : T x = 0 := by
    change wedgeCAM frame (V.val x) (Y x) = 0
    rw [hz x hx]
    exact map_zero ((wedgeCAMCLM frame : Alt 0 →L[ℝ] Alt 4 →L[ℝ] Alt 4).flip (Y x))
  change compactTopIntegral λ₄ frame T = _
  rw [localTopIntegrate_testSupport G P φ hc hs T hT hz']
  apply integral_congr_ae
  apply P.ae_eq_of_eqOn
  intro y hy
  have ht := P.closed_subset (P.region_subset_closedRegion hy)
  obtain ⟨c,hc,hO⟩ := metric_exists_oriented_orthonormal_basis
    frame (metricInChart G.metric P.center y)
  change topFormCoefficient frame (formWedgeTo frame (rfl : 0+4=4) V.val
    (manifoldHodgeStar frame (rfl : 0+4=4) G.metric R.val)) P.center y = _
  rw [topFormCoefficient_hodgePairing_eq frame c G.positiveAtlas (rfl : 0+4=4)
    G.metric V.val R.val P.center ht hc hO]
  have hidx (i : Index 4 0) : i = emptyIndex 4 :=
    Subtype.ext (Finset.card_eq_zero.mp i.property)
  rw [Finset.sum_eq_single (emptyIndex 4)
      (fun i _ hi => (hi (hidx i)).elim) (fun h => (h (Finset.mem_univ _)).elim),
    localScalarZero_eval P V y _,localScalarZero_eval P R y _,hV y ht,
    ← gramDensity_eq_det_orthonormal frame c _ hc hO]
  change nativeRiemannianChartDensity frame G.metric P.center y *
    (φ y * nativeScalarChartFunction P R y) =
      φ y * (nativeScalarChartFunction P R y *
        nativeRiemannianChartDensity frame G.metric P.center y)
  ring

/-- For the actual native Poisson gradient sequence, its local L²
covector limit satisfies the true weak divergence equation on the cube.
The coefficient includes the Riemannian metric and its volume, and the
right hand side is the genuine local δ₁α, not a free distribution. -/
theorem nativeScalarPoisson_local_weakDivergence (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (A : O) (f : ℕ → Z) (g : Lp CL 2 P.measure)
    (hf : Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 (nativeScalarWeakGradient G A)))
    (hg : Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g))
    (φ : K → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior P.region) :
    (∫ y, nativeScalarChartTestFlux G P φ y (g y) ∂P.measure) =
      ∫ y, φ y * nativeScalarChartVolumeSource G P A y ∂P.measure := by
  obtain ⟨V,hV,hz,hDz⟩ := nativeScalarInteriorTest_exists_lift P φ hφ hc hs
  let flux := nativeScalarChartTestFlux G P φ
  let hflux := nativeScalarChartTestFlux_memLp G P φ hφ
  let F := hflux.toLp flux
  let pair := (ContinuousLinearMap.apply ℝ ℝ : CL →L[ℝ] (CL →L[ℝ] ℝ) →L[ℝ] ℝ).lpPairing
    P.measure 2 2
  let L (z : Lp CL 2 P.measure) := pair z F
  have hL : Continuous L := pair.continuous.clm_apply continuous_const
  have hLP (z : Lp CL 2 P.measure) : L z = ∫ y, flux y (z y) ∂P.measure := by
    unfold L pair
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hflux.coeFn_toLp] with y hy
    change F y = flux y at hy
    rw [ContinuousLinearMap.apply_apply,hy]
  let R (w : NativeOneL2 G) : ℝ := ⟪w,nativeScalarGradient G V⟫_ℝ
  have hR : Continuous R := continuous_id.inner continuous_const
  have hSeq (n : ℕ) :
      L (nativeScalarChartDerivativeToL2 P (f n)) = R (nativeScalarGradient G (f n)) := by
    rw [hLP]
    unfold R
    rw [nativeScalarChartTest_gradient_pair G P φ hc hs V (f n) hV hDz]
    apply integral_congr_ae
    filter_upwards [(nativeScalarChartDerivative_memLp P (f n)).coeFn_toLp] with y hy
    change nativeScalarChartDerivativeToL2 P (f n) y = nativeScalarChartDerivative P (f n) y at hy
    rw [hy]
  have hlim : L g = R (nativeScalarWeakGradient G A) :=
    tendsto_nhds_unique ((hL.tendsto g).comp hg)
      (((hR.tendsto (nativeScalarWeakGradient G A)).comp hf).congr (fun n => (hSeq n).symm))
  rw [hLP] at hlim
  unfold R at hlim
  rw [nativeScalarWeakGradient_variational G A V,
    nativeScalarChartTest_source_pair G P A φ hc hs V hV hz] at hlim
  exact hlim

/-- The local actual L² potential of the weak native scalar Poisson
correction has both its distributional coordinate derivative and the
weighted weak divergence identity. -/
theorem nativeScalarPoisson_local_weakEquation (G : NativeScalarEnergyData M)
    (P : NativeScalarLocalCube M) (A : O) :
    ∃ (f : ℕ → Z) (u : Lp ℝ 2 P.measure) (g : Lp CL 2 P.measure),
      Tendsto (fun n => nativeScalarGradient G (f n)) atTop (𝓝 (nativeScalarWeakGradient G A)) ∧
      Tendsto (fun n => nativeScalarChartToL2 P (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => nativeScalarChartDerivativeToL2 P (f n)) atTop (𝓝 g) ∧
      (∫ x, u x ∂P.measure) = 0 ∧
      ∀ (φ : K → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior P.region →
        (∀ v : K, (∫ x, g x v * φ x ∂P.measure) = - ∫ x, u x * fderiv ℝ φ x v ∂P.measure) ∧
        (∫ y, nativeScalarChartTestFlux G P φ y (g y) ∂P.measure) =
          ∫ y, φ y * nativeScalarChartVolumeSource G P A y ∂P.measure := by
  obtain ⟨f,u,g,hf,hu,hg,hDu⟩ := nativeScalarPoisson_local_weakPotential G P A
  exact ⟨f,u,g,hf,hu,hg,nativeScalarChartL2_limit_integral_zero P f u hu,fun φ hφ hc hs =>
    ⟨hDu φ hφ hc hs,nativeScalarPoisson_local_weakDivergence G P A f g hf hg φ hφ hc hs⟩⟩

end IntrinsicTest
end Generic

end CannasHarness.Smooth.Ch17NativeScalarLocalPotential
