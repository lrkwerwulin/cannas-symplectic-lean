import CannasHarness.HW23ActualExcisionOmegaPolar
import CannasHarness.Chapter30MarkedEndpointFTC
import CannasHarness.Chapter30MarkedFiniteEndpointMesh

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function Metric
open scoped BigOperators

namespace CannasHarness.Smooth.HW23ActualExcisionOmegaMesh
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.Ch11ActualRadialMesh

private theorem inner_endpoint_positive_uniform
    {a b : ℝ} (hb : 0 < b) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 a ×ˢ Icc 0 b)) :
    TendstoUniformlyOn
      (fun n : ℕ => fun s : ℝ => markedEndpointSum (fun t => f (s,t)) (n+1) 0 b)
      (fun s : ℝ => markedEndpointIntegral (fun t => f (s,t)) 0 b) atTop (Icc 0 a) := by
  let F : ℝ × ℝ → ℝ := fun z => f (z.1,markedClockBetween 0 b z.2)
  have hF : ContinuousOn F (Icc 0 a ×ˢ Icc (0:ℝ) 1) := by
    let g : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,markedClockBetween 0 b z.2)
    have hg : Continuous g := by
      unfold g markedClockBetween
      fun_prop
    refine hf.comp hg.continuousOn (fun z hz => ?_)
    exact ⟨hz.1,markedClockBetween_mapsTo (convex_Icc 0 b) ⟨le_rfl,hb.le⟩
      ⟨hb.le,le_rfl⟩ hz.2⟩
  have h := actual_joint_mesh_limit_uniform_on_compact isCompact_Icc hF
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε/b) (div_pos hε hb)] with n hn s hs
  have hu := hn s hs
  change dist (jointMeshLimit F s) (meshAverage (fun t => F (s,t)) (n+1)) < ε/b at hu
  rw [Real.dist_eq] at hu
  simp only [markedEndpointIntegral,markedEndpointSum,sub_zero,smul_eq_mul]
  change dist (b * jointMeshLimit F s)
    (b * meshAverage (fun t => F (s,t)) (n+1)) < ε
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hb]
  calc
    _ < b * (ε/b) := mul_lt_mul_of_pos_left hu hb
    _ = ε := by field_simp

private theorem inner_endpoint_positive_continuousOn
    {a b : ℝ} (hb : 0 < b) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 a ×ˢ Icc 0 b)) :
    ContinuousOn (fun s : ℝ => markedEndpointIntegral (fun t => f (s,t)) 0 b) (Icc 0 a) := by
  refine (inner_endpoint_positive_uniform hb f hf).continuousOn (Eventually.of_forall ?_).frequently
  intro n
  unfold markedEndpointSum meshAverage
  apply ContinuousOn.const_smul
  apply ContinuousOn.const_smul
  refine continuousOn_finsetSum _ (fun i hi => ?_)
  have hGeom : Continuous (fun s : ℝ => (s,markedClockBetween 0 b (meshPoint (n+1) i))) :=
    continuous_id.prodMk continuous_const
  refine hf.comp hGeom.continuousOn (fun s hs => ?_)
  exact ⟨ hs,markedClockBetween_mapsTo (convex_Icc 0 b) ⟨le_rfl,hb.le⟩
    ⟨hb.le,le_rfl⟩ (actual_mesh_cell_left_mem (Nat.succ_pos n) (Finset.mem_range.1 hi))⟩

private theorem endpointSum_positive_diff_bound
    {b C : ℝ} (hb : 0 ≤ b) (f g : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (hC : ∀ x ∈ Icc 0 b, |f x-g x| ≤ C) :
    |markedEndpointSum f n 0 b - markedEndpointSum g n 0 b| ≤ b*C := by
  rw [markedEndpointSum,markedEndpointSum,sub_zero,← smul_sub,← marked_mesh_average_sub,
    ← Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  apply mul_le_mul_of_nonneg_left _ hb
  apply marked_mesh_average_norm_le hn
  intro u hu
  have h := hC _ (markedClockBetween_mapsTo (convex_Icc 0 b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hu)
  simpa only [Function.comp_def,Real.norm_eq_abs] using h

private theorem rectangle_endpoint_diagonal_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc 0 a ×ˢ Icc 0 b)) :
    Tendsto (fun n : ℕ =>
      markedEndpointSum (fun s => markedEndpointSum (fun t => f (s,t)) (n+1) 0 b) (n+1) 0 a)
      atTop (𝓝 (markedEndpointIntegral (fun s => markedEndpointIntegral (fun t => f (s,t)) 0 b) 0 a)) := by
  let A : ℝ → ℝ := fun s => markedEndpointIntegral (fun t => f (s,t)) 0 b
  let Q : ℕ → ℝ → ℝ := fun n s => markedEndpointSum (fun t => f (s,t)) (n+1) 0 b
  have hA : ContinuousOn A (Icc 0 a) := inner_endpoint_positive_continuousOn hb f hf
  have hOut := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc 0 a) hA
    (a := 0) (b := a) ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩
  have hOut' : Tendsto (fun n : ℕ => markedEndpointSum A (n+1) 0 a)
      atTop (𝓝 (markedEndpointIntegral A 0 a)) :=
    hOut.comp (tendsto_add_atTop_nat 1)
  have hU := inner_endpoint_positive_uniform hb f hf
  have hDiff : Tendsto (fun n : ℕ =>
      markedEndpointSum (Q n) (n+1) 0 a - markedEndpointSum A (n+1) 0 a) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε / (2*a))
      (div_pos hε (mul_pos (by norm_num) ha))] with n hn
    rw [Real.dist_eq,sub_zero]
    have hError := endpointSum_positive_diff_bound ha.le (Q n) A (n+1) (Nat.succ_pos n)
      (C := ε/(2*a)) (fun s hs => by
        have h := hn s hs
        rw [Real.dist_eq,abs_sub_comm] at h
        exact h.le)
    have hHalf : a * (ε / (2*a)) = ε/2 := by field_simp
    exact hError.trans_lt (by rw [hHalf]; linarith only [hε])
  have hLim := hDiff.add hOut'
  simpa only [sub_add_cancel,zero_add] using hLim

private theorem endpointIntegral_positive_const {b : ℝ} (hb : 0 ≤ b) (k : ℝ) :
    markedEndpointIntegral (fun _ : ℝ => k) 0 b = b*k := by
  have h := marked_endpoint_mean_tendsto isCompact_Icc (convex_Icc 0 b)
    (continuousOn_const (c := k)) (a := 0) (b := b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩
  have hMean : markedEndpointMean (fun _ : ℝ => k) 0 b = k := by
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (marked_mesh_average_const k hn).symm
  rw [markedEndpointIntegral,hMean,sub_zero,smul_eq_mul]

private theorem endpointIntegral_positive_diff_bound
    {b C : ℝ} (hb : 0 ≤ b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (hC : ∀ x ∈ Icc 0 b, |f x-g x| ≤ C) :
    |markedEndpointIntegral f 0 b - markedEndpointIntegral g 0 b| ≤ b*C := by
  have h := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc 0 b) hf hg
    (a := 0) (b := b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact hC _ (markedClockBetween_mapsTo (convex_Icc 0 b) ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hu))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hb] using h

end CannasHarness.Smooth.HW23ActualExcisionOmegaMesh


/-! Actual two-dimensional rectangle endpoint meshes for the literal
native Ω polar density. The mesh is taken first in the actual radian
variable and also converges along the equal-size diagonal. This
parametrized integral has not been identified with a manifold integral. -/
namespace CannasHarness.Smooth.HW23ActualExcisionOmegaMesh
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open ChartedSpace IsManifold
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "T" => (2 * Real.pi)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- The actual signed equal-size double endpoint mesh in the genuine
polar rectangle. The same positive radius and radian angular order as
the native polar pullback are used in both integrals. -/
def actualExcisionOmegaPolarEndpointSum (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (n : ℕ) (r : ℝ) : ℝ :=
  markedEndpointSum (fun s => markedEndpointSum (actualExcisionNativePolarCoefficient p e Ω s) n 0 T) n 0 r

/-- Iterated signed endpoint mesh integral of the same actual polar
coefficient; there is no different area functional in this definition. -/
def actualExcisionOmegaPolarEndpointIntegral (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  markedEndpointIntegral (fun s =>
    markedEndpointIntegral (actualExcisionNativePolarCoefficient p e Ω s) 0 T) 0 r

/-- Continuity of the literal native Ω density on the genuine polar
rectangle follows from the actual chart coefficient and true pullback
identity, including the zero-radius face. -/
theorem actualExcisionOmegaPolar_continuousOn
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u) (r : ℝ)
    (hCont : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target)
    (hTarget : ∀ s ∈ Icc (0 : ℝ) r, ∀ t ∈ Icc (0 : ℝ) T,
      ordinaryFixedPointChartCircle p e s t ∈ (c).target) :
    ContinuousOn (fun q : ℝ × ℝ => actualExcisionNativePolarCoefficient p e Ω q.1 q.2)
      (Icc 0 r ×ˢ Icc 0 T) := by
  let Y : ℝ × ℝ → E := fun q => ordinaryFixedPointChartCircle p e q.1 q.2
  have hClock : Continuous ordinaryUnitClock := by
    unfold ordinaryUnitClock
    fun_prop
  have hY : Continuous Y :=
    continuous_const.add (continuous_fst.smul (e.symm.continuous.comp (hClock.comp continuous_snd)))
  have hMaps : MapsTo Y (Icc (0:ℝ) r ×ˢ Icc (0:ℝ) T) (c).target :=
    fun q hq => hTarget q.1 hq.1 q.2 hq.2
  have hC := hCont.comp hY.continuousOn hMaps
  refine (continuous_fst.continuousOn.mul hC).congr (fun q hq => ?_)
  exact actualExcisionNativePolarCoefficient_eq p e Ω hSkew q.1 q.2 (hTarget q.1 hq.1 q.2 hq.2)

/-- At every positive small radius, genuine signed double meshes
converge to the actual iterated endpoint integral, and its absolute
value tends to zero at least quadratically. The coefficient bound is
uniform in true radial and angular variables. -/
theorem actualExcisionOmegaPolarEndpoint_tendsto_and_quadratic
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hCont : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun n : ℕ => actualExcisionOmegaPolarEndpointSum p e Ω (n+1) r)
        atTop (𝓝 (actualExcisionOmegaPolarEndpointIntegral p e Ω r)) ∧
      |actualExcisionOmegaPolarEndpointIntegral p e Ω r| ≤
        Real.pi * r^2 * (|Ω p (e.symm 1) (e.symm Complex.I)|+2*ε) ∧
      |actualExcisionOmegaPolarEndpointIntegral p e Ω r -
        Real.pi*r^2*Ω p (e.symm 1) (e.symm Complex.I)| ≤ T*r^2*ε := by
  intro ε hε
  have hCZ := (hCont z₀ (mem_extChartAt_target p)).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  obtain ⟨R,hR,hBound⟩ := actualExcisionNativePolarCoefficient_uniform p e Ω hSkew hCZ ε hε
  refine ⟨R,hR,?_⟩
  intro r hr hrr
  let f : ℝ × ℝ → ℝ := fun q => actualExcisionNativePolarCoefficient p e Ω q.1 q.2
  let A : ℝ → ℝ := fun s => markedEndpointIntegral (fun t => f (s,t)) 0 T
  let k := Ω p (e.symm 1) (e.symm Complex.I)
  let L : ℝ → ℝ := fun s => T*s*k
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  have hf : ContinuousOn f (Icc 0 r ×ˢ Icc 0 T) :=
    actualExcisionOmegaPolar_continuousOn p e Ω hSkew r hCont
      (fun s hs t _ => (hBound s hs.1 (hs.2.trans_lt hrr) t).1)
  refine ⟨rectangle_endpoint_diagonal_tendsto hr hT f hf,?_⟩
  have hA : ContinuousOn A (Icc 0 r) := inner_endpoint_positive_continuousOn hT f hf
  have hL : ContinuousOn L (Icc 0 r) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  have hAngleErr (s : ℝ) (hs : s ∈ Icc 0 r) : |A s - L s| ≤ T*s*ε := by
    have hSection : ContinuousOn (fun t : ℝ => f (s,t)) (Icc 0 T) := by
      refine hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ?_)
      exact ⟨hs,ht⟩
    have h := endpointIntegral_positive_diff_bound hT.le (fun t => f (s,t)) (fun _ => s*k)
      hSection continuousOn_const (C := s*ε) (fun t _ => (hBound s hs.1 (hs.2.trans_lt hrr) t).2)
    rw [endpointIntegral_positive_const hT.le] at h
    change |A s - T*(s*k)| ≤ T*(s*ε) at h
    simpa only [L,mul_assoc] using h
  have hO := endpointIntegral_positive_diff_bound hr.le A L hA hL
    (C := T*r*ε) (fun s hs => (hAngleErr s hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 hT.le) hε.le))
  have hRef : markedEndpointIntegral L 0 r = Real.pi*r^2*k := by
    let Q : ℝ → ℝ := fun s => (Real.pi*k)*(s*s)
    have hDer (s : ℝ) (_ : s ∈ Icc (0:ℝ) r) : HasDerivWithinAt Q (L s) (Icc 0 r) s := by
      have hd : HasDerivAt (fun x : ℝ => x*x) (s+s) s := by
        simpa only [Pi.mul_def,id_eq,one_mul,mul_one] using (hasDerivAt_id s).mul (hasDerivAt_id s)
      have hq := hd.const_mul (Real.pi*k)
      have hl : (Real.pi*k)*(s+s) = L s := by dsimp [L]; ring
      rw [← hl]
      exact hq.hasDerivWithinAt
    rw [marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc (convex_Icc 0 r)
      hL hDer (a := 0) (b := r) ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩]
    dsimp [Q]
    ring
  let I := actualExcisionOmegaPolarEndpointIntegral p e Ω r
  let K := Real.pi*r^2*k
  have hErr : |I-K| ≤ T*r^2*ε := by
    rw [hRef] at hO
    change |markedEndpointIntegral A 0 r - Real.pi*r^2*k| ≤ T*r^2*ε
    convert hO using 1
    ring
  change |I| ≤ Real.pi*r^2*(|k|+2*ε) ∧ |I-K| ≤ T*r^2*ε
  refine ⟨?_,hErr⟩
  have hPos : 0 ≤ Real.pi*r^2 := mul_nonneg Real.pi_pos.le (sq_nonneg r)
  have hK : |K| = Real.pi*r^2*|k| := by
    change |(Real.pi*r^2)*k| = _
    rw [abs_mul,abs_of_nonneg hPos]
  calc
    |I| = |(I-K)+K| := by rw [sub_add_cancel]
    _ ≤ |I-K|+|K| := abs_add_le _ _
    _ ≤ T*r^2*ε + |K| := by linarith only [hErr]
    _ = _ := by rw [hK]; ring

#print axioms actualExcisionOmegaPolar_continuousOn
#print axioms actualExcisionOmegaPolarEndpoint_tendsto_and_quadratic
end CannasHarness.Smooth.HW23ActualExcisionOmegaMesh
