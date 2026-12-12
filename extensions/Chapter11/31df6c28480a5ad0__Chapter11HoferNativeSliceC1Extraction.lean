import CannasHarness.Chapter11HoferNativeC1TangentLimitReconstruction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! True native C¹ extraction from compact total tangent range and
equicontinuity of actual slice lifts. A smooth extension of the
limiting curve preserves its germ on the full closed unit slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferNativeAscoli
open Ch11HoferSliceLimit Ch11HoferEnergy
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

abbrev WideNativeSliceTime := ↥(Icc (-1:ℝ) 2)

local instance : CompactSpace WideNativeSliceTime :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private def clipWideNativeTime (x : ℝ) : WideNativeSliceTime :=
  ⟨max (-1) (min 2 x),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem clipWideNativeTime_continuous : Continuous clipWideNativeTime :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clipWideNativeTime_eq (x : ℝ) (hx : x∈Icc (-1:ℝ) 2) :
    clipWideNativeTime x=⟨x,hx⟩ := by
  apply Subtype.ext
  change max (-1) (min 2 x)=x
  rw [min_eq_right hx.2,max_eq_right hx.1]

/-- Smooth bounded change of argument, literally the identity as a
germ at both endpoints of [0,1] as well as all interior times. -/
theorem actual_smooth_collar_into_wide_slice :
    ∃ r : ℝ→ℝ, ContDiff ℝ ∞ r ∧
      (∀ t,r t∈Ioo (-1:ℝ) 2) ∧ (∀ t∈Icc (0:ℝ) 1,r=ᶠ[𝓝 t] id) := by
  let c : ℝ := 1/2
  let b : ContDiffBump c := ⟨3/4,1,by norm_num,by norm_num⟩
  let r : ℝ→ℝ := fun t=>c+b t*(t-c)
  have hR : ContDiff ℝ ∞ r := contDiff_const.add
    (b.contDiff.mul (contDiff_id.sub contDiff_const))
  refine ⟨r,hR,?_,?_⟩
  · intro t
    have ht : |b t*(t-c)|<1 := by
      by_cases h : dist t c<1
      · have htc : |t-c|<1 := by rw [Real.dist_eq] at h; exact h
        rw [abs_mul,abs_of_nonneg (b.nonneg' t)]
        exact (mul_le_mul_of_nonneg_right b.le_one (abs_nonneg (t-c))).trans_lt (by simpa only [one_mul] using htc)
      · have hZ := b.zero_of_le_dist (le_of_not_gt h)
        rw [hZ,zero_mul,abs_zero]
        exact zero_lt_one
    obtain ⟨ha,hb⟩ := abs_lt.mp ht
    change -1<c+b t*(t-c) ∧ c+b t*(t-c)<2
    dsimp only [c] at *
    exact ⟨by linarith,by linarith⟩
  · intro t ht
    have h : t∈Metric.ball c b.rIn := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [b,c]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (b.eventuallyEq_one_of_mem_ball h).mono (fun u hu=>by
      change b u=1 at hu
      change c+b u*(u-c)=u
      rw [hu,one_mul]
      ring)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeCurveUnitVelocity_congr_on_germ (f g : ℝ→M) {t : ℝ}
    (h : f=ᶠ[𝓝 t]g) :
    nativeCurveUnitVelocity (E:=E) f t=nativeCurveUnitVelocity (E:=E) g t := by
  have hD := h.mfderiv_eq (I:=IR) (I':=IE)
  have hE := congrArg (fun L : ℝ→L[ℝ]E=>L 1) hD
  exact TotalSpace.ext h.eq_of_nhds (heq_of_eq hE)

variable {B : Type*} [MetricSpace B]

/-- A genuine subsequence with uniform native tangent-lift convergence
on the original closed unit slice; the limit is a true C¹ curve
globally on ℝ. Compact range and equicontinuity of the original
total tangent lifts on [-1,2] are independent analytic inputs. -/
theorem actual_native_C1_slice_sequence_extract
    (b : TB ≃ₜ B) (f : ℕ→ℝ→M) (hF : ∀ n,ContMDiff IR IE 1 (f n))
    (K : Set B) (hK : IsCompact K)
    (hRange : ∀ (n : ℕ) (t : WideNativeSliceTime),
      b (nativeCurveUnitVelocity (E:=E) (f n) t)∈K)
    (hEqui : Equicontinuous (fun (n : ℕ) (t : WideNativeSliceTime)=>
      b (nativeCurveUnitVelocity (E:=E) (f n) t))) :
    ∃ (φ : ℕ→ℕ) (γ : ℝ→M), StrictMono φ ∧ ContMDiff IR IE 1 γ ∧
      (∀ t∈Icc (0:ℝ) 1,b (nativeCurveUnitVelocity (E:=E) γ t)∈K) ∧
      TendstoUniformlyOn (fun n t=>b (nativeCurveUnitVelocity (E:=E) (f (φ n)) t))
        (fun t=>b (nativeCurveUnitVelocity (E:=E) γ t)) atTop (Icc (0:ℝ) 1) := by
  let F : ℕ→WideNativeSliceTime→B := fun n t=>b (nativeCurveUnitVelocity (E:=E) (f n) t)
  have hFC (n : ℕ) : Continuous (F n) :=
    (b.continuous.comp (nativeCurveUnitVelocity_continuous (f n) (hF n))).comp continuous_subtype_val
  obtain ⟨φ,g,hφ,hgK,hLim⟩ := actual_metric_slice_ascoli_subsequence F hFC K hK hRange hEqui
  let G : ℝ→B := g∘clipWideNativeTime
  have hG : Continuous G := g.continuous.comp clipWideNativeTime_continuous
  have hGK (x : ℝ) (_ : x∈Icc (-1:ℝ) 2) : G x∈K := hgK _
  have hLimR : TendstoUniformlyOn
      (fun n t=>b (nativeCurveUnitVelocity (E:=E) (f (φ n)) t)) G atTop (Icc (-1:ℝ) 2) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hLim ε hε] with n hn
    intro x hx
    have h := hn (⟨x,hx⟩ : WideNativeSliceTime)
    change dist (g (clipWideNativeTime x))
      (b (nativeCurveUnitVelocity (E:=E) (f (φ n)) x))<ε
    rw [clipWideNativeTime_eq x hx]
    exact h
  have hRange' (n : ℕ) (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) :
      b (nativeCurveUnitVelocity (E:=E) (f (φ n)) t)∈K := hRange (φ n) ⟨t,ht⟩
  obtain ⟨hRaw,hVel⟩ := actual_native_uniform_tangent_limit_is_C1 b
    (fun n=>f (φ n)) (fun n=>hF (φ n)) G hG isOpen_Ioo Ioo_subset_Icc_self K hK
    hRange' hGK hLimR
  obtain ⟨r,hr,hrIn,hrId⟩ := actual_smooth_collar_into_wide_slice
  let γ := (nativeAscoliBase b G)∘r
  have hγ : ContMDiff IR IE 1 γ :=
    hRaw.comp_contMDiff (hr.of_le (by simp)).contMDiff hrIn
  have hUinside : Icc (0:ℝ) 1⊆Ioo (-1:ℝ) 2 := by
    intro x hx
    exact ⟨(by norm_num : (-1:ℝ)<0).trans_le hx.1,hx.2.trans_lt (by norm_num)⟩
  have hUwide : Icc (0:ℝ) 1⊆Icc (-1:ℝ) 2 := hUinside.trans Ioo_subset_Icc_self
  have hVelEq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      b (nativeCurveUnitVelocity (E:=E) γ t)=G t := by
    have he := (hrId t ht).mono (fun x hx=>congrArg (nativeAscoliBase b G) hx)
    have hEq := nativeCurveUnitVelocity_congr_on_germ (E:=E) γ (nativeAscoliBase b G) he
    rw [hEq,hVel t (hUinside ht),b.apply_symm_apply]
  refine ⟨φ,γ,hφ,hγ,fun t ht=>hVelEq t ht ▸ hGK t (hUwide ht),?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLimR ε hε] with n hn
  intro t ht
  rw [hVelEq t ht]
  exact hn t (hUwide ht)

/-- The true vertical slice of a smooth native half-strip map is
smooth as an actual map on real times. -/
theorem actual_hofer_halfStrip_vertical_slice_contMDiff
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (s : ℝ) (hs : 0<s) :
    ContMDiff IR IE ∞ (fun t : ℝ=>F.u (s,t)) := by
  have hLine : ContDiff ℝ ∞ (fun t : ℝ=>(s,t)) := contDiff_const.prodMk contDiff_id
  exact F.smooth_u.comp_contMDiff hLine.contMDiff (fun t=>⟨hs,mem_univ t⟩)

/-- Native Arzelà–Ascoli for actual Hofer vertical tangent slices.
The returned C¹ curve and convergence are proved; compact total
tangent range and equicontinuity are stated as assumptions. -/
theorem actual_hofer_slice_native_C1_subsequence
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (s : ℕ→ℝ) (hs : ∀ n,0<s n)
    (b : TB ≃ₜ B) (K : Set B) (hK : IsCompact K)
    (hRange : ∀ (n : ℕ) (t : WideNativeSliceTime),
      b (nativeSliceUnitVelocity (E:=E) F.u (s n) t)∈K)
    (hEqui : Equicontinuous (fun (n : ℕ) (t : WideNativeSliceTime)=>
      b (nativeSliceUnitVelocity (E:=E) F.u (s n) t))) :
    ∃ (φ : ℕ→ℕ) (γ : ℝ→M), StrictMono φ ∧ ContMDiff IR IE 1 γ ∧
      (∀ t∈Icc (0:ℝ) 1,b (nativeCurveUnitVelocity (E:=E) γ t)∈K) ∧
      TendstoUniformlyOn (fun n t=>b (nativeSliceUnitVelocity (E:=E) F.u (s (φ n)) t))
        (fun t=>b (nativeCurveUnitVelocity (E:=E) γ t)) atTop (Icc (0:ℝ) 1) := by
  let f : ℕ→ℝ→M := fun n t=>F.u (s n,t)
  have hfc (n : ℕ) : ContMDiff IR IE 1 (f n) :=
    (actual_hofer_halfStrip_vertical_slice_contMDiff α R J F (s n) (hs n)).of_le (by simp)
  have he (n : ℕ) (t : ℝ) : nativeSliceUnitVelocity (E:=E) F.u (s n) t =
      nativeCurveUnitVelocity (E:=E) (f n) t :=
    nativeSliceUnitVelocity_eq_curve F.u F.smooth_u (s n) (hs n) t
  simp_rw [he] at hRange hEqui ⊢
  exact actual_native_C1_slice_sequence_extract b f hfc K hK hRange hEqui

#print axioms actual_smooth_collar_into_wide_slice
#print axioms actual_native_C1_slice_sequence_extract
#print axioms actual_hofer_halfStrip_vertical_slice_contMDiff
#print axioms actual_hofer_slice_native_C1_subsequence
end CannasHarness.Smooth.Ch11HoferNativeAscoli
