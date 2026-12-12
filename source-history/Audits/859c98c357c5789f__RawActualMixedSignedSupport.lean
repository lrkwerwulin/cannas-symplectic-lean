import CannasHarness.Chapter28ActualMixedSignedSupport
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Topology Metric BigOperators
namespace RawActualMixedSignedSupport
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
open CannasHarness.Chapter28ActualMixedSignedSupport

local notation "Disk" => Metric.closedBall (0:ℂ) 1
local notation "Z" => SignedCell Unit (Fin 0) Unit
local notation "D" => (ℝ→L[ℝ]ℝ)
local instance diskCompact : CompactSpace Disk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private def project (z:Z):ℂ := z.2.2 ()
private def encode (z:ℂ):Z := ((),0,fun _↦z)
private theorem project_encode (z:ℂ) : project (encode z)=z := rfl
private theorem encode_project (z:Z) : encode (project z)=z := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext i; cases i; rfl
private theorem project_cont : Continuous project :=
  (continuous_apply ()).comp (continuous_snd.comp continuous_snd)
private theorem encode_cont : Continuous encode :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_pi (fun _↦continuous_id)))

private def p : Disk := ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
private def toDisk (z:Z) : Disk := by
  classical
  exact if h:project z∈Disk then ⟨project z,h⟩ else p

private theorem toDisk_val (z:Z) (hz:project z∈Metric.ball (0:ℂ) 1) :
    (toDisk z).val=project z := by
  classical
  rw [toDisk,dif_pos (ball_subset_closedBall hz)]

/-- Actual open center chart of the true compact closed complex
disk, not the identity of an unbounded model. -/
private def chart : OpenPartialHomeomorph Z Disk where
  toPartialEquiv :=
    { toFun := toDisk
      invFun := fun z↦encode z.val
      source := project ⁻¹' Metric.ball (0:ℂ) 1
      target := Subtype.val ⁻¹' Metric.ball (0:ℂ) 1
      map_source' := by
        intro z hz
        change (toDisk z).val∈Metric.ball (0:ℂ) 1
        rwa [toDisk_val z hz]
      map_target' := by
        intro z hz
        change project (encode z.val)∈Metric.ball (0:ℂ) 1
        rwa [project_encode]
      left_inv' := by
        intro z hz
        rw [toDisk_val z hz,encode_project]
      right_inv' := by
        intro z hz
        apply Subtype.ext
        rw [toDisk_val _ (by rwa [project_encode]),project_encode] }
  open_source := Metric.isOpen_ball.preimage project_cont
  open_target := Metric.isOpen_ball.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    have h := (project_cont.comp (continuous_subtype_val :
      Continuous (Subtype.val:(project ⁻¹' Metric.ball (0:ℂ) 1)→Z))).subtype_mk
      (fun z↦ball_subset_closedBall z.property)
    refine h.congr ?_
    intro z
    apply Subtype.ext
    exact (toDisk_val z.val z.property).symm
  continuousOn_invFun := (encode_cont.comp continuous_subtype_val).continuousOn

private def orbit (_:Unit) : Disk := p
private def moment (z:Disk) : D := (-Complex.normSq z.val)•ContinuousLinearMap.id ℝ ℝ
private def free (i:Fin 0) : ℝ := Fin.elim0 i
private def column (a:Unit→ℤ) : ℝ := a ()

private theorem axis_mem (g:Unit) :
    actualCenterAxis (J:=Fin 0) (K:=Unit) g∈chart.source := by
  change (0:ℂ) ∈ Metric.ball 0 1
  exact Metric.mem_ball_self (by norm_num)

private theorem axis_read (g:Unit) :
    chart (actualCenterAxis (J:=Fin 0) (K:=Unit) g)=orbit g := by
  apply Subtype.ext
  exact toDisk_val _ (axis_mem g)

private theorem moment_zero : moment p=0 := by simp [moment,p]
private theorem moment_continuous : Continuous moment :=
  (Complex.continuous_normSq.comp continuous_subtype_val).neg.smul continuous_const

private theorem moment_range :
    range moment=(ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ)) ''
      Icc (-1:ℝ) 0 := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨-Complex.normSq q.val,⟨?_, neg_nonpos.mpr (Complex.normSq_nonneg _)⟩,rfl⟩
    have h : ‖q.val‖≤1 := by
      have z := q.property
      rwa [Metric.mem_closedBall,dist_zero_right] at z
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg q.val]
  · rintro ⟨y,hy,rfl⟩
    let z : ℂ := Real.sqrt (-y)
    have hZ : ‖z‖≤1 := by
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num,by linarith only [hy.1]⟩
    let q : Disk := ⟨z,by rwa [Metric.mem_closedBall,dist_zero_right]⟩
    refine ⟨q,?_⟩
    change (-Complex.normSq z)•ContinuousLinearMap.id ℝ ℝ=y•ContinuousLinearMap.id ℝ ℝ
    have h0 : Complex.normSq z=-y := by
      change Complex.normSq (Real.sqrt (-y):ℂ)=-y
      rw [Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (neg_nonneg.mpr hy.2)]
    rw [h0,neg_neg]

private theorem fiber_center : IsPreconnected (moment ⁻¹' {moment p}) := by
  have h : moment ⁻¹' {moment p}={p} := by
    ext q
    constructor
    · intro hq
      have e : moment q=moment p := hq
      rw [moment_zero] at e
      have h0 := congrArg (fun f:D↦f 1) e
      have hz : -Complex.normSq q.val=0 := by simpa [moment] using h0
      have hZ : q.val=0 := Complex.normSq_eq_zero.mp (neg_eq_zero.mp hz)
      exact mem_singleton_iff.mpr (Subtype.ext hZ)
    · rintro hq
      rw [mem_singleton_iff.mp hq]
      rfl
  rw [h]
  exact isPreconnected_singleton

private theorem weight_read (z:Z) (hz:z∈chart.source) (a:Unit→ℤ) :
    moment (chart z) (column a)-moment p (column a)=
      -((1:ℝ)*∑i:Unit,(a i:ℝ)*Complex.normSq (z.2.2 i)) := by
  rw [moment_zero,zero_apply,sub_zero]
  rw [show moment (chart z)=(-Complex.normSq (project z))•ContinuousLinearMap.id ℝ ℝ by
    unfold moment; rw [show (chart z).val=project z from toDisk_val z hz]]
  simp [column,project,mul_comm]

/-- Actual compact unit disk with bounded, convex literal moment
image and true center chart: positive and negative integer rates
have exactly the claimed global support. -/
theorem raw_compact_disk_exact_sign (a:Unit→ℤ) :
    (∀ q:Disk,moment q (column a)≤moment p (column a))↔0≤a () := by
  have hConv : Convex ℝ (range moment) := by
    rw [moment_range]
    exact (convex_Icc _ _).linear_image (ContinuousLinearMap.toSpanSingleton ℝ
      (ContinuousLinearMap.id ℝ ℝ)).toLinearMap
  have h := actualMixedChart_signedSupport_iff chart moment p orbit axis_read axis_mem
    free column 1 (by norm_num) (fun _↦rfl) (fun _ _ i↦Fin.elim0 i) weight_read
    () rfl fiber_center moment_continuous hConv a
  exact h.trans ⟨fun s↦s (),fun s i↦by cases i; exact s⟩

/-- Negative weights are genuinely excluded, not rounded to a
zero derivative by normalizing the clock. -/
theorem raw_compact_disk_negative_not_support :
    ¬ ∀ q:Disk,moment q (column (fun _↦(-3:ℤ)))≤moment p (column (fun _↦(-3:ℤ))) := by
  intro h
  have he := (raw_compact_disk_exact_sign (fun _↦(-3:ℤ))).mp h
  omega

end RawActualMixedSignedSupport

#print axioms CannasHarness.Chapter28ActualMixedOrbitCenterSaturation.actualMixedChart_centerFiber_eq
#print axioms CannasHarness.Chapter28ActualMixedOrbitCenterSaturation.actualMixedChart_wholeCenterFiber_eq
#print axioms CannasHarness.Chapter28ActualMixedOrbitCenterSaturation.actualMixedChart_saturatedMomentNeighborhood
#print axioms CannasHarness.Chapter28ActualMixedSignedSupport.actualMixedChart_signedSupport_iff
#print axioms RawActualMixedSignedSupport.raw_compact_disk_exact_sign
#print axioms RawActualMixedSignedSupport.raw_compact_disk_negative_not_support

