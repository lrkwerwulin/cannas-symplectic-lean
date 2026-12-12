import CannasHarness.Chapter30ActualNativeChartEffectiveStabilizer
import CannasHarness.Chapter30ActualLinearFixedSubspaceHaarNull

/-! On the genuine linear chart the old full stabilizer and its
effective quotient have the same orbit topology. The dense
open conull principal set has the *actual* old stabilizer equal
to the embedded native derivative kernel, not necessarily the
trivial group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
noncomputable section
open Set Function Topology Filter TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart
open Ch30ActualLiteralImageLevelOrbitQuotient

variable {H E L : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
  {x : L} (hs : ∀ a : MulAction.stabilizer H x,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : L=>a.val•y))
  (C : ActualSeparatedIsotropyLinearization H E x)
local notation "K" => MulAction.stabilizer H x
local notation "R" => actualNativeStabilizerLinearRep x hs
local notation "Keff" => ActualEffectiveLinearGroup R
local notation "T" => actualIsotropyLinearTarget C

theorem actual_native_effective_target_orbit_homeomorph :
    letI := actualNativeEffectiveTargetAction hs C
    letI := actualIsotropyLinearTargetAction C hs
    ∃ e : ActualNativeOrbitQuotient K T≃ₜActualNativeOrbitQuotient Keff T,
      (∀ v,e (actualNativeOrbitClass (G:=K) v)=actualNativeOrbitClass (G:=Keff) v) ∧
      ∀ v,e.symm (actualNativeOrbitClass (G:=Keff) v)=actualNativeOrbitClass (G:=K) v := by
  letI := actualNativeEffectiveTargetAction hs C
  letI := actualIsotropyLinearTargetAction C hs
  let q : T→ActualNativeOrbitQuotient K T := actualNativeOrbitClass (G:=K)
  let r : T→ActualNativeOrbitQuotient Keff T := actualNativeOrbitClass (G:=Keff)
  have hO (v w : T) : v∈MulAction.orbit K w ↔ v∈MulAction.orbit Keff w := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨QuotientGroup.mk a,(actual_native_effective_target_smul_mk hs C a w).trans ha⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective b
      exact ⟨a,(actual_native_effective_target_smul_mk hs C a w).symm.trans hb⟩
  have hF (v w : T) : q v=q w ↔ r v=r w :=
    (actual_native_orbit_class_eq_iff (G:=K) v w).trans
      ((hO v w).trans (actual_native_orbit_class_eq_iff (G:=Keff) v w).symm)
  exact actual_same_fiber_quotient_homeomorph q r isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' hF

def actualNativeEffectiveTargetRegular : Set T :=
  (Subtype.val : T→E)⁻¹'actualLinearRepRegular (actualEffectiveLinearRep R)

def actualNativeEffectiveSliceRegular : Set C.neighborhood.carrier :=
  (actualIsotropyChartHomeomorph C)⁻¹'actualNativeEffectiveTargetRegular hs C

theorem actual_native_effective_slice_regular_stabilizer (u : C.neighborhood.carrier) :
    u∈actualNativeEffectiveSliceRegular hs C ↔
      MulAction.stabilizer H u.val=(R).ker.map (K).subtype := by
  let v := (actualIsotropyChartHomeomorph C u).val
  have hUv : u.val∈C.chart.source := by rw [C.source_eq]; exact u.property
  have hFix (a : K) : (R a) v=v ↔ a.val•u.val=u.val := by
    obtain ⟨hA,hEq⟩ := C.forwards a u.val hUv
    change (R a) (C.chart u.val)=C.chart u.val ↔ a.val•u.val=u.val
    constructor
    · intro h
      exact C.chart.toPartialEquiv.injOn hA hUv (hEq.trans h)
    · intro h
      exact hEq.symm.trans (congrArg (fun y=>C.chart y) h)
  have hCenter (a : H) (ha : a•u.val=u.val) : a∈K := by
    by_contra hn
    exact Set.disjoint_left.mp (C.neighborhood.disjoint_translate a hn)
      ⟨u.val,u.property,ha⟩ u.property
  change (∀ b : Keff,actualEffectiveLinearRep R b v=v → b=1) ↔ _
  rw [actual_effective_linear_rep_fixed_quotient_iff]
  constructor
  · intro hv
    ext a
    constructor
    · intro ha
      have h : a•u.val=u.val := ha
      let k : K := ⟨a,hCenter a h⟩
      exact Subgroup.mem_map.mpr ⟨k,hv k ((hFix k).mpr h),rfl⟩
    · intro ha
      obtain ⟨k,hk,rfl⟩ := Subgroup.mem_map.mp ha
      change k.val•u.val=u.val
      apply (hFix k).mp
      have e := DFunLike.congr_fun ((MonoidHom.mem_ker).mp hk) v
      exact e
  · intro h a ha
    have hk : (a:H)∈MulAction.stabilizer H u.val := (hFix a).mp ha
    rw [h] at hk
    obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp hk
    exact (show b=a from Subtype.ext he) ▸ hb

section Haar
variable [Finite H] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem actual_native_effective_chart_regular_open_dense_conull :
    IsOpen (actualNativeEffectiveTargetRegular hs C) ∧
    Dense (actualNativeEffectiveTargetRegular hs C) ∧
    μ ((T:Set E)\actualLinearRepRegular (actualEffectiveLinearRep R))=0 ∧
    IsOpen (actualNativeEffectiveSliceRegular hs C) ∧
    Dense (actualNativeEffectiveSliceRegular hs C) := by
  letI : Finite Keff := actual_effective_linear_group_finite R
  obtain ⟨ho,hd,hn⟩ := actual_linear_rep_regular_on_open (actualEffectiveLinearRep R) μ
    (actual_effective_linear_rep_faithful R) T
  exact ⟨ho,hd,hn,ho.preimage (actualIsotropyChartHomeomorph C).continuous,
    hd.preimage (actualIsotropyChartHomeomorph C).isOpenMap⟩
end Haar

#print axioms actual_native_effective_target_orbit_homeomorph
#print axioms actual_native_effective_slice_regular_stabilizer
#print axioms actual_native_effective_chart_regular_open_dense_conull
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
