import CannasHarness.Chapter30ActualNativeAffineMoserBandData
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Saturated physical cutoff of the verified signed Moser inverse
field on the true open product. The two time coordinates are not
interchanged: the physical coordinate has derivative zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology Metric Manifold Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30ActualCompactMoser
open CannasHarness.Chapter28ActualNativeMoserInverseField

/-- The support lies strictly inside the same actual physical band. -/
def actualNativeMoserPhysicalBump {r : ℝ} (hr : 0<r) : ContDiffBump (0:ℝ) :=
  ⟨r/4,r/2,by linarith,by linarith⟩

theorem actual_native_moser_physical_bump_one {r : ℝ} (hr : 0<r) (t : ℝ) (ht : |t|≤r/4) :
    actualNativeMoserPhysicalBump hr t=1 := by
  apply (actualNativeMoserPhysicalBump hr).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  exact ht

theorem actual_native_moser_physical_bump_zero {r : ℝ} (hr : 0<r) (t : ℝ) (ht : r/2≤|t|) :
    actualNativeMoserPhysicalBump hr t=0 := by
  apply (actualNativeMoserPhysicalBump hr).zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  exact ht

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "VM" => (F×ℝ)
local notation "VS" => (ℝ×VM)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local notation "IS" => 𝓘(ℝ,VS)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
local notation:max "Space(" r ")" => ℝ×Band(r)

instance (priority:=10) actualNativePhysicalMoserSpacetimeCharts (r : ℝ) :
    ChartedSpace (ℝ×(F×ℝ)) (ℝ×(P×BookNativeMomentClock r)) :=
  prodChartedSpace ℝ ℝ (F×ℝ) (P×BookNativeMomentClock r)

instance actualNativePhysicalMoserSpacetimeManifold (r : ℝ) [IsManifold 𝓘(ℝ,F) ∞ P] :
    IsManifold 𝓘(ℝ,ℝ×(F×ℝ)) ∞ (ℝ×(P×BookNativeMomentClock r)) := by
  rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
  exact IsManifold.prod (I:=IR) (I':=IJ) ℝ (Band(r))

theorem actual_native_physical_moser_clock_smooth (r : ℝ) :
    ContMDiff IS IR ∞ (fun x : Space(r)=>x.2.2.val) := by
  rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
  exact (actual_native_stock_clock_time_smooth (F:=F) (P:=P) r).comp contMDiff_snd

theorem actual_native_physical_moser_clock_jet {r : ℝ} (x : Space(r)) (v : VS) :
    (show VS→L[ℝ]ℝ from mfderiv IS IR (fun z : Space(r)=>z.2.2.val) x) v=v.2.2 := by
  rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
  have h := mfderiv_comp x
    ((actual_native_stock_clock_time_smooth (F:=F) (P:=P) r).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I:=IR) (I':=IJ))
  change (show VS→L[ℝ]ℝ from mfderiv (ModelWithCorners.prod IR IJ) IR (fun z : Space(r)=>z.2.2.val) x)=
    (show VM→L[ℝ]ℝ from mfderiv IJ IR (fun z : Band(r)=>z.2.val) x.2).comp
      (show VS→L[ℝ]VM from mfderiv (ModelWithCorners.prod IR IJ) IJ (Prod.snd:Space(r)→Band(r)) x) at h
  rw [actual_signed_clock_value_derivative,mfderiv_snd] at h
  exact DFunLike.congr_fun h v

theorem actual_native_moser_parameter_clock_jet {r : ℝ} (x : Space(r)) (v : VS) :
    (show VS→L[ℝ]ℝ from mfderiv IS IR (fun z : Space(r)=>z.1-1/2) x) v=v.1 := by
  rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
  have hS : HasMFDerivAt IR IR (fun t : ℝ=>t-1/2) x.1 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id x.1).sub_const (1/2:ℝ)).hasMFDerivAt
  have hC : HasMFDerivAt (ModelWithCorners.prod IR IJ) IR (fun z : Space(r)=>z.1-1/2) x
      ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ VM)) :=
    hS.comp x (hasMFDerivAt_fst (I:=IR) (I':=IJ) x)
  rw [hC.mfderiv]
  rfl

/-- The literal compact real interval inside the actual open clock,
not the closure of a set that might meet the omitted endpoints. -/
theorem actual_native_moser_physical_hull_compact {r : ℝ} (hr : 0<r) :
    IsCompact {t : Clock(r) | t.val∈Icc (-(r/2)) (r/2)} := by
  let A := Icc (-(r/2)) (r/2)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (t : A) : Clock(r) :=
    ⟨t.val,⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : range f={t : Clock(r) | t.val∈Icc (-(r/2)) (r/2)} := by
    ext t
    refine ⟨?_,fun ht=>⟨⟨t.val,ht⟩,Subtype.ext rfl⟩⟩
    rintro ⟨u,rfl⟩
    exact u.property
  rw [←he]
  exact isCompact_range hf

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]
variable {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act
local notation:max "Family(" B ")" => actualNativeAffineClockMoserPair (ActualNativeClockMoserData.endpoint (B:Data))
  (ActualNativeClockMoserData.primitive (B:Data))

/-- The genuine smooth autonomous suspension on (Moser-time ×
original narrow physical band), masked only by its literal physical
coordinate. The original inverse field remains the field on the
unit mask and the unit Moser plateau. -/
def actualNativeCompactPhysicalMoserSuspension (B : Data) : SmoothVectorField VS (Space(r)) := by
  let V := actualNativeCompactSignedMoserSuspension (Family(B)) B.primitive B.primitiveSmooth
    (actual_native_clock_moser_affine_chart_joint B) B.nondegenerate
  let k (x : Space(r)) : ℝ := actualNativeMoserPhysicalBump B.positive x.2.2.val
  have hk : ContMDiff IS IR ∞ k :=
    (actualNativeMoserPhysicalBump B.positive).contDiff.contMDiff.comp
      (actual_native_physical_moser_clock_smooth r)
  exact ⟨fun x=>k x • V.atPoint x,hk.smul_section V.smooth⟩

theorem actual_native_compact_physical_suspension_coefficients (B : Data) (z : Space(r)) :
    let k := actualNativeMoserPhysicalBump B.positive z.2.2.val
    (actualNativeCompactPhysicalMoserSuspension B).atPoint z=
      (k*actualMoserClockWeight z.1,
       k • actualBufferedNativeMoserSpatial (Family(B)) B.primitive z.1 z.2) := by
  rfl

theorem actual_native_compact_physical_suspension_physical_zero (B : Data) (x : Space(r)) :
    ((actualNativeCompactPhysicalMoserSuspension B).atPoint x).2.2=0 := by
  rw [actual_native_compact_physical_suspension_coefficients]
  by_cases hs : x.1∈Icc (-1:ℝ) 2
  · have hY := actual_native_moser_inverse_zero_physical_clock (Family(B)) B.primitive x.1 x.2
      (actualNativeStockBandOrbitJet (F:=VM) (actualNativeStockClockAction act r) x.2)
      (B.nondegenerate x.1 hs x.2) (B.clockContraction x.1 hs x.2) (B.primitiveHorizontal x.2)
    change _ • (actualMoserClockWeight x.1 • (actualNativeMoserInverseField (Family(B)) B.primitive x.1 x.2).2)=0
    rw [hY,smul_zero,smul_zero]
  · have hN : x.1∉Icc (-3/4:ℝ) (7/4) := fun hx=>hs
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [actualBufferedNativeMoserSpatial,actual_moser_clock_weight_zero_off x.1 hN,zero_smul,smul_zero]
    rfl

theorem actual_native_compact_physical_suspension_support [CompactSpace P] (B : Data) :
    IsCompact (closure {z : Space(r) | (actualNativeCompactPhysicalMoserSuspension B).atPoint z≠0}) := by
  let J : Set (Clock(r)) := {z | z.val∈Icc (-(r/2)) (r/2)}
  let K : Set (Space(r)) := Icc (-3/4:ℝ) (7/4) ×ˢ ((univ : Set P) ×ˢ J)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_univ.prod
    (actual_native_moser_physical_hull_compact B.positive))
  have hcJ : IsClosed J := isClosed_Icc.preimage continuous_subtype_val
  have hc : IsClosed K := isClosed_Icc.prod (isClosed_univ.prod hcJ)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc
  intro x hx
  have ht : x.1∈Icc (-3/4:ℝ) (7/4) := by
    by_contra h
    apply hx
    rw [actual_native_compact_physical_suspension_coefficients,
      actualBufferedNativeMoserSpatial,actual_moser_clock_weight_zero_off x.1 h]
    simp
    rfl
  have hp : x.2.2∈J := by
    by_contra h
    have ha : r/2≤|x.2.2.val| := by
      apply le_of_not_gt
      intro h'
      exact h ⟨(abs_lt.mp h').1.le,(abs_lt.mp h').2.le⟩
    apply hx
    rw [actual_native_compact_physical_suspension_coefficients,
      actual_native_moser_physical_bump_zero B.positive x.2.2.val ha]
    simp
    rfl
  exact ⟨ht,mem_univ _,hp⟩

#print axioms actual_native_physical_moser_clock_jet
#print axioms actual_native_moser_parameter_clock_jet
#print axioms actual_native_moser_physical_hull_compact
#print axioms actual_native_compact_physical_suspension_physical_zero
#print axioms actual_native_compact_physical_suspension_support
end CannasHarness.Smooth.Ch30ActualFullSignedBand
