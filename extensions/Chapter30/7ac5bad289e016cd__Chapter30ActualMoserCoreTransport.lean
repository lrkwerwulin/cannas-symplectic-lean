import CannasHarness.Chapter30ActualMoserCoreEndpoint
import CannasHarness.Chapter28ActualNativeMoserPencilTransport

/-! Actual derivative and signed pullback transport of the very
same compactly supported physical Moser trajectories. On the
smaller core the true elapsed Moser clock and the physical mask
both have their intended unit values. No transport is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30ActualCompactMoser
open Ch27NativeCompactFlow
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeMoserPencilTransport
variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "VM" => (F×ℝ)
local notation "VS" => (ℝ×VM)
local notation "IP" => 𝓘(ℝ,F)
local notation "IJ" => 𝓘(ℝ,VM)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,VS)
local notation "IT" => ModelWithCorners.prod IR IJ
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => P×Clock(a)
local notation:max "Space(" a ")" => ℝ×Band(a)
local notation:max "Core(" a ")" => Band(a/4)
local notation "UnitTime" => Icc (0:ℝ) 1
variable {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act
local notation:max "Family(" B ")" => actualNativeAffineClockMoserPair (ActualNativeClockMoserData.endpoint B)
  (ActualNativeClockMoserData.primitive B)

def actualNativePhysicalMoserCoreData (B : Data) : ActualNativeClockMoserData (r/4) act :=
  B.restrict (by linarith [B.positive]) (by linarith [B.positive])

/-- The time derivative on the true core, not merely the
spacetime suspension equation on an auxiliary space. -/
theorem actual_native_physical_moser_core_derivative (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (s : ℝ) (hs : s∈UnitTime) (x : Core(r)) :
    (show ℝ→L[ℝ]VM from mfderiv IR IJ (fun u=>actualNativePhysicalMoserCoreTrajectory B Φ (u,x)) s) 1=
      actualNativeMoserInverseField (Family(actualNativePhysicalMoserCoreData B))
        (actualNativePhysicalMoserCoreData B).primitive s
          (actualNativePhysicalMoserCoreTrajectory B Φ (s,x)) := by
  let J := actualNativeMoserCoreIncl B
  let f (u : ℝ) := actualNativePhysicalMoserCoreTrajectory B Φ (u,x)
  let q (u : ℝ) := Φ.complete.eval ((0,J x),u)
  let V := actualNativeCompactPhysicalMoserSuspension B
  have hF : ContMDiff IR IJ ∞ f :=
    (actual_native_moser_core_trajectory_smooth B Φ).comp (contMDiff_id.prodMk contMDiff_const)
  have hPr : ContMDiff IS IJ ∞ (Prod.snd : Space(r)→Band(r)) := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact contMDiff_snd
  have he : J ∘ f=(Prod.snd:Space(r)→Band(r)) ∘ q :=
    funext (fun u=>actual_native_moser_core_trajectory_incl B Φ u x)
  have hD₁ := mfderiv_comp s ((actual_native_moser_core_incl_smooth B).mdifferentiableAt
    (by simp) (x:=f s)) (hF.mdifferentiableAt (by simp) (x:=s))
  change (show ℝ→L[ℝ]VM from mfderiv IR IJ (J ∘ f) s)=
    (show VM→L[ℝ]VM from mfderiv IJ IJ J (f s)).comp (mfderiv IR IJ f s) at hD₁
  have hJ : (show VM→L[ℝ]VM from mfderiv IJ IJ J (f s))=ContinuousLinearMap.id ℝ VM :=
    actual_native_narrow_band_incl_jet _ (f s)
  rw [hJ,ContinuousLinearMap.id_comp,he] at hD₁
  have hq := Φ.complete.derivative (0,J x) s
  change HasMFDerivAt IR IS q s ((1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint (q s))) at hq
  have hD₂ := mfderiv_comp s (hPr.mdifferentiableAt (by simp) (x:=q s)) hq.mdifferentiableAt
  change (show ℝ→L[ℝ]VM from mfderiv IR IJ ((Prod.snd:Space(r)→Band(r)) ∘ q) s)=
    (show VS→L[ℝ]VM from mfderiv IS IJ (Prod.snd:Space(r)→Band(r)) (q s)).comp
      (mfderiv IR IS q s) at hD₂
  have hPrJ : (show VS→L[ℝ]VM from mfderiv IS IJ (Prod.snd:Space(r)→Band(r)) (q s))=
      ContinuousLinearMap.snd ℝ ℝ VM := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact mfderiv_snd
  rw [hPrJ,hq.mfderiv] at hD₂
  have hSmall : |(J x).2.val|≤r/4 := (abs_lt.mpr x.2.property).le
  have hPhys : (q s).2.2.val=(J x).2.val := Φ.physicalConstant (0,J x) s
  have hClock : (q s).1=s := by
    have h : (0:ℝ)+s-1/2∈Ioo (-(3/4:ℝ)) (3/4) :=
      ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa using Φ.parameterTranslation (0,J x) s hSmall (by norm_num [mem_Ioo]) h
  have hK : actualNativeMoserPhysicalBump B.positive (q s).2.2.val=1 := by
    rw [hPhys]
    exact actual_native_moser_physical_bump_one _ _ hSmall
  have hSpatial : (V.atPoint (q s)).2=
      actualNativeMoserInverseField (Family(B)) B.primitive s (q s).2 := by
    change ((actualNativeCompactPhysicalMoserSuspension B).atPoint (q s)).2=_
    rw [actual_native_compact_physical_suspension_coefficients]
    change actualNativeMoserPhysicalBump B.positive (q s).2.2.val •
      actualBufferedNativeMoserSpatial (Family(B)) B.primitive (q s).1 (q s).2=_
    rw [hK,one_smul,hClock,actualBufferedNativeMoserSpatial,
      actual_moser_clock_weight_one s hs,one_smul]
  have hEval : (show ℝ→L[ℝ]VM from mfderiv IR IJ f s) (1:ℝ)=(V.atPoint (q s)).2 := by
    rw [← hD₁,hD₂]
    change ((1:ℝ) • V.atPoint (q s)).2=(V.atPoint (q s)).2
    rw [one_smul]
  change (show ℝ→L[ℝ]VM from mfderiv IR IJ f s) 1=_
  rw [hEval,hSpatial,← actual_native_moser_core_trajectory_incl B Φ s x]
  exact (actual_native_restricted_moser_inverse_field_eq B _ _ s (f s)).symm

/-- Actual equal pullback on the identical physical plateau at
every unit elapsed Moser time. In particular this uses the negative
contraction sign `ι_Y P_s=-λ` and `∂_sP_s=dλ`. -/
theorem actual_native_physical_moser_core_pullback (B : Data) (Φ : ActualNativePhysicalMoserFlow B)
    (s : ℝ) (hs : s∈UnitTime) :
    Form.pullback (E:=VM) (fun x=>actualNativePhysicalMoserCoreTrajectory B Φ (s,x))
      (Family(actualNativePhysicalMoserCoreData B) s)=Family(actualNativePhysicalMoserCoreData B) 0 := by
  let C := actualNativePhysicalMoserCoreData B
  let H := actualNativePhysicalMoserCoreTrajectory B Φ
  let vel := actualNativeMoserInverseField (Family(C)) C.primitive
  have hWide (t : ℝ) (ht : t∈UnitTime) : t∈Icc (-1:ℝ) 2 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h0 : (fun x=>H (0,x))=(id:Core(r)→Core(r)) :=
    funext (actual_native_moser_core_trajectory_zero B Φ)
  funext x
  have h := actualNativeMoserPencil_pullback_constant (Family(C)) C.primitive H
    (actual_native_moser_core_trajectory_smooth B Φ) univ univ isOpen_univ vel
    (fun p t y hy _ => (actual_native_clock_moser_affine_chart_joint C p).contDiffAt
      ((isOpen_univ.prod (chartAt VM p).open_target).mem_nhds ⟨mem_univ t,hy⟩))
    (fun p y hy _ => (C.primitiveSmooth p).contDiffAt ((chartAt VM p).open_target.mem_nhds hy))
    (fun q _ t ht => ⟨mem_univ _,actual_native_physical_moser_core_derivative B Φ t ht q⟩)
    (fun t ht q _ v => actualNativeMoserInverseField_contraction_eval
      (Family(C)) C.primitive t q (C.nondegenerate t (hWide t ht) q) v)
    (fun t _ q _=>⟨actual_native_clock_moser_affine_time_closed C t q,
      actual_native_clock_moser_affine_parameter C t q⟩) x (mem_univ _) s hs
  rw [h0] at h
  refine h.trans ?_
  ext v
  change Family(C) 0 x (mfderiv IJ IJ (id:Core(r)→Core(r)) x ∘ v)=Family(C) 0 x v
  rw [mfderiv_id]
  rfl

theorem actual_native_physical_moser_core_endpoint_pullback [T2Space P] (B : Data) (Φ : ActualNativePhysicalMoserFlow B) :
    Form.pullback (E:=VM) (actualNativePhysicalMoserCoreEndpoint B Φ)
      (actualNativePhysicalMoserCoreData B).endpoint=Family(actualNativePhysicalMoserCoreData B) 0 := by
  have h1 : (1:ℝ)∈UnitTime := ⟨by norm_num,le_rfl⟩
  have h := actual_native_physical_moser_core_pullback B Φ 1 h1
  rw [actualNativeAffineClockMoserPair,sub_self,zero_smul,add_zero] at h
  exact h

#print axioms actual_native_physical_moser_core_derivative
#print axioms actual_native_physical_moser_core_pullback
#print axioms actual_native_physical_moser_core_endpoint_pullback
end CannasHarness.Smooth.Ch30ActualFullSignedBand
