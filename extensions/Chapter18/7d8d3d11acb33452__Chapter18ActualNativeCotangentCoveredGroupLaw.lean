import CannasHarness.Chapter18ActualNativeCotangentIntrinsicSlice

/-! Cannas §18.1: the one fitted, actual stock cotangent clock satisfies
composition when the three requested marks are covered and the physical
base slices satisfy their original local-flow law. No common chart for
the three marks is required. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "AT" => ActualNativeBaseClockAtlas E M
local notation "D" => Fiber E

/-- The original fixed-time native base footprint of the covered clock:
the starting base point, admitted base mark, and physical endpoint
occupy a witnessing chart, without selecting it. -/
def nativeBaseClockTimeSource (A : AT) (t : ℝ) : Set M :=
  {m | ∃ a : M, m ∈ (chartAt E a).source ∧
    (t,chartAt E a m) ∈ A.source a ∧
    nativePhysicalClockSlice A t m ∈ (chartAt E a).source}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeBaseClockTimeSource_open (A : AT) (t : ℝ) :
    IsOpen (nativeBaseClockTimeSource A t) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro m ⟨a,hm,ht,he⟩
  let e := chartAt E a
  have hMark : ContinuousAt (fun y : M => (t,e y)) m :=
    continuousAt_const.prodMk (e.continuousAt hm)
  have hEnd : ContinuousAt (nativePhysicalClockSlice A t) m :=
    (nativePhysicalClockSlice_continuous A t).continuousAt
  filter_upwards [e.open_source.mem_nhds hm,
    hMark.tendsto.eventually ((A.base_clock a).open_source.mem_nhds ht),
    hEnd.tendsto.eventually (e.open_source.mem_nhds he)] with y hy hyt hyE
  exact ⟨a,hy,hyt,hyE⟩

theorem nativeCotangentCoveredClock_iff_base_mark (A : AT) (t : ℝ) (z : CR) :
    (t,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)) ↔
      z.proj ∈ nativeBaseClockTimeSource A t :=
  mem_iUnion

/-- A property solely of the given physical base map on the original
covered marks. The derivative and cotangent law will be conclusions. -/
def NativeCoveredBaseClockLaw (A : AT) : Prop :=
  ∀ (s t : ℝ) (m : M),
    m ∈ nativeBaseClockTimeSource A s →
    nativePhysicalClockSlice A s m ∈ nativeBaseClockTimeSource A t →
    m ∈ nativeBaseClockTimeSource A (t+s) →
    nativePhysicalClockSlice A (t+s) m =
      nativePhysicalClockSlice A t (nativePhysicalClockSlice A s m)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The three actual covered marks persist on an open spatial germ.
Consequently one may differentiate the true base law, rather than just
its one-point equality. -/
theorem nativeCoveredBaseClockLaw_germ (A : AT) (hA : NativeCoveredBaseClockLaw A)
    {s t : ℝ} {m : M}
    (hs : m ∈ nativeBaseClockTimeSource A s)
    (ht : nativePhysicalClockSlice A s m ∈ nativeBaseClockTimeSource A t)
    (hts : m ∈ nativeBaseClockTimeSource A (t+s)) :
    nativePhysicalClockSlice A (t+s) =ᶠ[𝓝 m]
      nativePhysicalClockSlice A t ∘ nativePhysicalClockSlice A s := by
  have hc : ContinuousAt (nativePhysicalClockSlice A s) m :=
    (nativePhysicalClockSlice_continuous A s).continuousAt
  filter_upwards [(nativeBaseClockTimeSource_open A s).mem_nhds hs,
    hc.tendsto.eventually ((nativeBaseClockTimeSource_open A t).mem_nhds ht),
    (nativeBaseClockTimeSource_open A (t+s)).mem_nhds hts] with y hy hyt hys
  exact hA s t y hy hyt hys

/-- Intrinsic composition from a genuine base addition germ. The three
fitted maps may each use a different stock cotangent chart. -/
theorem nativeCotangentFittedClock_add_of_germ (A : AT) (s t : ℝ) (z : CR)
    (hs : (s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (ht : (t,nativeCotangentFittedClock A ⟨(s,z),hs⟩) ∈
      (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (hts : (t+s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (hbase : nativePhysicalClockSlice A (t+s) =ᶠ[𝓝 z.proj]
      nativePhysicalClockSlice A t ∘ nativePhysicalClockSlice A s) :
    nativeCotangentFittedClock A ⟨(t+s,z),hts⟩ =
      nativeCotangentFittedClock A ⟨(t,nativeCotangentFittedClock A ⟨(s,z),hs⟩),ht⟩ := by
  let us : nativeCotangentCoveredClock A := ⟨(s,z),hs⟩
  let zs := nativeCotangentFittedClock A us
  let ut : nativeCotangentCoveredClock A := ⟨(t,zs),ht⟩
  let uts : nativeCotangentCoveredClock A := ⟨(t+s,z),hts⟩
  let zt := nativeCotangentFittedClock A ut
  let zts := nativeCotangentFittedClock A uts
  let fs := nativePhysicalClockSlice A s
  let ft := nativePhysicalClockSlice A t
  let fts := nativePhysicalClockSlice A (t+s)
  have hPS : zs.proj = fs z.proj := nativeCotangentFittedClock_actual_base A us
  have hPT : zt.proj = ft zs.proj := nativeCotangentFittedClock_actual_base A ut
  have hPTS : zts.proj = fts z.proj := nativeCotangentFittedClock_actual_base A uts
  have hS : MDifferentiableAt IE IE fs z.proj :=
    (nativeCotangentFittedClock_actual_dual_inverse A us).1
  have hT : MDifferentiableAt IE IE ft zs.proj :=
    (nativeCotangentFittedClock_actual_dual_inverse A ut).1
  let Ls := mfderiv IE IE fs z.proj
  let Lt := mfderiv IE IE ft zs.proj
  let Lts := mfderiv IE IE fts z.proj
  have hLt : (mfderiv IE IE ft (fs z.proj) : E →L[ℝ] E) = Lt :=
    mfderiv_congr_point hPS.symm
  have hL : Lts = Lt.comp Ls := by
    calc
      _ = mfderiv IE IE (ft ∘ fs) z.proj := hbase.mfderiv_eq
      _ = (mfderiv IE IE ft (fs z.proj)).comp Ls := mfderiv_comp_of_eq hT hS hPS.symm
      _ = _ := by rw [hLt]
  have hpS : (zs.snd : D).comp Ls = (z.snd : D) :=
    nativeCotangentFittedClock_pullback_covector A us
  have hpT : (zt.snd : D).comp Lt = (zs.snd : D) :=
    nativeCotangentFittedClock_pullback_covector A ut
  have hpTS : (zts.snd : D).comp Lts = (z.snd : D) :=
    nativeCotangentFittedClock_pullback_covector A uts
  have hP : zt.proj = zts.proj := by
    rw [hPT,hPTS,hPS]
    exact hbase.self_of_nhds.symm
  have hpC : (zt.snd : D).comp Lts = (z.snd : D) := by
    rw [hL, ← comp_assoc,hpT,hpS]
  obtain ⟨_,B,_,hB,_⟩ := nativeCotangentFittedClock_actual_dual_inverse A uts
  change Lts.comp B = ContinuousLinearMap.id ℝ E at hB
  have hp : (zts.snd : D) = (zt.snd : D) := by
    have h := congrArg (fun p : D => p.comp B) (hpTS.trans hpC.symm)
    simpa only [comp_assoc,hB,comp_id] using h
  change zts = zt
  exact TotalSpace.ext hP.symm (heq_of_eq hp)

theorem nativeCotangentFittedClock_add (A : AT) (hA : NativeCoveredBaseClockLaw A)
    (s t : ℝ) (z : CR)
    (hs : (s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (ht : (t,nativeCotangentFittedClock A ⟨(s,z),hs⟩) ∈
      (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (hts : (t+s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR))) :
    nativeCotangentFittedClock A ⟨(t+s,z),hts⟩ =
      nativeCotangentFittedClock A ⟨(t,nativeCotangentFittedClock A ⟨(s,z),hs⟩),ht⟩ := by
  have hPS := nativeCotangentFittedClock_actual_base A ⟨(s,z),hs⟩
  have h₁ := (nativeCotangentCoveredClock_iff_base_mark A s z).mp hs
  have h₂ := (nativeCotangentCoveredClock_iff_base_mark A t _).mp ht
  have h₃ := (nativeCotangentCoveredClock_iff_base_mark A (t+s) z).mp hts
  rw [hPS] at h₂
  exact nativeCotangentFittedClock_add_of_germ A s t z hs ht hts
    (nativeCoveredBaseClockLaw_germ A hA h₁ h₂ h₃)

theorem nativeCotangentFittedClock_cancel_negative (A : AT) (hA : NativeCoveredBaseClockLaw A)
    (h₀ : ∀ m : M, A.physical (0,m) = m)
    (hMark : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a)
    (s : ℝ) (z : CR)
    (hs : (s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (hr : (-s,nativeCotangentFittedClock A ⟨(s,z),hs⟩) ∈
      (nativeCotangentCoveredClock A : Set (ℝ × CR))) :
    nativeCotangentFittedClock A ⟨(-s,nativeCotangentFittedClock A ⟨(s,z),hs⟩),hr⟩ = z := by
  have hsum : ((-s)+s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)) := by
    rw [neg_add_cancel]
    exact nativeCotangentCoveredClock_contains_zero A h₀ hMark z
  have h := nativeCotangentFittedClock_add A hA s (-s) z hs hr hsum
  simp only [neg_add_cancel] at h
  exact h.symm.trans (nativeCotangentFittedClock_identity_at_zero A h₀ hMark z)

#print axioms nativeBaseClockTimeSource_open
#print axioms nativeCotangentCoveredClock_iff_base_mark
#print axioms nativeCoveredBaseClockLaw_germ
#print axioms nativeCotangentFittedClock_add_of_germ
#print axioms nativeCotangentFittedClock_add
#print axioms nativeCotangentFittedClock_cancel_negative
end CannasHarness.Smooth.Ch18ActualCotangentLift
