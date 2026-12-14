import CannasHarness.Chapter30ActualCompactSignedMoserSuspension
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! Actual complete compact suspension supplies a jointly smooth
native nonautonomous flow and the actual reversible time-one map.
The scalar first jet is computed at the physical clock, and the
inverse is the signed autonomous time-minus-one slice, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCompactMoser
open Ch30ActualTransverseTube Ch30ActualCircleCoupling Ch27NativeCompactFlow
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => ModelWithCorners.prod IR IE
local notation "IP" => 𝓘(ℝ,ℝ×E)
local notation "T" => Icc (0:ℝ) 1
local notation "N" => ℝ×Q

local instance actualMoserFlowCharts : ChartedSpace (ℝ×E) (ℝ×Q) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×Q)
  infer_instance

local instance actualMoserFlowManifold : IsManifold IP ∞ (ℝ×Q) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IR) (I':=IE) ℝ Q

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
private theorem physical_moser_first_jet (z : N) (u : ℝ×E) :
    (mfderiv IP IR (Prod.fst : N→ℝ) z : (ℝ×E)→L[ℝ]ℝ) u=u.1 := by
  rw [modelWithCornersSelf_prod]
  change (show (ℝ×E)→L[ℝ]ℝ from mfderiv IS IR (Prod.fst : N→ℝ) z) u=_
  rw [mfderiv_fst]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
private theorem physical_moser_second_jet (z : N) (u : ℝ×E) :
    (mfderiv IP IE (Prod.snd : N→Q) z : (ℝ×E)→L[ℝ]E) u=u.2 := by
  rw [modelWithCornersSelf_prod]
  change (show (ℝ×E)→L[ℝ]E from mfderiv IS IE (Prod.snd : N→Q) z) u=_
  rw [mfderiv_snd]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Q] in
private theorem actual_moser_centered_scalar_jet (z : N) (u : ℝ×E) :
    actualTubeScalarDerivative (E:=ℝ×E) (fun y : N=>y.1-1/2) z u=u.1 := by
  let c := fun s : ℝ=>s-1/2
  have hc : HasFDerivAt c (ContinuousLinearMap.id ℝ ℝ) z.1 :=
    (hasFDerivAt_id z.1).sub_const (1/2)
  have hs : ContMDiff IP IR ∞ (Prod.fst : N→ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have he := mfderiv_comp z hc.differentiableAt.mdifferentiableAt (hs.mdifferentiableAt (by simp))
  change (mfderiv IP IR (fun y : N=>y.1-1/2) z : (ℝ×E)→L[ℝ]ℝ)=
    (mfderiv IR IR c z.1).comp (mfderiv IP IR (Prod.fst : N→ℝ) z) at he
  rw [mfderiv_eq_fderiv,hc.fderiv] at he
  have h := congrArg (fun L : (ℝ×E)→L[ℝ]ℝ => L u) he
  change actualTubeScalarDerivative (E:=ℝ×E) (fun y : N=>y.1-1/2) z u =
    (mfderiv IP IR (Prod.fst : N→ℝ) z : (ℝ×E)→L[ℝ]ℝ) u at h
  exact h.trans (physical_moser_first_jet z u)

variable [T2Space Q] [CompactSpace Q]

theorem exists_actual_buffered_native_moser_flow_and_endpoint
    (P : ℝ→Form E Q 2) (α : Form E Q 1) (hα : α.IsSmooth)
    (hP : ∀ q : Q, ContDiffOn ℝ ∞
      (fun z : ℝ×E => Form.inChart (P z.1) q z.2) (univ ×ˢ (chartAt E q).target))
    (hND : ∀ s∈Icc (-1:ℝ) 2,∀ q : Q,actualNativeComparisonPointRadicalZero (P s) q) :
    ∃ F : ℝ×Q→Q, ContMDiff IS IE ∞ F ∧ (∀ q,F (0,q)=q) ∧
      (∀ (s : ℝ), s∈T → ∀ q : Q,
        (mfderiv IR IE (fun t : ℝ=>F (t,q)) s : ℝ→L[ℝ]E) (1:ℝ)=
          actualNativeMoserInverseField P α s (F (s,q))) ∧
      ∃ e : Q ≃ₘ⟮IE,IE⟯ Q, ∀ q,e q=F (1,q) := by
  let V := actualNativeCompactSignedMoserSuspension P α hα hP hND
  have hV : IsCompact (closure {z | V.atPoint z≠0}) :=
    actual_native_signed_moser_suspension_support P α
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow V hV
  let f := fun x : N=>x.1-1/2
  have hf : ContMDiff IP IR ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.sub contMDiff_const
  have hJet (x : N) : actualTubeScalarDerivative (E:=ℝ×E) f x (V.atPoint x)=actualMoserClockBump (f x) :=
    actual_moser_centered_scalar_jet x (V.atPoint x)
  have hClock (s : ℝ) (q : Q) (t : ℝ)
      (ha : s-1/2∈Ioo (-(3/4:ℝ)) (3/4)) (hb : s+t-1/2∈Ioo (-(3/4:ℝ)) (3/4)) :
      (Φ.eval ((s,q),t)).1=s+t := by
    have hb' : f (s,q)+t∈Ioo (-actualMoserClockBump.rIn) actualMoserClockBump.rIn := by
      change s-1/2+t∈Ioo (-(3/4:ℝ)) (3/4)
      exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
    have h := actual_tube_complete_flow_clock_translation V Φ f hf actualMoserClockBump hJet (s,q) t ha hb'
    change (Φ.eval ((s,q),t)).1-1/2=s-1/2+t at h
    linarith
  have hForward (s : ℝ) (hs : s∈T) (q : Q) :
      (Φ.eval ((0,q),s)).1=s :=
    (hClock 0 q s (by constructor <;> norm_num)
      ⟨by linarith [hs.1],by linarith [hs.2]⟩).trans (zero_add s)
  have hReverse (q : Q) : (Φ.eval ((1,q),-1)).1=0 := by
    rw [hClock 1 q (-1) (by constructor <;> norm_num) (by constructor <;> norm_num)]
    norm_num
  let F := fun v : ℝ×Q=> (Φ.eval ((0,v.2),v.1)).2
  let B := fun q : Q => (Φ.eval ((1,q),-1)).2
  have h₁ : ContMDiff IS IP ∞ (fun v : ℝ×Q => ((0:ℝ),v.2)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_snd
  have h₂ : ContMDiff IE IP ∞ (fun q : Q => ((1:ℝ),q)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hProj : ContMDiff IP IE ∞ (Prod.snd : N→Q) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hFs : ContMDiff IS IE ∞ F :=
    hProj.comp (hΦ.comp (h₁.prodMk contMDiff_fst))
  have hBs : ContMDiff IE IE ∞ B :=
    hProj.comp (hΦ.comp (h₂.prodMk contMDiff_const))
  have hZero (q : Q) : F (0,q)=q := congrArg Prod.snd (Φ.zero (0,q))
  have hODE (s : ℝ) (hs : s∈T) (q : Q) :
      (mfderiv IR IE (fun t : ℝ=>F (t,q)) s : ℝ→L[ℝ]E) (1:ℝ)=
        actualNativeMoserInverseField P α s (F (s,q)) := by
    let z := Φ.eval ((0,q),s)
    have hD := mfderiv_comp s (hProj.mdifferentiableAt (by simp) (x:=z))
      ((Φ.derivative (0,q) s).mdifferentiableAt)
    change (mfderiv IR IE (fun t : ℝ=>F (t,q)) s : ℝ→L[ℝ]E)=
      (mfderiv IP IE (Prod.snd : N→Q) z).comp (mfderiv IR IP (fun t=>Φ.eval ((0,q),t)) s) at hD
    rw [(Φ.derivative (0,q) s).mfderiv] at hD
    have hg := congrArg (fun L : ℝ→L[ℝ]E => L (1:ℝ)) hD
    change (mfderiv IR IE (fun t : ℝ=>F (t,q)) s : ℝ→L[ℝ]E) (1:ℝ)=
      (mfderiv IP IE (Prod.snd : N→Q) z : (ℝ×E)→L[ℝ]E) ((1:ℝ) • V.atPoint z) at hg
    rw [one_smul,physical_moser_second_jet] at hg
    change _=actualBufferedNativeMoserSpatial P α z.1 z.2 at hg
    rw [show z.1=s from hForward s hs q,actualBufferedNativeMoserSpatial,
      actual_moser_clock_weight_one s hs,one_smul] at hg
    exact hg
  have h01 (q : Q) : Φ.eval ((0,q),1)=(1,F (1,q)) :=
    Prod.ext (hForward 1 ⟨by norm_num,le_rfl⟩ q) rfl
  have h10 (q : Q) : Φ.eval ((1,q),-1)=(0,B q) := Prod.ext (hReverse q) rfl
  let e : Q ≃ₘ⟮IE,IE⟯ Q := by
    refine ⟨⟨fun q=>F (1,q),B,?_,?_⟩,hFs.comp (contMDiff_const.prodMk contMDiff_id),hBs⟩
    · intro q
      have h := Φ.time_add (0,q) (-1) 1
      rw [show (-1:ℝ)+1=0 by norm_num,Φ.zero,h01] at h
      exact congrArg Prod.snd h.symm
    · intro q
      have h := Φ.time_add (1,q) 1 (-1)
      rw [show (1:ℝ)+ -1=0 by norm_num,Φ.zero,h10] at h
      exact congrArg Prod.snd h.symm
  exact ⟨F,hFs,hZero,hODE,e,fun _=>rfl⟩

#print axioms exists_actual_buffered_native_moser_flow_and_endpoint
end CannasHarness.Smooth.Ch30ActualCompactMoser
