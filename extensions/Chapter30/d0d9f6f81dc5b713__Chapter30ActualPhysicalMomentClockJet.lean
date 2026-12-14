import CannasHarness.Chapter30ActualPhysicalFixedCouplingRestriction
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Differential of the genuine, real-valued moment clock on the
original physical band. The open-ball subtype is not assigned an
unjustified derivative: its actual restricted chart is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

section OpenModelClock

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In the stock native open-subtype chart the restriction of the
identity on the real model space has the identity tangent map. -/
theorem book_hasMFDerivAt_open_model_clock_val (C : Opens Y) (t : C) :
    HasMFDerivAt 𝓘(ℝ,Y) 𝓘(ℝ,Y) (Subtype.val : C → Y) t
      (ContinuousLinearMap.id ℝ Y) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have h := C.chartAt_subtype_val_symm_eventuallyEq (H:=Y) (x:=t)
  have hEq : (writtenInExtChartAt 𝓘(ℝ,Y) 𝓘(ℝ,Y) t (Subtype.val : C → Y)) =ᶠ[𝓝 (t:Y)] id := by
    simpa only [writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_apply,
      Function.comp_id,Function.id_comp,Function.comp_apply, id_eq] using h.symm
  have hp : extChartAt 𝓘(ℝ,Y) t t = t.val := rfl
  rw [hp]
  exact ((hasFDerivAt_id (𝕜:=ℝ) t.val).congr_of_eventuallyEq hEq).hasFDerivWithinAt

end OpenModelClock

variable {ι G E F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
/-- Domain of the genuine physical band comparison, with the clock
as the actual stock open ball. -/
abbrev BookActualPhysicalBandDomain
    (μ : M → BookActualClockCoordinates ι)
    (hInv : ∀ (g : G) x, μ (g • x) = μ x) (c : BookActualClockCoordinates ι) (r : ℝ) :=
  ↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)

variable (P : BookActualMomentBandHomeo μ hInv c r)
variable [ChartedSpace F ↥(bookMomentLevelAction μ hInv c)]
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F×Y)
local notation "N" => (BookActualPhysicalBandDomain μ hInv c r)
local instance bookActualMomentClockJetProductChart : ChartedSpace (F × BookActualClockCoordinates ι)
    (↥(bookMomentLevelAction μ hInv c) × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (↥(bookMomentLevelAction μ hInv c))
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- The literal real inverse clock of the given physical band is
read from the original moment map, translated by its reference
value. No differentiability assumption on the inverse is used. -/
theorem book_actual_band_inverse_real_clock
    (b : ↥(bookMomentBandAction μ hInv c r)) :
    ((P.physical.symm b).2 : Y) = μ b.val - c := by
  let q := P.physical.symm b
  have hE : μ (P.physical q).val = μ b.val :=
    congrArg (fun u : ↥(bookMomentBandAction μ hInv c r) => μ u.val)
      (P.physical.apply_symm_apply b)
  have h := hE.symm.trans (P.clock q.1 q.2)
  change (q.2:Y) = μ b.val - c
  rw [h,add_sub_cancel_left]

/-- Only the native second coordinate of the actual inverse
is derived here, from the original moment, not from an assumed
smooth map between quotient bands. -/
theorem book_actual_band_inverse_clock_smooth (hμ : ContMDiff IE IY ∞ μ) :
    let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
    let C := bookActualClockOpens Y r
    let f : U → C := fun b => (P.physical.symm b).2
    ContMDiff (M':=C) IE IY ∞ f := by
  let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
  let C := bookActualClockOpens Y r
  let f : U → C := fun b => (P.physical.symm b).2
  apply (ContMDiff.subtypeVal_comp_iff C f).mp
  have hEq : (Subtype.val ∘ f) = (fun b : U => μ b.val - c) :=
    funext fun b => book_actual_band_inverse_real_clock P b
  rw [hEq]
  have hs : ContDiff ℝ ∞ (fun v : Y => v - c) := contDiff_id.sub contDiff_const
  exact hs.contMDiff.comp (hμ.comp contMDiff_subtype_val)

/-- True derivative of the marked original clock law. In particular,
all horizontal vectors have zero moment derivative, and every scaled
vertical coordinate has the same sign as the physical moment. -/
theorem book_actual_physical_moment_clock_jet
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) (q : N) :
    (mfderiv IE IY μ (bookActualPhysicalBandAmbient P q)).comp
      (mfderiv IN IE (bookActualPhysicalBandAmbient P) q) = ContinuousLinearMap.snd ℝ F Y := by
  let f : N → M := bookActualPhysicalBandAmbient P
  let C := bookActualClockOpens Y r
  let j : N → C := Prod.snd
  let s : C → Y := Subtype.val
  let a : Y → Y := fun v => c + v
  have ha : HasMFDerivAt IY IY a q.2.val (ContinuousLinearMap.id ℝ Y) :=
    ((hasFDerivAt_id (𝕜:=ℝ) q.2.val).const_add c).hasMFDerivAt
  have hs : HasMFDerivAt IY IY s (j q) (ContinuousLinearMap.id ℝ Y) :=
    book_hasMFDerivAt_open_model_clock_val C q.2
  have hj : HasMFDerivAt IN IY j q (ContinuousLinearMap.snd ℝ F Y) := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd q
  have hE : μ ∘ f = a ∘ (s ∘ j) := funext fun p => P.clock p.1 p.2
  have hC := mfderiv_comp (I:=IN) (I':=IE) (I'':=IY) q
    (hμ.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  have hD : HasMFDerivAt IN IY (a ∘ (s ∘ j)) q (ContinuousLinearMap.snd ℝ F Y) := by
    refine (ha.comp q (hs.comp q hj)).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hEq : (mfderiv IN IY (μ ∘ f) q : F×Y →L[ℝ] Y) = ContinuousLinearMap.snd ℝ F Y := by
    rw [hE]
    exact hD.mfderiv
  exact hC.symm.trans hEq

/-- The canonical normalized transverse lift for the true moment
differential is the actual ambient band jet on the vertical clock. -/
def bookActualPhysicalClockTangentLift (q : N) : Y →L[ℝ] E :=
  (mfderiv IN IE (bookActualPhysicalBandAmbient P) q).comp (ContinuousLinearMap.inr ℝ F Y)

theorem book_actual_physical_clock_tangent_right_split
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) (q : N) :
    (mfderiv IE IY μ (bookActualPhysicalBandAmbient P q) : E →L[ℝ] Y).comp
      (bookActualPhysicalClockTangentLift (E:=E) (F:=F) P q) = ContinuousLinearMap.id ℝ Y := by
  have h := book_actual_physical_moment_clock_jet (F:=F) P hμ hF q
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun h (0,v)

end Cannas.ActualBookNearbyFree
