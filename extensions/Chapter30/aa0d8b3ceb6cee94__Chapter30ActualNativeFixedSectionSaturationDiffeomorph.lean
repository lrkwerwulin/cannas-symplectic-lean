import CannasHarness.Chapter30ActualNativeFixedSectionWholePhase

/-! The existing fixed-section principal homeomorphism upgrades
to a genuine diffeomorphism of its exact full saturation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G] [T2Space X] [CompactSpace G] [ContinuousSMul G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IQ)
variable {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)

omit [TopologicalSpace G] [ChartedSpace V G] [T2Space X] [CompactSpace G] [ContinuousSMul G X] in
/-- The genuinely native base readout is the actual quotient
projection restricted to the exact original saturated subtype. -/
theorem whole_base_readout_smooth (hp : ContMDiff IX IQ ∞ p) :
    ContMDiff IX IQ ∞ S.baseReadout := by
  apply (ContMDiff.subtypeVal_comp_iff S.base S.baseReadout).mp
  exact hp.comp contMDiff_subtype_val

variable [FiniteDimensional ℝ E] [CompleteSpace V] [CompleteSpace H]
variable (hA : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ (fun z : G×X => z.1 • z.2))
  (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (bookBandOrbitClass G : X → BookBandOrbitQuotient G X))
  (hMul : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞ (fun a : G×G => a.1*a.2))

/-- Honest native product trivialization of one entire fixed
section saturation. It uses the exact old positive group action
and the actual old continuous phase, now proved smooth everywhere. -/
def wholePhaseDiffeomorph
    (hO : ∀ z : S.saturation,
      Injective (mfderiv IV IX (fun g : G => g • z.val) (1:G) : V →L[ℝ] E)) :
    Diffeomorph IP IX (G × S.base) S.saturation ∞ where
  toEquiv := (S.phaseHomeomorph hFree).toEquiv
  contMDiff_toFun := by
    change ContMDiff IP IX ∞ S.phaseMap
    apply (ContMDiff.subtypeVal_comp_iff S.saturation S.phaseMap).mp
    exact hA.comp (contMDiff_fst.prodMk (S.smooth.comp contMDiff_snd))
  contMDiff_invFun := by
    change ContMDiff IX IP ∞ (fun z : S.saturation => (S.phase hFree z,S.baseReadout z))
    exact (S.whole_phase_smooth hFree hA hp hMul hO).prodMk (S.whole_base_readout_smooth hp)

variable (hO : ∀ z : S.saturation,
  Injective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) (fun g : G => g • z.val) (1:G) : V →L[ℝ] E))

/-- The diffeomorphism is exactly the original positive action
on the original section, and has the literal original phase inverse. -/
theorem whole_phase_diffeomorph_at
    (a : G × S.base) (z : S.saturation) :
    (S.wholePhaseDiffeomorph hFree hA hp hMul hO a).val = a.1 • S.lift a.2 ∧
      (S.wholePhaseDiffeomorph hFree hA hp hMul hO).symm z = (S.phase hFree z,S.baseReadout z) :=
  ⟨rfl,rfl⟩

/-- Actual original quotient and whole-fibre equivariance; the
target scalar action is expressed on native ambient values, not
a new artificial action on an open-subtype replacement. -/
theorem whole_phase_diffeomorph_projection_action
    (g : G) (a : G × S.base) :
    p (S.wholePhaseDiffeomorph hFree hA hp hMul hO a).val = a.2.val ∧
      (S.wholePhaseDiffeomorph hFree hA hp hMul hO (g*a.1,a.2)).val =
        g • (S.wholePhaseDiffeomorph hFree hA hp hMul hO a).val := by
  refine ⟨?_,?_⟩
  · exact congrArg Subtype.val (S.phase_map_base a)
  · exact mul_smul g a.1 (S.lift a.2)

end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
