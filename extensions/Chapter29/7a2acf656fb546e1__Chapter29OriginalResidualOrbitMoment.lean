import CannasHarness.Chapter29OriginalResidualActiveStabilizer
import CannasHarness.Chapter29OriginalLevelPathConnected
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualOrbitMoment
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalLevelPathConnected
open CannasHarness.Chapter29OriginalResidualActiveStabilizer
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "TD" => (S.indices→Circle)
local notation "TR" => (Fin n→Circle)
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S
local notation "rot" => actualKernelZeroRotation Gamma normal bounds S.indices
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "sqrtZ" => actualOriginalSqrtLevelSection Gamma normal bounds P S
local notation "paramZ" => actualOriginalLevelParametrization Gamma normal bounds P S
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Literal original moment with its proved original value carrier. -/
def actualOriginalResidualMomentToCarrier (b : Q0) : P := ⟨muQ b,by
  exact (congrArg (fun A : Set (D→L[ℝ]ℝ)↦muQ b∈A)
    (actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)).mp ⟨b,rfl⟩⟩
local notation "muP" => actualOriginalResidualMomentToCarrier Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualOriginalResidualMomentToCarrier_continuous : Continuous muP := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).continuous.subtype_mk _

/-- A global, CONTINUOUS section of the same original moment, using
the genuine nonnegative square roots at all boundary points. -/
def actualOriginalResidualMomentSection (xi : P) : Q0 := pi0 (sqrtZ xi)
local notation "sectionQ" => actualOriginalResidualMomentSection Gamma normal bounds Z0 P S

theorem actualOriginalResidualMomentSection_continuous : Continuous sectionQ :=
  (continuous_quotient_mk' : Continuous pi0).comp
    (actualOriginalSqrtLevelSection_continuous Gamma normal bounds P S)

theorem actualOriginalResidualMomentSection_rightInverse : Function.RightInverse sectionQ muP := by
  intro xi
  apply Subtype.ext
  change muA (sqrtZ xi).val=xi.val
  have hxi := (congrArg (fun A : Set (D→L[ℝ]ℝ)↦xi.val∈A) S.carrier).mp xi.property
  exact actualResidualAmbientMoment_eq_of_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (sqrtZ xi).val xi.val (actualMomentLevelPoint_squared_norm Gamma normal bounds S.indices xi.val hxi)

theorem actualOriginalResidualMomentToCarrier_action (t : TR) (b : Q0) :
    muP (resAct t b)=muP b := by
  apply Subtype.ext
  exact actualOriginalResidualMoment_fullAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts (secT t) b

/-- The actual orbit map from one canonical square-root basepoint
per moment value, with no assumed global smooth section. -/
def actualOriginalResidualPhaseMap (x : P×TR) : Q0 := resAct x.2 (sectionQ x.1)
local notation "phaseQ" => actualOriginalResidualPhaseMap Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

theorem actualOriginalResidualPhaseMap_moment (x : P×TR) : muP (phaseQ x)=x.1 :=
  (actualOriginalResidualMomentToCarrier_action Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    x.2 (sectionQ x.1)).trans
    (actualOriginalResidualMomentSection_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x.1)

include h0 in
theorem actualOriginalResidualPhaseMap_continuous : Continuous phaseQ := by
  letI := CSN
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  letI := CSQ
  have hs := (actualResidualTorusSection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts).continuous
  have hp := (actualFullTorusQuotientAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).continuous
  exact hp.comp ((hs.comp continuous_snd).prodMk
    ((actualOriginalResidualMomentSection_continuous Gamma normal bounds Z0 P S).comp continuous_fst))

/-- Every point of the SAME original Q is an actual residual phase of
the canonical square-root point over its OWN moment value. -/
theorem exists_actualOriginalResidualPhase_at_moment (b : Q0) :
    ∃t : TR,resAct t (sectionQ (muP b))=b := by
  obtain ⟨z,rfl⟩ := actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S b
  let g := actualOriginalCoordinatePhase S.indices z.val
  have hz : rot g (sqrtZ (muP (pi0 z)))=z :=
    actualOriginalLevel_phase_parametrization Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
  refine ⟨prT g,?_⟩
  rw [←actualResidualTorusAction_factor]
  change pi0 (rot g (sqrtZ (muP (pi0 z))))=pi0 z
  rw [hz]

include h0 in
theorem actualOriginalResidualPhaseMap_surjective : Function.Surjective phaseQ := by
  intro b
  obtain ⟨t,ht⟩ := exists_actualOriginalResidualPhase_at_moment Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts b
  exact ⟨(muP b,t),ht⟩

/-- Every nonempty actual moment fiber is exactly one FULL residual
orbit, including singular fibers; not a mere connectedness statement. -/
theorem actualOriginalResidualMoment_fiber_iff (b c : Q0) :
    muQ b=muQ c↔∃t : TR,resAct t b=c := by
  letI := actualOriginalResidualMulAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  constructor
  · intro h
    have he : muP b=muP c := Subtype.ext h
    obtain ⟨t,ht⟩ := exists_actualOriginalResidualPhase_at_moment Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts b
    obtain ⟨u,hu⟩ := exists_actualOriginalResidualPhase_at_moment Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts c
    have hb : t • sectionQ (muP c)=b := he ▸ ht
    have hc : u • sectionQ (muP c)=c := hu
    refine ⟨u*t⁻¹,?_⟩
    change (u*t⁻¹)•b=c
    rw [←hb,←mul_smul,mul_assoc,inv_mul_cancel,mul_one,hc]
  · rintro ⟨t,rfl⟩
    exact congrArg Subtype.val
      (actualOriginalResidualMomentToCarrier_action Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts t b).symm

/-- The exact genuine residual orbit quotient of the same Q. -/
@[reducible] def actualOriginalResidualOrbitRelation : Setoid Q0 :=
  letI := actualOriginalResidualMulAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  MulAction.orbitRel TR Q0
local notation "OR" => actualOriginalResidualOrbitRelation Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

/-- The image polytope really is the original RESIDUAL orbit space,
with the actual quotient topology and the true same moment. -/
def actualOriginalResidualOrbitMomentHomeomorph : Quotient OR≃ₜP := by
  have hRespect : ∀b c : Q0,(OR).r b c→muP b=muP c := by
    intro b c h
    obtain ⟨t,ht⟩ := h
    exact (actualOriginalResidualMoment_fiber_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts c b).mpr
      ⟨t,ht⟩ |>.symm |> Subtype.ext
  let f : Quotient OR→P := Quotient.lift muP hRespect
  have hF : Continuous f := (actualOriginalResidualMomentToCarrier_continuous Gamma normal bounds
    Z0 R0 h0 P S hCompact q hq hPrim hCharts).quotient_lift hRespect
  let g : P→Quotient OR := fun xi↦Quotient.mk OR (sectionQ xi)
  have hG : Continuous g := (continuous_quotient_mk' : Continuous (Quotient.mk OR)).comp
    (actualOriginalResidualMomentSection_continuous Gamma normal bounds Z0 P S)
  refine ⟨⟨f,g,?_,?_⟩,hF,hG⟩
  · intro a
    induction a using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      obtain ⟨t,ht⟩ := exists_actualOriginalResidualPhase_at_moment Gamma normal bounds Z0 R0 h0 P S
        hCompact q hq hPrim hCharts b
      letI := actualOriginalResidualMulAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
      change ∃u : TR,u•b=sectionQ (muP b)
      refine ⟨t⁻¹,?_⟩
      have hh : t•sectionQ (muP b)=b := ht
      calc
        t⁻¹•b=t⁻¹•(t•sectionQ (muP b)) := congrArg (fun y : Q0↦t⁻¹•y) hh.symm
        _=sectionQ (muP b) := inv_smul_smul t _
  · exact actualOriginalResidualMomentSection_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualOriginalResidualOrbitMomentHomeomorph_value (b : Q0) :
    actualOriginalResidualOrbitMomentHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
      (Quotient.mk OR b)=muP b := rfl
end CannasHarness.Chapter29OriginalResidualOrbitMoment
