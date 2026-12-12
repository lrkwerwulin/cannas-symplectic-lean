import CannasHarness.Chapter30ActualFreePhaseProductAction
import CannasHarness.Chapter30ActualCoverAdaptedNativeAtlas

/-! The actual identity change from the product atlas to the
same adapted cover atlas gives a genuine linear tangent splitting.
In it, the literal slice projection is the second coordinate and
the actual orbit derivative at the unit-phase representative is
exactly the first factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction

variable {G D B X E N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)

/-- Tangent change of coordinates is literally the derivative of
the already verified smooth identity and its smooth inverse. -/
def actualAdaptedPhaseIdentityJetEquiv
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) (p : G×X) : (D×B)≃L[ℝ]E := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  let a : (D×B)→L[ℝ]E := mfderiv IP IE (id : G×X→G×X) p
  let b : E→L[ℝ](D×B) := mfderiv IE IP (id : G×X→G×X) p
  have hs := actual_cover_adapted_identity_smooth_both IP q hq
  have ha : HasMFDerivAt IP IE id p a := (hs.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hb : HasMFDerivAt IE IP id p b := (hs.2.mdifferentiableAt (by simp)).hasMFDerivAt
  have hl : (mfderiv IP IP (id : G×X→G×X) p : (D×B)→L[ℝ](D×B))=b.comp a := (hb.comp p ha).mfderiv
  have hr : (mfderiv IE IE (id : G×X→G×X) p : E→L[ℝ]E)=a.comp b := (ha.comp p hb).mfderiv
  rw [mfderiv_id] at hl hr
  exact ContinuousLinearEquiv.equivOfInverse a b
    (fun v=>(DFunLike.congr_fun hl v).symm) (fun v=>(DFunLike.congr_fun hr v).symm)

theorem actual_adapted_phase_projection_smooth
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    ContMDiff IE IB ∞ (Prod.snd : G×X→X) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  have h : ContMDiff IP IB ∞ (Prod.snd : G×X→X) := contMDiff_snd
  exact h.comp (actual_cover_adapted_identity_smooth_both IP q hq).2

theorem actual_adapted_phase_projection_jet
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) (p : G×X) (v : E) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) v =
      ((actualAdaptedPhaseIdentityJetEquiv q hq p).symm v).2 := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  let e := actualAdaptedPhaseIdentityJetEquiv q hq p
  have hb : HasMFDerivAt IE IP (id : G×X→G×X) p e.symm.toContinuousLinearMap :=
    ((actual_cover_adapted_identity_smooth_both IP q hq).2.mdifferentiableAt (by simp)).hasMFDerivAt
  have hs : HasMFDerivAt IP IB (Prod.snd : G×X→X) p (ContinuousLinearMap.snd ℝ D B) :=
    hasMFDerivAt_snd (I:=ID) (I':=IB) p
  exact DFunLike.congr_fun (hs.comp p hb).mfderiv v

variable [Group G]

theorem actual_adapted_phase_unit_orbit_jet
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (x : X) (u : D) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    (mfderiv ID IE (fun a : G=>Ψ.action a ((1:G),x)) (1:G) : D→L[ℝ]E) u =
      actualAdaptedPhaseIdentityJetEquiv q hq ((1:G),x) (u,0) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let e := actualAdaptedPhaseIdentityJetEquiv q hq ((1:G),x)
  let b : G→G×X := fun y=>(y,x)
  have hi : HasMFDerivAt IP IE (id : G×X→G×X) ((1:G),x) e.toContinuousLinearMap :=
    ((actual_cover_adapted_identity_smooth_both IP q hq).1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hb : HasMFDerivAt ID IP b (1:G) ((ContinuousLinearMap.id ℝ D).prod (0:D→L[ℝ]B)) :=
    (hasMFDerivAt_id (I:=ID) (1:G)).prodMk (hasMFDerivAt_const (I:=ID) (I':=IB) x (1:G))
  have he : (fun a : G=>Ψ.action a ((1:G),x))=(id : G×X→G×X)∘b := by
    funext a
    exact Prod.ext (mul_one a) rfl
  change (mfderiv ID IE (fun a : G=>Ψ.action a ((1:G),x)) (1:G) : D→L[ℝ]E) u = e (u,0)
  rw [he]
  exact DFunLike.congr_fun (hi.comp (1:G) hb).mfderiv u

#print axioms actualAdaptedPhaseIdentityJetEquiv
#print axioms actual_adapted_phase_projection_smooth
#print axioms actual_adapted_phase_projection_jet
#print axioms actual_adapted_phase_unit_orbit_jet
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
