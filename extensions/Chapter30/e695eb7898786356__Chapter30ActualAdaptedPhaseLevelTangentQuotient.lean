import CannasHarness.Chapter30ActualAdaptedPhaseTangentSplit
import CannasHarness.Chapter30ActualNativePhaseReducedTangentForm

/-! At the actual unit-phase representative, the native derivative
of the slice projection carries the moment kernel onto the slice
moment kernel. Its kernel on the constrained tangent is precisely
the genuine orbit-jet submodule. The resulting quotient equivalence
is checked on every actual representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualPhaseTangentReduction

variable {G D B X E N : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_adapted_phase_level_tangent_quotient
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→TD) (m : X→TD) (hm : ContMDiff IB Iμ ∞ m)
    (hFact : f=m∘(Prod.snd : G×X→X)) (x : X)
    (w : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
         letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
         SymplecticForm E (G×X)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let p : G×X := ((1:G),x)
    ∀ hHam : IsMomentMap Ψ w f,
      ∃ e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ]
          (mfderiv IB Iμ m x : B→L[ℝ]TD).toLinearMap.ker,
        ∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
          ((e (Submodule.Quotient.mk u)).val : B) =
            (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) u.val := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let p : G×X := ((1:G),x)
  let b : G×X→X := Prod.snd
  let J : E→L[ℝ]TD := actualNativePhaseMomentJet (E:=E) f p
  let Jm : B→L[ℝ]TD := mfderiv IB Iμ m x
  let Q : E→L[ℝ]B := mfderiv IE IB b p
  let L := actualAdaptedPhaseIdentityJetEquiv q hq p
  let U := actualNativePhaseLevelJetModule (E:=E) f p
  let K := Jm.toLinearMap.ker
  change ∀ hHam : IsMomentMap Ψ w f, ∃ e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K,
    ∀ u : U,(e (Submodule.Quotient.mk u)).val=Q u.val
  intro hHam
  let V := actualNativePhaseVerticalJetModule Ψ w f hHam p
  have hs : ContMDiff IE IB ∞ b := actual_adapted_phase_projection_smooth q hq
  have hJ : J=Jm.comp Q := by
    change (mfderiv IE Iμ f p : E→L[ℝ]TD)=Jm.comp Q
    rw [hFact]
    exact mfderiv_comp p (hm.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hQ (v : E) : Q v=(L.symm v).2 := actual_adapted_phase_projection_jet q hq p v
  have hOrb (a : D) : actualNativePhaseOrbitJet Ψ p a=L (a,0) :=
    actual_adapted_phase_unit_orbit_jet q hq hmul x a
  let P : U→ₗ[ℝ]K := (Q.toLinearMap.comp U.subtype).codRestrict K (fun u=>by
    change Jm (Q u.val)=0
    rw [←ContinuousLinearMap.comp_apply,←hJ]
    exact u.property)
  have hV : V=P.ker := by
    ext u
    rw [actual_native_phase_vertical_jet_mem Ψ w f hHam p u]
    constructor
    · rintro ⟨a, ha⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change Q u.val=0
      rw [←ha,hOrb,hQ,L.symm_apply_apply]
    · intro hu
      have hu₀ : Q u.val=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
      have hz : (L.symm u.val).2=0 := (hQ u.val).symm.trans hu₀
      refine ⟨(L.symm u.val).1,?_⟩
      rw [hOrb]
      have hPair : ((L.symm u.val).1,(0:B))=L.symm u.val := Prod.ext rfl hz.symm
      exact (congrArg L hPair).trans (L.apply_symm_apply u.val)
  have hP : Surjective P := by
    intro k
    have hQk : Q (L (0,k.val))=k.val := by rw [hQ,L.symm_apply_apply]
    have hUk : L (0,k.val)∈U := by
      change J (L (0,k.val))=0
      rw [hJ,ContinuousLinearMap.comp_apply,hQk]
      exact k.property
    refine ⟨⟨L (0,k.val),hUk⟩,Subtype.ext hQk⟩
  let e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K :=
    (Submodule.quotEquivOfEq V P.ker hV).trans (P.quotKerEquivOfSurjective hP)
  exact ⟨e,fun _=>rfl⟩

#print axioms actual_adapted_phase_level_tangent_quotient
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
