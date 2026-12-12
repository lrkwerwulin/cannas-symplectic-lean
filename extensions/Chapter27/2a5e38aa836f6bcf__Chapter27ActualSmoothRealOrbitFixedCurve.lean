import CannasHarness.Chapter27ActualClosureTorusNativeGenerator
import CannasHarness.Chapter27NativeCriticalFixedCircle

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRealClosureCritical
open Ch27ClosedLiftLattice Ch27GeneralConvexity Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold

section GeneralOrbit
variable {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- For any ACTUAL smooth real one-parameter action curve, a zero
initial orbit jet implies that every actual real time fixes the
original point. This is an all-time equation, not a claimed local
infinitesimal stabilizer equivalence by mere continuity. -/
theorem actual_smooth_one_parameter_orbit_fixed_of_zero_jet
    (ψ : SmoothAction D G E M) (p : M) (γ : ℝ → G)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ γ) (hγ₀ : γ 0=1)
    (hγAdd : ∀ t s : ℝ, γ (t+s)=γ t*γ s)
    (hD₀ : (show ℝ →L[ℝ] E from
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => ψ.action (γ t) p) 0) (1 : ℝ)=0) :
    ∀ t : ℝ, ψ.action (γ t) p=p := by
  let O : G → M := fun z => ψ.action z p
  let c : ℝ → M := O ∘ γ
  have hO : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c := hO.comp hγ
  let Dc (t : ℝ) : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t
  have hcD0 : Dc 0=0 := by
    apply ContinuousLinearMap.ext
    intro s
    change Dc 0 s=0
    have hs := congrArg (fun y : E => s • y) (show Dc 0 1=0 from hD₀)
    simpa only [← map_smul,smul_eq_mul,mul_one,smul_zero] using hs
  have hcAll (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t=0 := by
    let B : M → M := fun q => ψ.action (γ t) q
    let S : ℝ → ℝ := fun s => t+s
    have hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ B :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hS : HasFDerivAt S (ContinuousLinearMap.id ℝ ℝ) 0 := by
      change HasFDerivAt ((fun _ : ℝ => t) + id) (ContinuousLinearMap.id ℝ ℝ) 0
      simpa only [zero_add] using
        (hasFDerivAt_const (𝕜 := ℝ) t (0 : ℝ)).add (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
    have he : c ∘ S = B ∘ c := by
      funext s
      change ψ.action (γ (t+s)) p=ψ.action (γ t) (ψ.action (γ s) p)
      rw [hγAdd,ψ.mul]
    let DS : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) S 0
    let DB : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) B (c 0)
    have hLeft : (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (c ∘ S) 0) =
        (Dc (S 0)).comp DS :=
      mfderiv_comp (0 : ℝ) (hc.mdifferentiableAt (x := S 0) (by simp))
        hS.hasMFDerivAt.mdifferentiableAt
    have hRight : (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (B ∘ c) 0) =
        DB.comp (Dc 0) :=
      mfderiv_comp (0 : ℝ) (hB.mdifferentiableAt (x := c 0) (by simp))
        (hc.mdifferentiableAt (by simp))
    have hS0 : S 0=t := add_zero _
    have hDS : DS=ContinuousLinearMap.id ℝ ℝ := hS.hasMFDerivAt.mfderiv
    rw [hS0,hDS,ContinuousLinearMap.comp_id] at hLeft
    rw [hcD0,ContinuousLinearMap.comp_zero] at hRight
    rw [he] at hLeft
    exact hLeft.symm.trans hRight
  have hc0 : c 0=p := by change ψ.action (γ 0) p=p; rw [hγ₀,ψ.one]
  have hconst := native_zero_derivative_locallyConstant c hc hcAll
  intro t
  exact (hconst.apply_eq_of_preconnectedSpace t (0 : ℝ)).trans hc0
end GeneralOrbit

section NativeTorus
variable {I E M : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The original torus line curve through identity has the exact
native orbit derivative given by the unchanged periodization jet. -/
theorem actual_native_torus_real_orbit_identity_jet :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (p : M) (x : I → ℝ),
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => ψ.action (actualTorusPeriodization (t • x)) p) 0) (1 : ℝ) =
          ψ.fundamental (actualNativePeriodizationJet x) p := by
  letI := standardCircleProductChartedSpace I
  intro ψ p x
  let L : ℝ →L[ℝ] (I → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  let F : (I → ℝ) → (I → Circle) := actualTorusPeriodization
  let γ : ℝ → (I → Circle) := F ∘ L
  let O : (I → Circle) → M := fun z => ψ.action z p
  let c : ℝ → M := O ∘ γ
  have hF : ContMDiff 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) ∞ F :=
    actualTorusPeriodization_contMDiff
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) ∞ γ :=
    hF.comp L.contDiff.contMDiff
  have hO : ContMDiff 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ₀ : γ 0=1 := by change F (L 0)=1; rw [map_zero]; exact actualTorusPeriodization_zero
  let Dγ : ℝ →L[ℝ] CircleProductModel I := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) γ 0
  let DF (y : I → ℝ) : (I → ℝ) →L[ℝ] CircleProductModel I :=
    mfderiv 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) F y
  let DL : ℝ →L[ℝ] (I → ℝ) := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,I → ℝ) L 0
  have hDL : DL=L := L.hasFDerivAt.hasMFDerivAt.mfderiv
  have hF₀ : DF (L 0)=(actualNativePeriodizationJet (I := I)) := congrArg DF (map_zero L)
  have hDγ : Dγ = (DF (L 0)).comp DL :=
    mfderiv_comp (0 : ℝ) (hF.mdifferentiableAt (x := L 0) (by simp))
      L.differentiableAt.mdifferentiableAt
  rw [hF₀,hDL] at hDγ
  have hDγ1 : Dγ 1=actualNativePeriodizationJet x := by
    rw [hDγ]
    change actualNativePeriodizationJet ((1 : ℝ) • x)=actualNativePeriodizationJet x
    rw [one_smul]
  let DO (z : I → Circle) : CircleProductModel I →L[ℝ] E :=
    mfderiv 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,E) O z
  let Dc : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0
  have hChain : Dc = (DO (γ 0)).comp Dγ :=
    mfderiv_comp 0 (hO.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  have hPoint : DO (γ 0)=DO 1 := congrArg DO hγ₀
  change Dc 1=DO 1 (actualNativePeriodizationJet x)
  calc
    Dc 1 = DO (γ 0) (Dγ 1) := congrArg (fun T : ℝ →L[ℝ] E => T 1) hChain
    _ = _ := by rw [hPoint,hDγ1]

/-- Exact original scalar-flow equivalence. It includes the zero
direction and supplies the whole fixing trajectory needed to pass
to its literal compact closure, not merely an existential circle. -/
theorem actual_native_real_torus_curve_fixed_iff :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (p : M) (x : I → ℝ),
      ψ.fundamental (actualNativePeriodizationJet x) p=0 ↔
        ∀ t : ℝ, ψ.action (actualTorusPeriodization (t • x)) p=p := by
  letI := standardCircleProductChartedSpace I
  intro ψ p x
  constructor
  · intro h
    let L : ℝ →L[ℝ] (I → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
    let γ : ℝ → (I → Circle) := actualTorusPeriodization ∘ L
    have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) ∞ γ :=
      actualTorusPeriodization_contMDiff.comp L.contDiff.contMDiff
    have hγ₀ : γ 0=1 := by change actualTorusPeriodization (L 0)=1; rw [map_zero]; exact actualTorusPeriodization_zero
    have hγAdd (t s : ℝ) : γ (t+s)=γ t*γ s := by
      change actualTorusPeriodization (L (t+s)) =
        actualTorusPeriodization (L t)*actualTorusPeriodization (L s)
      rw [map_add,actualTorusPeriodization_add]
    have hD := (actual_native_torus_real_orbit_identity_jet ψ p x).trans h
    exact actual_smooth_one_parameter_orbit_fixed_of_zero_jet ψ p γ hγ hγ₀ hγAdd hD
  · intro h
    have he : (fun t : ℝ => ψ.action (actualTorusPeriodization (t • x)) p) = fun _ => p :=
      funext h
    have hD := actual_native_torus_real_orbit_identity_jet ψ p x
    rw [he] at hD
    let Z : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun _ : ℝ => p) 0
    have hZ : Z=0 := mfderiv_const
    have hz1 : Z (1 : ℝ)=0 := by rw [hZ]; rfl
    exact hD.symm.trans hz1
end NativeTorus

#print axioms actual_smooth_one_parameter_orbit_fixed_of_zero_jet
#print axioms actual_native_torus_real_orbit_identity_jet
#print axioms actual_native_real_torus_curve_fixed_iff
end CannasHarness.Smooth.Ch27ActualRealClosureCritical
