import CannasHarness.Chapter27ActualNativePeriodizationJet
import CannasHarness.Chapter27NativeCriticalFixedCircle

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27NativeMomentRegularity
open Ch27ClosedLiftLattice Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type*} [Fintype I]
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A nonzero native infinitesimal stabilizer direction forces the
ORIGINAL stabilizer subgroup to be nondiscrete in its inherited
topology. Realize the direction by the actual periodization jet;
the actual orbit curve's zero derivative propagates via the true
group/action law, so the entire NONCONSTANT torus curve fixes p. -/
theorem actual_native_nonzero_infinitesimal_stabilizer_nondiscrete :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M) (p : M)
      (v : CircleProductModel I),
      v≠0 → ψ.fundamental v p=0 → ¬DiscreteTopology (ψ.stabilizer p) := by
  letI := standardCircleProductChartedSpace I
  intro ψ p v hv hFix
  obtain ⟨x,hx⟩ := (actual_native_periodization_jet_bijective (I := I)).2 v
  have hx0 : x≠0 := by
    intro h0
    apply hv
    simpa [h0] using hx.symm
  let L : ℝ →L[ℝ] (I → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  let F : (I → ℝ) → (I → Circle) := actualTorusPeriodization
  let γ : ℝ → (I → Circle) := F ∘ L
  let O : (I → Circle) → M := fun z => ψ.action z p
  let c : ℝ → M := O ∘ γ
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) ∞ γ :=
    actualTorusPeriodization_contMDiff.comp L.contDiff.contMDiff
  have hO : ContMDiff 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c := hO.comp hγ
  have hγ₀ : γ 0=1 := by change F (L 0)=1; rw [map_zero]; exact actualTorusPeriodization_zero
  have hγAdd (t s : ℝ) : γ (t+s)=γ t*γ s := by
    change F (L (t+s))=F (L t)*F (L s)
    rw [map_add]
    exact actualTorusPeriodization_add _ _
  have hγD : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) γ 0 =
      (actualNativePeriodizationJet (I := I)).comp L := by
    have hLdiff : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,I → ℝ) L 0 :=
      L.differentiableAt.mdifferentiableAt
    have hh := mfderiv_comp (0 : ℝ)
      (actualTorusPeriodization_contMDiff.mdifferentiableAt (x := L 0) (by simp))
      hLdiff
    rw [map_zero] at hh
    have hL : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,I → ℝ) L 0=L :=
      L.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hL] at hh
    exact hh
  have hγD1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) γ 0 (1 : ℝ)=v := by
    rw [hγD]
    change actualNativePeriodizationJet ((1 : ℝ) • x)=v
    rwa [one_smul]
  let Dc (t : ℝ) : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t
  have hcD : Dc 0 (1 : ℝ)=0 := by
    let DO (z : I → Circle) : CircleProductModel I →L[ℝ] E :=
      mfderiv 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,E) O z
    let Dγ : ℝ →L[ℝ] CircleProductModel I := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleProductModel I) γ 0
    have hChain : Dc 0 = (DO (γ 0)).comp Dγ :=
      mfderiv_comp 0 (hO.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    have hPoint : DO (γ 0)=DO 1 := congrArg DO hγ₀
    have hV : Dγ 1=v := hγD1
    calc
      Dc 0 1 = DO (γ 0) (Dγ 1) := congrArg (fun T : ℝ →L[ℝ] E => T 1) hChain
      _ = DO 1 v := by rw [hPoint,hV]
      _ = 0 := hFix
  have hcD0 : Dc 0=0 := by
    apply ContinuousLinearMap.ext
    intro s
    change Dc 0 s=0
    have hs := congrArg (fun y : E => s • y) hcD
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
  have c0 : c 0=p := by change ψ.action (γ 0) p=p; rw [hγ₀,ψ.one]
  have hconst := native_zero_derivative_locallyConstant c hc hcAll
  have hIn (t : ℝ) : γ t∈ψ.stabilizer p := by
    change c t=p
    exact (hconst.apply_eq_of_preconnectedSpace t (0 : ℝ)).trans c0
  have hJ : ∃ j, x j≠0 := by
    by_contra! h
    exact hx0 (funext h)
  obtain ⟨j,hj⟩ := hJ
  let t := (1/2 : ℝ)/(x j)
  have hNontriv : γ t≠1 := by
    intro he
    have hi := congrFun he j
    change Circle.exp (2*Real.pi*(t*x j))=1 at hi
    have ha : 2*Real.pi*(t*x j)=Real.pi := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ hj]
      ring
    rw [ha] at hi
    exact Circle.exp_pi_ne_one hi
  intro hDisc
  letI : DiscreteTopology (ψ.stabilizer p) := hDisc
  let K (t : ℝ) : ψ.stabilizer p := ⟨γ t,hIn t⟩
  have hK : Continuous K := hγ.continuous.subtype_mk _
  have hSub := (isPreconnected_range hK).subsingleton
  have hEq := hSub (mem_range_self t) (mem_range_self (0 : ℝ))
  have ht : γ t=γ 0 := congrArg Subtype.val hEq
  exact hNontriv (ht.trans hγ₀)

/-- Actual nonzero infinitesimal stabilization supplies a nonzero
genuine integer-parametrized circle that fixes the original point,
using the exact elementary closed subgroup theorem. -/
theorem actual_native_nonzero_infinitesimal_stabilizer_integer_circle [T2Space M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M) (p : M)
      (v : CircleProductModel I),
      v≠0 → ψ.fundamental v p=0 →
      ∃ k : I → ℤ, k≠0 ∧ ∀ z : Circle, ψ.action (fun i => z^(k i)) p=p := by
  letI := standardCircleProductChartedSpace I
  intro ψ p v hv hFix
  have hO : Continuous (fun z => ψ.action z p) :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  have hH : IsClosed (ψ.stabilizer p : Set (I → Circle)) :=
    isClosed_eq hO continuous_const
  exact actual_closed_nondiscrete_torus_subgroup_contains_integer_circle (ψ.stabilizer p) hH
    (actual_native_nonzero_infinitesimal_stabilizer_nondiscrete ψ p v hv hFix)

#print axioms actual_native_nonzero_infinitesimal_stabilizer_nondiscrete
#print axioms actual_native_nonzero_infinitesimal_stabilizer_integer_circle
end CannasHarness.Smooth.Ch27NativeMomentRegularity
