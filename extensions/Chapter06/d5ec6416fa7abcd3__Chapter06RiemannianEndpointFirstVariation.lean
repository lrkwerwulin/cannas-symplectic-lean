import CannasHarness.Chapter06RiemannianMixedPhaseVariation

/-! Full first variation of the actual phase energy, including both
moving endpoints. No first-variation, Jacobi-field, or geodesic
minimality hypothesis is inserted. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

def phaseEnergy (g : E → Gram E) (z : E × E) : ℝ := g z.1 z.2 z.2

theorem phaseEnergy_smooth (h : IsSmoothChartMetric U g) :
    ContDiffOn ℝ ∞ (phaseEnergy g) (U ×ˢ (univ : Set E)) :=
  ((h.smooth.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_snd).clm_apply contDiffOn_snd

theorem phaseEnergy_derivable (h : IsSmoothChartMetric U g) {z : E × E} (hz : z.1 ∈ U) :
    HasFDerivAt (phaseEnergy g) (fderiv ℝ (phaseEnergy g) z) z := by
  apply DifferentiableAt.hasFDerivAt
  exact ((phaseEnergy_smooth h).contDiffAt
    ((h.open_target.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩)).differentiableAt (by simp)

variable [FiniteDimensional ℝ E]

theorem SprayFlowGerm.energy_phaseVariation (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {p : GeoParam E} (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E × E) :
    fderiv ℝ g (A.position p) (A.phasePositionVariation p w) (A.speed p) (A.speed p) +
      2 * g (A.position p) (A.speed p) (A.phaseVelocityVariation p w) =
      fderiv ℝ (phaseEnergy g) p.2 w := by
  let V : ℝ → GeoParam E := fun s => (p.1,p.2+s • w)
  let q := A.position p
  let v := A.speed p
  let Y := A.phasePositionVariation p w
  let W := A.phaseVelocityVariation p w
  have hq : q ∈ U := A.unitPhase_stays hp.2 hp.1
  have ha : HasDerivAt (A.position ∘ V) Y 0 := A.phasePositionVariation_line hp w
  have hv : HasDerivAt (A.speed ∘ V) W 0 := A.phaseVelocityVariation_line hp w
  have hV0 : V 0 = p := by simp [V]
  have hG : HasFDerivAt g (fderiv ℝ g q) q :=
    ((h.smooth.contDiffAt (h.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hY := hG.comp_hasDerivAt_of_eq 0 ha (show q = (A.position ∘ V) 0 from (congrArg A.position hV0).symm)
  have hYa : HasDerivAt (fun s => g (A.position (V s)) (A.speed (V s)))
      ((fderiv ℝ g q Y) v + g q W) 0 := by
    simpa only [Function.comp_apply,hV0] using hY.clm_apply hv
  have hYb : HasDerivAt (fun s => g (A.position (V s)) (A.speed (V s)) (A.speed (V s)))
      ((fderiv ℝ g q Y v + g q W) v + g q v W) 0 := by
    simpa only [Function.comp_apply,hV0] using hYa.clm_apply hv
  let b : ℝ → E × E := fun s => p.2+s • w
  have hb : HasDerivAt b w 0 := (phaseLine_deriv p.1 p.2 w).snd
  have hb0 : b 0 = p.2 := by simp [b]
  have hp0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hq0 : p.2.1 ∈ U := by
    simpa only [A.unitPhase_initial hp.2] using A.unitPhase_stays hp.2 hp0
  have hd : HasDerivAt (fun s => phaseEnergy g (b s)) (fderiv ℝ (phaseEnergy g) p.2 w) 0 :=
    (phaseEnergy_derivable h hq0).comp_hasDerivAt_of_eq 0 hb hb0.symm
  have hNear :
      (fun s => g (A.position (V s)) (A.speed (V s)) (A.speed (V s))) =ᶠ[𝓝 (0:ℝ)]
        (fun s => phaseEnergy g (b s)) := by
    filter_upwards [hb.continuousAt.preimage_mem_nhds
      (hb0.symm ▸ A.unitDomain_open.mem_nhds hp.2)] with s hs
    exact A.unitPhase_energy h hs hp.1
  have hEq := (hYb.congr_of_eventuallyEq hNear.symm).unique hd
  simp only [add_apply] at hEq
  rw [h.symmetric q hq W v] at hEq
  linarith

theorem SprayFlowGerm.phasePairing_derivative (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {p : GeoParam E} (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E × E) :
    HasDerivAt
      (fun s => g (A.position (s,p.2)) (A.speed (s,p.2)) (A.phasePositionVariation (s,p.2) w))
      (fderiv ℝ (phaseEnergy g) p.2 w / 2) p.1 := by
  let q := A.position p
  let v := A.speed p
  let Y := A.phasePositionVariation p w
  let W := A.phaseVelocityVariation p w
  let a := christoffel g q v v
  have hq : q ∈ U := A.unitPhase_stays hp.2 hp.1
  have hda : HasDerivAt (fun s => A.position (s,p.2)) v p.1 := (A.unitPhase_solves hp.2 hp.1).fst
  have hdv : HasDerivAt (fun s => A.speed (s,p.2)) (-a) p.1 := (A.unitPhase_solves hp.2 hp.1).snd
  have hdY : HasDerivAt (fun s => A.phasePositionVariation (s,p.2) w) W p.1 :=
    A.phasePositionVariation_time hp w
  have hg : HasFDerivAt g (fderiv ℝ g q) q :=
    ((h.smooth.contDiffAt (h.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h2 := hg.comp_hasDerivAt p.1 hda
  have h3 : HasDerivAt (fun s => g (A.position (s,p.2)) (A.speed (s,p.2)))
      (fderiv ℝ g q v v + g q (-a)) p.1 := h2.clm_apply hdv
  have h4 : HasDerivAt
      (fun s => g (A.position (s,p.2)) (A.speed (s,p.2)) (A.phasePositionVariation (s,p.2) w))
      ((fderiv ℝ g q v v + g q (-a)) Y + g q v W) p.1 := h3.clm_apply hdY
  have hvY := christoffel_metric h hq v v Y
  have hYv := christoffel_koszul h hq v Y v
  rw [metricDerivative_symmetric h hq v Y v] at hYv
  have hEnergy := A.energy_phaseVariation h hp w
  have hValue : (fderiv ℝ g q v v + g q (-a)) Y + g q v W = fderiv ℝ (phaseEnergy g) p.2 w / 2 := by
    simp only [add_apply,map_neg,neg_apply]
    rw [hvY,h.symmetric q hq v (christoffel g q v Y),hYv]
    change fderiv ℝ g q Y v v + 2 * g q v W = fderiv ℝ (phaseEnergy g) p.2 w at hEnergy
    dsimp [a]
    linarith
  rwa [hValue] at h4

theorem SprayFlowGerm.phasePairing (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) (w : E × E) :
    g (A.position (t,z)) (A.speed (t,z)) (A.phasePositionVariation (t,z) w) =
      g z.1 z.2 w.1 + t * (fderiv ℝ (phaseEnergy g) z w / 2) := by
  let j : ℝ → ℝ := fun s => g (A.position (s,z)) (A.speed (s,z)) (A.phasePositionVariation (s,z) w)
  let b := fderiv ℝ (phaseEnergy g) z w / 2
  let f : ℝ → ℝ := fun s => j s - s*b
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hd (s : ℝ) (hs : s ∈ Ioo (-2:ℝ) 2) : HasDerivAt f 0 s := by
    have hF := A.phasePairing_derivative h (p := (s,z)) ⟨hs,hz⟩ w
    have hL : HasDerivAt (fun u : ℝ => u*b) b s := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const b
    have hh := hF.sub hL
    change HasDerivAt f (b-b) s at hh
    rwa [sub_self] at hh
  have hC := (convex_Ioo (-2:ℝ) 2).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [((hd s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)]
      ext; simp) ht h0
  change j t - t*b = j 0 - 0*b at hC
  have hj0 : j 0 = g z.1 z.2 w.1 := by
    unfold j
    rw [A.phasePositionVariation_initial hz]
    change g (A.unitPhase (0,z)).1 (A.unitPhase (0,z)).2 w.1 = g z.1 z.2 w.1
    rw [A.unitPhase_initial hz]
  rw [hj0,zero_mul,sub_zero] at hC
  exact sub_eq_iff_eq_add.mp hC

/-- Full endpoint first variation of the genuine geodesic energy.
The first term is the terminal boundary term; the second is the
initial boundary term for a moving base. -/
theorem SprayFlowGerm.energy_endpoint_first_variation (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain) (w : E × E) :
    fderiv ℝ (phaseEnergy g) z w =
      2 * (g (A.exp z) (A.speed (1,z)) (fderiv ℝ A.exp z w) - g z.1 z.2 w.1) := by
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have he := A.phasePairing h hz h1 w
  rw [A.phasePositionVariation_endpoint hz,one_mul] at he
  change g (A.exp z) (A.speed (1,z)) (fderiv ℝ A.exp z w) =
    g z.1 z.2 w.1 + fderiv ℝ (phaseEnergy g) z w / 2 at he
  linarith

#print axioms SprayFlowGerm.energy_phaseVariation
#print axioms SprayFlowGerm.phasePairing_derivative
#print axioms SprayFlowGerm.energy_endpoint_first_variation
end CannasHarness.Smooth.Ch06RiemannianCoordinates
