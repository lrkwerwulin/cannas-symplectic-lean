import CannasHarness.Chapter06RiemannianGaussPairing

/-! The actual Gauss lemma for the actual time-one exponential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

theorem SprayFlowGerm.unitDomain_scale (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) {a : ℝ} (ha : |a| ≤ 1) :
    scalePhase a z ∈ A.unitDomain := by
  change scalePhase A.clock⁻¹ (scalePhase a z) ∈ ball (x,(0:E)) A.radius
  have hComm : scalePhase A.clock⁻¹ (scalePhase a z) = scalePhase a (scalePhase A.clock⁻¹ z) := by
    simp only [scalePhase_apply,smul_smul,mul_comm]
  rw [hComm]
  exact scalePhase_mem_ball a ha hz

theorem SprayFlowGerm.exp_scale (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) {a : ℝ} (ha : |a| ≤ 1) :
    A.exp (scalePhase a z) = A.position (a,z) := by
  have hComm : scalePhase A.clock⁻¹ (scalePhase a z) = scalePhase a (scalePhase A.clock⁻¹ z) := by
    simp only [scalePhase_apply,smul_smul,mul_comm]
  have he := congrArg Prod.fst (A.rescale (z := scalePhase A.clock⁻¹ z) hz a ha A.clock_mem)
  change (A.phase (A.clock,scalePhase a (scalePhase A.clock⁻¹ z))).1 =
    (A.phase (a*A.clock,scalePhase A.clock⁻¹ z)).1 at he
  change (A.phase (A.clock * 1,scalePhase A.clock⁻¹ (scalePhase a z))).1 =
    (A.phase (A.clock * a,scalePhase A.clock⁻¹ z)).1
  rw [mul_one,hComm,mul_comm A.clock a]
  exact he

theorem SprayFlowGerm.exp_radial_velocity (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) :
    fderiv ℝ A.exp z (0,z.2) = A.speed (1,z) := by
  let b : ℝ → E × E := fun s => (z.1,s • z.2)
  have hb : HasDerivAt b (0,z.2) 1 := by
    have hh : HasDerivAt (fun s : ℝ => s • z.2) z.2 1 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (1:ℝ)).smul_const z.2
    exact (hasDerivAt_const 1 z.1).prodMk hh
  have hb1 : b 1 = z := by simp [b]
  have hd : DifferentiableAt ℝ A.exp z :=
    (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hA := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hb hb1.symm
  have ht : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hc : HasDerivAt (fun s => A.position (s,z)) (A.speed (1,z)) 1 :=
    (A.unitPhase_solves hz ht).fst
  have hBc : EqOn (A.exp ∘ b) (fun s => A.position (s,z)) (Icc (-1:ℝ) 1) :=
    fun _ hs => A.exp_scale hz (abs_le.mpr hs)
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hU := uniqueDiffOn_Icc (show (-1:ℝ)<1 by norm_num) 1 h1
  have heq := hc.hasDerivWithinAt.congr (fun _ hs => hBc hs) (hBc h1)
  exact (hA.hasDerivWithinAt.derivWithin hU).symm.trans (heq.derivWithin hU)

theorem SprayFlowGerm.exp_velocity_variation (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) (w : E) :
    fderiv ℝ A.exp z (0,w) = A.spatialVariation (1,z) w := by
  let Y : ℝ → E × E := fun s => (z.1,z.2+s • w)
  have hY : HasDerivAt Y (0,w) 0 := (velocityLine_deriv 1 z w).snd
  have hY0 : Y 0 = z := by simp [Y]
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hp : ((1:ℝ),z) ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain := ⟨h1,hz⟩
  have hd : DifferentiableAt ℝ A.exp z :=
    (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hA := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY0.symm
  exact hA.unique (A.fderiv_position_variation hp w)

/-- Exact Gauss lemma on the actual open domain of the time-one
exponential. It applies to each radial velocity v and every w. -/
theorem SprayFlowGerm.gauss_lemma [FiniteDimensional ℝ E] (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain) (w : E) :
    g (A.exp z) (fderiv ℝ A.exp z (0,z.2)) (fderiv ℝ A.exp z (0,w)) = g z.1 z.2 w := by
  have ht : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hPair := A.gauss_pairing h hz ht w
  rw [A.exp_radial_velocity hz,A.exp_velocity_variation hz]
  simpa only [SprayFlowGerm.position,SprayFlowGerm.exp,one_mul] using hPair

#print axioms SprayFlowGerm.exp_scale
#print axioms SprayFlowGerm.exp_radial_velocity
#print axioms SprayFlowGerm.gauss_lemma
end CannasHarness.Smooth.Ch06RiemannianCoordinates
