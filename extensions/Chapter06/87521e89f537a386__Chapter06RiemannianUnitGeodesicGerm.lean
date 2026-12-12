import CannasHarness.Chapter06RiemannianGeodesicLocalFlow

/-! The standard time-one exponential germ is obtained by genuine
reparametrization of the short Picard flow, not by assuming
existence over [0,1] or inserting the endpoint map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

def SprayFlowGerm.clock (A : SprayFlowGerm U g x) : ℝ := A.radius / 2

theorem SprayFlowGerm.clock_pos (A : SprayFlowGerm U g x) : 0 < A.clock := half_pos A.radius_pos

theorem SprayFlowGerm.clock_mem (A : SprayFlowGerm U g x) : A.clock ∈ Ioo (-A.radius) A.radius := by
  change -A.radius < A.radius/2 ∧ A.radius/2 < A.radius
  constructor <;> linarith [A.radius_pos]

def SprayFlowGerm.unitDomain (A : SprayFlowGerm U g x) :=
  (scalePhase (E := E) A.clock⁻¹) ⁻¹' ball (x,0) A.radius

theorem SprayFlowGerm.unitDomain_open (A : SprayFlowGerm U g x) : IsOpen A.unitDomain :=
  isOpen_ball.preimage (scalePhase A.clock⁻¹).continuous

theorem SprayFlowGerm.zero_in_unitDomain (A : SprayFlowGerm U g x) : (x,0) ∈ A.unitDomain := by
  change scalePhase A.clock⁻¹ (x,0) ∈ ball (x,0) A.radius
  rw [scalePhase_apply,smul_zero]
  exact mem_ball_self A.radius_pos

def SprayFlowGerm.unitPhase (A : SprayFlowGerm U g x) (z : ℝ × (E × E)) : E × E :=
  scalePhase A.clock (A.phase (A.clock * z.1,scalePhase A.clock⁻¹ z.2))

theorem SprayFlowGerm.clock_map (A : SprayFlowGerm U g x) {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    A.clock * t ∈ Ioo (-A.radius) A.radius := by
  have hC : A.clock * 2 = A.radius := by unfold SprayFlowGerm.clock; ring
  have hneg : A.clock * (-2) = -A.radius := by linarith
  exact ⟨hneg ▸ mul_lt_mul_of_pos_left ht.1 A.clock_pos, hC ▸ mul_lt_mul_of_pos_left ht.2 A.clock_pos⟩

theorem SprayFlowGerm.unitPhase_smooth (A : SprayFlowGerm U g x) :
    ContDiffOn ℝ ∞ A.unitPhase (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := by
  let Q : (ℝ × (E × E)) →L[ℝ] (ℝ × (E × E)) :=
    (A.clock • ContinuousLinearMap.id ℝ ℝ).prodMap (scalePhase A.clock⁻¹)
  have hs : MapsTo Q (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (Ioo (-A.radius) A.radius ×ˢ ball (x,0) A.radius) := by
    intro z hz
    exact ⟨A.clock_map hz.1,hz.2⟩
  exact (scalePhase A.clock).contDiff.comp_contDiffOn (A.smooth.comp Q.contDiff.contDiffOn hs)

theorem SprayFlowGerm.unitPhase_initial (A : SprayFlowGerm U g x) {z : E × E}
    (hz : z ∈ A.unitDomain) : A.unitPhase (0,z) = z := by
  unfold SprayFlowGerm.unitPhase
  change scalePhase A.clock (A.phase (A.clock * 0, scalePhase A.clock⁻¹ z)) = z
  rw [mul_zero,A.initial _ hz,scalePhase_inverse _ A.clock_pos.ne']

theorem SprayFlowGerm.unitPhase_stays (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) : (A.unitPhase (t,z)).1 ∈ U := by
  let q : ℝ × (E × E) := (A.clock * t,scalePhase A.clock⁻¹ z)
  have hq : q ∈ Ioo (-A.radius) A.radius ×ˢ ball (x,0) A.radius := ⟨A.clock_map ht,hz⟩
  have hX := A.domain_inside_chart (A.stays hq)
  exact hX.1

theorem SprayFlowGerm.unitPhase_solves (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (fun s => A.unitPhase (s,z)) (spray g (A.unitPhase (t,z))) t :=
  scaledCurve_solves A.clock t (A.solve _ hz _ (A.clock_map ht))

theorem SprayFlowGerm.unitPhase_energy [FiniteDimensional ℝ E] (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    g (A.unitPhase (t,z)).1 (A.unitPhase (t,z)).2 (A.unitPhase (t,z)).2 = g z.1 z.2 z.2 := by
  have eq := spray_energy_constant h (z := fun s => A.unitPhase (s,z))
    (fun _ hs => A.unitPhase_stays hz hs) (fun _ hs => A.unitPhase_solves hz hs) ht
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 from by constructor <;> norm_num)
  rw [A.unitPhase_initial hz] at eq
  exact eq

/-- The exact short fixed-time endpoint. -/
def SprayFlowGerm.shortExp (A : SprayFlowGerm U g x) (z : E × E) : E :=
  (A.phase (A.clock,z)).1

theorem SprayFlowGerm.shortExp_smooth (A : SprayFlowGerm U g x) :
    ContDiffOn ℝ ∞ A.shortExp (ball (x,0) A.radius) :=
  (A.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun z hz => show (A.clock,z) ∈ _ from ⟨A.clock_mem,hz⟩)).fst

/-- The exact time-one endpoint of the constructed geodesic. -/
def SprayFlowGerm.exp (A : SprayFlowGerm U g x) (z : E × E) : E :=
  (A.unitPhase (1,z)).1

theorem SprayFlowGerm.exp_smooth (A : SprayFlowGerm U g x) : ContDiffOn ℝ ∞ A.exp A.unitDomain := by
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  exact (A.unitPhase_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun z hz => show ((1:ℝ),z) ∈ _ from ⟨h1,hz⟩)).fst

theorem SprayFlowGerm.exp_zero (A : SprayFlowGerm U g x) {y : E} (hy : (y,0) ∈ A.unitDomain) :
    A.exp (y,0) = y := by
  have hY : (y,(0:E)) ∈ ball (x,0) A.radius := by
    simpa only [SprayFlowGerm.unitDomain, mem_preimage, scalePhase_apply,smul_zero] using hy
  have hh := congrArg Prod.fst (A.stationary hY A.clock_mem)
  simpa only [SprayFlowGerm.exp,SprayFlowGerm.unitPhase,scalePhase_apply,mul_one,smul_zero] using hh

#print axioms SprayFlowGerm.unitPhase_smooth
#print axioms SprayFlowGerm.unitPhase_solves
#print axioms SprayFlowGerm.unitPhase_energy
#print axioms SprayFlowGerm.exp_zero

end CannasHarness.Smooth.Ch06RiemannianCoordinates
