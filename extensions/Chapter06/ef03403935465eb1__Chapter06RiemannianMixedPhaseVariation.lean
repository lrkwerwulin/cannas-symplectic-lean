import CannasHarness.Chapter06RiemannianGeodesicVariation

/-! Mixed differentiation with arbitrary simultaneous variation of the
base point and initial velocity of the actual geodesic. This is the
input for endpoint-constrained first variation. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

def phaseDirection (w : E × E) : GeoParam E := (0,w)
def SprayFlowGerm.phasePositionVariation (A : SprayFlowGerm U g x) (p : GeoParam E) (w : E × E) : E :=
  fderiv ℝ A.position p (phaseDirection w)
def SprayFlowGerm.phaseVelocityVariation (A : SprayFlowGerm U g x) (p : GeoParam E) (w : E × E) : E :=
  fderiv ℝ A.speed p (phaseDirection w)

theorem phaseLine_deriv (t : ℝ) (z w : E × E) :
    HasDerivAt (fun s : ℝ => (t,z+s • w)) (phaseDirection w) 0 := by
  have hw : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  exact (hasDerivAt_const 0 t).prodMk (hw.const_add z)

theorem SprayFlowGerm.phasePositionVariation_line (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E × E) :
    HasDerivAt (fun s : ℝ => A.position (p.1,p.2+s • w)) (A.phasePositionVariation p w) 0 := by
  have ht : IsOpen (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := isOpen_Ioo.prod A.unitDomain_open
  have hd := (A.position_smooth.contDiffAt (ht.mem_nhds hp)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (phaseLine_deriv p.1 p.2 w) (by simp)

theorem SprayFlowGerm.phaseVelocityVariation_line (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E × E) :
    HasDerivAt (fun s : ℝ => A.speed (p.1,p.2+s • w)) (A.phaseVelocityVariation p w) 0 := by
  have ht : IsOpen (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := isOpen_Ioo.prod A.unitDomain_open
  have hd := (A.speed_smooth.contDiffAt (ht.mem_nhds hp)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (phaseLine_deriv p.1 p.2 w) (by simp)

/-- Genuine Hessian interchange for arbitrary initial phase directions,
not only the fixed-start direction of Gauss's lemma. -/
theorem SprayFlowGerm.phasePositionVariation_time (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E × E) :
    HasDerivAt (fun s => A.phasePositionVariation (s,p.2) w) (A.phaseVelocityVariation p w) p.1 := by
  let T := Ioo (-2:ℝ) 2 ×ˢ A.unitDomain
  have hT : IsOpen T := isOpen_Ioo.prod A.unitDomain_open
  let d := timeDirection (E := E)
  let υ := phaseDirection w
  let F := A.position
  have hF : ContDiffAt ℝ ∞ F p := A.position_smooth.contDiffAt (hT.mem_nhds hp)
  have hF' := ((A.position_smooth.fderiv_of_isOpen hT (show ∞+1 ≤ (∞ : ℕ∞ω) by simp)).contDiffAt
      (hT.mem_nhds hp)).differentiableAt (by simp)
  let Ld : (GeoParam E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E d
  let Lυ : (GeoParam E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E υ
  have hEq : Ld ∘ fderiv ℝ F =ᶠ[𝓝 p] A.speed := by
    filter_upwards [hT.mem_nhds hp] with q hq
    exact A.fderiv_position_time hq
  have hf := (Ld.hasFDerivAt.comp p hF'.hasFDerivAt).fderiv
  rw [hEq.fderiv_eq] at hf
  have hfυ := congrArg (fun L : GeoParam E →L[ℝ] E => L υ) hf
  have hle : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hs := (hF.of_le hle).isSymmSndFDerivAt (by simp)
  have hU := (Lυ.hasFDerivAt.comp p hF'.hasFDerivAt).comp_hasDerivAt p.1 (timeLine_deriv p.2 p.1)
  change HasDerivAt (fun s => A.phasePositionVariation (s,p.2) w)
    (fderiv ℝ (fderiv ℝ F) p d υ) p.1 at hU
  rw [hs.eq d υ] at hU
  change fderiv ℝ A.speed p υ = fderiv ℝ (fderiv ℝ F) p υ d at hfυ
  rw [← hfυ] at hU
  exact hU

theorem SprayFlowGerm.phasePositionVariation_initial (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) (w : E × E) : A.phasePositionVariation (0,z) w = w.1 := by
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hD := A.phasePositionVariation_line (p := (0,z)) ⟨h0,hz⟩ w
  let R : ℝ → E × E := fun s => z+s • w
  have hR : HasDerivAt R w 0 := (phaseLine_deriv 0 z w).snd
  have hz0 : R 0 = z := by simp [R]
  have hE : (fun s => A.position (0,R s)) =ᶠ[𝓝 (0:ℝ)] (fun s => (R s).1) := by
    filter_upwards [hR.continuousAt.preimage_mem_nhds (hz0.symm ▸ A.unitDomain_open.mem_nhds hz)] with s hs
    exact congrArg Prod.fst (A.unitPhase_initial hs)
  exact (hD.congr_of_eventuallyEq hE.symm).unique hR.fst

theorem SprayFlowGerm.phasePositionVariation_endpoint (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) (w : E × E) :
    A.phasePositionVariation (1,z) w = fderiv ℝ A.exp z w := by
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hD := A.phasePositionVariation_line (p := (1,z)) ⟨h1,hz⟩ w
  have hQ : HasDerivAt (fun s : ℝ => z+s • w) w 0 := (phaseLine_deriv 1 z w).snd
  have hF := ((A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact hD.unique (hF.comp_hasDerivAt_of_eq 0 hQ (by simp))

#print axioms SprayFlowGerm.phasePositionVariation_time
#print axioms SprayFlowGerm.phasePositionVariation_initial
#print axioms SprayFlowGerm.phasePositionVariation_endpoint
end CannasHarness.Smooth.Ch06RiemannianCoordinates
