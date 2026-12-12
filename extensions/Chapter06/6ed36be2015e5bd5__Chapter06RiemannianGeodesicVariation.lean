import CannasHarness.Chapter06RiemannianUnitGeodesicGerm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Mixed differentiation of the actual two-variable geodesic family.
No Jacobi field, compatibility condition, or interchange lemma is passed in. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}
abbrev GeoParam (E : Type*) := ℝ × (E × E)
def timeDirection : GeoParam E := (1,(0,0))
def velocityDirection (w : E) : GeoParam E := (0,(0,w))

def SprayFlowGerm.position (A : SprayFlowGerm U g x) (p : GeoParam E) : E := (A.unitPhase p).1
def SprayFlowGerm.speed (A : SprayFlowGerm U g x) (p : GeoParam E) : E := (A.unitPhase p).2
def SprayFlowGerm.spatialVariation (A : SprayFlowGerm U g x) (p : GeoParam E) (w : E) : E :=
  fderiv ℝ A.position p (velocityDirection w)
def SprayFlowGerm.speedVariation (A : SprayFlowGerm U g x) (p : GeoParam E) (w : E) : E :=
  fderiv ℝ A.speed p (velocityDirection w)

theorem SprayFlowGerm.position_smooth (A : SprayFlowGerm U g x) :
    ContDiffOn ℝ ∞ A.position (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := A.unitPhase_smooth.fst

theorem SprayFlowGerm.speed_smooth (A : SprayFlowGerm U g x) :
    ContDiffOn ℝ ∞ A.speed (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := A.unitPhase_smooth.snd

theorem timeLine_deriv (z : E × E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s,z)) (timeDirection (E := E)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t z)

theorem velocityLine_deriv (t : ℝ) (z : E × E) (w : E) :
    HasDerivAt (fun s : ℝ => (t,(z.1,z.2+s • w))) (velocityDirection w) 0 := by
  have hw : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  have hv : HasDerivAt (fun s : ℝ => z.2+s • w) w 0 := by
    exact hw.const_add z.2
  exact (hasDerivAt_const 0 t).prodMk ((hasDerivAt_const 0 z.1).prodMk hv)

theorem SprayFlowGerm.fderiv_position_time (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) :
    fderiv ℝ A.position p (timeDirection (E := E)) = A.speed p := by
  have hpo : IsOpen (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := isOpen_Ioo.prod A.unitDomain_open
  have hP := (A.position_smooth.contDiffAt (hpo.mem_nhds hp)).differentiableAt (by simp)
  have hD := hP.hasFDerivAt.comp_hasDerivAt p.1 (timeLine_deriv p.2 p.1)
  exact hD.unique (A.unitPhase_solves hp.2 hp.1).fst

theorem SprayFlowGerm.fderiv_velocity_variation (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E) :
    HasDerivAt (fun s : ℝ => A.speed (p.1,(p.2.1,p.2.2+s • w))) (A.speedVariation p w) 0 := by
  have hpo : IsOpen (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := isOpen_Ioo.prod A.unitDomain_open
  have hP := (A.speed_smooth.contDiffAt (hpo.mem_nhds hp)).differentiableAt (by simp)
  exact hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 (velocityLine_deriv p.1 p.2 w) (by simp)

theorem SprayFlowGerm.fderiv_position_variation (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E) :
    HasDerivAt (fun s : ℝ => A.position (p.1,(p.2.1,p.2.2+s • w))) (A.spatialVariation p w) 0 := by
  have hpo : IsOpen (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) := isOpen_Ioo.prod A.unitDomain_open
  have hP := (A.position_smooth.contDiffAt (hpo.mem_nhds hp)).differentiableAt (by simp)
  exact hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 (velocityLine_deriv p.1 p.2 w) (by simp)

theorem SprayFlowGerm.spatialVariation_time (A : SprayFlowGerm U g x) {p : GeoParam E}
    (hp : p ∈ Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) (w : E) :
    HasDerivAt (fun s : ℝ => A.spatialVariation (s,p.2) w) (A.speedVariation p w) p.1 := by
  let T := Ioo (-2:ℝ) 2 ×ˢ A.unitDomain
  have hT : IsOpen T := isOpen_Ioo.prod A.unitDomain_open
  let d := timeDirection (E := E)
  let υ := velocityDirection w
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
  have h2 : ContDiffAt ℝ 2 F p := hF.of_le hle
  have hs := h2.isSymmSndFDerivAt (by simp)
  have hU := (Lυ.hasFDerivAt.comp p hF'.hasFDerivAt).comp_hasDerivAt p.1 (timeLine_deriv p.2 p.1)
  change HasDerivAt (fun s => A.spatialVariation (s,p.2) w)
    (fderiv ℝ (fderiv ℝ F) p d υ) p.1 at hU
  rw [hs.eq d υ] at hU
  change fderiv ℝ A.speed p υ = fderiv ℝ (fderiv ℝ F) p υ d at hfυ
  rw [← hfυ] at hU
  exact hU

theorem SprayFlowGerm.spatialVariation_initial (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ A.unitDomain) (w : E) : A.spatialVariation (0,z) w = 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hD := A.fderiv_position_variation (p := (0,z)) ⟨h0,hz⟩ w
  let R : ℝ → E × E := fun s => (z.1,z.2+s • w)
  have hR : HasDerivAt R (0,w) 0 := by
    exact (velocityLine_deriv 0 z w).snd
  have hz0 : R 0 = z := by simp [R]
  have hE : (fun s => A.position (0,R s)) =ᶠ[𝓝 (0:ℝ)] (fun _ => z.1) := by
    filter_upwards [hR.continuousAt.preimage_mem_nhds
      (hz0.symm ▸ A.unitDomain_open.mem_nhds hz)] with s hs
    exact (show (A.unitPhase (0,R s)).1 = (R s).1 from congrArg Prod.fst (A.unitPhase_initial hs))
  exact (hD.congr_of_eventuallyEq hE.symm).unique (hasDerivAt_const 0 z.1)

#print axioms SprayFlowGerm.fderiv_position_time
#print axioms SprayFlowGerm.spatialVariation_time
#print axioms SprayFlowGerm.spatialVariation_initial

end CannasHarness.Smooth.Ch06RiemannianCoordinates
