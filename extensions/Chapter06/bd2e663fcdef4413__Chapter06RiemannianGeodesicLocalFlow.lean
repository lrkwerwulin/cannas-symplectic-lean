import CannasHarness.Chapter06RiemannianCoordinateKoszul
import CannasHarness.Chapter18ActualElapsedPicardRepair
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-! The smooth ODE and its signed time scaling are actual constructions,
with every trajectory staying in the original metric chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates
open Ch18CompactPathIntegral Ch18SignedPicardSegments Ch18ActualElapsedPicardRepair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E}

structure SprayFlowGerm (U : Set E) (g : E → Gram E) (x : E) where
  domainRadius : ℝ
  domainRadius_pos : 0 < domainRadius
  domain_inside_chart : ball (x,0) domainRadius ⊆ U ×ˢ (univ : Set E)
  lipConst : NNReal
  lipschitz : LipschitzOnWith lipConst (spray g) (ball (x,0) domainRadius)
  radius : ℝ
  radius_pos : 0 < radius
  phase : ℝ × (E × E) → E × E
  smooth : ContDiffOn ℝ ∞ phase (Ioo (-radius) radius ×ˢ ball (x,0) radius)
  initial : ∀ z ∈ ball (x,0) radius, phase (0,z) = z
  stays : MapsTo phase (Ioo (-radius) radius ×ˢ ball (x,0) radius) (ball (x,0) domainRadius)
  solve : ∀ z ∈ ball (x,0) radius, ∀ t ∈ Ioo (-radius) radius,
    HasDerivAt (fun s => phase (s,z)) (spray g (phase (t,z))) t

variable [FiniteDimensional ℝ E]

/-- Localize by a true smooth plateau and use the proven smooth Picard
branch. The localizing neighborhood is also a uniformly Lipschitz
region of the original, unmodified geodesic spray. -/
theorem actual_spray_flow_germ (h : IsSmoothChartMetric U g) {x : E} (hx : x ∈ U) :
    Nonempty (SprayFlowGerm U g x) := by
  let p : E × E := (x,0)
  let V := U ×ˢ (univ : Set E)
  letI : CompleteSpace (E × E) := FiniteDimensional.complete ℝ (E × E)
  have hV : IsOpen V := h.open_target.prod isOpen_univ
  have hp : p ∈ V := ⟨hx,trivial⟩
  have hd : ContDiffAt ℝ 1 (spray g) p :=
    ((spray_smooth h).contDiffAt (hV.mem_nhds hp)).of_le (by simp)
  obtain ⟨K,W,hW,hL⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r,hr,hrVW⟩ := Metric.mem_nhds_iff.mp (inter_mem (hV.mem_nhds hp) hW)
  let D := ball p (r/4)
  have hDV : D ⊆ V := (ball_subset_ball (by linarith : r/4 ≤ r)).trans (hrVW.trans inter_subset_left)
  have hDW : D ⊆ W := (ball_subset_ball (by linarith : r/4 ≤ r)).trans (hrVW.trans inter_subset_right)
  let b : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let X : E × E → E × E := fun z => b z • spray g z
  have hSup : tsupport b ⊆ V := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut < r from by dsimp [b]; linarith)).trans
      (hrVW.trans inter_subset_left)
  have hX : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V
    · exact b.contDiff.contDiffAt.smul ((spray_smooth h).contDiffAt (hV.mem_nhds hz))
    · apply (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show z ∈ (tsupport b)ᶜ from fun hh => hz (hSup hh))]
        with y hy
      have hby : b y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [X,hby]
  have hXD (z : E × E) (hz : z ∈ D) : X z = spray g z := by
    have hOne : b z = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [X,hOne]
  obtain ⟨d,hd,w,_hw,hwEnd,hStay,hODE⟩ :=
    exists_actualElapsedPicardGerm X hX p D isOpen_ball (mem_ball_self (by positivity))
  let S := Ioo (-d) d ×ˢ ball p d
  let Q : ℝ × (E × E) → E × E := fun z => w z oneUnitTime
  have hQD : MapsTo Q S D := by
    intro z hz
    have hh := (hStay z hz).2 1 oneUnitTime.property
    change w z oneUnitTime ∈ D
    rw [← extendPath_of_mem (w z) oneUnitTime.property]
    exact hh
  refine ⟨⟨r/4,by positivity,hDV,K,hL.mono hDW,d,hd,Q,hwEnd,?_,hQD,?_⟩⟩
  · intro z hz
    exact (hODE z hz).1
  · intro z hz t ht
    have hdt := (hODE z hz).2 t ht
    rw [hXD _ (hQD ⟨ht,hz⟩)] at hdt
    exact hdt

omit [FiniteDimensional ℝ E] in
theorem SprayFlowGerm.initial_mem_domain {x : E} (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ ball (x,0) A.radius) :
    z ∈ ball (x,0) A.domainRadius := by
  have h0 : (0:ℝ) ∈ Ioo (-A.radius) A.radius := ⟨by linarith [A.radius_pos],A.radius_pos⟩
  have hh : A.phase (0,z) ∈ ball (x,0) A.domainRadius := A.stays ⟨h0,hz⟩
  simpa only [A.initial z hz] using hh

omit [FiniteDimensional ℝ E] in
theorem SprayFlowGerm.stationary {x y : E} (A : SprayFlowGerm U g x)
    (hy : (y,(0:E)) ∈ ball (x,0) A.radius) {t : ℝ} (ht : t ∈ Ioo (-A.radius) A.radius) :
    A.phase (t,(y,0)) = (y,0) := by
  have h0 : (0:ℝ) ∈ Ioo (-A.radius) A.radius := ⟨by linarith [A.radius_pos],A.radius_pos⟩
  have hC (s : ℝ) : HasDerivAt (fun _ : ℝ => (y,(0 : E))) (spray g (y,0)) s := by
    rw [show spray g (y,0) = 0 by simp [spray,christoffel_zero]]
    exact hasDerivAt_const s _
  exact ODE_solution_unique_of_mem_Ioo
    (v := fun _ : ℝ => spray g) (s := fun _ : ℝ => ball (x,0) A.domainRadius)
    (fun _ _ => A.lipschitz) h0 (fun s hs => ⟨A.solve _ hy s hs,A.stays ⟨hs,hy⟩⟩)
    (fun s _ => ⟨hC s,A.initial_mem_domain hy⟩) (A.initial _ hy) ht

omit [FiniteDimensional ℝ E] in
/-- Reparametrizing the curve rescales its velocity, not its position. -/
def scalePhase (a : ℝ) : (E × E) →L[ℝ] E × E :=
  (ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] in
theorem scalePhase_apply (a : ℝ) (z : E × E) : scalePhase a z = (z.1,a • z.2) := rfl

omit [FiniteDimensional ℝ E] in
theorem scalePhase_inverse (a : ℝ) (ha : a ≠ 0) (z : E × E) :
    scalePhase a (scalePhase a⁻¹ z) = z := by
  simp [scalePhase_apply,smul_smul,mul_inv_cancel₀ ha]

omit [FiniteDimensional ℝ E] in
theorem scalePhase_spray (a : ℝ) (z : E × E) :
    a • scalePhase a (spray g z) = spray g (scalePhase a z) := by
  ext
  · simp [scalePhase_apply,spray]
  · simp [scalePhase_apply,spray,christoffel_scale,smul_smul]

omit [FiniteDimensional ℝ E] in
theorem scaledCurve_solves {z : ℝ → E × E} (a t : ℝ)
    (hz : HasDerivAt z (spray g (z (a*t))) (a*t)) :
    HasDerivAt (fun s => scalePhase a (z (a*s))) (spray g (scalePhase a (z (a*t)))) t := by
  have hT : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul a
  have hS : HasDerivAt (fun s => z (a*s)) (a • spray g (z (a*t))) t := hz.scomp t hT
  have hh := (scalePhase (E := E) a).hasFDerivAt.comp_hasDerivAt t hS
  change HasDerivAt (fun s => scalePhase a (z (a*s))) (scalePhase a (a • spray g (z (a*t)))) t at hh
  rwa [map_smul,scalePhase_spray] at hh

omit [FiniteDimensional ℝ E] in
theorem scalePhase_mem_ball (a : ℝ) (ha : |a| ≤ 1) {z : E × E} {x : E} {d : ℝ}
    (hz : z ∈ ball (x,0) d) : scalePhase a z ∈ ball (x,0) d := by
  rw [← ball_prod_same] at hz ⊢
  refine ⟨hz.1,?_⟩
  change a • z.2 ∈ ball (0:E) d
  simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs] using
    (mul_le_of_le_one_left (norm_nonneg z.2) ha).trans_lt
      (by simpa only [mem_ball,dist_zero_right] using hz.2 : ‖z.2‖ < d)

omit [FiniteDimensional ℝ E] in
/-- The actual signed short-time branch has the radial time/velocity
identity. This is an ODE-uniqueness proof, not reparametrization data. -/
theorem SprayFlowGerm.rescale {x : E} (A : SprayFlowGerm U g x)
    {z : E × E} (hz : z ∈ ball (x,0) A.radius)
    (a : ℝ) (ha : |a| ≤ 1) {t : ℝ} (ht : t ∈ Ioo (-A.radius) A.radius) :
    A.phase (t,scalePhase a z) = scalePhase a (A.phase (a*t,z)) := by
  have h0 : (0:ℝ) ∈ Ioo (-A.radius) A.radius := ⟨by linarith [A.radius_pos],A.radius_pos⟩
  have hza := scalePhase_mem_ball a ha hz
  have haT (s : ℝ) (hs : s ∈ Ioo (-A.radius) A.radius) : a*s ∈ Ioo (-A.radius) A.radius := by
    apply abs_lt.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg s) ha).trans_lt (abs_lt.mpr hs)
  apply ODE_solution_unique_of_mem_Ioo (v := fun _ : ℝ => spray g)
    (s := fun _ : ℝ => ball (x,0) A.domainRadius) (fun _ _ => A.lipschitz) h0
    (fun s hs => ⟨A.solve _ hza s hs,A.stays ⟨hs,hza⟩⟩)
    (fun s hs => ⟨scaledCurve_solves a s (A.solve z hz (a*s) (haT s hs)),
      scalePhase_mem_ball a ha (A.stays ⟨haT s hs,hz⟩)⟩) _ ht
  rw [mul_zero,A.initial z hz,A.initial _ hza]

theorem spray_energy_constant (h : IsSmoothChartMetric U g)
    {z : ℝ → E × E} {a b : ℝ}
    (hX : ∀ t ∈ Ioo a b, (z t).1 ∈ U)
    (hZ : ∀ t ∈ Ioo a b, HasDerivAt z (spray g (z t)) t)
    {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    g (z u).1 (z u).2 (z u).2 = g (z v).1 (z v).2 (z v).2 := by
  let f : ℝ → ℝ := fun t => g (z t).1 (z t).2 (z t).2
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f 0 t :=
    spray_energy_derivative_zero h (hX t ht) (hZ t ht)
  exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have he := ((hd t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)
      rw [he]
      (ext; simp)) hu hv

#print axioms actual_spray_flow_germ
#print axioms SprayFlowGerm.stationary
#print axioms SprayFlowGerm.rescale
#print axioms spray_energy_constant

end CannasHarness.Smooth.Ch06RiemannianCoordinates
