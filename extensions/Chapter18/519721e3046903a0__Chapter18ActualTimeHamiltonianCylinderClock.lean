import CannasHarness.Chapter18ActualCompactHamiltonianLiouville

/-! Nonautonomous Hamiltonian motion. On a true original chart
cylinder the evaluation of the original pulled-back two-form on
the clock and a horizontal vector is exactly the horizontal
differential of (r,y) ↦ H(r, Φ(r,y)). The clock portion of dH is
never confused with the original spatial Hamiltonian equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation
open Ch06ActualTimeFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,Z)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "clock" => ((1,0):Z)
local notation "xslot" => (fun u : E => ((0,u):Z))

def actualGlobalTimeFlowSlice {V : ActualTimeField E M} (P : ActualGlobalTimeFlow V) (s : ℝ) :
    ℝ×M→M := fun q => P.eval q.1 s q.2

omit [IsManifold IE ∞ M] in
theorem actual_global_flow_slice_smooth {V : ActualTimeField E M} (P : ActualGlobalTimeFlow V) (s : ℝ) :
    ContMDiff IP IE ∞ (actualGlobalTimeFlowSlice P s) :=
  P.jointly.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))

/-- Actual nonautonomous ODE, taking the original clock jet in the
cylinder and keeping its instantaneous value V(t,Φ(t,x)). -/
theorem actual_timed_flow_cylinder_clock_jet
    {V : ActualTimeField E M} (P : ActualGlobalTimeFlow V) (s : ℝ)
    (p : M) (t : ℝ) (y : E) (hy : y∈(chartAt E p).target) :
    mfderiv IZ IE (actualFlowChartCylinder (E:=E) (actualGlobalTimeFlowSlice P s) p) (t,y) clock =
      V t (P.eval t s ((chartAt E p).symm y)) := by
  let c := chartAt E p
  let Φ := actualGlobalTimeFlowSlice P s
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let j : ℝ→Z := fun r => (r,y)
  have hU : IsOpen ((univ : Set ℝ)×ˢc.target) := isOpen_univ.prod c.open_target
  have hq : (t,y)∈(univ : Set ℝ)×ˢc.target := ⟨mem_univ _,hy⟩
  have hF := (actual_flow_chart_cylinder_smoothOn Φ (actual_global_flow_slice_smooth P s) p).contMDiffAt
    (hU.mem_nhds hq)
  have hJ : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) t := hasFDerivAt_prodMk_left t y
  have hd := mfderiv_comp (f:=j) (g:=f) t (hF.mdifferentiableAt (by simp))
    hJ.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hJ.fderiv] at hd
  have he : (mfderiv IZ IE f (t,y) : Z→L[ℝ]E).comp (ContinuousLinearMap.inl ℝ ℝ E) =
      timeLine (show E from V t (f (t,y))) :=
    hd.symm.trans (P.derivative s (c.symm y) t (mem_univ t)).mfderiv
  have hh := DFunLike.congr_fun he (1:ℝ)
  change (mfderiv IZ IE f (t,y) : Z→L[ℝ]E) (1,0) =
    (1:ℝ) • (show E from V t (f (t,y))) at hh
  exact hh.trans (one_smul ℝ (show E from V t (f (t,y))))

def actualTimedHamiltonianCylinderScalar (H : ℝ×M→ℝ) (Φ : ℝ×M→M) (p : M) : Z→ℝ :=
  fun q => H (q.1, actualFlowChartCylinder (E:=E) Φ p q)

/-- The exact spatial derivative of the jointly time-dependent
scalar H(r,Φ(r,y)), with the time coordinate held fixed. -/
theorem actual_timed_hamiltonian_cylinder_scalar_smooth_and_spatial
    (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ)
    (p : M) (t : ℝ) (y : E) (hy : y∈(chartAt E p).target) :
    ContDiffAt ℝ ∞ (actualTimedHamiltonianCylinderScalar (E:=E) H Φ p) (t,y) ∧
    ∀ u : E, fderiv ℝ (actualTimedHamiltonianCylinderScalar (E:=E) H Φ p) (t,y) (xslot u) =
      mfderiv IE IR (fun z : M => H (t,z)) (actualFlowChartCylinder (E:=E) Φ p (t,y))
        (mfderiv IZ IE (actualFlowChartCylinder (E:=E) Φ p) (t,y) (xslot u)) := by
  let c := chartAt E p
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let K : Z→ℝ := actualTimedHamiltonianCylinderScalar (E:=E) H Φ p
  let j : E→Z := fun z => (t,z)
  let g : M→ℝ := fun z => H (t,z)
  have hU : IsOpen ((univ : Set ℝ)×ˢc.target) := isOpen_univ.prod c.open_target
  have hq : (t,y)∈(univ : Set ℝ)×ˢc.target := ⟨mem_univ _,hy⟩
  have hf := (actual_flow_chart_cylinder_smoothOn Φ hΦ p).contMDiffAt (hU.mem_nhds hq)
  have h1 : ContMDiff IZ IR ∞ (Prod.fst : Z→ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff
  have hK : ContDiffAt ℝ ∞ K (t,y) :=
    (hH.contMDiffAt.comp (t,y) (h1.contMDiffAt.prodMk hf)).contDiffAt
  refine ⟨hK,?_⟩
  have hg : ContMDiff IE IR ∞ g := hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y := hasFDerivAt_prodMk_right t y
  have hj' : MDifferentiableAt IE IZ j y := hj.differentiableAt.mdifferentiableAt
  have hF' : MDifferentiableAt IZ IE f (j y) := hf.mdifferentiableAt (by simp)
  have hD := mfderiv_comp (f:=j) (g:=f) y hF' hj'
  rw [mfderiv_eq_fderiv,hj.fderiv] at hD
  have hm := mfderiv_comp (f:=f ∘ j) (g:=g) y
    (hg.mdifferentiableAt (by simp)) (hF'.comp y hj')
  rw [mfderiv_eq_fderiv,hD] at hm
  have hl := ((hK.differentiableAt (by simp)).hasFDerivAt.comp y hj).fderiv
  have hEq : K ∘ j=g ∘ (f ∘ j) := rfl
  rw [hEq,hm] at hl
  intro u
  exact DFunLike.congr_fun hl.symm u

variable [FiniteDimensional ℝ E]

/-- Signed, original equation i_(V_t) ω = d_x H(t,·). -/
def ActualTimeHamiltonianEquation (w : SymplecticForm E M)
    (H : ℝ×M→ℝ) (V : ActualTimeField E M) : Prop :=
  ∀ (t : ℝ) (x : M) (u : TangentSpace IE x),
    Form.eval₂ w.form x (V t x) u=mfderiv IE IR (fun z : M => H (t,z)) x u

theorem actual_time_hamiltonian_global_flow_exact_clock
    (w : SymplecticForm E M) (H : ℝ×M→ℝ) (hH : ContMDiff IP IR ∞ H)
    {V : ActualTimeField E M} (hHam : ActualTimeHamiltonianEquation w H V)
    (P : ActualGlobalTimeFlow V) (s : ℝ) (p : M) (t : ℝ) (y : E)
    (hy : y∈(chartAt E p).target) (u : E) :
    actualFlowChartCylinderForm w (actualGlobalTimeFlowSlice P s) p (t,y) ![clock,xslot u] =
      fderiv ℝ (actualTimedHamiltonianCylinderScalar (E:=E) H (actualGlobalTimeFlowSlice P s) p)
        (t,y) (xslot u) := by
  let Φ := actualGlobalTimeFlowSlice P s
  let F : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let D : Z→L[ℝ]E := mfderiv IZ IE F (t,y)
  let K : Z→ℝ := actualTimedHamiltonianCylinderScalar (E:=E) H Φ p
  have hPair : D ∘ (![clock,xslot u] : Fin 2→Z) = ![D clock,D (xslot u)] := by
    funext i
    fin_cases i <;> rfl
  have hC : D clock=V t (F (t,y)) := actual_timed_flow_cylinder_clock_jet P s p t y hy
  change w.form (F (t,y)) (D ∘ (![clock,xslot u] : Fin 2→Z))=fderiv ℝ K (t,y) (xslot u)
  rw [hPair,hC]
  exact (hHam t (F (t,y)) (D (xslot u))).trans
    ((actual_timed_hamiltonian_cylinder_scalar_smooth_and_spatial H hH Φ
      (actual_global_flow_slice_smooth P s) p t y hy).2 u).symm

#print axioms actual_global_flow_slice_smooth
#print axioms actual_timed_flow_cylinder_clock_jet
#print axioms actual_timed_hamiltonian_cylinder_scalar_smooth_and_spatial
#print axioms actual_time_hamiltonian_global_flow_exact_clock
end CannasHarness.Smooth.Ch18ActualFlowPreservation
