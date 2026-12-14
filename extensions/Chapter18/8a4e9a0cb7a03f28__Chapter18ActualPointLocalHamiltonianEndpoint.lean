import CannasHarness.Chapter18ActualAdmissibleOrderedClockTensor
import CannasHarness.Chapter18ActualJointRegularProjectionChart

/-! At an actual original regular point, use the true local
submersion section and the actual joint finite-time endpoint. The
real product carries the original integral functions as base, and
the full tensor is the section pullback plus the real clock/base
canonical term. No full regular value, compactness, or completeness
is demanded beyond the named point's rank condition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "Z" => ((Fin n→ℝ)×(Fin n→ℝ))
local notation "IZ" => 𝓘(ℝ,((Fin n→ℝ)×(Fin n→ℝ)))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

omit [T2Space M] in
theorem actualPointLocal_original_integral_section (p : M)
    (hdim : Module.finrank ℝ E=2*n)
    (hR : Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p)) :
    let c := actualJointIntegralMap H.f p
    ∃ A : Opens Y, c∈A ∧ ∃ σ : Y→M, ContMDiffOn IY IM ∞ σ A ∧
      σ c=p ∧ ∀ b∈A, actualJointIntegralMap H.f (σ b)=b := by
  let f := actualJointIntegralMap H.f
  let c := f p
  have hD : Module.finrank ℝ E=Module.finrank ℝ Y+Module.finrank ℝ Y := by simp [hdim,two_mul]
  obtain ⟨e,hp,hE⟩ := actualJointMap_projectionChart (Q:=Y) f
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) p hR hD
  let j : Y→Z := fun b => (b,(e p).2)
  have hj : ContMDiff IY IZ ∞ j := by
    have hi : ContDiff ℝ ∞ (id : Y→Y) := contDiff_id
    have hk : ContDiff ℝ ∞ (fun _ : Y => (e p).2) := contDiff_const
    have h : ContDiff ℝ ∞ j := hi.prodMk hk
    exact h.contMDiff
  let A : Opens Y := ⟨j ⁻¹' e.target,e.open_target.preimage hj.continuous⟩
  let σ : Y→M := e.symm ∘ j
  have hc' : j c=e p := Prod.ext ((hE p hp).symm) rfl
  have hc : c∈A := by
    change j c∈e.target
    rw [hc']
    exact e.map_source hp
  have hσc : σ c=p := by
    change e.symm (j c)=p
    rw [hc']
    exact e.left_inv hp
  exact ⟨A,hc,σ,e.symm.contMDiffOn.comp hj.contMDiffOn (fun _ h => h),hσc,
    fun b hb => (hE (e.symm (j b)) (e.map_target hb)).symm.trans
      (congrArg Prod.fst (e.right_inv hb))⟩

def actualPointLocalJointEndpoint (σ : Y→M) (z : Z) : M :=
  H.actualAmbientJointEndpoint z.2 (σ z.1)

def actualPointLocalJointDomain (σ : Y→M) (A : Opens Y) : Set Z :=
  {z | z.1∈A ∧ H.actualAmbientJointEndpointAdmissible z.2 (σ z.1)}

theorem actualPointLocalJointEndpoint_smooth_domain (σ : Y→M) (A : Opens Y)
    (hσ : ContMDiffOn IY IM ∞ σ A) :
    IsOpen (H.actualPointLocalJointDomain σ A) ∧
      ContMDiffOn IZ IM ∞ (H.actualPointLocalJointEndpoint σ) (H.actualPointLocalJointDomain σ A) := by
  let U := H.actualPointLocalJointDomain σ A
  let P : Z→M := σ ∘ Prod.fst
  have hP (z : Z) (hz : z∈U) : ContMDiffAt IZ IM ∞ P z := by
    have h1 : ContMDiff IZ IY ∞ (Prod.fst : Z→Y) :=
      (ContinuousLinearMap.fst ℝ Y Y).contDiff.contMDiff
    exact ((hσ _ hz.1).contMDiffAt (A.isOpen.mem_nhds hz.1)).comp z (h1 z)
  have hS (i : Fin n) : ContMDiff IZ IR ∞ (fun z : Z => z.2 i) :=
    (actualTimeCoordinateCLM i).contDiff.contMDiff
  have hNear (z : Z) (hz : z∈U) :=
    orderedNativeClocks_actual_smooth_near IZ H.clock H.domainSet
      (fun i => (H.clock_open_smooth i).1) (fun i => (H.clock_open_smooth i).2)
      Prod.snd P z (fun i => hS i z) (hP z hz) hz.2
  constructor
  · refine isOpen_iff_mem_nhds.mpr (fun z hz => ?_)
    have hA : ∀ᶠ w : Z in 𝓝 z, w.1∈A :=
      (A.isOpen.preimage continuous_fst).mem_nhds (show z.1∈A from hz.1)
    exact hA.and (hNear z hz).2
  · exact fun z hz => (hNear z hz).1.contMDiffWithinAt

theorem actualPointLocalJointEndpoint_integral_law (σ : Y→M) (A : Opens Y)
    (hσ : ∀ b∈A, actualJointIntegralMap H.f (σ b)=b)
    (z : Z) (hz : z∈H.actualPointLocalJointDomain σ A) :
    actualJointIntegralMap H.f (H.actualPointLocalJointEndpoint σ z)=z.1 :=
  (H.actualAmbientJointEndpoint_integral_at_admissible hz.2).trans (hσ _ hz.1)

theorem actualPointLocalJointEndpoint_pullback_eval (σ : Y→M) (A : Opens Y)
    (hσ : ContMDiffOn IY IM ∞ σ A) (hSec : ∀ b∈A, actualJointIntegralMap H.f (σ b)=b)
    (z : Z) (hz : z∈H.actualPointLocalJointDomain σ A) (u v : Z) :
    Form.eval₂ (Form.pullback (E:=Z) (F:=E) (H.actualPointLocalJointEndpoint σ) H.form.form) z u v =
      Form.eval₂ (Form.pullback (E:=Y) (F:=E) σ H.form.form) z.1 u.1 v.1 +
        ∑ i : Fin n, (u.2 i*v.1 i-v.2 i*u.1 i) := by
  let P : Z→M := σ ∘ Prod.fst
  let B : Form Y Y 2 := Form.pullback (E:=Y) (F:=E) σ H.form.form
  have hF : HasMFDerivAt IZ IY (Prod.fst : Z→Y) z (ContinuousLinearMap.fst ℝ Y Y) :=
    (ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt.hasMFDerivAt
  have hσA : ContMDiffAt IY IM ∞ σ z.1 := (hσ _ hz.1).contMDiffAt (A.isOpen.mem_nhds hz.1)
  have hFsm : ContMDiff IZ IY ∞ (Prod.fst : Z→Y) :=
    (ContinuousLinearMap.fst ℝ Y Y).contDiff.contMDiff
  have hP : ContMDiffAt IZ IM ∞ P z := hσA.comp z (hFsm z)
  have hSs (i : Fin n) : ContMDiff IZ IR ∞ (fun w : Z => w.2 i) :=
    (actualTimeCoordinateCLM i).contDiff.contMDiff
  have hS (i : Fin n) : ContMDiffAt IZ IR ∞ (fun w : Z => w.2 i) z := hSs i z
  have hLaw := H.actualAdmissibleAmbientEndpoint_pullback_eval (Prod.snd : Z→Y) P z hS hP hz.2 u v
  change Form.eval₂ (Form.pullback (E:=Z) (F:=E) (H.actualPointLocalJointEndpoint σ) H.form.form) z u v = _ at hLaw
  rw [hLaw]
  have hBase : Form.eval₂ (Form.pullback (E:=Z) (F:=E) P H.form.form) z u v =
      Form.eval₂ B z.1 u.1 v.1 := by
    have hCh := actualCompactPeriod_pullback_chain_at (E:=Z) (F:=Y) (G:=E)
      Prod.fst σ H.form.form z hF.mdifferentiableAt (hσA.mdifferentiableAt (by simp))
    calc
      _ = Form.eval₂ (Form.pullback (E:=Z) (F:=Y) (Prod.fst : Z→Y) B) z u v :=
        congrArg (fun W : Z[⋀^Fin 2]→L[ℝ]ℝ => W ![u,v]) hCh
      _ = _ := by
        rw [actualCompactPeriod_pullback_eval₂]
        exact congrArg₂ (fun a b : Y => Form.eval₂ B z.1 a b)
          (DFunLike.congr_fun hF.mfderiv u) (DFunLike.congr_fun hF.mfderiv v)
  rw [hBase]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : H.f i ∘ P =ᶠ[𝓝 z] (actualBaseCoordinateCLM i : Z→ℝ) := by
    apply Filter.eventuallyEq_of_mem ((A.isOpen.preimage continuous_fst).mem_nhds
      (show z.1∈A from hz.1))
    intro q hq
    exact congrFun (hSec q.1 hq) i
  have hDb := he.mfderiv_eq (I:=IZ) (I':=IR)
  have ht : (show Z→L[ℝ]ℝ from mfderiv IZ IR (fun q : Z => q.2 i) z)=actualTimeCoordinateCLM i :=
    (actualTimeCoordinateCLM i).hasFDerivAt.hasMFDerivAt.mfderiv
  have hb : (show Z→L[ℝ]ℝ from mfderiv IZ IR (H.f i ∘ P) z)=actualBaseCoordinateCLM i :=
    hDb.trans (actualBaseCoordinateCLM i).hasFDerivAt.hasMFDerivAt.mfderiv
  exact congrArg₂ (fun L K : Z→L[ℝ]ℝ => L u*K v-L v*K u) ht hb

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualPointLocal_original_integral_section
#print axioms ActualJointHamiltonianData.actualPointLocalJointEndpoint_smooth_domain
#print axioms ActualJointHamiltonianData.actualPointLocalJointEndpoint_integral_law
#print axioms ActualJointHamiltonianData.actualPointLocalJointEndpoint_pullback_eval
end CannasHarness.Smooth.Ch18JointRegular
