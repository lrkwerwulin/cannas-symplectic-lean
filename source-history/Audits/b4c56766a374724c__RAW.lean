import CannasHarness.Chapter18ActualCompactBandTrueTorusDescent

/-! Independent client. Derive the actual source open set, its native
standard circle-product chart, exact original target components and
true form transport from the original commuting Hamiltonian data.
No period frame, section, quotient, or atlas is provided by the client. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawActualCompactRegularTorusDescent

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular CannasHarness.Smooth.Ch18NativePeriodLattice
open CannasHarness.Chapter29StandardCircleProductManifold Ch30BookCircle
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "T" => (NativePeriodTorusProduct n n)
local notation "IT" => (nativePeriodTorusModel n n)
local notation "K" => ((Fin n→ℝ) × CircleProductModel (Fin n))

theorem raw_actual_compact_period_torus_partialDiffeomorph
    (H : ActualJointHamiltonianData n E M) (c : Y) (C : Opens Y) (hc : c∈C)
    (hC : ∀ b∈C, CompactSpace (JointLevel (actualJointIntegralMap H.f) b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : JointLevel (actualJointIntegralMap H.f) b,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
    ∃ ε > (0:ℝ), Metric.ball c ε⊆C ∧
      ∃ σ : Y→M, ContMDiffOn IY IM ∞ σ (Metric.ball c ε) ∧ σ c=p.val ∧
      ∃ v : Y → Fin n → Y, ∃ e : PartialDiffeomorph IT IM T M ∞,
        e.source = Prod.fst⁻¹' Metric.ball c ε ∧
        e.target = {x | ∃ b∈Metric.ball c ε,
          ∃ q r : JointLevel (actualJointIntegralMap H.f) b,
            q.val=σ b ∧ r.val=x ∧ r∈connectedComponent q} ∧
        (∀ b ∈ Metric.ball c ε, ∀ θ : Y, e (b,fun i => actualBookCircleExp (θ i)) =
          orderedNativeClocks H.clock (∑ i : Fin n,θ i • v b i) (σ b)) ∧
        ∀ z : Y×Y, z.1∈Metric.ball c ε →
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := K)
            (fun x : Y×Y => (x.1,fun i => actualBookCircleExp (x.2 i)))
            (Form.pullback (E := K) (F := E) e H.form.form) z) =
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := Y)
            (Prod.fst : Y×Y→Y) (Form.pullback (E := Y) (F := E) σ H.form.form) z) +
            ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
                (actualBaseActionCoordinateCLM (normalizedActualAction v c) z.1 i) := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
  let f := actualJointIntegralMap H.f
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    simp [hdim,two_mul]
  let D := actualJointRegularAtlas (Q := Y) f c
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg c hc) hdim'
  let σ := D.actualNearbyLevelSection p
  have hSec := D.actualNearbyLevelSection_smooth_section p
  obtain ⟨ε,hε,hεC,hεS,v,e,heS,heT,_,hFact,hPb⟩ :=
    H.actual_compact_regular_band_genuine_torus_descent D p C hc hC hdim hReg
  refine ⟨ε,hε,hεC,σ,hSec.1.mono hεS,(D.actualNearbyLevelSection_at_center p).2,v,e,heS,heT,?_,hPb⟩
  intro b hb θ
  have h := hFact (b,θ) hb
  change e (b,fun i => actualBookCircleExp (θ i)) =
    orderedNativeClocks H.clock (periodFrameCLM (v b) θ) (σ b) at h
  rw [periodFrameCLM_apply] at h
  exact h

#print axioms raw_actual_compact_period_torus_partialDiffeomorph
end RawActualCompactRegularTorusDescent
