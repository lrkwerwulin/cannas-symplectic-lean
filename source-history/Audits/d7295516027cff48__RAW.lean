import CannasHarness.Chapter18ActualSingleCompactLeafActionAngle

/-! Independently consume the compact connected original leaf result
in the original ambient manifold. The source is the real base times
the standard circle product; the central slice is literally the
image of the original connected component. The endpoint uses the
original complete-at-these-points clocks and the entire original
tensor, with no whole-fiber compactness or global properness premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawOriginalSingleLeafActionAngle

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

theorem raw_original_leaf_action_angle_with_literal_projection
    (H : ActualJointHamiltonianData n E M) (c : Y)
    (p : JointLevel (actualJointIntegralMap H.f) c)
    (hd : Module.finrank ℝ E=2*n)
    (hR : ∀ q : JointLevel (actualJointIntegralMap H.f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (hC : IsCompact (connectedComponent p)) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
    ∃ δ > (0:ℝ), ∃ v : Y→Fin n→Y, ∃ γ : Y→Y, ∃ σ : Y→M,
      γ c=0 ∧ σ c=p.val ∧
      ∃ a : PartialDiffeomorph IY IY Y Y ∞,
      ∃ e : PartialDiffeomorph IT IM T M ∞,
        Metric.ball c δ⊆a.source ∧ e.source=Prod.fst⁻¹' Metric.ball c δ ∧
        e.target ∩ (actualJointIntegralMap H.f) ⁻¹' ({c}:Set Y)=
          (Subtype.val : JointLevel (actualJointIntegralMap H.f) c→M) '' connectedComponent p ∧
        (∀ x∈e.target, ∀ (i : Fin n) (t : ℝ), t∈H.domain i x) ∧
        (∀ z∈e.source, actualJointIntegralMap H.f (e z)=z.1) ∧
        (∀ b∈Metric.ball c δ, ∀ θ : Y, e (b,fun i => actualBookCircleExp (θ i)) =
          orderedNativeClocks H.clock (∑ i : Fin n,(θ+γ b) i • v b i) (σ b)) ∧
        ∀ z : Y×Y, z.1∈Metric.ball c δ →
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := K)
            (fun x : Y×Y => (x.1,fun i => actualBookCircleExp (x.2 i)))
            (Form.pullback (E := K) (F := E) e H.form.form) z) =
          ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
            (actualBaseActionCoordinateCLM (a : Y→Y) z.1 i) := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI : ChartedSpace K T := prodChartedSpace Y Y (CircleProductModel (Fin n)) (Fin n→Circle)
  obtain ⟨δ,hδ,v,γ,σ,_,hγ,_,hσ,_,⟨a,ha,haF⟩,e,hS,hT,_,hComp,hF,hClock,hForm⟩ :=
    H.actual_single_compact_regular_leaf_canonical_action_angle p hd hR hC
  refine ⟨δ,hδ,v,γ,σ,hγ,hσ,a,e,ha,hS,hT,
    (fun x hx i t => hComp x hx i ▸ mem_univ t),hF,?_,?_⟩
  · intro b hb θ
    have hh := hClock (b,θ) hb
    change e (b,fun i => actualBookCircleExp (θ i)) =
      orderedNativeClocks H.clock (periodFrameCLM (v b) (θ+γ b)) (σ b) at hh
    rw [periodFrameCLM_apply] at hh
    exact hh
  · intro z hz
    change _=∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
      (actualBaseActionCoordinateCLM a.toFun z.1 i)
    rw [haF]
    exact hForm z hz

#print axioms raw_original_leaf_action_angle_with_literal_projection
end RawOriginalSingleLeafActionAngle
