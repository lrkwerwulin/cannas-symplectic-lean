import CannasHarness.Chapter06ActualTimeStripReadout
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)
structure ActualTimeStrip (V : ActualTimeField E M) (a : ℝ) where
  eval : ℝ→ℝ→M→M
  jointly : ContMDiff I2 IE ∞ (fun q : ℝ×ℝ×M => eval q.1 q.2.1 q.2.2)
  diagonal : ∀ s x, eval s s x=x
  derivative : ∀ s∈Ioo (-a) a, ∀ x : M,
    ActualTimeSolutionOn V (Ioo (-a) a) (fun t => eval t s x)
variable [FiniteDimensional ℝ E] [T2Space M]
theorem exists_actual_time_strip (V : ActualTimeField E M) (hV : SmoothTimeField V)
    {a : ℝ} (ha : 0<a) {K : Set M} (hK : IsCompact K)
    (hSpace : ∀ t∈Icc (-(2*a)) (2*a), ∀ p∉K,V t p=0) :
    Nonempty (ActualTimeStrip V a) := by
  obtain ⟨c,hc,hcs,hc1⟩ := timeField_compact_plateau (E:=E) K hK
  obtain ⟨P,hP⟩ := cut_time_suspension_complete V hV ha hK hSpace c hc hcs
  let B := scalarTimeField (stripTimeBump ha) (stripTimeBump ha).contDiff
  have hB : IsCompact (closure {r : ℝ | B.atPoint r≠0}) := (stripTimeBump ha).hasCompactSupport
  obtain ⟨Q,_⟩ := actual_native_smooth_compactly_supported_complete_flow B hB
  let ψ := fun t s x => (evaluatedTimeSlice P t s x).1
  have hI : ContMDiff I2 IF ∞ (fun z : ℝ×ℝ×M => (z.2.2,z.2.1)) := by
    rw [modelWithCornersSelf_prod]
    have hx : ContMDiff I2 IE ∞ (fun z : ℝ×ℝ×M => z.2.2) := contMDiff_snd.snd
    have hs : ContMDiff I2 IR ∞ (fun z : ℝ×ℝ×M => z.2.1) := contMDiff_snd.fst
    exact hx.prodMk hs
  have hS : ContMDiff I2 IR ∞ (fun z : ℝ×ℝ×M => z.1-z.2.1) := by
    have ht : ContMDiff I2 IR ∞ (Prod.fst : ℝ×ℝ×M→ℝ) := contMDiff_fst
    have hs : ContMDiff I2 IR ∞ (fun z : ℝ×ℝ×M => z.2.1) := contMDiff_snd.fst
    exact ht.sub hs
  have hf : ContMDiff IF IE ∞ (Prod.fst : M×ℝ→M) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hsm : ContMDiff I2 IE ∞ (fun z : ℝ×ℝ×M => ψ z.1 z.2.1 z.2.2) :=
    hf.comp (hP.comp (hI.prodMk hS))
  refine ⟨⟨ψ,hsm,(fun s x => by simp [ψ,evaluatedTimeSlice,P.zero]),?_⟩⟩
  intro s hs x t ht
  by_cases hx : x∈K
  · have hclock := cutTimeSuspension_true_clock V hV ha hSpace c hc hc1 P Q x hx hs ht
    have hD := evaluatedTimeSlice_fst_derivative P t s x
    have he : (show E×ℝ from (cutTimeSuspension V hV c hc ha).atPoint
        (evaluatedTimeSlice P t s x)).1 = V t (ψ t s x) := by
      rw [cutTimeSuspension_eval]
      change stripTimeBump ha (evaluatedTimeSlice P t s x).2 •
        V (evaluatedTimeSlice P t s x).2 (ψ t s x)=V t (ψ t s x)
      rw [hclock,stripTimeBump_one ha ht,one_smul]
    rwa [he] at hD
  · have heq : (fun r => ψ r s x)=(fun _ : ℝ => x) :=
      funext (fun r => cutTimeSuspension_outside V hV ha hSpace c hc P Q x hx s (r-s))
    have hKtime : t∈Icc (-(2*a)) (2*a) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change HasMFDerivAt IR IE (fun r => ψ r s x) t (timeLine (D:=E) (V t (ψ t s x)))
    rw [heq,show ψ t s x=x from congrFun heq t,hSpace t hKtime x hx]
    simpa [timeLine] using (hasMFDerivAt_const (I:=IR) (I':=IE) x t)
#print axioms exists_actual_time_strip
end CannasHarness.Smooth.Ch06ActualTimeFlow
