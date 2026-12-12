import CannasHarness.Chapter30ActualAutonomousChartField
import CannasHarness.Chapter18ActualElapsedPicardRepair

/-! The actual elapsed-time analytic fixed branch, applied to the
new genuine autonomous native chart localization. This constructs
a native C∞ short flow on an open rectangle and verifies the exact
ODE for the original tangent field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow Ch18CompactPathIntegral Ch18SignedPicardSegments Ch18ActualElapsedPicardRepair

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem exists_actual_native_smooth_autonomous_germ (V : SmoothVectorField E M) (p : M) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ ∃ d > (0:ℝ), ∃ Φ : M×ℝ → M,
      ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ Φ (W ×ˢ Ioo (-d) d) ∧
      (∀ x∈W, Φ (x,0)=x) ∧
      ∀ x∈W, IsMIntegralCurveOn (I:=IE) (fun t => Φ (x,t)) V.atPoint (Ioo (-d) d) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := extChartAt IE p
  let a := e p
  obtain ⟨U,hU,ha,hUe,X,hX,hXE⟩ := exists_actual_autonomous_pushed_field_plateau V p
  obtain ⟨d,hd,w,_hwPaths,hw,hStay,hTime⟩ :=
    exists_actualElapsedPicardGerm X hX a U hU ha
  let T : Set (ℝ × E) := Ioo (-d) d ×ˢ ball a d
  let Q : ℝ × E → E := fun z => w z oneUnitTime
  have hQU (z : ℝ × E) (hz : z∈T) : Q z∈U := by
    have ht : (1:ℝ)∈UnitInterval := oneUnitTime.property
    have h := (hStay z hz).2 (1:ℝ) ht
    change w z oneUnitTime∈U
    rw [← extendPath_of_mem (w z) oneUnitTime.property]
    exact h
  let W : Set M := e.source ∩ e ⁻¹' ball a d
  have hW : IsOpen W :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hpW : p∈W := ⟨mem_extChartAt_source p,mem_ball_self hd⟩
  let D := W ×ˢ Ioo (-d) d
  let j : M×ℝ → ℝ×E := fun z => (z.2,e z.1)
  let Φ : M×ℝ → M := e.symm ∘ Q ∘ j
  have hJT : MapsTo j D T := fun _ hz => ⟨hz.2,hz.1.2⟩
  have hJₑ : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ (e ∘ Prod.fst) D := by
    apply (contMDiffOn_extChartAt (I:=IE) (x:=p)).comp contMDiffOn_fst
    intro z hz
    change z.1∈(chartAt E p).source
    simpa only [e,extChartAt_source] using hz.1.1
  have hJ : ContMDiffOn (ModelWithCorners.prod IE IR) (ModelWithCorners.prod IR IE) ∞ j D := contMDiffOn_snd.prodMk hJₑ
  have hQ : ContMDiffOn (ModelWithCorners.prod IR IE) IE ∞ Q T := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact hw.contMDiffOn
  have hΦ : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ Φ D :=
    (contMDiffOn_extChartAt_symm p).comp (hQ.comp hJ hJT)
      (fun z hz => hUe (hQU (j z) (hJT hz)))
  refine ⟨W,hW,hpW,d,hd,Φ,hΦ,?_,?_⟩
  · intro x hx
    change e.symm (Q (0,e x))=x
    rw [show Q (0,e x)=e x from (hTime (e x) hx.2).1]
    exact e.left_inv hx.1
  · intro x hx t ht
    let γ : ℝ → E := fun s => Q (s,e x)
    have hγ : γ t∈U := hQU (t,e x) ⟨ht,hx.2⟩
    have hD : HasDerivAt γ (X (γ t)) t := (hTime (e x) hx.2).2 t ht
    rw [hXE hγ] at hD
    exact (actualNativePushedSolution_to_native V p γ t (hUe hγ) hD).hasMFDerivWithinAt

#print axioms exists_actual_native_smooth_autonomous_germ
end CannasHarness.Smooth.Ch30ActualCircleCoupling
