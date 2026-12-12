import CannasHarness.Chapter30ActualRegularLevelClosedEmbedding
import Mathlib.Topology.Maps.Proper.Basic

/-! Genuine smooth lifting into the literal regular level. In
particular an actual ambient smooth action preserving the moment
installs a smooth action on the same native regular level, without
freeness, quotient, or a supplied level-action witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "Kmod" => ActualNativeRegularLevelModel E F
local notation "IK" => 𝓘(ℝ,Kmod)
variable (f : M→F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) (∞ : ℕ∞ω) f) (a : F)
variable (hr : ∀ p : ActualNativeRegularLevel f a, Surjective (nativeRegularLevelDerivative (E:=E) f p))
local notation "Z" => ActualNativeRegularLevel f a

section Lift
variable {U H X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]

/-- A smooth ambient map actually landing in the level is smooth as
a map into the newly constructed, inherited-topology level atlas. -/
theorem actualNativeRegularLevel_lift_contMDiff (IX : ModelWithCorners ℝ U H)
    (g : X→M) (hg : ContMDiff IX IE ∞ g)
    (hG : ∀ x, f (g x)=a) :
    letI := actualNativeRegularLevelChartedSpace f hf a hr
    ContMDiff IX IK ∞ (fun x : X => (⟨g x,hG x⟩ : Z)) := by
  letI := actualNativeRegularLevelChartedSpace f hf a hr
  letI := actualNativeRegularLevel_isManifold f hf a hr
  let Q : X→Z := fun x => ⟨g x,hG x⟩
  have hQ : Continuous Q := hg.continuous.subtype_mk hG
  intro x
  let p := Q x
  let c := actualNativeRegularLevelChart f hf a hr p
  let O := levelAmbient f hf a hr p
  let P : F×nativeRegularLevelKernel (E:=E) f p→L[ℝ]Kmod :=
    (actualRegularLevelModelEquiv (E:=E) f p (hr p)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ F (nativeRegularLevelKernel (E:=E) f p))
  have hp : p∈c.source := actualNativeRegularLevelChart_mem f hf a hr p
  have hO := (O.smooth _ O.memSource).contMDiffAt (O.ambient.open_source.mem_nhds O.memSource)
  have hP : ContMDiff 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f p) IK ∞ P := P.contDiff.contMDiff
  have hRaw : ContMDiffAt IX IK ∞ (fun y => P (O.ambient (g y))) x :=
    hP.contMDiffAt.comp x (hO.comp x hg.contMDiffAt)
  have hWin : ∀ᶠ y in 𝓝 x, Q y∈c.source :=
    hQ.continuousAt (c.open_source.mem_nhds hp)
  have hChart : ContMDiffAt IX IK ∞ (c ∘ Q) x := by
    apply hRaw.congr_of_eventuallyEq
    filter_upwards [hWin] with y hy
    exact actualNativeRegularLevelChart_forward f hf a hr p (Q y) hy
  have ht : c p∈c.target := c.map_source hp
  have hci : ContMDiffOn IK IK ∞ c.symm c.target := contMDiffOn_chart_symm
  have hComp : ContMDiffAt IX IK ∞ (c.symm ∘ (c ∘ Q)) x :=
    (hci.contMDiffAt (c.open_target.mem_nhds ht)).comp x hChart
  apply hComp.congr_of_eventuallyEq
  filter_upwards [hWin] with y hy
  exact (c.left_inv hy).symm
end Lift

section Action
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
local notation "IG" => 𝓘(ℝ,D)

def actualNativeRegularLevel_originalAction (ψ : SmoothAction D G E M)
    (hInv : ∀ g p, f (ψ.action g p)=f p) :
    letI := actualNativeRegularLevelChartedSpace f hf a hr
    SmoothAction D G Kmod Z := by
  letI := actualNativeRegularLevelChartedSpace f hf a hr
  letI := actualNativeRegularLevel_isManifold f hf a hr
  let i : Z→M := Subtype.val
  have hi : ContMDiff IK IE ∞ i := actualNativeRegularLevel_inclusion_contMDiff f hf a hr
  have hg : ContMDiff (ModelWithCorners.prod IG IK) IE ∞ (fun x : G×Z => ψ.action x.1 (i x.2)) :=
    ψ.smooth.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd))
  exact {
    action := fun g p => ⟨ψ.action g p,(hInv g p).trans p.2⟩
    one := fun p => Subtype.ext (ψ.one p)
    mul := fun g h p => Subtype.ext (ψ.mul g h p)
    smooth := actualNativeRegularLevel_lift_contMDiff f hf a hr (ModelWithCorners.prod IG IK) _ hg (fun x : G×Z =>
      (hInv x.1 x.2).trans x.2.2) }

theorem actualNativeRegularLevel_originalAction_exact (ψ : SmoothAction D G E M)
    (hInv : ∀ g p, f (ψ.action g p)=f p) (g : G) (p : Z) :
    letI := actualNativeRegularLevelChartedSpace f hf a hr
    ((actualNativeRegularLevel_originalAction f hf a hr ψ hInv).action g p : M)=ψ.action g p := rfl
end Action

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace E M] [IsManifold IE ∞ M] in
theorem actualNativeRegularLevel_compact_of_originalProper (h : IsProperMap f) :
    CompactSpace Z := isCompact_iff_compactSpace.mp (h.isCompact_preimage (K:={a}) isCompact_singleton)

#print axioms actualNativeRegularLevel_lift_contMDiff
#print axioms actualNativeRegularLevel_originalAction
#print axioms actualNativeRegularLevel_originalAction_exact
#print axioms actualNativeRegularLevel_compact_of_originalProper
end CannasHarness.Smooth.Ch30BookCircle
