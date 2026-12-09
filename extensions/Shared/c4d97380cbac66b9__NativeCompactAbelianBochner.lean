import CannasHarness.NativeGlobalActionSpatialFDeriv
import CannasHarness.NativeBochnerMFDerivCenter
import CannasHarness.NativeBochnerCoordinateGerm
import CannasHarness.NativeInvariantCoordinateAction
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff Topology

namespace CannasHarness.NativeDelzant

variable {F E G M : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [ChartedSpace F G] [IsManifold (𝓘(ℝ,F)) 1 G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) 1 M]
    [MulAction G M]

local notation "IG" => 𝓘(ℝ,F)
local notation "IM" => 𝓘(ℝ,E)

def compactGroupProbabilityHaar (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)

instance compactGroupProbabilityHaar_probability : IsProbabilityMeasure (compactGroupProbabilityHaar G) :=
  isProbabilityMeasure_iff.mpr (haarMeasure_self
    (K₀ := (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)))

instance compactGroupProbabilityHaar_rightInvariant : IsMulRightInvariant (compactGroupProbabilityHaar G) := by
  constructor
  intro g
  have h : (fun x : G => x * g) = (fun x : G => g * x) := funext (fun x => mul_comm x g)
  rw [h]
  letI : IsMulLeftInvariant (compactGroupProbabilityHaar G) := by
    unfold compactGroupProbabilityHaar
    infer_instance
  exact map_mul_left_eq_self _ g

/-- For a genuine compact commutative smooth action, use the actual coordinate
action and its true derivative representation, not arbitrary local smooth data.
The average is formed with normalized Haar measure. -/
theorem compactAbelianAction_actual_bochner
    (p : M) (hfix : ∀ g : G, g • p = p)
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 (fun a : G × M => a.1 • a.2))
    (ρ : G →* (E →L[ℝ] E))
    (hρ : ∀ g : G, ρ g = mfderiv IM IM (fun y : M => g • y) p) :
    let c := chartAt E p
    let f : G → E → E := fun g x => c (g • c.symm x)
    ∃ e : OpenPartialHomeomorph E E, c p ∈ e.source ∧
      (∀ x ∈ e.source, e x = compactChartAverage (compactGroupProbabilityHaar G) ρ f x) ∧
      HasStrictFDerivAt e (ContinuousLinearMap.id ℝ E) (c p) ∧
      ∀ h : G, ∀ᶠ x in 𝓝 (c p), x ∈ e.source ∧ f h x ∈ e.source ∧
        e (f h x) = ρ h (e x) := by
  dsimp only
  let c := chartAt E p
  let f : G → E → E := fun g x => c (g • c.symm x)
  obtain ⟨V, hV, hpV, hVc, hgV, hU, hpU, hcenter, hmap, hmul, hf⟩ :=
    compactAction_invariant_chart_coordinates c hA.continuous p hfix (mem_chart_source E p)
  let U := c '' V
  let D : G × E → E →L[ℝ] E := fun a => fderiv ℝ (f a.1) a.2
  have hAV : ∀ t : G, ∀ x ∈ V, t • x ∈ c.source := fun t x hx => hVc (hgV t x hx)
  have hD : ContinuousOn D ((univ : Set G) ×ˢ U) :=
    joint_action_spatial_fderiv_continuousOn (fun a : G × M => a.1 • a.2) hA p V hV hVc hAV
  have hslice (g : G) : MDifferentiableAt IM IM (fun y : M => g • y) p := by
    have h : ContMDiff IM IM 1 (fun y : M => g • y) :=
      hA.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
    exact h.mdifferentiable one_ne_zero p
  have htan (g : G) : D (g,c p) = ρ g := by
    rw [hρ]
    have hh := fixed_point_chart_fderiv_eq_mfderiv (fun y : M => g • y) p (hfix g) (hslice g)
    simpa only [D,f,c,extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,id_comp,comp_id,Function.comp_def,id_eq] using hh
  have hpt : Continuous (fun g : G => (g,c p)) := continuous_id.prodMk continuous_const
  have hptU : ∀ g : G, (g,c p) ∈ ((univ : Set G) ×ˢ U) := fun _ => ⟨mem_univ _,hpU⟩
  have hρc : Continuous ρ := by
    have hcd := hD.comp_continuous hpt hptU
    exact hcd.congr fun g => htan g
  have hgcont (x : E) (hx : x ∈ U) : Continuous (fun g : G => f g x) :=
    hf.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,hx⟩)
  have hd (g : G) (x : E) (hx : x ∈ U) : HasFDerivAt (f g) (D (g,x)) x := by
    let e := chartAt F g
    let q : F × E := (e g,x)
    let Fg := fun a : F × E => c (e.symm a.1 • c.symm a.2)
    have hs := joint_action_chart_contDiffOn (fun a : G × M => a.1 • a.2)
      hA g p V hVc hAV
    have hq : q ∈ e.target ×ˢ U := ⟨e.map_source (mem_chart_source F g),hx⟩
    have hh := chart_action_has_spatial_fderiv Fg _ (e.open_target.prod hU) hs q hq
    have hf' : (fun y : E => Fg (q.1,y)) = f g := by
      funext y
      change c (e.symm (e g) • c.symm y) = c (g • c.symm y)
      rw [e.left_inv (mem_chart_source F g)]
    rw [hf'] at hh
    rw [show D (g,x) = fderiv ℝ (f g) x from rfl, hh.fderiv]
    exact hh
  have hmul' (h : G) : ∀ᶠ x in 𝓝 (c p), ∀ g : G, f g (f h x) = f (g*h) x := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    exact fun g => hmul g h x hx
  exact compactChartAverage_local_linearization (compactGroupProbabilityHaar G)
    ρ hρc f D (c p) hU hpU hD hd hgcont htan hcenter hmul'

end CannasHarness.NativeDelzant
