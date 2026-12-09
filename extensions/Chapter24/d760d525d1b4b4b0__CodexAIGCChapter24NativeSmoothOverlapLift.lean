import CannasHarness.CodexAIGCChapter24NativeSmoothOverlapDisk

/-! A fixed genuine transporter followed by the normalized smooth
orbit correction produces a smooth overlap lift in the original two
transverse coordinate models. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch24FiniteStabilizer
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)
local notation "F" => (D →L[ℝ] ℝ)

variable {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
  {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]

abbrev nativeOverlapInput (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (g : G) (u : K₁) : M := ψ.action g (S₁.param u)

abbrev nativeOverlapCorrected (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (g : G) (u : K₁) : M :=
  let x := nativeOverlapInput S₁ g u
  ψ.action (S₂.gauge.move x) x

abbrev nativeOverlapLift (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (g : G) (u : K₁) : K₂ :=
  S₂.read (nativeOverlapCorrected S₁ S₂ g u)

/-- All data needed on a genuine local overlap patch: the map takes
values in the target disk, is smooth, and literally moves each point
along its original group orbit. -/
structure NativeOverlapLiftPatch (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (g : G) (u₀ : K₁) (v₀ : K₂) where
  domain : Set K₁
  open_domain : IsOpen domain
  at_base : u₀ ∈ domain
  in_source : domain ⊆ S₁.disk
  in_gauge : MapsTo (nativeOverlapInput S₁ g) domain S₂.gauge.domain
  lands_in : MapsTo (nativeOverlapLift S₁ S₂ g) domain S₂.disk
  smooth_lift : ContMDiffOn 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) ∞ (nativeOverlapLift S₁ S₂ g) domain
  base_lift : nativeOverlapLift S₁ S₂ g u₀ = v₀
  lifted : ∀ u ∈ domain, S₂.param (nativeOverlapLift S₁ S₂ g u) =
    ψ.action (S₂.gauge.move (nativeOverlapInput S₁ g u) * g) (S₁.param u)

/-- The actual smooth lift at a pair of corresponding orbit
representatives. No abstract quotient lifting property is used. -/
theorem exists_nativeOverlapLiftPatch (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂) (hμ : IsMomentMap ψ η μ)
    (u₀ : K₁) (hu₀ : u₀ ∈ S₁.disk) (v₀ : K₂) (hv₀ : v₀ ∈ S₂.disk)
    (g : G) (hg : ψ.action g (S₁.param u₀) = S₂.param v₀) :
    Nonempty (NativeOverlapLiftPatch S₁ S₂ g u₀ v₀) := by
  let b := nativeOverlapInput S₁ g
  let c := nativeOverlapCorrected S₁ S₂ g
  let L := nativeOverlapLift S₁ S₂ g
  let V := S₁.disk ∩ b ⁻¹' S₂.gauge.domain
  have hb : ContMDiffOn 𝓘(ℝ,K₁) Iₑ ∞ b S₁.disk :=
    (fixedElement_contMDiff ψ g).comp_contMDiffOn S₁.smooth_param
  have hV : IsOpen V := hb.continuousOn.isOpen_inter_preimage S₁.disk_open S₂.gauge.open_domain
  have hbu : b u₀ = S₂.param v₀ := hg
  have huV : u₀ ∈ V := by
    refine ⟨hu₀,?_⟩
    change b u₀ ∈ S₂.gauge.domain
    rw [hbu]
    exact S₂.in_gauge v₀ hv₀
  have hc : ContMDiffOn 𝓘(ℝ,K₁) Iₑ ∞ c V :=
    S₂.gauge.smooth_corrected.comp (hb.mono inter_subset_left) inter_subset_right
  have huC : c u₀ = S₂.param v₀ := by
    change ψ.action (S₂.gauge.move (b u₀)) (b u₀) = S₂.param v₀
    rw [hbu,S₂.gauge.identity_on_zero _ (S₂.in_gauge v₀ hv₀) (S₂.level_and_zero v₀ hv₀).2,ψ.one]
  let W := V ∩ c ⁻¹' S₂.visible
  have hW : IsOpen W := hc.continuousOn.isOpen_inter_preimage hV S₂.open_visible
  have huW : u₀ ∈ W := by
    refine ⟨huV,?_⟩
    change c u₀ ∈ S₂.visible
    rw [huC]
    exact S₂.param_visible v₀ hv₀
  have hLevels : μ p₁ = μ p₂ := calc
    μ p₁ = μ (S₁.param u₀) := (S₁.level_and_zero u₀ hu₀).1.symm
    _ = μ (b u₀) := (momentValue_preserved_comm ψ η μ hμ g (S₁.param u₀)).symm
    _ = μ (S₂.param v₀) := congrArg μ hbu
    _ = μ p₂ := (S₂.level_and_zero v₀ hv₀).1
  have hL : ContMDiffOn 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) ∞ L W :=
    S₂.smooth_read.comp (hc.mono inter_subset_left) (fun _ h ↦ h.2.1)
  have hBase : L u₀ = v₀ := (congrArg S₂.read huC).trans (S₂.read_param v₀ hv₀)
  refine ⟨⟨W,hW,huW,fun _ h ↦ h.1.1,fun _ h ↦ h.1.2,
    fun _ h ↦ h.2.2,hL,hBase,?_⟩⟩
  intro u hu
  have hz : P₂ (S₂.C.map (c u)) = 0 := S₂.gauge.solves (b u) hu.1.2
  have hm : μ (c u) = μ p₂ := calc
    μ (c u) = μ (b u) := momentValue_preserved_comm ψ η μ hμ (S₂.gauge.move (b u)) (b u)
    _ = μ (S₁.param u) := momentValue_preserved_comm ψ η μ hμ g (S₁.param u)
    _ = μ p₁ := (S₁.level_and_zero u hu.1.1).1
    _ = μ p₂ := hLevels
  calc
    S₂.param (L u) = c u := S₂.param_read (c u) hu.2 hm hz
    _ = ψ.action (S₂.gauge.move (b u) * g) (S₁.param u) :=
      (ψ.mul (S₂.gauge.move (b u)) g (S₁.param u)).symm

end CannasHarness.Smooth.Ch24FiniteSlice
