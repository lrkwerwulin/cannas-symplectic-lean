import CannasHarness.CodexAIGCChapter23ClosedRegularFiber
import CannasHarness.CodexAIGCChapter23SliceTransverse
import CannasHarness.CodexAIGCReduction

/-! Cannas da Silva §23.2 PDF151:b004 and §23.3 PDF153:b004:
actual joint smoothness of the zero-level restricted group action in
the inherited regular-fiber atlas, and its injective orbit differential. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped Manifold ContDiff
open Set Filter Topology ChartedSpace

namespace CannasHarness.Smooth.Ch23MomentImage

section Lift
variable {E F M H N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace N] [ChartedSpace H N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (f : M → F) (y : F)
local notation "Z" => {x : M // f x = y}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))

/-- The installed regular-fiber atlas has the native smooth lifting
property: a map into the fiber is smooth when its ambient composite is. -/
theorem regularFiber_contMDiff_of_val
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (g : N → Z) (hg : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ (Subtype.val ∘ g)) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,Q) ∞ g := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  letI := regularFiberIsManifold (E := E) f y hf hr
  intro x
  let p := g x
  let K := (fderiv ℝ (f ∘ (chartAt E p.val).symm) (chartAt E p.val p.val)).ker
  let e : OpenPartialHomeomorph M (F × K) :=
    (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose
  let A : Q ≃L[ℝ] K := regularChartKernelModel (E := E) f hf p.val (hr p)
  let r : M → Q := fun m ↦ A.symm (e m).2
  let c := chartAt Q p
  have he := (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose_spec
  have hp : p.val ∈ e.source := he.1
  have hrc : r ∘ (Subtype.val : Z → M) = (c : Z → Q) := rfl
  have hread : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Q) ∞ r p.val :=
    (A.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffAt.comp p.val
      ((he.2.2.2.1 p.val hp).contMDiffAt (e.open_source.mem_nhds hp))
  have hcoord : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,Q) ∞ (c ∘ g) x := by
    have hh := hread.comp x (hg x)
    change ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,Q) ∞ ((r ∘ Subtype.val) ∘ g) x at hh
    rwa [hrc] at hh
  have hcp : p ∈ c.source := mem_chart_source Q p
  have hct : c p ∈ c.target := c.map_source hcp
  have hback := (contMDiffOn_chart_symm (I := 𝓘(ℝ,Q)) (x := p) (n := ∞) _ hct).contMDiffAt
    (c.open_target.mem_nhds hct)
  have hcont : Continuous g := hg.continuous.subtype_mk (fun v ↦ (g v).property)
  have hh := hback.comp x hcoord
  apply hh.congr_of_eventuallyEq
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcp)] with v hv
  change g v = c.symm (c (g v))
  exact (c.left_inv hv).symm

end Lift

section Moment
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

/-- The actual zero-level action is smooth in the already installed
regular-fiber atlas; its underlying action is the existing restriction. -/
def regularZeroSmoothAction (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val)) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    SmoothAction D G Q Z := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  refine { action := (· • ·), one := one_smul G, mul := mul_smul, smooth := ?_ }
  let f : G × Z → Z := fun gp ↦ gp.1 • gp.2
  change ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,Q)) 𝓘(ℝ,Q) ∞ f
  letI : ChartedSpace (D × Q) (G × Z) :=
    (inferInstance : ChartedSpace (ModelProd D Q) (G × Z))
  rw [← modelWithCornersSelf_prod]
  apply regularFiber_contMDiff_of_val μ 0 h.smooth hr
  rw [modelWithCornersSelf_prod]
  have hi := regularFiberInclusion_contMDiff (E := E) μ 0 h.smooth hr
  exact ψ.smooth.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd))

theorem regularZeroSmoothAction_val (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (g : G) (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    ((regularZeroSmoothAction ψ η μ h hr).action g p).val = ψ.action g p.val := rfl

theorem regularZeroSmoothAction_toMulAction (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val)) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    (regularZeroSmoothAction ψ η μ h hr).toMulAction = zeroLevelAction h := rfl

theorem regularZeroSmoothAction_orbit_inclusion (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (v : D) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
    orbitLinear ψ p.val v =
      (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p)
        (orbitLinear (regularZeroSmoothAction ψ η μ h hr) p v) := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  let a := regularZeroSmoothAction ψ η μ h hr
  let j : Z → M := Subtype.val
  let o : G → Z := fun g ↦ a.action g p
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,Q) ∞ o :=
    a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hj := regularFiberInclusion_contMDiff (E := E) μ 0 h.smooth hr
  have hbase : o (1 : G) = p := a.one p
  have hchain := mfderiv_comp (1 : G) (hj.mdifferentiableAt (by simp))
    (ho.mdifferentiableAt (by simp))
  have hv := congrArg (fun L : D →L[ℝ] E ↦ L v) hchain
  change orbitLinear ψ p.val v = (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) j (o 1))
    ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,Q) o 1) v) at hv
  rw [hbase] at hv
  exact hv

theorem regularZeroSmoothAction_orbit_injective (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
    Function.Injective (orbitLinear (regularZeroSmoothAction ψ η μ h hr) p) := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  have hamb := (moment_surjective_iff_orbit_injective ψ η μ h p.val).mp (hr p)
  intro u v huv
  apply hamb
  rw [regularZeroSmoothAction_orbit_inclusion ψ η μ h hr p u,
    regularZeroSmoothAction_orbit_inclusion ψ η μ h hr p v,huv]

/-- The V181 IFT slice is now available on the literal regular zero
fiber itself, without assuming a smooth action on that fiber. -/
theorem exists_regularZeroSliceLocalProduct [IsManifold 𝓘(ℝ,D) ∞ G]
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
    let a := regularZeroSmoothAction ψ η μ h hr
    ∃ K : Submodule ℝ Q, IsCompl (orbitLinear a p).range K ∧
      ∃ e : OpenPartialHomeomorph (G × K) Z, (1,0) ∈ e.source ∧
        EqOn e (Ch23ProperSlice.chartSliceProduct a p K) e.source := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  exact Ch23ProperSlice.exists_chartSliceLocalProduct (regularZeroSmoothAction ψ η μ h hr) p
    (regularZeroSmoothAction_orbit_injective ψ η μ h hr p)

#print axioms exists_regularZeroSliceLocalProduct
#print axioms regularFiber_contMDiff_of_val
#print axioms regularZeroSmoothAction
#print axioms regularZeroSmoothAction_val
#print axioms regularZeroSmoothAction_toMulAction
#print axioms regularZeroSmoothAction_orbit_inclusion
#print axioms regularZeroSmoothAction_orbit_injective

end Moment
end CannasHarness.Smooth.Ch23MomentImage
