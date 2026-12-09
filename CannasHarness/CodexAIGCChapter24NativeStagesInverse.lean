import CannasHarness.CodexAIGCChapter24NativeStagesForward

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, smooth local lifts of the projection between native zero levels and smoothness of the inverse quotient comparison. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth
open Ch24ProductMoment

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

open Ch23MomentImage
open Set Topology Function

/-- A pointwise version of the installed regular-fiber smooth lift. -/
theorem regularFiber_contMDiffAt_of_val_native
    {D V N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace N] [ChartedSpace V N]
    (f : M → D) (y : D) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f)
    (hr : ∀ p : {x : M // f x = y}, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p.val))
    (g : N → {x : M // f x = y}) (x : N)
    (hg : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Subtype.val ∘ g) x) :
    letI := regularFiberChartedSpace f y hf hr
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ D))) ∞ g x := by
  letI := regularFiberChartedSpace f y hf hr
  letI := regularFiberIsManifold f y hf hr
  let Q := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ D))
  let p := g x
  let K := (fderiv ℝ (f ∘ (chartAt E p.val).symm) (chartAt E p.val p.val)).ker
  let e : OpenPartialHomeomorph M (D × K) :=
    (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose
  let auxA : Q ≃L[ℝ] K := regularChartKernelModel (E := E) f hf p.val (hr p)
  let r : M → Q := fun m ↦ auxA.symm (e m).2
  let c := chartAt Q p
  have he := (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose_spec
  have hp : p.val ∈ e.source := he.1
  have hrc : r ∘ (Subtype.val : {x : M // f x = y} → M) = c := rfl
  have hread : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Q) ∞ r p.val :=
    (auxA.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffAt.comp p.val
      ((he.2.2.2.1 p.val hp).contMDiffAt (e.open_source.mem_nhds hp))
  have hcoord : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,Q) ∞ (c ∘ g) x := by
    have hh := hread.comp x hg
    change ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,Q) ∞ ((r ∘ Subtype.val) ∘ g) x at hh
    rwa [hrc] at hh
  have hcp : p ∈ c.source := mem_chart_source Q p
  have hct : c p ∈ c.target := c.map_source hcp
  have hback := (contMDiffOn_chart_symm (I := 𝓘(ℝ,Q)) (x := p) (n := ∞) _ hct).contMDiffAt
    (c.open_target.mem_nhds hct)
  have hcont : ContinuousAt g x := IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hg.continuousAt
  have hh := hback.comp x hcoord
  apply hh.congr_of_eventuallyEq
  filter_upwards [hcont.preimage_mem_nhds (c.open_source.mem_nhds hcp)] with v hv
  exact (c.left_inv hv).symm

local instance : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  prodChartedSpace D₁ G₁ D₂ G₂

section
variable {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (h₁ : IsMomentMap (firstAction ψ) w (firstMoment μ))

local notation "B" => ProductReductionFirstQuotient h₁
local notation "ν" => productReductionSecondMoment h₁ (secondMoment_crossInvariant h)
local notation "Z" => {p : M // μ p = 0}
local notation "S" => {b : B // ν b = 0}
local notation "comm" => (fun a b p => (factorActions_commute ψ a b p).symm)
local notation "A" => productReductionResidualMulAction h₁ (firstMoment_crossInvariant h) comm

open Ch23MomentImage Ch23ProperSlice
open Set Topology Function

local notation "L" => ProductReductionFirstLevel (firstMoment μ)
local notation "π" => productReductionFirstProjection h₁
local notation "Q₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E -
  Module.finrank ℝ ((D₁ × D₂) →L[ℝ] ℝ)))
local notation "Q₁" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E -
  Module.finrank ℝ (D₁ →L[ℝ] ℝ)))
local notation "H₁" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₁ - Module.finrank ℝ D₁))
local notation "Q₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ H₁ -
  Module.finrank ℝ (D₂ →L[ℝ] ℝ)))
local notation "R" => MulAction.orbitRel (G₁ × G₂) Z
local notation "T" => MulAction.orbitRel G₂ S

local notation "H₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₀ - Module.finrank ℝ (D₁ × D₂)))
local notation "H₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q₂ - Module.finrank ℝ D₂))

variable [CompactSpace G₁] [CompactSpace G₂] [T2Space M]

omit [CompactSpace G₂] in
/-- The native first-stage smooth sections locally lift the stage-two
zero level into the direct zero level. -/
theorem stagedLevelProjection_exists_localSmoothSection
    (hr₀ : ∀ z : Z, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,(D₁ × D₂) →L[ℝ] ℝ) μ z.val))
    (hr₁ : ∀ z : L, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) (firstMoment μ) z.val))
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1) :
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∀ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    letI := regularFiberChartedSpace μ 0 h.smooth hr₀
    ∀ b : S, ∃ (U : Set S) (j : S → Z), IsOpen U ∧ b ∈ U ∧
      ContMDiffOn 𝓘(ℝ,Q₂) 𝓘(ℝ,Q₀) ∞ j U ∧
      ∀ y ∈ U, stagedLevelProjection h h₁ (j y) = y := by
  letI : MulAction G₁ L := zeroLevelAction h₁
  letI := regularFiberChartedSpace (firstMoment μ) 0 h₁.smooth hr₁
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  intro hn hr₂
  letI := regularFiberChartedSpace ν 0 hn hr₂
  letI := regularFiberChartedSpace μ 0 h.smooth hr₀
  intro b
  obtain ⟨U,k,hU,hb,hk,hπ,_⟩ := exists_nativeOrbitQuotientSmoothSection
    (regularZeroNativeOrbitData (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁) b.val
  have hzero (y : S) (hy : y.val ∈ U) : μ (k y.val).val = 0 := by
    apply (productMoment_eq_zero_iff μ _).2
    refine ⟨(k y.val).property, ?_⟩
    change ν (Quotient.mk (MulAction.orbitRel G₁ L) (k y.val)) = 0
    rw [hπ _ hy]
    exact y.property
  classical
  let j : S → Z := fun y => if hy : y.val ∈ U then ⟨(k y.val).val,hzero y hy⟩
    else ⟨(k b.val).val,hzero b hb⟩
  have hOp : IsOpen (Subtype.val ⁻¹' U : Set S) := hU.preimage continuous_subtype_val
  refine ⟨Subtype.val ⁻¹' U,j,hOp,hb,?_,?_⟩
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply regularFiber_contMDiffAt_of_val_native μ 0 h.smooth hr₀ j y
    letI : ChartedSpace H₁ (Quotient (MulAction.orbitRel G₁ L)) :=
      regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    have hval := regularFiberInclusion_contMDiff ν 0 hn hr₂
    have hloc := ((hk _ hy).contMDiffAt (hU.mem_nhds hy)).comp y (hval y)
    have hi := regularFiberInclusion_contMDiff (firstMoment μ) 0 h₁.smooth hr₁
    apply ((hi _).comp y hloc).congr_of_eventuallyEq
    filter_upwards [hOp.mem_nhds hy] with t ht
    change t.val ∈ U at ht
    simp [j, ht, Function.comp_def]
  · intro y hy
    change y.val ∈ U at hy
    apply Subtype.ext
    change π (⟨(j y).val, _⟩ : L) = y.val
    have hj : j y = ⟨(k y.val).val, hzero y hy⟩ := dif_pos hy
    simp only [hj]
    exact hπ y.val hy

theorem stagedOrbitHomeomorph_symm_contMDiff_of_nativeOrbitData
    (hr₀ : ∀ z : Z, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,(D₁ × D₂) →L[ℝ] ℝ) μ z.val))
    (hf₀ : ∀ z : Z, ∀ g : G₁ × G₂, ψ.action g z.val = z.val → g = 1)
    (hr₁ : ∀ z : L, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D₁ →L[ℝ] ℝ) (firstMoment μ) z.val))
    (hf₁ : ∀ z : L, ∀ g : G₁, (firstAction ψ).action g z.val = z.val → g = 1) :
    letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
      rw [modelWithCornersSelf_prod]
      exact Prod.instLieGroup
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
    ∀ (hn : ContMDiff 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ ν)
      (hr₂ : ∀ b : S, Surjective (mfderiv 𝓘(ℝ,H₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ν b.val)),
    letI := regularFiberChartedSpace ν 0 hn hr₂
    ∀ (d : ∀ b : Quotient T, NativeOrbitChartData D₂ G₂ Q₂ S H₂ b),
    letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
    letI := nativeOrbitQuotientChartedSpace d
    ContMDiff 𝓘(ℝ,H₂) 𝓘(ℝ,H₀) ∞ ((stagedOrbitHomeomorph h h₁).symm : Quotient T → Quotient R) := by
  letI : LieGroup 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  letI : ChartedSpace H₁ B := regularZeroNativeQuotientChartedSpace (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  letI : IsManifold 𝓘(ℝ,H₁) ∞ B := regularZeroNativeQuotientIsManifold (firstAction ψ) w (firstMoment μ) h₁ hr₁ hf₁
  intro hn hr₂
  letI := regularFiberChartedSpace ν 0 hn hr₂
  intro d
  letI := regularFiberChartedSpace μ 0 h.smooth hr₀
  letI : ChartedSpace H₀ (Quotient R) := regularZeroNativeQuotientChartedSpace ψ w μ h hr₀ hf₀
  letI := nativeOrbitQuotientChartedSpace d
  apply productReduction_contMDiff_of_localSections (E := Q₂) (F := H₂) (E' := H₀) (Quotient.mk T)
  · intro b
    obtain ⟨U,j,hU,hb,hj,hproj⟩ :=
      stagedLevelProjection_exists_localSmoothSection h h₁ hr₀ hr₁ hf₁ hn hr₂ b
    have hπ₀ := regularZeroNativeQuotientProjection_contMDiff ψ w μ h hr₀ hf₀
    apply ((hπ₀ _).comp b (hj.contMDiffAt (hU.mem_nhds hb))).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hb] with y hy
    change (stagedOrbitHomeomorph h h₁).symm (Quotient.mk T y) = Quotient.mk R (j y)
    apply (stagedOrbitHomeomorph h h₁).injective
    rw [Homeomorph.apply_symm_apply]
    change Quotient.mk T y = Quotient.mk T (stagedLevelProjection h h₁ (j y))
    rw [hproj _ hy]
  · intro b
    obtain ⟨U,j,hU,hb,hj,hπ,_⟩ := exists_nativeOrbitQuotientSmoothSection d b
    exact ⟨U,j,hU,hb,hj,hπ⟩

#print axioms stagedOrbitHomeomorph_symm_contMDiff_of_nativeOrbitData
#print axioms stagedLevelProjection_exists_localSmoothSection
#print axioms regularFiber_contMDiffAt_of_val_native
end
end CannasHarness.Smooth
